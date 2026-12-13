module

public import Lean
import all RidoutFullSolution

/-! Check the proof and its transitive axioms. Run the additional body
traversal from a full Lean environment to see private imported proofs. -/

open Lean
namespace EffectiveRidoutFull.Audit

private meta def permitted := #[`propext, `Classical.choice, `Quot.sound]
private meta def root := ``EffectiveRidoutFull.effective_ridout_nonprimitive

private meta def checkProof : MetaM Unit := do
  let env ← getEnv
  for mod in #[`RidoutFullChallenge, `Challenge] do
    if (env.getModuleIdx? mod).isSome then throwError "unexpected import {mod}"
  let some (.thmInfo t) := env.checked.get.find? root | throwError "missing theorem {root}"
  let .ok ty := Lean.Kernel.check env {} t.value | throwError "kernel rejected {root}"
  unless Lean.Kernel.isDefEqGuarded env {} ty t.type do throwError "wrong proof type for {root}"
  let axs ← Lean.collectAxioms root
  unless axs == permitted do throwError "unexpected axioms for {root} {axs}"
  logInfo m!"{root} Kernel.check=true Lean.collectAxioms={axs}"

run_meta checkProof

/-- Traverse types, proof bodies, constructors and recursor rules with private
imports visible. Require exact agreement with Lean's transitive axiom collector. -/
public meta def sweep : MetaM Unit := do
  checkProof
  let env ← getEnv
  let mut pending := #[root]
  let mut seen : NameHashSet := {}
  let mut found : NameSet := {}
  let mut proofs : Nat := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "missing dependency {n}"
    if let .axiomInfo _ := c then
      unless permitted.contains n do throwError "forbidden axiom {n}"
      found := found.insert n
    if let .thmInfo _ := c then proofs := proofs + 1
    pending := pending ++ c.type.getUsedConstants
    if let some value := c.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
    if let .inductInfo i := c then pending := pending ++ i.ctors.toArray
    if let .recInfo r := c then
      pending := pending ++ r.all.toArray
      for rule in r.rules do pending := pending ++ rule.rhs.getUsedConstants
  let axs := found.toArray.qsort Name.lt
  unless axs == permitted do throwError "unexpected primitive set {axs}"
  logInfo m!"Body traversal reached {seen.size} declarations, {proofs} theorems, axioms={axs}"

end EffectiveRidoutFull.Audit
