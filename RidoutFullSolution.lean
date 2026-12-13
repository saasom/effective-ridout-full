module

public import EffectiveGranville.Ridout
import EffectiveGranville.Main
import EffectiveRoth.Liouville

/-! Passing to the primitive part preserves the root and degree and can only
decrease the coefficient norm. The positive height term absorbs equality
at the stated threshold. -/

namespace EffectiveRidoutFull
open EffectiveGranville Polynomial Real

/-- Effective Ridout for a real root of an integer polynomial irreducible over ℚ.
The polynomial may have nonunit content. The fraction is reduced and the two
coordinate norms at each prime l are normalized by |l|ₗ = 1/l. -/
public theorem effective_ridout_nonprimitive (d : ℕ) (hd : 2 ≤ d)
    (f : ℤ[X]) (hf : f.natDegree = d) (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : aeval α f = 0) (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (x y : ℤ)
    (hx : x ≠ 0) (hy : 0 < y) (hxy : IsCoprime x y)
    (hl : (granvilleCutoff (d + 2) ⌈1 / ε⌉₊ + 1) * (height f + logSum S) ≤ log y) :
    (y : ℝ) ^ (-2 - ε) < |α - x / y| *
      ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := by
  have hn : f ≠ 0 := by intro h; simp [h] at hf; omega
  have hc : f.content ≠ 0 := mt content_eq_zero_iff.mp hn
  have hu : IsUnit (C ((Int.castRingHom ℚ) f.content)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hc))
  have hir : Irreducible f.primPart := by
    rw [eq_C_content_mul_primPart f, Polynomial.map_mul, map_C] at hi
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mpr
      ((associated_unit_mul_left _ _ hu).irreducible_iff.mp hi)
  have he (i) : f.coeff i = f.content * f.primPart.coeff i :=
    congrArg (fun p : ℤ[X] => p.coeff i) f.eq_C_content_mul_primPart |>.trans (coeff_C_mul _)
  have hs : f.support = f.primPart.support := by
    ext i
    rw [mem_support_iff, mem_support_iff, he, mul_ne_zero_iff]
    simp [hc]
  have hh : height f.primPart ≤ height f := by
    apply add_le_add_right
    have hp : 1 ≤ coeffNorm f.primPart := EffectiveRoth.norm_one f.primPart_ne_zero
    apply log_le_log (zero_lt_one.trans_le hp)
    unfold coeffNorm
    rw [hs]
    apply Finset.sum_le_sum
    intro i _
    rw [he, Int.cast_mul, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hc)
  have h0 : 0 < height f + logSum S := by
    have h1 : 1 ≤ height f := EffectiveRoth.height_one hn
    have h2 : 0 ≤ logSum S := Finset.sum_nonneg fun l h =>
      log_nonneg (by exact_mod_cast (hS l h).one_le)
    exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le h1) h2
  refine ridout_of_granville Descent.strong _ f.isPrimitive_primPart hir
    (by rw [natDegree_primPart, hf]; exact hd) α (aeval_primPart_eq_zero hn hα)
    S hS ε hε hε' x y hx hy hxy ?_
  rw [natDegree_primPart, hf]
  refine lt_of_lt_of_le ?_ hl
  rw [add_mul (granvilleCutoff _ _) 1, one_mul, mul_comm (granvilleCutoff _ _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_left hh _) (exp_pos _).le)
    (lt_add_of_pos_right _ h0)

end EffectiveRidoutFull
