module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Effective Ridout for integer polynomials of arbitrary content

The cutoff uses the coefficients of the polynomial as given. The definitions
below spell out the multiplier from the Granville–Ridout development.
-/

@[expose] public section
noncomputable section
namespace EffectiveGranville
open Real

/-- Sum in ℝ of the absolute values of the coefficients of f. -/
def coeffNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- One plus the natural logarithm of the coefficient norm. -/
def height (f : Polynomial ℤ) : ℝ := 1 + log (coeffNorm f)

/-- Sum of the natural logarithms of the primes in S, zero for the empty set. -/
def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, log l

namespace Bounds

/-- Scale the rounded reciprocal error m by 10⁴. -/
def E (m : ℕ) : ℕ := 10^4 * m

/-- Power of two with exponent 10¹⁰ times the form degree d times E m. -/
def s (d m : ℕ) : ℕ := 2^(10^10 * d * E m)

/-- Apply the base-two exponential twice to the square of s. -/
def L (d m : ℕ) : ℕ := 2^(2^(s d m ^ 2))

/-- The 200th power of L. -/
def S (d m : ℕ) : ℕ := L d m ^ 200

/-- Two raised to the ceiling of twice the triple natural exponential of S. -/
def k (d m : ℕ) : ℕ := 2^⌈2 * exp (exp (exp (S d m)))⌉₊

/-- Square of k. -/
def Q (d m : ℕ) : ℕ := k d m ^ 2

/-- Square of Q times the ceiling of the natural exponential of k. -/
def n (d m : ℕ) : ℕ := Q d m ^ 2 * ⌈exp (k d m)⌉₊

end Bounds

/-- Double natural exponential of Bounds.n for form degree d and reciprocal scale m. -/
def granvilleCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

end EffectiveGranville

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
      ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := by sorry

end EffectiveRidoutFull
