# Effective Ridout for integer polynomials of arbitrary content

**Sigurd Høystad** · Lean 4.35.0 · [Apache-2.0](LICENSE)

The theorem `EffectiveRidoutFull.effective_ridout_nonprimitive` gives an explicit
denominator threshold for simultaneous real and finite-place approximation.
For example, one can apply it directly to $6X^2-12$ at $\sqrt 2$ using
$1+\log 18$ for the height. The input polynomial may have a common coefficient
factor. The numerator and denominator must still be coprime.

## Statement

Let $f=\sum_i f_i X^i\in\mathbb Z[X]$ have degree $d\ge 2$, with irreducible
image in $\mathbb Q[X]$ and real root $\alpha$. Fix a finite set $S$ of primes
and a real $0<\varepsilon\le 1$. Put

$$
h(f)=1+\log\sum_i |f_i|,\qquad s(S)=\sum_{\ell\in S}\log\ell,\qquad
m=\lceil 1/\varepsilon\rceil .
$$

Write $R(D,m)$ for `granvilleCutoff D m`, defined explicitly in
[RidoutFullChallenge.lean](RidoutFullChallenge.lean). For all coprime integers
$x\ne 0$ and $y>0$, the weak threshold

$$
(R(d+2,m)+1)(h(f)+s(S))\le\log y
$$

implies the strict inequality

$$
y^{-2-\varepsilon}
< \left|\alpha-\frac{x}{y}\right|
\prod_{\ell\in S}|x|_\ell\,|y|_\ell .
$$

All logarithms are natural and $|\ell|_\ell=1/\ell$. For $S=\varnothing$
the sum vanishes and the product is one. The degree in the cutoff remains
$d+2$, reflecting the two coordinate factors in the underlying binary form.
The multiplier is a noncomputable Lean expression involving exponentials
and ceilings. This development provides no numerical evaluator.

## Proof

[RidoutFullSolution.lean](RidoutFullSolution.lean) writes $f=cg$ with
$c$ the content and $g$ the primitive part. The degree hypothesis makes
$c$ nonzero. It is therefore a unit over $\mathbb Q$, so $g$ remains
irreducible over $\mathbb Q$. Gauss's lemma gives irreducibility in
$\mathbb Z[X]$. The degree and the real root are unchanged.

The supports coincide and $|f_i|=|c||g_i|\ge |g_i|$. Thus $h(g)\le h(f)$.
Writing $R=R(d+2,m)>0$, we have

$$
(h(g)+s(S))R\le (h(f)+s(S))R < (R+1)(h(f)+s(S))\le\log y,
$$

where strictness follows from $h(f)\ge 1$ and $s(S)\ge 0$.
The primitive theorem now applies to the original coordinates. The proof uses
[`ridout_of_granville`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Ridout.lean)
with [`Descent.strong`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Main.lean)
from the whole-value scalar Bézout clearing development.

## Scope and sources

At $\varepsilon=1/(t+1)$ for $t\in\mathbb N$, including zero, $m=t+1$.
Rounding $R(d+2,t+1)+1$ upward gives a natural multiplier for the input
domain of `RidoutWith` in Alpöge's [statement archive](https://alpo.ge/statements_only.tar.gz).
This comparison leaves the archive's particular `ridoutExplicit` bound open here.

The historical references are [Ridout (1957)](https://doi.org/10.1112/S0025579300001182),
[Roth (1955)](https://doi.org/10.1112/S0025579300000644) and its
[corrigendum](https://doi.org/10.1112/S0025579300000826), and
[Granville (1998)](https://doi.org/10.1155/S1073792898000592).
The pinned GranvilleRidout dependency builds on
[OpenAI's Lean development](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory).
Its proof uses the integer probe obstruction from OpenAI's
[Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)
and methods from [The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf).
[formalization.yaml](formalization.yaml) records source relationships and agent assistance.
No claim of literature priority is made.

## Verification

Use the pinned toolchain and committed manifest. Run the following in order
from the repository root.

```sh
lake --wfail build
lake build RidoutFullChallenge
lake --wfail build RidoutFullCompare
printf 'import RidoutFullAudit\nrun_meta EffectiveRidoutFull.Audit.sweep\n' |
  lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
```

The default targets build the proof and [audit](RidoutFullAudit.lean).
The isolated Mathlib challenge has one intentional `sorry`. The
[comparison](RidoutFullCompare.lean) reads its compiled declarations as data
and checks the theorem type and the definitions it uses. The final command
traverses the proof with private bodies visible. It requires exactly
`propext`, `Classical.choice` and `Quot.sound`.
[comparator.json](comparator.json) selects the single public theorem for
Lake Comparator. The [manual workflow](.github/workflows/palomar-preflight.yml)
requests the full Palomar mechanical preflight.
