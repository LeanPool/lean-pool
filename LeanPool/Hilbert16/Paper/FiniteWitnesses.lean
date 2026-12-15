/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Paper.AllDegreeArithmetic
public import LeanPool.Hilbert16.Proof.Geometry.SquareHost
public import LeanPool.Hilbert16.Proof.Iteration
public import LeanPool.Hilbert16.Proof.PerronEstimate

/-!
# Finite orbit witnesses for every sufficiently large degree

Liu, Qin and Sun, [arXiv:2611.37789](https://arxiv.org/abs/2611.37789), Theorem 1.1.

The statement records the chosen iteration depth, the exact witness count, and the degree
budget. All indexed orbits are hyperbolic limit cycles of the same field.
-/

@[expose] public section

namespace Hilbert16.Paper

/-- Every natural degree budget at least 343 admits one field with a finite injective family
of hyperbolic isolated orbit images whose count exceeds the source's real-power bound.

The constants `q` and `β` are fixed local abbreviations. Powers with the natural exponent
`j` are natural powers, and the power with exponent `β` is `Real.rpow`.
The additional depth, exact count and degree bracket retain the constructive witnesses in
the source. Discarding those extra clauses gives the finite-witness input used by `T01_Main`.

Proof, following the source and the seven steps of the DAG node:

1. Fix `D ≥ 343`, and put `λ = 101 + Real.sqrt 10593`, `q = Real.sqrt λ` and
   `β = Real.log 367 / Real.log q`. Apply the coverage clause of `A04_AllDegreeArithmetic`
   (`all_degree_arithmetic`) at the integer `(D : ℤ)`. Cast the natural lower bound
   to integers and identify `((D : ℤ) : ℝ)` with `(D : ℝ)`.
   It gives a natural `j ≥ 1` with `24 * q ^ j ≤ (D : ℝ) < 24 * q ^ (j + 1)`.
   Retain this same depth throughout the construction. The arithmetic theorem proves
   `24 * q < 343` and excludes the zero-depth case.

2. Apply `A02_Iteration` at this `j`. It gives a legal positive-power word `P` on a
   positive compact interval, exponent product one, actual natural length `L ≥ 1`, and
   `367 ^ j` selected distinct hyperbolic interior fixed points. Put `k = 367 ^ j` in `ℕ`
   and index these fixed points by `Fin k`. All fixed points belong to this single word.
   Its length obeys `L ≤ n j + b j`, where the natural budgets start at `(1, 0)` and obey
   `n (r + 1) = 200 * n r + 198 * b r + 796` and `b (r + 1) = 4 * n r + 2 * b r + 8`.
   Legality, the exponent product, interiority and the nonunit derivatives are exactly
   the inputs required by `G13_SquareHost`.

3. Cast these two budget sequences into `ℝ`. The casts preserve their initial values,
   nonnegativity, addition and multiplication, so the equality recurrences imply the
   inequalities in `A03_PerronEstimate` (`Hilbert16.perron_estimate`). Since `j ≥ 1`,
   that theorem gives `(n j : ℝ) + (b j : ℝ) < (507 / 100) * λ ^ j`.
   Cast the length bound and use transitivity to obtain
   `1 ≤ (L : ℝ) < (507 / 100) * λ ^ j`. The Perron theorem is applied to the budgets;
   no recurrence is imposed on the actual word length.

4. Apply `G13_SquareHost` once to this word and the whole `Fin k` family of fixed points.
   It gives one `X : Hilbert16Target.PolynomialVectorField` and one injective
   `O : Fin k → Set Hilbert16Target.Plane`. For every index `r`, its orbit image satisfies
   exactly `Hilbert16Target.HyperbolicLimitCycle X (O r)`. In particular this includes a
   genuine nonconstant periodic ODE solution, its range, an open isolating neighborhood,
   and a nonzero divergence integral over a positive period. These are provided by the
   host's existing `G14_FloquetOrbitBridge` obligation and its common first-return section;
   they are not inferred from a formal fixed-point count alone. Each component of `X`
   has total degree at most `d = 20 * max 2 (Nat.ceil (Real.sqrt (L : ℝ) / 2))` in `ℕ`.

5. Apply the degree clause of `all_degree_arithmetic` to `(L : ℝ)`, using step 3 and
   weakening its strict length upper bound. This gives `(d : ℝ) < 24 * q ^ j ≤ (D : ℝ)`.
   By `Nat.cast_lt`, `d < D`, hence `d ≤ D`. Compose this with the componentwise bounds
   from step 4. Retain the complete maximum in `d`: the case `d = 40` for short words
   is already handled by the arithmetic theorem. Only the degree bound is relaxed;
   the field `X` and every listed orbit stay the same.

6. Apply the count clause of `all_degree_arithmetic` at `(D : ℤ)` and the same bracketed
   `j`. After the same cast identifications as in step 1 it gives
   `((D : ℝ) / 343) ^ β < (367 : ℝ) ^ j`.
   Since `k = 367 ^ j` in `ℕ`, `Nat.cast_pow` identifies the right side with `(k : ℝ)`.
   This is the direct constructive count from source line 444. It does not require a
   supremum over fields or a numerical ceiling comparison. The separate comparison of
   `β` with the frozen rational exponent belongs to `A05_Exponent` and `T01_Main`.

7. Package `j`, the field `X`, the natural count `k` and the map `O` with the bracket
   and depth from step 1, the count identity from step 2, the degree bounds from step 5,
   the real count inequality from step 6, and the injectivity and orbit predicates from
   step 4. The injective map out of `Fin k` lists `k` geometrically distinct orbits;
   other cycles of `X` may exist. For the source's integer degree domain, any integer
   `D ≥ 343` is nonnegative and equals its natural representative after casting, so this
   natural-degree theorem gives the same witnesses for every such integer budget.

At `D = 343`, the real-power expression is 1 while `j ≥ 1` gives `k ≥ 367`.
Thus the strict count remains valid at the threshold.
Degrees below 343 are outside the statement. Orbit sets, rather than parametrizations or
periods, are the indices' values. One field is chosen before all its orbit predicates.
-/
theorem finite_witnesses (D : ℕ) (hD : 343 ≤ D) :
    let q : ℝ := Real.sqrt (101 + Real.sqrt 10593)
    let β : ℝ := Real.log 367 / Real.log q
    ∃ (j : ℕ) (X : Hilbert16Target.PolynomialVectorField) (k : ℕ)
      (O : Fin k → Set Hilbert16Target.Plane),
      1 ≤ j ∧ k = 367 ^ j ∧
      24 * q ^ j ≤ (D : ℝ) ∧ (D : ℝ) < 24 * q ^ (j + 1) ∧
      (∀ i : Fin 2, (X i).totalDegree ≤ D) ∧
      ((D : ℝ) / 343) ^ β < (k : ℝ) ∧
      Function.Injective O ∧ ∀ r : Fin k, Hilbert16Target.HyperbolicLimitCycle X (O r) := by
  dsimp only
  obtain ⟨hdegree, _, hcoverage, hcount⟩ := all_degree_arithmetic
  have hDint : (343 : ℤ) ≤ D := by exact_mod_cast hD
  obtain ⟨j, hj, hjlo, hjhi⟩ := hcoverage (D : ℤ) hDint
  norm_cast at hjlo hjhi
  let budgets : ℕ → ℕ × ℕ :=
    Nat.rec (1, 0) (fun _ previous ↦
      (200 * previous.1 + 198 * previous.2 + 796, 4 * previous.1 + 2 * previous.2 + 8))
  obtain ⟨lower, upper, P, p, hlower, hupper, hlegal, hlength_pos, hlength,
      hprod, hp_injective, hp⟩ := iteration j
  change P.length ≤ (budgets j).1 + (budgets j).2 at hlength
  have hn_step (r : ℕ) : ((budgets (r + 1)).1 : ℝ) ≤
      200 * ((budgets r).1 : ℝ) + 198 * ((budgets r).2 : ℝ) + 796 := by
    exact_mod_cast (le_refl (200 * (budgets r).1 + 198 * (budgets r).2 + 796))
  have hb_step (r : ℕ) : ((budgets (r + 1)).2 : ℝ) ≤
      4 * ((budgets r).1 : ℝ) + 2 * ((budgets r).2 : ℝ) + 8 := by
    exact_mod_cast (le_refl (4 * (budgets r).1 + 2 * (budgets r).2 + 8))
  have hbudget := perron_estimate
    (fun r ↦ ((budgets r).1 : ℝ)) (fun r ↦ ((budgets r).2 : ℝ))
    (fun r ↦ Nat.cast_nonneg _) (fun r ↦ Nat.cast_nonneg _)
    (by norm_num [budgets]) (by norm_num [budgets]) hn_step hb_step j hj
  have hlength_real : (P.length : ℝ) ≤ ((budgets j).1 : ℝ) + ((budgets j).2 : ℝ) := by
    exact_mod_cast hlength
  have hdegree_real := hdegree j P.length hj (by exact_mod_cast hlength_pos)
    (hlength_real.trans_lt hbudget).le
  have hdegree_nat : 20 * max 2 (Nat.ceil (Real.sqrt (P.length : ℝ) / 2)) ≤ D := by
    exact_mod_cast (hdegree_real.trans_le hjlo).le
  obtain ⟨X, O, hXdegree, hO_injective, hO⟩ := squareHost P lower upper
    ⟨hlower, hupper.le, hlegal⟩ hprod (367 ^ j) p hp_injective
    (fun r ↦ (hp r).1) (fun r ↦ (hp r).2.1) (fun r ↦ (hp r).2.2.2)
  refine ⟨j, X, 367 ^ j, O, hj, rfl, hjlo, hjhi,
    fun i ↦ (hXdegree i).trans hdegree_nat, ?_, hO_injective, hO⟩
  simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using
    hcount (D : ℤ) hDint j hj (by exact_mod_cast hjlo) (by exact_mod_cast hjhi)

end Hilbert16.Paper
