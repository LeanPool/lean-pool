/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Defs
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import LeanPool.OQP34.PaperLib.Intervals
public import Mathlib.NumberTheory.Real.Irrational

/-!
# The test polynomial and the set of attainable γ

For a correlation `p` in the scenario with three settings and three outcomes, and a real `γ`,

`F(p, γ) = Σ_{x,y,a,b} a b p(a,b|x,y) - 2γ Σ_{x,a,b} a p(a,b|x,0) + γ²`

where the outcomes `0, 1, 2` are used as the weights `a` and `b`. For a set `C` of correlations,
`Γ(C)` is the set of `γ` for which some synchronous `p ∈ C` has `F(p, γ) = 0`.

* `OQP34.gammaSet_mono`: `Γ` is monotone.
* `OQP34.isFiniteUnionOfPointsAndIntervals_gammaSet`: if `C` is semialgebraic, `Γ(C)` is a
  finite union of points and open intervals (Tarski-Seidenberg, then the one-variable case).
* `OQP34.gammaSet_finite`: if moreover `Γ(C)` consists of rationals, it is finite.

This is Lemma 3 of the written proof.
-/

@[expose] public section

noncomputable section

open CStarAlgebra MvPolynomial

namespace OQP34

/-- The weight of an outcome: outcome `a` counts as the real number `a ∈ {0, 1, 2}`. -/
def wt (a : Outcome) : ℝ := ((a : ℕ) : ℝ)

/-- The coordinates of a correlation table in the scenario. -/
abbrev Coord : Type := Setting × Setting × Outcome × Outcome

/-- The test polynomial `F(p, γ)`. Bob's setting `0` is used for Alice's marginal, which keeps
`F` a polynomial on all tables without appealing to no-signalling. -/
def witnessF (p : BipartiteCorrelation Setting Setting Outcome Outcome) (γ : ℝ) : ℝ :=
  (∑ x, ∑ y, ∑ a, ∑ b, wt a * wt b * p x y a b) -
    2 * γ * (∑ x, ∑ a, ∑ b, wt a * p x 0 a b) + γ ^ 2

/-- `Γ(C)`: the values `γ` with `F(p, γ) = 0` for some synchronous `p ∈ C`. -/
def gammaSet (C : Set (BipartiteCorrelation Setting Setting Outcome Outcome)) : Set ℝ :=
  {γ | ∃ p ∈ C, IsSynchronous p ∧ witnessF p γ = 0}

theorem gammaSet_mono {C C' : Set (BipartiteCorrelation Setting Setting Outcome Outcome)}
    (h : C ⊆ C') : gammaSet C ⊆ gammaSet C' := by
  rintro γ ⟨p, hp, hs, hF⟩
  exact ⟨p, h hp, hs, hF⟩

/-! ### `F` as a polynomial in the flattened coordinates and `γ` -/

/-- The variables: `Sum.inl 0` is `γ`, `Sum.inr q` is the table entry at `q`. -/
abbrev Var : Type := Fin 1 ⊕ Coord

/-- `F` as a polynomial in the variables `Var`. -/
def witnessPoly : MvPolynomial Var ℝ :=
  (∑ q : Coord, C (wt q.2.2.1 * wt q.2.2.2) * X (Sum.inr q)) -
    2 * X (Sum.inl 0) * (∑ q : Setting × Outcome × Outcome,
      C (wt q.2.1) * X (Sum.inr (q.1, 0, q.2.1, q.2.2))) + X (Sum.inl 0) ^ 2

/-- The table with flattened coordinates `v ∘ Sum.inr`. -/
def tableOf (v : Var → ℝ) : BipartiteCorrelation Setting Setting Outcome Outcome :=
  (behaviorFlattenEquiv Setting Setting Outcome Outcome).symm (v ∘ Sum.inr)

theorem eval_witnessPoly (v : Var → ℝ) :
    eval v witnessPoly = witnessF (tableOf v) (v (Sum.inl 0)) := by
  simp only [witnessPoly, witnessF, tableOf, map_add, map_sub, map_mul, map_sum, map_pow,
    eval_C, eval_X, behaviorFlattenEquiv_symm_apply, Function.comp_apply]
  simp only [Fintype.sum_prod_type, map_ofNat]

/-! ### Lemma 3 -/

/-- The set of `v` whose table is a synchronous member of `C` with `F = 0`. -/
def gammaGraph (C : Set (BipartiteCorrelation Setting Setting Outcome Outcome)) :
    Set (Var → ℝ) :=
  {v | tableOf v ∈ C ∧ IsSynchronous (tableOf v) ∧ eval v witnessPoly = 0}

theorem isSemialgebraic_gammaGraph
    {C : Set (BipartiteCorrelation Setting Setting Outcome Outcome)}
    (hC : IsSemialgebraicBehaviorSet C) : TauCeti.IsSemialgebraic (gammaGraph C) := by
  classical
  -- membership in `C`
  have h1 : TauCeti.IsSemialgebraic {v : Var → ℝ | tableOf v ∈ C} := by
    have := (show TauCeti.IsSemialgebraic
      (behaviorFlattenEquiv Setting Setting Outcome Outcome '' C) from hC).preimage_comp
        (Sum.inr : Coord → Var)
    convert this using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, tableOf]
    constructor
    · intro hv
      exact ⟨_, hv, by simp⟩
    · rintro ⟨p, hp, hpv⟩
      rw [← hpv]
      simpa using hp
  -- synchrony
  have h2 : TauCeti.IsSemialgebraic {v : Var → ℝ | IsSynchronous (tableOf v)} := by
    have : {v : Var → ℝ | IsSynchronous (tableOf v)} =
        ⋂ i : Setting × Outcome × Outcome,
          (if i.2.1 ≠ i.2.2 then
            {v : Var → ℝ | eval v (X (Sum.inr (i.1, i.1, i.2.1, i.2.2))) = 0}
          else Set.univ) := by
      ext v
      simp only [Set.mem_ofPred_eq, IsSynchronous, Set.mem_iInter, tableOf,
        behaviorFlattenEquiv_symm_apply, Function.comp_apply, Prod.forall]
      constructor
      · intro h x a b
        by_cases hab : a ≠ b
        · simpa [hab, eval_X] using h x a b hab
        · simp [hab]
      · intro h x a b hab
        simpa [hab, eval_X] using h x a b
    rw [this]
    refine TauCeti.IsSemialgebraic.iInter fun i => ?_
    split_ifs
    · exact TauCeti.isSemialgebraic_eval_eq_zero _
    · exact TauCeti.isSemialgebraic_univ
  -- `F = 0`
  have h3 : TauCeti.IsSemialgebraic {v : Var → ℝ | eval v witnessPoly = 0} :=
    TauCeti.isSemialgebraic_eval_eq_zero _
  exact h1.inter (h2.inter h3)

/-- If `C` is semialgebraic, `Γ(C)` is a finite union of points and open intervals.
The projection argument follows Lemma 3 of the upstream written proof (commit
`d991cc4e8455b649a28aba074c483db08861b991`, section The test polynomial). -/
theorem isFiniteUnionOfPointsAndIntervals_gammaSet
    {C : Set (BipartiteCorrelation Setting Setting Outcome Outcome)}
    (hC : IsSemialgebraicBehaviorSet C) :
    (gammaSet C).IsFiniteUnionOfPointsAndIntervals := by
  have hproj := (isSemialgebraic_gammaGraph hC).setOf_exists_sumElim
  have hfin := hproj.isFiniteUnionOfPointsAndIntervals_fin_one
  convert hfin using 1
  ext γ
  simp only [gammaSet, gammaGraph, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hs, hF⟩
    refine ⟨behaviorFlattenEquiv Setting Setting Outcome Outcome p, ?_⟩
    have ht : tableOf (Sum.elim ![γ] (behaviorFlattenEquiv Setting Setting Outcome Outcome p)) =
        p := by
      ext x y a b; rfl
    refine ⟨by rw [ht]; exact hp, by rw [ht]; exact hs, ?_⟩
    rw [eval_witnessPoly, ht]
    simpa using hF
  · rintro ⟨y, hp, hs, hF⟩
    refine ⟨_, hp, hs, ?_⟩
    rw [eval_witnessPoly] at hF
    simpa using hF

/-- If `C` is semialgebraic and every element of `Γ(C)` is rational, then `Γ(C)` is finite. -/
theorem gammaSet_finite {C : Set (BipartiteCorrelation Setting Setting Outcome Outcome)}
    (hC : IsSemialgebraicBehaviorSet C)
    (hQ : ∀ γ ∈ gammaSet C, ∃ q : ℚ, γ = q) : (gammaSet C).Finite := by
  by_contra hinf
  obtain ⟨a, b, hab, hsub⟩ :=
    ((isFiniteUnionOfPointsAndIntervals_gammaSet hC).infinite_iff_exists_Ioo_subset).mp hinf
  obtain ⟨r, hr_irr, har, hrb⟩ := exists_irrational_btwn hab
  obtain ⟨q, hq⟩ := hQ r (hsub ⟨har, hrb⟩)
  exact hr_irr ⟨q, hq.symm⟩

end OQP34
