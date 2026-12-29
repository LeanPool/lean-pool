/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Curves.GM.Matrix

/-!
# Path basis on Gm with prescribed comparison

We normalize the loop generator to have period 2πi, and the chosen
path to correspond to a given logarithm. This needs distinct endpoints
(unless the log is zero) since PathBasis fixes the reference path between
a point and itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace PathBasis

theorem exists_adjusted {C α : Type*} [TopologicalSpace C] (b : PathBasis C α)
    {x y : C} (hne : x ≠ y) (γ : πpath x y) :
    ∃ c : PathBasis C α, (∀ i, c.gen x i = b.gen x i) ∧ c.refPath x y = γ := by
  classical
  let f := Function.update (b.refPath x) y γ
  have h : f x = .refl x := by simp [f, hne]
  refine ⟨.ofFundamentalGroup f (b.loops x), ?_, ?_⟩
  · intro i
    rw [ofFundamentalGroup_gen _ _ h]
    rfl
  · rw [ofFundamentalGroup_refPath, h]
    simp [f]

end PathBasis

namespace GM

open Matrix Complex

theorem sumWord {M : Type*} [AddCommMonoid M] (f : Word Unit 1 → M) :
    ∑ i, f i = f letter + f empty := by
  rw [← wordEquiv.sum_comp, Fin.sum_univ_two, wordEquiv_zero, wordEquiv_one]

variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}

/-- The `GM` value assembled from `poleDlog (puncture k)`. -/
abbrev forms (k : Type) [Field k] := poleDlog (puncture k)

/-- Alignment of the comparison matrix. -/
def Aligned (b : PathBasis (Sol ι (R k)) Unit) (x y : Sol ι (R k)) (ℓ : ℂ) : Prop :=
  b.compGL (forms k) 1 x y = (matrix ℓ).P

variable (curveTopology : CurveTopo) (perfectComparison : Perfect) (freeLine : FreeLine)
  {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}

include curveTopology perfectComparison freeLine in
theorem aligned_of
    (h : regularWord (b.gen x ()) [ω k] = tatePeriod)
    (g : regularWord (b.refPath x y) [ω k] = ℓ) :
    Aligned b x y ℓ := by
  have B := poleDlog_basis (curveTopology := curveTopology) (freeLine := freeLine)
    (perfectComparison := perfectComparison) (puncture k) ι
  apply Units.ext
  ext i j
  rw [matrix_apply]
  cases i using casesWord <;> cases j using casesWord
  · rw [b.compGL_leading (perfectComparison := perfectComparison) (curveTopology := curveTopology)
      B _ _ _ _ _ rfl, wordEquiv_symm_letter]
    change (b.firstPeriod (poleDlog (puncture k)) x () ()) * 1 = tatePeriod
    rw [mul_one]
    exact h
  · have H := congrFun (b.compGL_betti (perfectComparison := perfectComparison)
      (curveTopology := curveTopology) B _ (b.refPath x y)) letter
    rw [regularHolonomy_coeff, b.betti_refPath, Matrix.mulVec, dotProduct, sumWord] at H
    simp [Series.coeff_eq] at H
    simp only [wordEquiv_symm_letter, Fin.isValue, wordEquiv_symm_empty, of_apply, cons_val',
      cons_val_one, cons_val_fin_one, cons_val_zero]
    exact H.trans g
  · rw [b.compGL_triangular (perfectComparison := perfectComparison)
      (curveTopology := curveTopology) B _ _ _ _ _ (by decide)]
    simp
  · rw [b.compGL_leading (perfectComparison := perfectComparison)
      (curveTopology := curveTopology) B _ _ _ _ _ rfl]
    rfl

include curveTopology perfectComparison freeLine in
theorem exists_aligned (h : exp ℓ = y (t k) / x (t k)) (he : x = y → ℓ = 0) :
    ∃ b, Aligned b x y ℓ := by
  obtain ⟨b, hb⟩ := poleLine_normal (curveTopology := curveTopology) (freeLine := freeLine)
    (puncture k) ι
  have hg : regularWord (b.gen x ()) [ω k] = tatePeriod :=
    (hb x () ()).trans (ite_eq_left rfl)
  by_cases hne : x = y
  · subst y
    have : IsAnalyticCurve (Sol ι (R k)) := analyticCurve curveTopology
    exact ⟨b, aligned_of curveTopology perfectComparison freeLine hg
      (by simp [regularWord, he rfl])⟩
  · obtain ⟨c, hc, hr⟩ := b.exists_adjusted hne (.mk (expPath ℓ h))
    exact ⟨c, aligned_of curveTopology perfectComparison freeLine (by rw [hc, hg])
      (by rw [hr, regularWord_expPath (curveTopology := curveTopology)])⟩

include curveTopology perfectComparison freeLine in
theorem Aligned.log_eq (h : Aligned b x y ℓ) (γ : πpath x y) :
    regularWord γ [ω k] = tatePeriod * (b.betti ℤ 1 γ [()] : ℂ) + ℓ := by
  have basis := poleDlog_basis (curveTopology := curveTopology) (freeLine := freeLine)
    (perfectComparison := perfectComparison) (puncture k) ι
  have H := congrFun (b.compGL_betti (perfectComparison := perfectComparison)
    (curveTopology := curveTopology) basis _ γ) letter
  rw [h, regularHolonomy_coeff, Matrix.mulVec, dotProduct, sumWord, Series.coeff_eq,
    Series.coeff_eq] at H
  simp only [matrix_apply, wordEquiv_symm_letter, Fin.isValue, of_apply, cons_val', cons_val_zero,
    cons_val_fin_one, val_letter, wordEquiv_symm_empty, cons_val_one, val_empty,
    PathBasis.betti_nil, mul_one, List.map_cons, List.map_nil] at H
  rw [← b.map_betti (Int.castRingHom ℂ)] at H
  simpa [-PathBasis.map_betti] using H.symm

end GM
end OAI.NumberTheory.Transcendence.Curves
