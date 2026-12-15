/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeakPartials
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.FinCases

/-! Euclidean coordinate isometries preserve the weak gradient on labeled configuration space. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace C187

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Transport of weak coordinate derivatives along a permutation of Euclidean axes. -/
theorem HasWeakPartials.reindex (e : ι ≃ κ)
    {f : EuclideanSpace ℝ ι → ℝ} {D : ι → EuclideanSpace ℝ ι → ℝ}
    (hD : HasWeakPartials f D) :
    let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    HasWeakPartials (f ∘ E.symm) (fun j ↦ D (e.symm j) ∘ E.symm) := by
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  change HasWeakPartials (f ∘ E.symm) (fun j ↦ D (e.symm j) ∘ E.symm)
  intro j φ hφ hφc
  have hEc : ContDiff ℝ ∞ (E : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hcomp := hD (e.symm j) (φ ∘ E) (hφ.comp hEc) (hφc.comp_homeomorph E.toHomeomorph)
  have hderiv (x : EuclideanSpace ℝ ι) :
      fderiv ℝ (φ ∘ E) x (EuclideanSpace.basisFun ι ℝ (e.symm j)) =
        fderiv ℝ φ (E x) (EuclideanSpace.basisFun κ ℝ j) := by
    have hφx := (hφ.differentiable (by simp) (E x)).hasFDerivAt
    have hEx := E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x)
    rw [(hφx.comp x hEx).fderiv]
    change fderiv ℝ φ (E x) (E (EuclideanSpace.basisFun ι ℝ (e.symm j))) = _
    classical
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
    simp [E, LinearIsometryEquiv.piLpCongrLeft_single]
  let l (y : EuclideanSpace ℝ κ) :=
    (f ∘ E.symm) y * fderiv ℝ φ y (EuclideanSpace.basisFun κ ℝ j)
  let r (y : EuclideanSpace ℝ κ) := (D (e.symm j) ∘ E.symm) y * φ y
  change (∫ y, l y) = -(∫ y, r y)
  rw [← E.measurePreserving.integral_comp E.toMeasurableEquiv.measurableEmbedding l,
    ← E.measurePreserving.integral_comp E.toMeasurableEquiv.measurableEmbedding r]
  simpa only [hderiv, l, r, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hcomp

/-- Transport of an L² function along a coordinate isometry preserves its quotient norm. -/
theorem norm_toLp_comp_euclideanReindex (e : ι ≃ κ) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 volume) :
    let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let hg := hf.comp_measurePreserving E.symm.measurePreserving
    ‖hg.toLp (f ∘ E.symm)‖ = ‖hf.toLp f‖ := by
  dsimp only
  rw [Lp.norm_toLp, Lp.norm_toLp,
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.measurePreserving]

/-- Reindexing preserves the sum of squared L² norms of the coordinate derivatives. -/
theorem sum_sq_norm_toLp_comp_euclideanReindex (e : ι ≃ κ) {D : ι → EuclideanSpace ℝ ι → ℝ}
    (hD : ∀ i, MemLp (D i) 2 volume) :
    let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let hG (j : κ) := (hD (e.symm j)).comp_measurePreserving E.symm.measurePreserving
    (∑ j : κ, ‖(hG j).toLp (D (e.symm j) ∘ E.symm)‖ ^ 2) =
      ∑ i : ι, ‖(hD i).toLp (D i)‖ ^ 2 := by
  dsimp only
  exact Fintype.sum_equiv e.symm _ _ fun j ↦
    congrArg (fun r : ℝ ↦ r ^ 2) (norm_toLp_comp_euclideanReindex e (hD (e.symm j)))

namespace PassB

/-- Index equivalence between particle-major trap coordinates and the two heat-kernel axes. -/
def particleAxisIndexEquiv (L : ℕ) : Fin L × Fin 2 ≃ Fin L ⊕ Fin L where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun j ↦ (j, 0)) (fun j ↦ (j, 1))
  left_inv := by
    rintro ⟨j, a⟩
    fin_cases a <;> simp
  right_inv := by
    rintro (j | j) <;> simp

/-- The isometry regrouping the printed trap coordinates by axis. -/
noncomputable def particleAxisReindex (L : ℕ) :
    EuclideanSpace ℝ (Fin L × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L ⊕ Fin L) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (particleAxisIndexEquiv L)

theorem volume_preserving_particleAxisReindex (L : ℕ) :
    MeasurePreserving (particleAxisReindex L) :=
  (particleAxisReindex L).measurePreserving

@[simp] theorem particleAxisReindex_inl {L : ℕ} (x : EuclideanSpace ℝ (Fin L × Fin 2)) (i : Fin L) :
    particleAxisReindex L x (Sum.inl i) = x (i, 0) := rfl

@[simp] theorem particleAxisReindex_inr {L : ℕ} (x : EuclideanSpace ℝ (Fin L × Fin 2)) (i : Fin L) :
    particleAxisReindex L x (Sum.inr i) = x (i, 1) := rfl

@[simp] theorem particleAxisReindex_symm_zero {L : ℕ}
    (y : EuclideanSpace ℝ (Fin L ⊕ Fin L)) (i : Fin L) :
    (particleAxisReindex L).symm y (i, 0) = y (Sum.inl i) := by
  rw [show particleAxisReindex L =
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (particleAxisIndexEquiv L) from rfl,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

@[simp] theorem particleAxisReindex_symm_one {L : ℕ}
    (y : EuclideanSpace ℝ (Fin L ⊕ Fin L)) (i : Fin L) :
    (particleAxisReindex L).symm y (i, 1) = y (Sum.inr i) := by
  rw [show particleAxisReindex L =
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (particleAxisIndexEquiv L) from rfl,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

end PassB
end C187

end
