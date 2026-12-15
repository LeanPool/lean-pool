/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CoordinateReindex
public import LeanPool.C187.C187FormLocality

/-! # Ambient form reindex -/

@[expose] public section

open Filter MeasureTheory

namespace C187

noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι
local notation "State" => Lp ℝ 2 (volume : Measure X)

/-- The isometry on states induced by permuting the Euclidean coordinates. -/
def reindexState (e : Equiv.Perm ι) : State →ₗᵢ[ℝ] State :=
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  Lp.compMeasurePreservingₗᵢ ℝ T.symm T.symm.measurePreserving

theorem reindexState_ae (e : Equiv.Perm ι) (u : State) :
    ⇑(reindexState e u) =ᵐ[volume]
      (⇑u ∘ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem reindexState_weak (e : Equiv.Perm ι) {u : State} (hu : HasL2WeakPartials u) :
    HasL2WeakPartials (reindexState e u) := by
  obtain ⟨D, hD, hDL2⟩ := hu
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  exact ⟨fun i ↦ D (e.symm i) ∘ T.symm, (hD.reindex e).congr (reindexState_ae e u),
    fun i ↦ (hDL2 (e.symm i)).comp_measurePreserving T.symm.measurePreserving⟩

theorem reindexState_formPartials (e : Equiv.Perm ι) {u : State} (hu : HasL2WeakPartials u)
    (i : ι) :
    formPartials (reindexState e u) i =ᵐ[volume]
      (formPartials u (e.symm i) ∘ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm) := by
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hD : HasWeakPartials (⇑u) (formPartials u) := by
    classical
    simpa only [formPartials, dite_eq_left hu] using hu.choose_spec.1
  exact formPartials_ae_eq (reindexState_ae e u) (hD.reindex e)
    (fun j ↦ (formPartials_memLp hu (e.symm j)).comp_measurePreserving T.symm.measurePreserving) i

theorem reindexState_weight (e : Equiv.Perm ι) {W : X → ℝ}
    (hW : ∀ x, W ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x) = W x)
    {u : State} (hu : WeightFinite W (⇑u)) : WeightFinite W (⇑(reindexState e u)) := by
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hI : Integrable (fun x ↦ |W x| * u x ^ 2) volume := hu
  refine ((T.symm.measurePreserving.integrable_comp_of_integrable hI).congr ?_)
  filter_upwards [reindexState_ae e u] with x hx
  change |W (T.symm x)| * u (T.symm x) ^ 2 = |W x| * (reindexState e u) x ^ 2
  rw [hW x, hx]
  rfl

/-- A coordinate permutation is an exact isometry of the form whenever
both multiplication weights are invariant. Individual relabels can be checked
on the ambient space before imposing antisymmetry. -/
theorem weightedSchrodingerForm_reindex (e : Equiv.Perm ι) {U V : X → ℝ} (g : ℝ)
    (hU : ∀ x, U ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x) = U x)
    (hV : ∀ x, V ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x) = V x)
    {u v : State} (hu : HasL2WeakPartials u) (hv : HasL2WeakPartials v) :
    weightedSchrodingerForm U V g (reindexState e u) (reindexState e v) =
      weightedSchrodingerForm U V g u v := by
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hmul (W : X → ℝ) (hW : ∀ x, W (T.symm x) = W x) :
      (∫ x, W x * (reindexState e u) x * (reindexState e v) x) = ∫ x, W x * u x * v x := by
    rw [← T.symm.measurePreserving.integral_comp T.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ W x * u x * v x)]
    apply integral_congr_ae
    filter_upwards [reindexState_ae e u, reindexState_ae e v] with x hux hvx
    exact show W x * (reindexState e u) x * (reindexState e v) x =
      W (T.symm x) * u (T.symm x) * v (T.symm x) by rw [hW, hux, hvx]; rfl
  have hgrad (i : ι) :
      (∫ x, formPartials (reindexState e u) i x * formPartials (reindexState e v) i x) =
        ∫ x, formPartials u (e.symm i) x * formPartials v (e.symm i) x := by
    rw [← T.symm.measurePreserving.integral_comp T.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ formPartials u (e.symm i) x * formPartials v (e.symm i) x)]
    apply integral_congr_ae
    filter_upwards [reindexState_formPartials e hu i, reindexState_formPartials e hv i] with x
        hux hvx
    rw [hux, hvx]
    rfl
  unfold weightedSchrodingerForm
  rw [hmul U hU, hmul V hV]
  simp_rw [hgrad]
  have hs := Fintype.sum_equiv e.symm
    (fun i ↦ ∫ x, formPartials u (e.symm i) x * formPartials v (e.symm i) x)
    (fun i ↦ ∫ x, formPartials u i x * formPartials v i x) (fun _ ↦ rfl)
  rw [hs]

end
end C187
