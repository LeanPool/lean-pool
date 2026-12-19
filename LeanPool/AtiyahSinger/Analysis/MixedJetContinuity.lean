/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.SmoothCompositionFamilies

/-!
# Continuity of families of mixed jets

Restrict and compose continuously varying derivatives of smooth maps.
The external parameter only has a topological space structure.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Set Topology
open scoped ContDiff

private theorem continuous_twice_jets
    {T X V : Type*} [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : T → X → V)
    (hjets : ∀ k : ℕ, Continuous (fun p : T × X ↦ iteratedFDeriv ℝ k (f p.1) p.2))
    (j : ℕ) : ∀ i : ℕ, Continuous
      (fun p : T × X ↦ iteratedFDeriv ℝ i (iteratedFDeriv ℝ j (f p.1)) p.2) := by
  induction j with
  | zero =>
    intro i
    let C := (continuousMultilinearCurryFin0 ℝ X V).symm.toContinuousLinearEquiv
    let P := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ X)
      V (X [×0]→L[ℝ] V) C.toContinuousLinearMap
    have h := P.continuous.comp (hjets i)
    apply h.congr
    intro p
    symm
    change iteratedFDeriv ℝ i (C ∘ f p.1) p.2 =
      C.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ i (f p.1) p.2)
    exact C.iteratedFDeriv_comp_left
  | succ j ih =>
    intro i
    let C :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ X) V).symm
        |>.toContinuousLinearEquiv
    let R := continuousMultilinearCurryRightEquiv' ℝ i X (X [×j]→L[ℝ] V)
    let P := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ X)
      (X →L[ℝ] X [×j]→L[ℝ] V) (X [×(j + 1)]→L[ℝ] V) C.toContinuousLinearMap
    have h := P.continuous.comp (R.continuous.comp (ih (i + 1)))
    apply h.congr
    intro p
    symm
    rw [iteratedFDeriv_succ_eq_comp_left]
    change iteratedFDeriv ℝ i (C ∘ fderiv ℝ (iteratedFDeriv ℝ j (f p.1))) p.2 = _
    rw [C.iteratedFDeriv_comp_left]
    congr 1
    change iteratedFDeriv ℝ i (fderiv ℝ (iteratedFDeriv ℝ j (f p.1))) p.2 =
      R (iteratedFDeriv ℝ (i + 1) (iteratedFDeriv ℝ j (f p.1)) p.2)
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact (R.apply_symm_apply _).symm

/-- Restrict a continuous family of full jets to derivatives in the second variable. -/
theorem partial_jet_family
    {T X Y V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : T → X × Y → V) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hjets : ∀ k : ℕ, Continuous
      (fun p : T × (X × Y) ↦ iteratedFDeriv ℝ k (f p.1) p.2)) (j : ℕ) :
    (∀ t, ContDiff ℝ ∞ (fun w : X × Y ↦ iteratedFDeriv ℝ j (fun y ↦ f t (w.1, y)) w.2)) ∧
    ∀ k : ℕ, Continuous (fun p : T × (X × Y) ↦ iteratedFDeriv ℝ k
      (fun w : X × Y ↦ iteratedFDeriv ℝ j (fun y ↦ f p.1 (w.1, y)) w.2) p.2) := by
  let R : Y →L[ℝ] X × Y := ContinuousLinearMap.inr ℝ X Y
  let P : ((X × Y) [×j]→L[ℝ] V) →L[ℝ] (Y [×j]→L[ℝ] V) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j ↦ R)
  have heq (t : T) : (fun w : X × Y ↦ iteratedFDeriv ℝ j (fun y ↦ f t (w.1, y)) w.2) =
      P ∘ iteratedFDeriv ℝ j (f t) := by
    funext w
    let g (z : X × Y) : V := f t ((w.1, 0) + z)
    have hg : ContDiff ℝ ∞ g := (hf t).comp (contDiff_const.add contDiff_id)
    have hcomp : (fun y ↦ f t (w.1, y)) = g ∘ R := by
      funext y
      simp only [g, R, Function.comp_apply, ContinuousLinearMap.inr_apply,
        Prod.mk_add_mk, add_zero, zero_add]
    rw [hcomp, R.iteratedFDeriv_comp_right hg w.2 (by simp)]
    change _ = (iteratedFDeriv ℝ j (f t) w).compContinuousLinearMap _
    congr 1
    dsimp only [g]
    rw [iteratedFDeriv_comp_add_left]
    simp only [R, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, Prod.eta]
  have hDj (t : T) : ContDiff ℝ ∞ (iteratedFDeriv ℝ j (f t)) :=
    (hf t).iteratedFDeriv_right (by simp)
  constructor
  · intro t
    rw [heq]
    exact P.contDiff.comp (hDj t)
  · intro k
    let Q := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin k ↦ X × Y) ((X × Y) [×j]→L[ℝ] V) (Y [×j]→L[ℝ] V) P
    have h := Q.continuous.comp (continuous_twice_jets f hjets j k)
    apply h.congr
    intro p
    symm
    rw [heq]
    exact P.iteratedFDeriv_comp_left (hDj p.1).contDiffAt (by simp)

private theorem linear_pullback_jet_family
    {T X Y V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : T → Y → V) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hjets : ∀ k : ℕ, Continuous (fun p : T × Y ↦ iteratedFDeriv ℝ k (f p.1) p.2))
    (L : X →L[ℝ] Y) :
    (∀ t, ContDiff ℝ ∞ (f t ∘ L)) ∧ ∀ k : ℕ,
      Continuous (fun p : T × X ↦ iteratedFDeriv ℝ k (f p.1 ∘ L) p.2) := by
  refine ⟨fun t ↦ (hf t).comp L.contDiff, ?_⟩
  intro k
  let P : (Y [×k]→L[ℝ] V) →L[ℝ] (X [×k]→L[ℝ] V) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k ↦ L)
  have h := P.continuous.comp ((hjets k).comp
    (continuous_fst.prodMk (L.continuous.comp continuous_snd)))
  apply h.congr
  intro p
  symm
  exact L.iteratedFDeriv_comp_right (hf p.1) p.2 (by simp)

-- Restrict full jets to each of the three original coordinate directions.
private theorem continuous_of_zero_jet {T P H : Type*} [TopologicalSpace T]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : T → P → H) (hf : Continuous (fun p : T × P ↦ iteratedFDeriv ℝ 0 (f p.1) p.2)) :
    Continuous (fun p : T × P ↦ f p.1 p.2) := by
  have hc := (continuousMultilinearCurryFin0 ℝ P H).continuous.comp hf
  change Continuous (fun p : T × P ↦ (iteratedFDeriv ℝ 0 (f p.1) p.2).curry0) at hc
  simpa only [ContinuousMultilinearMap.curry0_apply, iteratedFDeriv_zero_apply] using hc

/-- A smooth family whose full derivatives are jointly continuous in the parameter and point. -/
def HasContinuousJetFamily {T X V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : T → X → V) : Prop :=
  (∀ t, ContDiff ℝ ∞ (f t)) ∧ ∀ k : ℕ,
    Continuous (fun p : T × X ↦ iteratedFDeriv ℝ k (f p.1) p.2)

/-- Taking a partial derivative preserves joint continuity of full jets. -/
theorem HasContinuousJetFamily.partialDerivative {T X Y V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : T → X × Y → V}
    (h : HasContinuousJetFamily f) (j : ℕ) :
    HasContinuousJetFamily (fun t (w : X × Y) ↦ iteratedFDeriv ℝ j (fun y ↦ f t (w.1, y)) w.2) :=
  partial_jet_family f h.1 h.2 j

/-- Precomposition by a continuous linear map preserves continuity of all jets. -/
theorem HasContinuousJetFamily.comp {T X Y V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : T → Y → V}
    (h : HasContinuousJetFamily f) (L : X →L[ℝ] Y) :
    HasContinuousJetFamily (fun t ↦ f t ∘ L) :=
  linear_pullback_jet_family f h.1 h.2 L

/-- The underlying family is jointly continuous by its continuous zeroth jet. -/
theorem HasContinuousJetFamily.continuous {T X V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : T → X → V} (h : HasContinuousJetFamily f) :
    Continuous (fun p : T × X ↦ f p.1 p.2) :=
  continuous_of_zero_jet f (h.2 0)

end AtiyahSinger
