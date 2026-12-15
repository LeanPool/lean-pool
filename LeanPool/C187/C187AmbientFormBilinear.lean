/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AmbientFormLinear

/-! # Ambient form bilinear -/

@[expose] public section

open Filter MeasureTheory

namespace C187

noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι
local notation "State" => Lp ℝ 2 (volume : Measure X)

theorem weightedSchrodingerForm_symm (U V : X → ℝ) (g : ℝ) (u v : State) :
    weightedSchrodingerForm U V g u v = weightedSchrodingerForm U V g v u := by
  unfold weightedSchrodingerForm
  simp only [mul_right_comm, mul_comm (formPartials u _ _)]

theorem weightedSchrodingerForm_add_left {U V : X → ℝ} (g : ℝ)
    (hU : AEMeasurable U volume) (hV : AEMeasurable V volume)
    {u v z : State} (hu : AmbientEnergy U V u) (hv : AmbientEnergy U V v)
    (hz : AmbientEnergy U V z) :
    weightedSchrodingerForm U V g (u + v) z =
      weightedSchrodingerForm U V g u z + weightedSchrodingerForm U V g v z := by
  have hgrad (i : ι) :
      (∫ x, formPartials (u + v) i x * formPartials z i x) =
        (∫ x, formPartials u i x * formPartials z i x) +
        (∫ x, formPartials v i x * formPartials z i x) := by
    have h1 : Integrable (fun x ↦ formPartials u i x * formPartials z i x) volume :=
      (formPartials_memLp hu.1 i).integrable_mul (formPartials_memLp hz.1 i)
    have h2 : Integrable (fun x ↦ formPartials v i x * formPartials z i x) volume :=
      (formPartials_memLp hv.1 i).integrable_mul (formPartials_memLp hz.1 i)
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    filter_upwards [(formPartials_add_ae hu.1 hv.1).2 i] with x hx
    rw [hx]
    exact add_mul _ _ _
  have hmul {W : X → ℝ} (hW : AEMeasurable W volume)
      (huW : WeightFinite W (⇑u)) (hvW : WeightFinite W (⇑v)) (hzW : WeightFinite W (⇑z)) :
      (∫ x, W x * (u + v) x * z x) = (∫ x, W x * u x * z x) + (∫ x, W x * v x * z x) := by
    rw [← integral_add
      (huW.integrable_mul hzW hW (Lp.memLp u) (Lp.memLp z))
      (hvW.integrable_mul hzW hW (Lp.memLp v) (Lp.memLp z))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with x hx
    rw [hx]
    change W x * (u x + v x) * z x = _
    ring
  unfold weightedSchrodingerForm
  rw [hmul hU hu.2.1 hv.2.1 hz.2.1, hmul hV hu.2.2 hv.2.2 hz.2.2]
  simp only [hgrad, Finset.sum_add_distrib]
  ring

theorem weightedSchrodingerForm_smul_left {U V : X → ℝ} (g c : ℝ)
    {u v : State} (hu : HasL2WeakPartials u) :
    weightedSchrodingerForm U V g (c • u) v = c * weightedSchrodingerForm U V g u v := by
  have hgrad (i : ι) :
      (∫ x, formPartials (c • u) i x * formPartials v i x) =
        c * ∫ x, formPartials u i x * formPartials v i x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(formPartials_smul_ae hu c).2 i] with x hx
    rw [hx]
    exact mul_assoc _ _ _
  have hmul (W : X → ℝ) :
      (∫ x, W x * (c • u) x * v x) = c * ∫ x, W x * u x * v x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with x hx
    rw [hx]
    change W x * (c * u x) * v x = _
    ring
  unfold weightedSchrodingerForm
  rw [hmul U, hmul V]
  simp_rw [hgrad, ← Finset.mul_sum]
  ring

theorem weightedSchrodingerForm_finset_left {α : Type*} {U V : X → ℝ} (g : ℝ)
    (hU : AEMeasurable U volume) (hV : AEMeasurable V volume)
    (s : Finset α) (A : α → State) {v : State}
    (hA : ∀ i ∈ s, AmbientEnergy U V (A i)) (hv : AmbientEnergy U V v) :
    weightedSchrodingerForm U V g (∑ i ∈ s, A i) v =
      ∑ i ∈ s, weightedSchrodingerForm U V g (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : AmbientEnergy U V (0 : State) := (ambientEnergySubmodule U V hU hV).zero_mem
    simpa using weightedSchrodingerForm_smul_left (U := U) (V := V) (v := v) g 0 hzero.1
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := hA j (Finset.mem_insert_of_mem hj)
    have hsum : AmbientEnergy U V (∑ j ∈ s, A j) :=
      Submodule.sum_mem (ambientEnergySubmodule U V hU hV) fun j hj ↦ hs j hj
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      weightedSchrodingerForm_add_left g hU hV (hA i (Finset.mem_insert_self i s)) hsum hv, ih hs]

end
end C187
