/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedPlanarTail
public import LeanPool.NoisyCubicShell.U1.Detector

/-! # Cubic Selected Physical Contest -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Product of the actual original detector atoms, one independent bit per read. -/
def physicalDetectorMass {W : Type*} [Fintype W] (δ : ℝ) (e : W → Bool) : ℝ :=
  ∏ i, bsc δ (e i)

theorem physicalDetectorMass_nonneg {W : Type*} [Fintype W] (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (e : W → Bool) : 0 ≤ physicalDetectorMass δ e :=
  by
  apply prod_nonneg
  intro i _
  have h : ∀ t : Bool, 0 ≤ bsc δ t := by
    intro t
    cases t <;> simp [bsc, sign] <;> linarith
  exact h _

theorem physicalDetectorMass_total {W : Type*} [Fintype W] [DecidableEq W] (δ : ℝ) :
    ∑ e : W → Bool, physicalDetectorMass δ e = 1 :=
  by
  unfold physicalDetectorMass
  rw [← Fintype.prod_sum]
  simp only [detector_sum, prod_const_one]

/-- Exact finite detector interface, separately proved by the native product
measure adapter. Kept as one proof argument for cloud-only compilation. -/
def NativeDetectorContest : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (_hS : S.Nonempty) (δ : ℝ)
    (_h₀ : 0 ≤ δ) (_h₁ : δ ≤ 1) (bad : W → Bool),
    4 * (S.filter (fun i => bad i = true)).card ≤ S.card →
      finiteEventMass (physicalDetectorMass δ)
          (fun e => (∑ w ∈ S, sign (bad w) * sign (e w)) ≤ 0) ≤
        Real.exp (-δ ^ 2 * (S.card : ℝ) / 8)

/-- A real fixed-coordinate detector score after conditioning on the exact
thermal correction vector in the selected state. -/
def selectedContestScore {Z W : Type*} (a : W → Z) (S : Finset W) (v : Z → Bit)
    (e : W → Bool) : ℝ :=
  ∑ w ∈ S, sign (decide (v (a w) ≠ 0)) * sign (e w)

theorem selected_planar_defect_reindex {Z W : Type*} (S : Finset W)
    (a : W → Z) (v : Z → Bit) :
    thermalDefectCount (fun w : ↥S => v (a w.val)) =
      (S.filter (fun w => decide (v (a w) ≠ 0) = true)).card := by
  classical
  rw [thermalDefectCount, ← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  constructor
  · intro h
    obtain ⟨v', hv', rfl⟩ := mem_image.mp h
    exact
      mem_filter.mpr
        ⟨v'.property, by simpa only [decide_eq_true_eq] using (mem_filter.mp hv').2⟩
  · intro h
    obtain ⟨hw, h⟩ := mem_filter.mp h
    exact
      mem_image.mpr
        ⟨⟨w, hw⟩, mem_filter.mpr ⟨mem_univ _, by simpa only [decide_eq_true_eq] using h⟩, rfl⟩

/-- Exact original physical contest on any distinct planar subset of the detector's
global coordinates. The shell correction need not have independent entries. -/
theorem selected_physical_planar_contest {Z : Type*} [Fintype Z] {W : Type} [Fintype W]
    [DecidableEq W] (hDetector : NativeDetectorContest) (Q : Z → Site) (a : W → Z)
    (S : Finset W) (hS : S.Nonempty) (hInj : Set.InjOn (Q ∘ a) (↑S : Set W))
    (axis : CubicPrime) (b : ℤ) (hPlane : ∀ w ∈ S, axisCoordinate axis (Q (a w)) = b)
    (u B δ : ℝ) (hu : 0 ≤ u) (hSmall : 629856 * u < 1) (hB : 0 ≤ B)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    (∑ v,
        selectedThermalAtom u hu hSmall Q v *
          finiteEventMass (physicalDetectorMass δ)
            (fun e => selectedContestScore a S v e ≤ 0)) ≤
      Real.exp (-δ ^ 2 * (S.card : ℝ) / 8) + Real.exp (-B * Real.sqrt (S.card : ℝ)) :=
  by
  let T := selectedThermalAtom u hu hSmall Q
  let D := physicalDetectorMass (W := W) δ
  let bad (v : Z → Bit) := (S.filter (fun w => decide (v (a w) ≠ 0) = true)).card
  let good (v : Z → Bit) : Prop := 4 * bad v ≤ S.card
  let P := Real.exp (-δ ^ 2 * (S.card : ℝ) / 8)
  let A (v : Z → Bit) := finiteEventMass D (fun e => selectedContestScore a S v e ≤ 0)
  have hT := selectedThermalAtom_nonneg u hu hSmall Q
  have hTot := selectedThermalAtom_total u hu hSmall Q
  have hOne (v : Z → Bit) : A v ≤ 1 :=
    finiteEventMass_le_one_of_total D (physicalDetectorMass_nonneg δ hδ₀ hδ₁)
      (physicalDetectorMass_total δ) _
  have hgood (v : Z → Bit) (hv : good v) : A v ≤ P :=
    hDetector S hS δ hδ₀ hδ₁ (fun w => decide (v (a w) ≠ 0)) hv
  have hBin : (∑ v, T v * A v) ≤ P + finiteEventMass T (fun v => ¬good v) := by
    calc
      _ ≤ ∑ v, (T v * P + (if ¬good v then T v else 0)) :=
        by
        apply sum_le_sum
        intro v _
        by_cases h : good v
        · simpa [h] using mul_le_mul_of_nonneg_left (hgood v h) (hT v)
        · simp only [h, not_false_eq_true, ite_true]
          calc
            _ ≤ T v := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hOne v) (hT v)
            _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (hT v) (Real.exp_nonneg _))
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, hTot, one_mul]
        congr 1
        unfold finiteEventMass
        apply sum_congr rfl
        intro v _
        by_cases h : good v <;> simp [h]
  let j (w : ↥S) := a w.val
  let q := Q ∘ j
  let : DecidableEq ↥S := Classical.decEq _
  let : Nonempty ↥S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hqi : Function.Injective q := fun x y h => Subtype.ext (hInj x.property y.property h)
  have hf :=
    selectedThermal_planar_fault_tail u B hu hSmall hB hAct q hqi axis b
      (fun w => hPlane w.val w.property)
  let E (v : ↥S → Bit) : Prop := (S.card : ℝ) / 4 ≤ (thermalDefectCount v : ℝ)
  have hEf :
    finiteEventMass (selectedThermalAtom u hu hSmall q) E ≤
      Real.exp (-B * Real.sqrt (S.card : ℝ)) :=
    by simpa only [Fintype.card_coe] using hf
  have hPull :
    finiteEventMass (selectedThermalAtom u hu hSmall q) E =
      finiteEventMass T (fun v => E (v ∘ j)) :=
    by
    have h := selectedThermalAtom_pullback u hu hSmall Q j (fun v => if E v then 1 else 0)
    unfold finiteEventMass
    have he₁ (v : ↥S → Bit) :
      (if E v then selectedThermalAtom u hu hSmall q v else 0) =
        selectedThermalAtom u hu hSmall q v * (if E v then 1 else 0) :=
      by by_cases h : E v <;> simp [h]
    have he₂ (v : Z → Bit) :
      (if E (v ∘ j) then T v else 0) = T v * (if E (v ∘ j) then 1 else 0) := by
      by_cases h : E (v ∘ j) <;> simp [h]
    simp_rw [he₁, he₂]
    exact h
  refine
    hBin.trans
      (add_le_add (le_refl P)
        ((finiteEventMass_mono_pred T hT (E := fun v => ¬good v) (F := fun v => E (v ∘ j))
              ?_).trans
          (hPull.symm.le.trans hEf)))
  intro v h
  have hn : S.card < 4 * bad v := lt_of_not_ge h
  have hn' : (S.card : ℝ) < 4 * (bad v : ℝ) := by exact_mod_cast hn
  have ht : thermalDefectCount (v ∘ j) = bad v := selected_planar_defect_reindex S a v
  change (S.card : ℝ) / 4 ≤ (thermalDefectCount (v ∘ j) : ℝ)
  rw [ht]
  linarith only [hn']

end
end U1.Chi
