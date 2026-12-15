/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Physical.ForwardShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite-shift uncertainty principle. If the band sees a small phase
and every large forward shift sends the aperture into the exterior, then a
fixed exponential-in-m global/exterior norm ratio holds for every input. -/

@[expose] public section
noncomputable section
namespace C182TriadOp
open MeasureTheory Set C182Rank U22P
open scoped FourierTransform
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

theorem forwardFilter_aperture (m : ℕ) (a : X) (B : Set X)
    (escape : ∀ q : ℕ, m≤q → Bᶜ ⊆ (fun x : X => x+(q:ℝ) • a) ⁻¹' B)
    (v : SpatialL2 X) : ‖restrictL2 volume Bᶜ (forwardFilter m a
        v)‖ ≤ 16^m * ‖restrictL2 volume B v‖ := by
  let N := ‖restrictL2 volume B v‖
  have h (j l : ℕ) (hj : j∈highShifts m) :
      ‖restrictL2 volume Bᶜ (spatialShiftL2 (((j+l:ℕ):ℝ) • a) v)‖≤N := by
    obtain ⟨_,hj'⟩ := Finset.mem_filter.mp hj
    let s := ((j+l:ℕ):ℝ) • a
    exact shifted_aperture_le (measurePreserving_add_right volume s) (Homeomorph.addRight
        s).isClosedEmbedding.measurableEmbedding
      B (escape (j+l) (by omega)) v _ (spatialShiftL2_ae s v)
  simp only [forwardFilter,map_sum,map_smul]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ j ∈ highShifts m, ∑ l ∈ Finset.range (2*m-j+1), ‖shiftWeight m j l‖*N := by
      apply Finset.sum_le_sum; intro j hj
      apply (norm_sum_le ..).trans; apply Finset.sum_le_sum
      intro l _; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h j l hj) (norm_nonneg _)
    _ ≤ _ := by
      simp_rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (shiftWeights_total m) (norm_nonneg _)

theorem finite_shift_uncertainty {m : ℕ} (hm : 1 ≤ m) (a : X) {B : Set X} (meas : MeasurableSet B)
    (escape : ∀ q : ℕ, m≤q → Bᶜ ⊆ (fun x : X => x+(q:ℝ) • a) ⁻¹' B) (v : SpatialL2 X)
    (arc : ∀ᵐ ξ ∂volume, ‖1-translationPhase a ξ‖≤1/16 ∨ (𝓕 v : SpatialL2 X) ξ=0) :
    ‖v‖ ≤ 2*(1+(16:ℝ)^m)*‖restrictL2 volume B v‖ := by
  let T := forwardFilter m a v
  let U := restrictL2 (volume : Measure X) Bᶜ
  let z := restrictL2 volume B v
  have rem := forwardFilter_remainder hm a v arc
  have b := forwardFilter_aperture m a B escape v
  have e : U v=U (v-T)+U T := by rw [map_sub,sub_add_cancel]
  have hi : ‖U v‖≤(1/4:ℝ)*‖v‖+16^m*‖z‖ := by
    calc ‖U v‖ = ‖U (v-T)+U T‖ := congrArg norm e
         _ ≤ _ := (norm_add_le ..).trans (add_le_add ((restrict_norm_le _ _ _).trans rem) b)
  have hi' := aperture_plus_exterior volume meas v
  change ‖v‖≤‖U v‖+‖z‖ at hi'
  change ‖v‖ ≤ _*‖z‖
  nlinarith only [hi,hi',norm_nonneg z,mul_nonneg (show (0:ℝ)≤16^m by positivity) (norm_nonneg z)]

end C182TriadOp
