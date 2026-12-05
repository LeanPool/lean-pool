/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187UniformPhysicalShift
public import LeanPool.C187.C187BrownianCutoffLimit

/-! A common coercive form shift for all bounded approximations of the C187 trap and pair sum. -/

@[expose] public section

open Filter MeasureTheory

namespace C187.PassB

variable {N M : ℕ}

private theorem signedCutoff_lower_bound {X : Type*} {U V : X → ℝ}
    (hU : ∀ x, 0 ≤ U x) (g : ℝ) (n : ℕ) (x : X) :
    -(|g| * |V x|) ≤ signedTrapPairCutoff U V g n x := by
  change -(|g| * |V x|) ≤ min (U x) n + g * (if |V x| ≤ (n : ℝ) then V x else 0)
  have hmin : 0 ≤ min (U x) n := le_min (hU x) (Nat.cast_nonneg _)
  split
  · have hv := (abs_le.mp (show |g * V x| ≤ |g| * |V x| by rw [abs_mul])).1
    linarith only [hmin, hv]
  · have hv := mul_nonneg (abs_nonneg g) (abs_nonneg (V x))
    rw [mul_zero, add_zero]
    linarith only [hmin, hv]

private theorem zero_trap_graph_component (z : oscillatorHilbertGraph N M 0 0) :
    (oscillatorHilbertData N M z).2.2 = 0 := by
  apply Lp.ext
  have hz := z.property.2.1
  change ((oscillatorHilbertData N M z).2.2 : Configuration N M → ℝ) =ᵐ[volume]
    (fun x => Real.sqrt (oscillatorWeight 0 0 x) * (oscillatorHilbertData N M z).1 x) at hz
  have he : ((oscillatorHilbertData N M z).2.2 : Configuration N M → ℝ) =ᵐ[volume]
      fun _ => 0 := by
    simpa only [oscillatorWeight, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
      add_zero, zero_div, Finset.sum_const_zero, Real.sqrt_zero] using hz
  exact he.trans (Lp.coeFn_zero ℝ 2 volume).symm

private theorem quarter_norm_le_cutoffEnergy {d k m p s : ℝ}
    (hnorm : d ≤ 2 * (m + k)) (hP : -(1 / 2 * k + s * m) ≤ p) (hm : 0 ≤ m) :
    1 / 4 * d ≤ k + (s + 1) * m + p := by
  nlinarith only [hnorm, hP, hm]

attribute [local irreducible] configurationPairWeight physicalKinetic in
/-- One shift and one coercivity constant work on the physical zero-trap
gradient graph for every bounded joint cutoff of the exact trap and pair sum. -/
theorem exists_uniform_cutoffGraphCoerciveShift {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ shift > 0, ∀ n : ℕ, ∀ z : oscillatorHilbertGraph N M 0 0,
      let u := oscillatorHilbertState N M 0 0 z
      (1 / 4) * ‖z‖ ^ 2 ≤ physicalKinetic u + shift * ‖u‖ ^ 2 +
        ∫ x, signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n x *
          (u x) ^ 2 := by
  let ε : ℝ := 1 / (2 * (|g| + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : |g| * ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨C, hC, hBound⟩ := hrel ε hε
  let shift := |g| * C + 1
  refine ⟨shift, by dsimp [shift]; positivity, fun n z => ?_⟩
  let y := oscillatorHilbertData N M z
  let u := oscillatorHilbertState N M 0 0 z
  let U := oscillatorWeight (N := N) (M := M) ωx ωy
  let V := configurationPairWeight (N := N) (M := M) w
  let W := signedTrapPairCutoff U V g n
  let kin := (1 / 2 : ℝ) * ∑ i, ‖y.2.1 i‖ ^ 2
  have hkin : 0 ≤ kin := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hk : physicalKinetic u = kin := physicalKinetic_eq_graph z.property
  have hnorm : ‖z‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + kin) := by
    have h := (oscillatorHilbertData_norm_comparison (z : OscillatorHilbertSpace N M)).2
    change ‖z‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + kin + ‖y.2.2‖ ^ 2) at h
    have hy : y.2.2 = 0 := zero_trap_graph_component z
    simpa only [hy, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using h
  have hD : HasL2WeakPartials u := ⟨_, z.property.1, fun i => Lp.memLp (y.2.1 i)⟩
  obtain ⟨hI, hBd⟩ := hBound u hD
  have hW : Measurable W := measurable_signedTrapPairCutoff
    (continuous_oscillatorWeight ωx ωy).measurable (measurable_configurationPairWeight hw) g n
  have hcutI : Integrable (fun x => W x * (u x) ^ 2) := by
    have hsq : Integrable (fun x => (u x) ^ 2) :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    have h := hsq.mul_bdd (c := (n : ℝ) + |g| * n) hW.aestronglyMeasurable
      (ae_of_all _ (norm_signedTrapPairCutoff_le_index (V := V) g (oscillatorWeight_nonneg ωx
          ωy) n))
    exact h.congr (ae_of_all _ fun x => mul_comm _ _)
  have hleft : Integrable (fun x => -|g| * (|V x| * (u x) ^ 2)) := hI.const_mul _
  have hIle : -|g| * (∫ x, |V x| * (u x) ^ 2) ≤ ∫ x, W x * (u x) ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono hleft hcutI
    intro x
    change -|g| * (|V x| * u x ^ 2) ≤ W x * u x ^ 2
    rw [← mul_assoc, neg_mul]
    exact mul_le_mul_of_nonneg_right (signedCutoff_lower_bound (V := V)
      (oscillatorWeight_nonneg ωx ωy) g n x) (sq_nonneg _)
  rw [hk] at hBd
  have hP : -((1 / 2) * kin + (|g| * C) * ‖u‖ ^ 2) ≤ ∫ x, W x * (u x) ^ 2 := by
    apply le_trans _ hIle
    rw [neg_mul]
    apply neg_le_neg
    calc
      _ ≤ |g| * (ε * kin + C * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hBd (abs_nonneg g)
      _ = (|g| * ε) * kin + (|g| * C) * ‖u‖ ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right he hkin) le_rfl
  change (1 / 4) * ‖z‖ ^ 2 ≤ physicalKinetic u + shift * ‖u‖ ^ 2 +
    ∫ x, W x * (u x) ^ 2
  rw [hk]
  exact quarter_norm_le_cutoffEnergy hnorm hP (sq_nonneg ‖u‖)

end C187.PassB
