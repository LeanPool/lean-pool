/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanLorentzInvariance. -/
module

public import LeanPool.C19FreeWaveLorentz.Certificate
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Weighted observations at matched events, with a separate aperture error
and spectral tail. The native base packet still obeys its chart hypotheses. -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open Filter Topology

variable {J I : Type} [Fintype J] [Fintype I] {branch : PropagatingBranch}

/-- Weighted sum of complex signals across the finite aperture. -/
def aperture (w : J → ℝ) (f : J → ℂ) : ℂ := ∑ j, (w j : ℂ) * f j

/-- Phase sum of the signal components excluded by a truncation. -/
def omitted {S : Type} (u : S → ℂ) (p : J → S → ℝ) (j : J) :=
  ∑' i, u i * wavePhase (p j i)

omit [Fintype J] in
theorem omitted_control {S : Type} (u : S → ℂ) (p : J → S → ℝ) (j : J)
    (hu : Summable fun i => ‖u i‖) :
    Summable (fun i => u i * wavePhase (p j i)) ∧
    ‖omitted u p j‖ ≤ ∑' i, ‖u i‖ := by
  have he (i : S) : ‖u i * wavePhase (p j i)‖ = ‖u i‖ := by
    rw [norm_mul,wave_phase_norm,mul_one]
  have hs : Summable fun i => ‖u i * wavePhase (p j i)‖ := by simpa only [he] using hu
  exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr he)⟩

theorem aperture_error {S R : Type} (w v : J → ℝ) (f g : J → ℂ)
    (a : S → ℂ) (b : R → ℂ) (p : J → S → ℝ) (q : J → R → ℝ)
    (ha : Summable fun i => ‖a i‖) (hb : Summable fun i => ‖b i‖)
    (D : J → ℝ) (M : ℝ) (gap : ∀ j, ‖f j - g j‖ ≤ D j) (cap : ∀ j, ‖g j‖ ≤ M) :
    ‖aperture w (fun j => f j + omitted a p j) - aperture v (fun j => g j + omitted b q j)‖ ≤
      ∑ j, (|w j| * D j + |w j - v j| * M + |w j| * (∑' i, ‖a i‖) +
        |v j| * (∑' i, ‖b i‖)) := by
  unfold aperture
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have weight (r E : ℝ) (z : ℂ) (h : ‖z‖ ≤ E) : ‖(r : ℂ)*z‖ ≤ |r| * E := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [show (w j : ℂ) * (f j + omitted a p j) - (v j : ℂ) * (g j + omitted b q j) =
    (w j : ℂ) * (f j - g j) + ((w j - v j : ℝ) : ℂ) * g j +
    (w j : ℂ) * omitted a p j - (v j : ℂ) * omitted b q j by push_cast; ring]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (weight _ _ _ (gap j)) (weight _ _ _ (cap j))))
      (weight _ _ _ (omitted_control a p j ha).2)))
    (weight _ _ _ (omitted_control b q j hb).2))

/-- A signed spatial or temporal window. Zero weights allow different masks.
The unmatched tails require no pairing of frequencies across the frames. -/
theorem aperture_frame {S R : Type} (w v : J → ℝ)
    (a b : PacketChart I branch) (A B ref : I → ℂ)
    (t t' : J → ℝ) (x x' : J → Fin 3 → ℝ) (steps : List FrameStep)
    (u : S → ℂ) (z : R → ℂ) (p : J → S → ℝ) (q : J → R → ℝ)
    (hu : Summable fun i => ‖u i‖) (hz : Summable fun i => ‖z i‖)
    (hmode : ∀ i, observedMomentum branch (b.k i) =
      steps.foldl (fun y step => step.apply y) (observedMomentum branch (a.k i)))
    (hevent : ∀ j, observedEvent (t' j) (x' j) =
      steps.foldl (fun y step => step.apply y) (observedEvent (t j) (x j))) :
    ‖aperture w (fun j => chartPacket a A (t j) (x j) + omitted u p j) -
      aperture v (fun j => chartPacket b B (t' j) (x' j) + omitted z q j)‖ ≤
    ∑ j, (|w j| * (((∑ i, ‖A i - ref i‖) +
        |t j| * ((∑ i, ‖ref i‖) * uniformFrequencyBound a.dt a.radius)) +
      ((∑ i, ‖B i - ref i‖) +
        |t' j| * ((∑ i, ‖ref i‖) * uniformFrequencyBound b.dt b.radius))) +
      |w j - v j| * (∑ i, ‖B i‖) + |w j| * (∑' i, ‖u i‖) + |v j| * (∑' i, ‖z i‖)) := by
  refine aperture_error w v (fun j => chartPacket a A (t j) (x j))
    (fun j => chartPacket b B (t' j) (x' j)) u z p q hu hz _ _
    (fun j => free_packet_frame_certificate a b A B ref _ _ _ _ steps hmode (hevent j)) ?_
  intro j
  unfold chartPacket phasePacket
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,wave_phase_norm,mul_one,le_refl]

omit [Fintype I] in
/-- A fixed number of observation bins. Use aperture_frame for a quantitative
choice of D and M. Times and positions may depend on the refinement. -/
theorem aperture_limit {S R : Type} (w v : ℕ → J → ℝ) (f g : ℕ → J → ℂ)
    (a : ℕ → S → ℂ) (b : ℕ → R → ℂ) (p : ℕ → J → S → ℝ) (q : ℕ → J → R → ℝ)
    (ha : ∀ n, Summable fun i => ‖a n i‖) (hb : ∀ n, Summable fun i => ‖b n i‖)
    (D : ℕ → J → ℝ) (M : ℝ) (gap : ∀ n j, ‖f n j - g n j‖ ≤ D n j)
    (cap : ∀ n j, ‖g n j‖ ≤ M) (target : J → ℝ)
    (hw : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (target j)))
    (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (target j)))
    (hd : ∀ j, Tendsto (fun n => D n j) atTop (𝓝 0))
    (hu : Tendsto (fun n => ∑' i, ‖a n i‖) atTop (𝓝 0))
    (hz : Tendsto (fun n => ∑' i, ‖b n i‖) atTop (𝓝 0)) :
    Tendsto (fun n =>
      aperture (w n) (fun j => f n j + omitted (a n) (p n) j) -
      aperture (v n) (fun j => g n j + omitted (b n) (q n) j)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n => aperture_error (w n) (v n) (f n) (g n)
    (a n) (b n) (p n) (q n) (ha n) (hb n) (D n) M (gap n) (cap n))
  have terms (j : J) := ((((hw j).abs.mul (hd j)).add
    (((hw j).sub (hv j)).abs.mul_const M)).add ((hw j).abs.mul hu)).add ((hv j).abs.mul hz)
  simpa using tendsto_finsetSum Finset.univ (fun j _ => terms j)

end
end LeanLorentz
