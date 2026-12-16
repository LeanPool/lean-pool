/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FreeWaveLorentz.FixedBoostRefinement
public import LeanPool.C19FreeWaveLorentz.RotationReadout
public import LeanPool.C19FreeWaveLorentz.PairedAsymptotics
public import LeanPool.C19FreeWaveLorentz.PairedRotation

/-! # Separation of time and space errors for a common C19 clock

At fixed wavelength, reducing the time step leaves a strictly positive angular
splitting on both branches. In a joint limit the two splittings agree at
sixth order in wave number. Their difference has a second, independent scale.
-/

@[expose] public section

namespace LeanLorentz

open Filter Topology LeanEinstein.V37Substrate

/-- Use the optical rotation estimate at the actual common rest phase,
then compare it to the massive pair at the same momenta. -/
theorem rotation_pair_order (dt v : ℝ) (p : RotationPair dt v)
    (hd : 0 < dt) (h0 : 0 < 2 * v ^ 2) (hs : 2 * v ^ 2 ≤ 1 / 4) :
    let s := 2 * v ^ 2
    0 < (s ^ 3 / 60 - s ^ 4 / 560) / (p.clock / dt) ^ 2 ∧
    (s ^ 3 / 60 - s ^ 4 / 560) / (p.clock / dt) ^ 2 ≤ p.lightGap ∧
    p.lightGap < p.matterGap := by
  obtain ⟨ha, hf⟩ := rotation_pair_band v hs
  have hv : v ≠ 0 := fun h => by simp [h] at h0
  have hz : axialMomentum 0 = fun _ => 0 := by funext j; fin_cases j <;> rfl
  have h := clock_normalized_axis_face_rotation v (1 / 2) dt p.a p.b p.clock
    (by norm_num) (by norm_num) ha hf hv hd p.rest.1.1
    (by simpa only [hz, branchNativeSq, branchMassSq, LeanDirac.c19_transport_symbol_zero,
      add_zero] using p.rest.2)
    p.light₁.1 p.light₂.1
    (by simpa only [branchNativeSq, branchMassSq, zero_add, axisSymbol] using p.light₁.2)
    (by simpa only [branchNativeSq, branchMassSq, zero_add, faceSymbol] using p.light₂.2)
  exact ⟨h.1, h.2.1, (rotation_pair_calibration dt v p hd h0 hs).2.1⟩

private theorem rest_rate_limit {ι : Type*} {l : Filter ι} (dt v : ι → ℝ)
    (p : ∀ i, RotationPair (dt i) (v i)) (hd : ∀ i, 0 < dt i)
    (ht : Tendsto dt l (𝓝 0)) :
    Tendsto (fun i => ((p i).clock / dt i) ^ 2) l (𝓝 (chi0 ^ 2)) := by
  have h := centered_native_frequency_tendsto (chi0 ^ 2) dt (fun i => (p i).clock)
    hd (fun i => (p i).rest.1) (fun i => (p i).rest.2) ht
  simpa only [Real.sq_sqrt (sq_nonneg chi0)] using h.pow 2

/-- At fixed nonzero wave number both angular gaps have the same strictly
positive time-refinement limit. This retains spatial dispersion. -/
theorem rotation_pair_fixed_wavelength {ι : Type*} {l : Filter ι} (dt : ι → ℝ) (v : ℝ)
    (p : ∀ i, RotationPair (dt i) v) (hd : ∀ i, 0 < dt i)
    (h0 : 0 < 2 * v ^ 2) (hs : 2 * v ^ 2 ≤ 1 / 4) (ht : Tendsto dt l (𝓝 0)) :
    let limit := (faceSymbol v - axisSymbol v) / chi0 ^ 2
    0 < limit ∧ Tendsto (fun i => (p i).lightGap) l (𝓝 limit) ∧
      Tendsto (fun i => (p i).matterGap) l (𝓝 limit) := by
  obtain ⟨hx, hxy, hy, _⟩ := rotation_pair_symbols v h0 hs
  have hm : 0 < chi0 ^ 2 := by norm_num [chi0]
  have hc := rest_rate_limit dt (fun _ => v) p hd ht
  let limit := (faceSymbol v - axisSymbol v) / chi0 ^ 2
  have hn : Tendsto (fun i => (p i).nativeGap) l (𝓝 limit) := by
    apply ((tendsto_const_nhds (x := faceSymbol v - axisSymbol v)).div hc hm.ne').congr
    intro i
    change _ / ((p i).clock / dt i) ^ 2 = dt i ^ 2 * _ / (p i).clock ^ 2
    rw [div_pow, div_div_eq_mul_div]
    ring
  have hu : Tendsto (fun i => (1 + dt i ^ 2 * (chi0 ^ 2 + faceSymbol v)) *
      (p i).nativeGap) l (𝓝 limit) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((ht.pow 2).mul_const (chi0 ^ 2 + faceSymbol v))).mul hn
  have ho (i : ι) := (p i).ordered_gaps (hd i) hx hxy (by unfold chi0; linarith)
  exact ⟨div_pos (sub_pos.mpr hxy) hm,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hn hu (fun i => (ho i).2.1)
      (fun i => (ho i).2.2.1.le.trans (ho i).2.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le hn hu
      (fun i => (ho i).2.1.trans (ho i).2.2.1.le) (fun i => (ho i).2.2.2)⟩

/-- For the V3.7 light and matter symbols measured on one native matter clock,
the common angular coefficient is 1/(60·19²). The signed difference between
the branch splittings has coefficient 1/360 at the mixed scale dt² |k|⁶.
The two limiting scales may approach zero at unrelated rates. -/
theorem rotation_pair_joint_limit {ι : Type*} {l : Filter ι} (dt v : ι → ℝ)
    (p : ∀ i, RotationPair (dt i) (v i)) (hd : ∀ i, 0 < dt i)
    (h0 : ∀ i, 0 < 2 * v i ^ 2) (hs : ∀ i, 2 * v i ^ 2 ≤ 1 / 4)
    (ht : Tendsto dt l (𝓝 0)) (hw : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => (p i).lightGap / (2 * v i ^ 2) ^ 3) l (𝓝 (1 / 60 / chi0 ^ 2)) ∧
    Tendsto (fun i => (p i).matterGap / (2 * v i ^ 2) ^ 3) l (𝓝 (1 / 60 / chi0 ^ 2)) ∧
    Tendsto (fun i => ((p i).matterGap - (p i).lightGap) /
      (dt i ^ 2 * (2 * v i ^ 2) ^ 3)) l (𝓝 (1 / 360)) := by
  have hb (i : ι) := rotation_pair_symbols (v i) (h0 i) (hs i)
  have hm : 0 < chi0 ^ 2 := by norm_num [chi0]
  have hc := rest_rate_limit dt v p hd ht
  have hs' : Tendsto (fun i => 2 * v i ^ 2) l (𝓝 0) := by
    simpa using (hw.pow 2).const_mul (2 : ℝ)
  have hy (i : ι) : faceSymbol (v i) < chi0 ^ 2 / 12 := by
    unfold chi0
    linarith only [(hb i).2.2.1]
  have hY (i : ι) : chi0 ^ 2 + faceSymbol (v i) ≤ 364 := by
    unfold chi0
    linarith only [(hb i).2.2.1]
  have h := PairedPhases.joint_limit dt (fun i => 2 * v i ^ 2)
    (fun i => axisSymbol (v i)) (fun i => faceSymbol (v i)) p hm hd h0
    (fun i => (hb i).1) (fun i => (hb i).2.1) hy hY
    (fun i => (hb i).2.2.2.1) (fun i => (hb i).2.2.2.2) ht hs' hc
  exact ⟨h.1, h.2, PairedPhases.mixed_limit dt (fun i => 2 * v i ^ 2)
    (fun i => axisSymbol (v i)) (fun i => faceSymbol (v i)) p hm hd h0
    (fun i => (hb i).1) (fun i => (hb i).2.1) hy hY
    (fun i => (hb i).2.2.2.1) (fun i => (hb i).2.2.2.2) ht hs' hc⟩

end LeanLorentz
