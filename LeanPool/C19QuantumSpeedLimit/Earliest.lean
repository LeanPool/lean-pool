/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.Band

/-! # Four ticks are necessary and attainable -/

@[expose] public section

namespace C19SpeedLimit

open Complex LeanDirac
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A common phase offset rotates the overlap by a unit scalar. -/
theorem overlap_shift (p ω : ι → ℝ) (t d : ℝ) :
    overlap p (fun j => ω j - d) t =
      overlap p ω t * Complex.exp (((-t*d : ℝ) : ℂ) * I) := by
  unfold overlap
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A normalized nonnegative superposition supported in an open semicircle
has strictly positive real part in the frame of that semicircle. -/
theorem semicircle_overlap_positive (p ω : ι → ℝ) (t : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1)
    (ha : ∀ j, |t * ω j| < Real.pi / 2) : 0 < (overlap p ω t).re := by
  have hcos (j : ι) : 0 < Real.cos (t * ω j) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (ha j))
  have hex : ∃ j, 0 < p j := by
    by_contra! h
    have hz : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    linarith
  obtain ⟨j,hj⟩ := hex
  unfold overlap
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hp k) (hcos k).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (hcos j)⟩

theorem tick_overlap_angles (h : ℝ) (K : ι → ℝ) (a : ι → ℂ) (n : ℕ)
    (hh : 0 < h) (hK : ∀ j, 0 ≤ K j) (hs : ∀ j, h ^ 2 * K j ≤ 4) :
    tickOverlap h K a n =
      overlap (fun j => normSq (a j)) (fun j => tickAngle h (K j)) n := by
  rw [tick_overlap_eq _ _ _ _ hh hK hs]
  unfold overlap
  apply Finset.sum_congr rfl
  intro j _
  have he : (n : ℝ) * h * frequency h (K j) = n * tickAngle h (K j) := by
    unfold frequency
    field_simp
  rw [he]

variable (L : ℕ) [NeZero L]

/-- At a strictly full-band-stable step, no normalized positive-frequency
periodic C19 packet can be orthogonal to itself in fewer than four ticks. -/
theorem no_native_orthogonality_before_four {h : ℝ} (hs : StableBand h)
    (a : PacketMode L → ℂ) (hn : ∑ j, normSq (a j) = 1)
    {n : ℕ} (hlt : n < 4) :
    nativeOverlap L (packet L h a 0) (packet L h a n) ≠ 0 := by
  let p : PacketMode L → ℝ := fun j => normSq (a j)
  let θ : PacketMode L → ℝ := fun j => tickAngle h (packetRates L j)
  let lo := tickAngle h 361
  let hi := tickAngle h 425
  let d := (lo+hi)/2
  have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
  have hf (j : PacketMode L) : 0 ≤ packetRates L j :=
    (by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower L j.1)
  have ha (j : PacketMode L) : |(n : ℝ) * (θ j-d)| < Real.pi / 2 := by
    have hl : lo ≤ θ j := tickAngle_monotone_rate h (modalRate_lower L j.1)
    have hh : θ j ≤ hi := tickAngle_monotone_rate h (modalRate_upper L j.1)
    have hθ : |θ j-d| ≤ (hi-lo)/2 := abs_le.mpr ⟨by dsimp [d]; linarith,
      by dsimp [d]; linarith⟩
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
    calc
      _ ≤ 3 * ((hi-lo)/2) := mul_le_mul hn3 hθ (abs_nonneg _) (by norm_num)
      _ < _ := by linarith [stableBand_gap_lt hs]
  intro hz
  rw [packet_native_overlap, tick_overlap_angles _ _ _ _ hs.1 hf (stable_packet_modes L hs)] at hz
  change overlap p θ n = 0 at hz
  have hpos := semicircle_overlap_positive p (fun j => θ j-d) n
    (fun j => normSq_nonneg _) hn ha
  rw [overlap_shift, hz, zero_mul, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private theorem low_ne_high : lowMode ≠ highMode := by
  intro h
  have ho := congrArg Prod.snd h
  norm_num [lowMode, highMode] at ho

/-- Place the two equally weighted amplitudes at the spectral endpoints. -/
def edgePacket (k : PacketMode 4) : ℂ :=
  if k = lowMode then twoAmplitudes 0 else if k = highMode then twoAmplitudes 1 else 0

private theorem sum_at_edges {R : Type*} [AddCommMonoid R] (f : PacketMode 4 → R) :
    (∑ k, if k = lowMode then f k else if k = highMode then f k else 0) =
      f lowMode + f highMode := by
  classical
  have he (k : PacketMode 4) :
      (if k = lowMode then f k else if k = highMode then f k else 0) =
        (if k = lowMode then f k else 0) + (if k = highMode then f k else 0) := by
    by_cases hk : k = lowMode
    · subst k
      simp [low_ne_high]
    · simp [hk]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

theorem edgePacket_normalized : ∑ k, normSq (edgePacket k) = 1 := by
  have he (k : PacketMode 4) : normSq (edgePacket k) =
      if k = lowMode then 1/2 else if k = highMode then 1/2 else 0 := by
    unfold edgePacket
    split <;> simp [twoAmplitudes_weight, equalWeight]
    split <;> simp [twoAmplitudes_weight, equalWeight]
  simp_rw [he]
  rw [sum_at_edges (fun _ => (1/2 : ℝ))]
  norm_num

theorem edgePacket_overlap (h : ℝ) (n : ℕ) :
    nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket n) =
      tickOverlap h (twoRates 361 425) twoAmplitudes n := by
  rw [packet_native_overlap]
  unfold tickOverlap modeAt
  let f (k : PacketMode 4) :=
    star (edgePacket k) * (C19Core.CoarseGraining.harmonicPhaseStep h (packetRates 4 k)^n *
      edgePacket k)
  have he (k : PacketMode 4) :
      f k = if k = lowMode then f k else if k = highMode then f k else 0 := by
    by_cases hl : k = lowMode
    · simp [hl]
    by_cases hh : k = highMode
    · simp [hh]
    · simp [f, edgePacket, hl, hh]
  change (∑ k, f k) = _
  rw [show (∑ k, f k) = f lowMode + f highMode from
    (Finset.sum_congr rfl fun k _ => he k).trans (sum_at_edges f)]
  simp [f, edgePacket, Ne.symm low_ne_high, lowMode_rate, highMode_rate,
    Fin.sum_univ_two, twoRates]

private theorem edgePacket_weighted_sum (g : PacketMode 4 → ℝ) :
    (∑ k, normSq (edgePacket k) * g k) = (1/2)*g lowMode + (1/2)*g highMode := by
  have he (k : PacketMode 4) :
      normSq (edgePacket k) * g k =
        if k = lowMode then (1/2)*g k else if k = highMode then (1/2)*g k else 0 := by
    by_cases hl : k = lowMode
    · simp [edgePacket, hl, twoAmplitudes_weight, equalWeight]
    by_cases hh : k = highMode
    · simp [edgePacket, hh, Ne.symm low_ne_high, twoAmplitudes_weight, equalWeight]
    · simp [edgePacket, hl, hh]
  simp_rw [he]
  exact sum_at_edges (fun k => (1/2)*g k)

theorem edgePacket_variance (h : ℝ) :
    variance (fun k => normSq (edgePacket k)) (fun k => frequency h (packetRates 4 k)) =
      variance equalWeight (fun j => frequency h (twoRates 361 425 j)) := by
  have hm :
      mean (fun k => normSq (edgePacket k)) (fun k => frequency h (packetRates 4 k)) =
        mean equalWeight (fun j => frequency h (twoRates 361 425 j)) := by
    unfold mean
    rw [edgePacket_weighted_sum]
    simp [lowMode_rate, highMode_rate, Fin.sum_univ_two, equalWeight, twoRates]
  unfold variance
  rw [hm, edgePacket_weighted_sum]
  simp [lowMode_rate, highMode_rate, Fin.sum_univ_two, equalWeight, twoRates]

/-- Tick four is attainable strictly inside the complete band stability
interval. The balanced extremal pair saturates Mandelstam–Tamm at that tick. -/
theorem four_tick_native_witness :
    ∃ h, StableBand h ∧
      nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket 4) = 0 ∧
      (4 : ℝ)*h * Real.sqrt
        (variance (fun k => normSq (edgePacket k)) (fun k => frequency h (packetRates 4 k))) =
          Real.pi / 2 ∧
      ∀ n : ℕ, n < 4 →
        nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket n) ≠ 0 := by
  obtain ⟨h,hs,he⟩ := exists_band_tick_four_step
  obtain ⟨hz,heq,_⟩ := twoMode_tick_saturation (n := 4) hs.1
    (by norm_num : (0 : ℝ) ≤ 361) (by norm_num : (361 : ℝ) ≤ 425) hs.2.le he
  exact ⟨h,hs,(edgePacket_overlap h 4).trans hz,by rw [edgePacket_variance]; exact heq,
    fun _ hn => no_native_orthogonality_before_four 4 hs edgePacket edgePacket_normalized hn⟩

end

end C19SpeedLimit
