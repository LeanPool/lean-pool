/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialTails
public import LeanPool.C19RydbergBinding.LiveFrequencyControl

/-! # Norms and energy of the prepared radial launches -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein
open scoped BigOperators ComplexConjugate
noncomputable section

theorem lattice_radius_le_twice_index (i : CubicSite) : latticeRadius i ≤ 2 * (cubicIndex i : ℝ)
  := by
  have each (j : Fin 3) : |(i j : ℝ)| ≤ (cubicIndex i : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast (Finset.le_sup (f := fun a : Fin 3 => (i a).natAbs) (Finset.mem_univ j))
  have square (j : Fin 3) : (i j : ℝ) ^ 2 ≤ (cubicIndex i : ℝ) ^ 2 := by
    have power := pow_le_pow_left₀ (abs_nonneg _) (each j) 2
    simpa only [sq_abs] using power
  apply le_of_sq_le_sq _ (by positivity)
  rw [latticeRadius, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith only [square 0, square 1, square 2, sq_nonneg ((cubicIndex i : ℝ))]

theorem full_radial_sample_uniform_upper (s k b : ℝ) (hs : 0 < s) (hk : 0 < k)
    (fine : k * s ≤ 1) :
    ‖fullRadialSample s k b hs hk fine‖ ^ 2 ≤
      (1248 * Real.exp (1 / 2) * (radialEnvelope k b) ^ 2) / k ^ 3 := by
  rw [← mass_eq]
  change (∑' i, Complex.normSq (radialSampleValue s k b i)) ≤ _
  let A := s ^ 3 * (radialEnvelope k b) ^ 2
  obtain ⟨series, cap⟩ := radial_decay_sum (k * s) (mul_pos hk hs) fine
  have add := (radial_sample_value_summable s k b hs hk fine).tsum_le_tsum
    (radial_sample_value_sq_le s k b hs.le hk) (series.mul_left A)
  refine add.trans ?_
  rw [series.tsum_mul_left]
  have posA : 0 ≤ A := by dsimp [A]; positivity
  refine (mul_le_mul_of_nonneg_left cap posA).trans_eq ?_
  change s ^ 3 * (radialEnvelope k b) ^ 2 * (1248 * Real.exp (1 / 2) / (k * s) ^ 3) =
    (1248 * Real.exp (1 / 2) * (radialEnvelope k b) ^ 2) / k ^ 3
  field_simp [hs.ne', hk.ne']

/-- Both sampled radial packets carry a uniformly positive whole-lattice
norm. A resolved interior cube already provides that lower bound. -/
theorem full_radial_sample_uniform_lower (k b : ℝ) (hk : 0 < k) :
    ∃ δ > 0, ∃ c > 0, ∀ s (hs : 0 < s) (fine : k * s ≤ 1), s ≤ δ / 2 →
      c ≤ ‖fullRadialSample s k b hs hk fine‖ ^ 2 := by
  let δ := 1 / (2 * (1+|b|))
  let B := Real.exp (-k * δ) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨δ, hδ, (δ / 2) ^ 3 * B ^ 2, by positivity, fun s hs fine ssmall => ?_⟩
  let L := δ / (2 * s)
  let N := ⌊L⌋₊
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have leL : 1 ≤ L := (le_div_iff₀ (by positivity)).2 (by linarith only [ssmall])
  have Nbound : (N : ℝ) ≤ L := Nat.floor_le hL
  have next : L < (N : ℝ) + 1 := Nat.lt_floor_add_one L
  have cardBound : L ^ 3 ≤ ((cubicBox N).card : ℝ) := by
    rw [cubic_box_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact pow_le_pow_left₀ hL (by linarith only [leL, next]) 3
  have myRadius (i : CubicSite) (hi : i ∈ cubicBox N) : s * latticeRadius i ≤ δ := by
    have bound : latticeRadius i ≤ 2 * (N : ℝ) := (lattice_radius_le_twice_index i).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast mem_cubic_box.1 hi) (by norm_num))
    have sc := mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left Nbound (by
      norm_num))) hs.le
    have reset : s * (2 * L) = δ := by dsimp [L]; field_simp [hs.ne']
    exact sc.trans_eq reset
  have inside (i : CubicSite) (hi : i ∈ cubicBox N) :
      s ^ 3 * B ^ 2 ≤ Complex.normSq (radialSampleValue s k b i) := by
    let t := s * latticeRadius i
    have ht : 0 ≤ t := mul_nonneg hs.le (lattice_radius_nonnegative i)
    have small := myRadius i hi
    have bδ : |b| * δ ≤ 1 / 2 := by
      dsimp [δ]
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith
    have bt : -1 / 2 ≤ b * t := by
      have h := (mul_le_mul_of_nonneg_left small (abs_nonneg b)).trans bδ
      have neg := neg_abs_le b
      nlinarith only [h, mul_le_mul_of_nonneg_right neg ht]
    have expBound : Real.exp (-k * δ) ≤ Real.exp (-k * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left small (neg_nonpos.2 hk.le))
    have shape : B ≤ radialShape k b s i := by
      change Real.exp (-k * δ) / 2 ≤ (1 + b * t) * Real.exp (-k * t)
      have h := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 + b * t by linarith) expBound
        (Real.exp_pos _).le (show 0 ≤ 1 + b * t by linarith)
      simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using h
    have sq := pow_le_pow_left₀ hB.le shape 2
    have scale : (s * Real.sqrt s) ^ 2 = s ^ 3 := by rw [mul_pow, Real.sq_sqrt hs.le]; ring
    change s ^ 3 * B ^ 2 ≤ Complex.normSq (((s * Real.sqrt s) * radialShape k b s i : ℝ) : ℂ)
    rw [Complex.normSq_ofReal, ← pow_two, mul_pow, scale]
    exact mul_le_mul_of_nonneg_left sq (pow_nonneg hs.le 3)
  rw [← mass_eq]
  change (δ / 2) ^ 3 * B ^ 2 ≤ ∑' i, Complex.normSq (radialSampleValue s k b i)
  calc
    _ = L ^ 3 * (s ^ 3 * B ^ 2) := by dsimp [L]; field_simp [hs.ne']
    _ ≤ ((cubicBox N).card : ℝ) * (s ^ 3 * B ^ 2) := mul_le_mul_of_nonneg_right cardBound (by
      positivity)
    _ ≤ ∑ i ∈ cubicBox N, Complex.normSq (radialSampleValue s k b i) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum inside
    _ ≤ _ := (radial_sample_value_summable s k b hs hk fine).sum_le_tsum _
      (fun i _ => Complex.normSq_nonneg _)

/-- A phase-prepared launch has energy of order the source strength
when its matter row has the stated detuning and residual bounds. -/
theorem radial_prepared_launch_energy {s : ℝ} (bg : PacketSource s) (u : L2)
    (q : ℝ) (phase : ℂ) (N D E : ℝ) (hN : 0 ≤ N) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (unit : ‖phase‖ = 1) (close : ‖phase - 1‖ ≤ D * s)
    (mass : ‖u‖ ≤ N) (detune : |q - matterRate s 0| ≤ D * s)
    (defect : ‖scalarTrialDefect bg 0 u q‖ ≤ E * s) :
    packetEnergy bg 0 (u, 0) (phase • u, 0) ≤ (D ^ 2 * N ^ 2 + (E + D * N) * N / 361) * s := by
  let x : Packet := (u, 0)
  let y : Packet := (phase • u, 0)
  have hs := bg.strength.1.le
  have hp : ‖coreCarrier s‖ = 1 := by
    have uCarrier : Complex.normSq (coreCarrier s) = 1 :=
      (V2.harmonic_phase_step_laws _ _ (bg.phase 0)).1
    rw [Complex.normSq_eq_norm_sq] at uCarrier
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (uCarrier.trans (one_pow 2).symm)
  have clock : (coreCarrier s).re ≤ 1 :=
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_eq hp
  have drift : ‖(y - x).1‖ ≤ (D * N) * s := by
    change ‖phase • u - u‖ ≤ _
    rw [show phase • u - u = (phase - 1) • u by simp [sub_smul], norm_smul]
    exact (mul_le_mul close mass (norm_nonneg _) (mul_nonneg hD hs)).trans_eq (by ring)
  have kinetic : packetClock s (y - x) (y - x) ≤ D ^ 2 * N ^ 2 * s := by
    rw [packetClock, diagonal_self]
    have zero : (y - x).2 = 0 := sub_zero _
    rw [zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    have h := pow_le_pow_left₀ (norm_nonneg _) drift 2
    have small : s ^ 2 ≤ s := by simpa [pow_two] using mul_le_of_le_one_left hs bg.strength.2
    calc
      _ ≤ ‖(y - x).1‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) clock
      _ ≤ (D * N * s) ^ 2 := h
      _ ≤ _ := by simpa only [mul_pow] using
        mul_le_mul_of_nonneg_left small (mul_nonneg (sq_nonneg D) (sq_nonneg N))
  let F := (packetResponse bg 0 x).1
  have response : F = scalarTrialDefect bg 0 u q + (q - matterRate s 0) • u := by
    unfold scalarTrialDefect F
    exact (sub_add_cancel _ _).symm
  have fBound : ‖F‖ ≤ (E + D * N) * s := by
    rw [response]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (add_le_add defect (mul_le_mul detune mass (norm_nonneg _) (mul_nonneg hD hs))).trans_eq
      (by ring)
  have yNorm : ‖y.1‖ ≤ N := calc
    ‖y.1‖ = ‖phase‖ * ‖u‖ := norm_smul phase u
    _ ≤ _ := by simpa only [unit, one_mul] using mass
  have spatial : packetStiffness bg 0 y x ≤ (E + D * N) * N * s / 361 := by
    rw [packet_stiffness_symm bg 0 y x, packet_stiffness_work]
    have zero : work (packetResponse bg 0 x).2 y.2 = 0 := by change work _ (0 : L2) = 0; simp [work]
    rw [zero, add_zero]
    have term : work F y.1 ≤ ‖F‖ * ‖y.1‖ :=
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    refine (mul_le_mul_of_nonneg_left (term.trans (mul_le_mul fBound yNorm (norm_nonneg _)
      (by positivity))) (by positivity : 0 ≤ (1 / 19 : ℝ) ^ 2)).trans_eq ?_
    ring
  change RotatingEnergy.energy (packetClock s) (packetStiffness bg 0) x y ≤ _
  unfold RotatingEnergy.energy
  exact (add_le_add kinetic spatial).trans_eq (by ring)

theorem native_prepared_channel_norm {s : ℝ} (bg : PacketSource s) (trial : L2) (z : ℂ) :
    ‖BindingReadout.demodulatedChannel z
      (nativeTrialOverlap bg (trial, 0) ((conj (coreCarrier s) * z) • trial, 0) trial) 0‖ =
      ‖z - conj z‖ * ‖trial‖ ^ 2 := by
  let p := coreCarrier s
  have hp : p * conj p = 1 := by
    have h : Complex.normSq p = 1 := (V2.harmonic_phase_step_laws _ _ (bg.phase 0)).1
    rw [Complex.mul_conj, h, Complex.ofReal_one]
  have ⟨atZero, atOne⟩ := live_packet_launch bg (trial, 0) ((conj p * z) • trial, 0)
  unfold BindingReadout.demodulatedChannel nativeTrialOverlap
  rw [atZero, atOne]
  simp only [Nat.zero_add, pow_zero, pow_one, one_mul, inner_smul_right]
  change ‖p * ((conj p * z) * inner ℂ trial trial) - conj z * inner ℂ trial trial‖ = _
  rw [← mul_assoc, ← mul_assoc p (conj p), hp, one_mul, ← sub_mul,
    inner_self_eq_norm_sq_to_K, norm_mul, norm_pow]
  change ‖z - conj z‖ * ‖((‖trial‖ : ℝ) : ℂ)‖ ^ 2 = _
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- An O(s) launch energy remains O(s) over the entire slow binding
window on the same exact point-source history. -/
theorem native_launch_energy_on_binding_window (E W : ℝ) (hE : 0 ≤ E) (hW : 0 ≤ W) :
    ∃ ε > 0, ∃ U ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∀ (bg : PacketSource s) (x y : Packet)
      (N : ℕ), (N : ℝ) * s ^ 2 ≤ W → packetEnergy bg 0 x y ≤ E * s →
      packetEnergy bg N (livePacket bg x y N) (livePacket bg x y (N + 1)) ≤ U * s := by
  obtain ⟨ε, hε, K, hK, stable⟩ := live_packet_binding_stability
  refine ⟨ε, hε, E * Real.exp (2 * K * W), by positivity, fun s hs bg x y N window launch => ?_⟩
  have gate := stable s hs bg (livePacket bg x y) N W 0 le_rfl window
    (fun j _ => by rw [live_packet_residual_zero]; simp)
  have root : Real.sqrt (packetEnergy bg N (livePacket bg x y N) (livePacket bg x y (N + 1))) ≤
      Real.sqrt (E * s) * Real.exp (K * W) := by
    have slim := mul_le_of_le_one_right (mul_nonneg hK hW) bg.strength.2
    simp only [mul_zero, add_zero, (live_packet_launch bg x y).1,
      (live_packet_launch bg x y).2] at gate
    exact gate.trans (mul_le_mul (Real.sqrt_le_sqrt launch) (Real.exp_le_exp.2 slim)
      (Real.exp_pos _).le (Real.sqrt_nonneg _))
  have square := pow_le_pow_left₀ (Real.sqrt_nonneg _) root 2
  rw [Real.sq_sqrt (packet_energy_nonnegative bg _ _ _), mul_pow,
    Real.sq_sqrt (mul_nonneg hE hs.1.le), pow_two (Real.exp _), ← Real.exp_add] at square
  convert square using 1
  rw [show K * W + K * W = 2 * K * W by ring]
  ring

theorem native_trial_overlap_defect_norm {s : ℝ} (bg : PacketSource s) (x₀ x₁ : Packet)
    (trial : L2) (q : ℝ) (n : ℕ) :
    ‖BindingReadout.projectedDefect (V2.harmonicPhaseStep (1 / 19) q)
      (nativeTrialOverlap bg x₀ x₁ trial) n‖ =
      ‖inner ℂ trial (packetResponse bg (n + 1) (livePacket bg x₀ x₁ (n + 1))).1 -
        ((q - matterRate s 0 : ℝ) : ℂ) * inner ℂ trial (livePacket bg x₀ x₁ (n + 1)).1‖ / 361 := by
  have carrier : Complex.normSq (coreCarrier s) = 1 :=
    (V2.harmonic_phase_step_laws _ _ (bg.phase 0)).1
  rw [Complex.normSq_eq_norm_sq] at carrier
  have unit := (sq_eq_sq₀ (norm_nonneg (coreCarrier s)) zero_le_one).1 (carrier.trans (one_pow
    2).symm)
  rw [native_trial_overlap_defect, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, unit,
    one_pow, mul_one]
  norm_num [norm_div]
  ring

end
end Rydberg.Quiet
