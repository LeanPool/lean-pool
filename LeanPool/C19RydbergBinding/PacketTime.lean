/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.PacketStiffness

/-! # Centered live packet evolution and slow-time stability -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate
noncomputable section

/-- Imaginary coefficient in the centered time difference after removing the core carrier. -/
def skewFactor (s : ℝ) : ℂ := Complex.I * ((coreCarrier s).im : ℂ)

/-- Constant complex multiplication implementing the rotating-frame skew term. -/
def skewMap (s : ℝ) : L2 →ₗ[ℝ] L2 :=
  multiply (fun _ => skewFactor s) ⟨Complex.normSq (skewFactor s), Complex.normSq_nonneg _,
    fun _ => le_rfl⟩

/-- Skew part introduced by removing the core carrier from the time step. -/
def skewForm (s : ℝ) : RotatingEnergy.Form Packet :=
  realForm ((skewMap s).comp (LinearMap.fst _ _ _)) (LinearMap.fst _ _ _)

theorem skew_form_self (s : ℝ) (x : Packet) : skewForm s x x = 0 := by
  rw [skewForm, real_form_apply]
  change work (skewMap s x.1) x.1 = 0
  rw [work_sum]
  have h (i : CubicSite) : (conj (skewMap s x.1 i) * x.1 i).re = 0 := by
    simp [skewMap, skewFactor, Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [h]
  simp

/-- Real Hilbert pairing of two matter–regulator packets. -/
def pairForm : RotatingEnergy.Form Packet :=
  realForm (LinearMap.fst _ _ _) (LinearMap.fst _ _ _) +
    realForm (LinearMap.snd _ _ _) (LinearMap.snd _ _ _)

private theorem pair_form_work (x y : Packet) :
    pairForm x y = work x.1 y.1 + work x.2 y.2 := rfl

/-- The native centered clock factor for the rotated packet. -/
def packetClock (s : ℝ) : RotatingEnergy.Form Packet := diagonal (coreCarrier s).re

/-- Residual of the exact rotating-frame recurrence on three layers. -/
def centeredResidual {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y z : Packet) : Packet :=
  ((coreCarrier s).re • ((z.1 - y.1) - (y.1 - x.1)) + skewMap s (z.1 - x.1) +
      (1 / 19 : ℝ) ^ 2 • (packetResponse bg n y).1,
    ((z.2 - y.2) - (y.2 - x.2)) + (1 / 19 : ℝ) ^ 2 • (packetResponse bg n y).2)

theorem centered_residual_work {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y z t : Packet) :
    packetClock s ((z - y) - (y - x)) t + skewForm s (z - x) t + packetStiffness bg n y t =
      pairForm (centeredResidual bg n x y z) t := by
  simp only [packetClock, diagonal, skewForm, centeredResidual, pair_form_work,
    packet_stiffness_work,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, real_form_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_sub, Prod.snd_sub, work_add_left,
      work_smul_left]
  ring

private theorem rotating_temporal_split (z a b c : ℂ) :
    z * c - 2 * b + conj z * a =
      (z.re : ℂ) * ((c - b) - (b - a)) + (Complex.I * (z.im : ℂ)) * (c - a) + 2 * ((z.re : ℂ) -
        1) * b := by
  have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  have hconj : conj z = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [show z * c = ((z.re : ℂ) + Complex.I * (z.im : ℂ)) * c by rw [← hz], hconj]
  ring

/-- The abstract work balance applies to the exact forced native
pointwise rows. In these coordinates the Ψ component has had the
single source-core carrier divided out. -/
theorem centered_residual_sites {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (x y z : Packet) (i : CubicSite) :
    (centeredResidual bg n x y z).1 i =
      coreCarrier s * z.1 i - 2 * y.1 i + conj (coreCarrier s) * x.1 i +
        ((1 / 19 : ℝ) ^ 2 : ℂ) * Native.matter (rotatingResident s n) (radialProfile s) y.1 y.2 i ∧
    (centeredResidual bg n x y z).2 i =
      z.2 i - 2 * y.2 i + x.2 i +
        ((1 / 19 : ℝ) ^ 2 : ℂ) * Native.restoring (rotatingResident s n) (radialProfile s) y.1
          y.2 i := by
  obtain ⟨hm, hc⟩ := packet_response_sites bg n y i
  constructor
  · simp only [centeredResidual, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply,
      Pi.smul_apply, Complex.real_smul, skewMap, multiply_apply, skewFactor, hm,
        rotating_temporal_split]
    have phase := congrArg (fun x : ℝ => (x : ℂ)) (core_phase_shift s)
    push_cast at phase
    norm_num at phase ⊢
    linear_combination (y.1 i) * phase
  · simp only [centeredResidual, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply,
      Pi.smul_apply, Complex.real_smul, hc]
    norm_num
    ring

/-- Energy of two adjacent transverse packet layers in the rotating frame. -/
def packetEnergy {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y : Packet) : ℝ :=
  RotatingEnergy.energy (packetClock s) (packetStiffness bg n) x y

theorem packet_clock_controls {s : ℝ} (bg : PacketSource s) (x : Packet) :
    ‖x.1‖ ^ 2 / 3 + ‖x.2‖ ^ 2 ≤ packetClock s x x := by
  rw [packetClock, diagonal_self]
  nlinarith only [mul_le_mul_of_nonneg_right (physical_clock_lower bg) (sq_nonneg ‖x.1‖)]

theorem packet_clock_nonnegative {s : ℝ} (bg : PacketSource s) (x : Packet) :
    0 ≤ packetClock s x x := (by positivity : 0 ≤ ‖x.1‖ ^ 2 / 3 + ‖x.2‖ ^ 2).trans
      (packet_clock_controls bg x)

theorem packet_clock_symm (s : ℝ) (x y : Packet) : packetClock s x y = packetClock s y x := by
  simp only [packetClock, diagonal, LinearMap.smul_apply, LinearMap.add_apply, real_form_apply,
    LinearMap.fst_apply, LinearMap.snd_apply]
  rw [work_comm x.1 y.1, work_comm x.2 y.2]

theorem packet_energy_coercive {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y : Packet) :
    (1 / 2 : ℝ) * packetClock s (y - x) (y - x)+
      packetStiffness bg n (RotatingEnergy.midpoint x y) (RotatingEnergy.midpoint x y) ≤
      packetEnergy bg n x y := by
  apply RotatingEnergy.energy_coercive _ _ _ _ _ (packet_stiffness_symm bg n)
  intro u
  convert (packet_stiffness_cfl bg n u).2 using 1
  norm_num [packetClock]

theorem packet_energy_nonnegative {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y : Packet) :
    0 ≤ packetEnergy bg n x y :=
  (add_nonneg (mul_nonneg (by norm_num) (packet_clock_nonnegative bg _))
    (packet_stiffness_cfl bg n _).1).trans (packet_energy_coercive bg n x y)

theorem packet_energy_controls_matter {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y : Packet) :
    s * ‖y.1‖ ^ 2 ≤ 15000 * packetEnergy bg n x y := by
  let m := RotatingEnergy.midpoint x y
  let d := y - x
  have ySplit : y.1 = m.1 + (1 / 2 : ℝ) • d.1 := by
    change y.1 = (2 : ℝ)⁻¹ • (x.1 + y.1) + (1 / 2 : ℝ) • (y.1 - x.1)
    module
  have norm : ‖y.1‖ ≤ ‖m.1‖ + ‖d.1‖ / 2 := by
    have h := norm_add_le m.1 ((1 / 2 : ℝ) • d.1)
    rw [← ySplit] at h
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      div_eq_mul_inv, mul_comm] using h
  have square : ‖y.1‖ ^ 2 ≤ 2 * ‖m.1‖ ^ 2 + ‖d.1‖ ^ 2 / 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) norm 2
    nlinarith only [h, sq_nonneg (‖m.1‖ - ‖d.1‖ / 2)]
  have mid : s * ‖m.1‖ ^ 2 ≤ 7220 * packetStiffness bg n m m := by
    nlinarith only [packet_matter_mass_control bg n m]
  have stiffPos := (packet_stiffness_cfl bg n m).1
  have clockPos := packet_clock_nonnegative bg d
  have diff := packet_clock_controls bg d
  have lower := packet_energy_coercive bg n x y
  have hd := mul_le_mul_of_nonneg_right bg.strength.2 (sq_nonneg ‖d.1‖)
  change _ + packetStiffness bg n m m ≤ _ at lower
  nlinarith only [mul_le_mul_of_nonneg_left square bg.strength.1.le, mid, diff, lower, hd,
    stiffPos, clockPos, sq_nonneg ‖d.2‖]

private theorem work_absolute (u v : L2) : |work u v| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)

private theorem pair_force_bound {s : ℝ} (bg : PacketSource s) (f t : Packet) :
    |pairForm f t| ≤ (2 * (‖f.1‖ + ‖f.2‖)) * Real.sqrt (packetClock s t t) := by
  let r := Real.sqrt (packetClock s t t)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = packetClock s t t := Real.sq_sqrt (packet_clock_nonnegative bg t)
  have lower := packet_clock_controls bg t
  have a : ‖t.1‖ ≤ 2 * r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [lower, hr2, sq_nonneg ‖t.2‖, sq_nonneg r]
  have b : ‖t.2‖ ≤ 2 * r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [lower, hr2, sq_nonneg ‖t.1‖, sq_nonneg r]
  rw [pair_form_work]
  refine (abs_add_le _ _).trans ((add_le_add ((work_absolute _ _).trans
    (mul_le_mul_of_nonneg_left a (norm_nonneg _))) ((work_absolute _ _).trans
      (mul_le_mul_of_nonneg_left b (norm_nonneg _)))).trans_eq ?_)
  change ‖f.1‖ * (2 * r) + ‖f.2‖ * (2 * r) = (2 * (‖f.1‖ + ‖f.2‖)) * r
  ring

theorem packet_forced_root_step {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y z : Packet) :
    let f := centeredResidual bg n x y z
    Real.sqrt (packetEnergy bg n y z) ≤ Real.sqrt (packetEnergy bg n x y)+
      2 * (‖f.1‖ + ‖f.2‖) / Real.sqrt (1 / 2 : ℝ) := by
  dsimp only
  exact RotatingEnergy.forced_root_step _ _ _ _ (1 / 2) _ x y z (by norm_num) (by positivity)
    (packet_clock_symm s) (packet_stiffness_symm bg n) (skew_form_self s)
    (packet_clock_nonnegative bg) (fun u => (packet_stiffness_cfl bg n u).1)
    (fun u => by
      convert (packet_stiffness_cfl bg n u).2 using 1
      norm_num [packetClock])
    (pair_force_bound bg _) (centered_residual_work bg n x y z)

theorem packet_energy_change {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y : Packet) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (vary : ∀ u, |packetStiffness bg (n + 1) u u - packetStiffness bg n u u| ≤ δ *
      packetStiffness bg n u u) :
    packetEnergy bg (n + 1) x y ≤ (1 + 2 * δ) * packetEnergy bg n x y := by
  have h := RotatingEnergy.coefficient_change (packetClock s) (packetStiffness bg n)
    (packetStiffness bg (n + 1)) (1 / 2) δ x y (by norm_num) (by norm_num) hδ
    (packet_stiffness_symm bg n) (packet_stiffness_symm bg (n + 1)) (packet_clock_nonnegative bg)
    (fun u => (packet_stiffness_cfl bg n u).1)
    (fun u => by
      convert (packet_stiffness_cfl bg n u).2 using 1
      norm_num [packetClock]) vary
  simpa [packetEnergy, div_eq_mul_inv, mul_comm] using h

/-- Uniform finite-energy stability over a binding interval. The
residual here is the exact two-row centered residual at each middle
layer, with both fields live. The bound is independent of any box. -/
theorem live_packet_binding_stability :
    ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∀ (bg : PacketSource s) (x : ℕ → Packet)
      (N : ℕ) (T R : ℝ), 0 ≤ R → (N : ℝ) * s ^ 2 ≤ T →
      (∀ j < N, let f := centeredResidual bg (j + 1) (x j) (x (j + 1)) (x (j + 2))
        ‖f.1‖ + ‖f.2‖ ≤ R) →
      Real.sqrt (packetEnergy bg N (x N) (x (N + 1))) ≤
        (Real.sqrt (packetEnergy bg 0 (x 0) (x 1)) + 4 * (N : ℝ) * R) * Real.exp (K * T * s) := by
  obtain ⟨ε, hε, K, hK, variation⟩ := packet_stiffness_variation
  refine ⟨ε, hε, K, hK, fun s hs bg x N T R hR interval forced => ?_⟩
  let f (n : ℕ) := Real.sqrt (packetEnergy bg n (x n) (x (n + 1)))
  let δ := K * s ^ 3
  let a := 1 + δ
  have δpos : 0 ≤ δ := mul_nonneg hK (pow_nonneg hs.1.le _)
  have ha : 1 ≤ a := le_add_of_nonneg_right δpos
  have rootFactor : Real.sqrt (1 + 2 * δ) ≤ 1 + δ := by
    apply (Real.sqrt_le_left (by linarith)).2
    nlinarith only [sq_nonneg δ]
  have halfFactor : (1 : ℝ) / 2 ≤ Real.sqrt (1 / 2 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 by norm_num)
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h
  have step (j : ℕ) (hj : j < N) : f (j + 1) ≤ a * f j + 4 * R := by
    have drift := packet_energy_change bg j (x j) (x (j + 1)) δ δpos (variation s hs bg j)
    have rootDrift := Real.sqrt_le_sqrt drift
    rw [Real.sqrt_mul (by linarith : 0 ≤ 1 + 2 * δ)] at rootDrift
    have oldBound : Real.sqrt (packetEnergy bg (j + 1) (x j) (x (j + 1))) ≤ a * f j :=
      rootDrift.trans (mul_le_mul_of_nonneg_right rootFactor (Real.sqrt_nonneg _))
    have work := packet_forced_root_step bg (j + 1) (x j) (x (j + 1)) (x (j + 2))
    dsimp only at work
    have forceBound := forced j hj
    dsimp only at forceBound
    have forceRoot :
        2 * (‖(centeredResidual bg (j + 1) (x j) (x (j + 1)) (x (j + 2))).1‖+
          ‖(centeredResidual bg (j + 1) (x j) (x (j + 1)) (x (j + 2))).2‖) / Real.sqrt (1 / 2 :
            ℝ) ≤ 4 * R := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [forceBound, mul_le_mul_of_nonneg_left halfFactor hR]
    exact work.trans (add_le_add oldBound forceRoot)
  have all : ∀ j ≤ N, f j ≤ (f 0 + 4 * (j : ℝ) * R) * a ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hn : j < N := Nat.lt_of_succ_le hj
      calc
        f (j + 1) ≤ a * f j + 4 * R := step j hn
        _ ≤ a * ((f 0 + 4 * (j : ℝ) * R) * a ^ j) + 4 * R :=
          add_le_add_left (mul_le_mul_of_nonneg_left (ih hn.le) (zero_le_one.trans ha)) _
        _ ≤ a * ((f 0 + 4 * (j : ℝ) * R) * a ^ j) + (4 * R) * a ^ (j + 1) := by
          have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := j + 1) ha)
            (by positivity : 0 ≤ 4 * R)
          linarith only [h]
        _ = _ := by rw [pow_succ, Nat.cast_succ]; ring
  have expRate : (N : ℝ) * δ ≤ K * T * s := by
    dsimp [δ]
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left interval hK) hs.1.le]
  have expBound : a ^ N ≤ Real.exp (K * T * s) := by
    calc
      a ^ N ≤ (Real.exp δ) ^ N := pow_le_pow_left₀ (zero_le_one.trans ha)
        (by simpa [a, add_comm] using Real.add_one_le_exp δ) _
      _ = Real.exp ((N : ℝ) * δ) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr expRate
  exact (all N le_rfl).trans
    (mul_le_mul_of_nonneg_left expBound (add_nonneg (Real.sqrt_nonneg _) (by positivity)))

/-- Transverse packet expressed relative to the core carrier. -/
def rotatingPacket (s : ℝ) (u v : ℕ → L2) (n : ℕ) : Packet :=
  (multiply (fun _ => conj ((coreCarrier s) ^ n)) ⟨_, Complex.normSq_nonneg _,
    fun _ => le_rfl⟩ (u n), v n)

/-- One time step of the unrotated transverse first variation. -/
def NativeProbeStep (s : ℝ) (u v : ℕ → L2) (n : ℕ) : Prop :=
  ∀ i : CubicSite,
    u (n + 2) i - 2 * u (n + 1) i + u n i = -((1 / 19 : ℂ) ^ 2)*
      Native.matter (resident s (n + 1)) (radialProfile s) (u (n + 1)) (v (n + 1)) i ∧
    v (n + 2) i - 2 * v (n + 1) i + v n i = -((1 / 19 : ℂ) ^ 2)*
      Native.restoring (resident s (n + 1)) (radialProfile s) (u (n + 1)) (v (n + 1)) i

theorem native_step_zero_rotating_residual {s : ℝ} (bg : PacketSource s) (u v : ℕ → L2) (n : ℕ)
    (step : NativeProbeStep s u v n) :
    centeredResidual bg (n + 1) (rotatingPacket s u v n) (rotatingPacket s u v (n + 1))
      (rotatingPacket s u v (n + 2)) = 0 := by
  have hz : Complex.normSq (coreCarrier s) = 1 :=
    (V2.harmonic_phase_step_laws _ _ (bg.phase 0)).1
  let x := rotatingPacket s u v
  have each (i : CubicSite) :
      (centeredResidual bg (n + 1) (x n) (x (n + 1)) (x (n + 2))).1 i = 0 ∧
      (centeredResidual bg (n + 1) (x n) (x (n + 1)) (x (n + 2))).2 i = 0 := by
    obtain ⟨hu, hv⟩ := step i
    have h := corotating_native_pair (coreCarrier s) hz (1 / 19)
      (resident s (n + 1)) (radialProfile s) (fun j => u j) (fun j => v j) n i
      (by norm_num at hu ⊢; exact hu) (by norm_num at hv ⊢; exact hv)
    obtain ⟨h₁, h₂⟩ := centered_residual_sites bg (n + 1) (x n) (x (n + 1)) (x (n + 2)) i
    obtain ⟨e₁, e₂⟩ := h
    change coreCarrier s * (x (n + 2)).1 i - 2 * (x (n + 1)).1 i + conj (coreCarrier s) * (x n).1
      i = _ at e₁
    change (x (n + 2)).2 i - 2 * (x (n + 1)).2 i + (x n).2 i = _ at e₂
    rw [h₁, h₂, e₁, e₂]
    have matterProfile (j : ℕ) : ((x j).1 : Native.Profile) = rotateOut (coreCarrier s) j (u j)
      := rfl
    have chiProfile (j : ℕ) : ((x j).2 : Native.Profile) = v j := rfl
    norm_num [rotatingResident, matterProfile, chiProfile]
  apply Prod.ext
  · apply lp.ext
    funext i
    exact (each i).1
  · apply lp.ext
    funext i
    exact (each i).2

/-- On the exact quiet source, any square-summable native
transverse wave packet is stable in the source-frame energy on
each fixed slow binding interval. -/
theorem native_packet_binding_stability :
    ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∃ bg : PacketSource s,
      ∀ (u v : ℕ → L2) (N : ℕ) (T : ℝ), (N : ℝ) * s ^ 2 ≤ T →
      (∀ n < N, NativeProbeStep s u v n) →
      Real.sqrt (packetEnergy bg N (rotatingPacket s u v N) (rotatingPacket s u v (N + 1))) ≤
        Real.sqrt (packetEnergy bg 0 (rotatingPacket s u v 0) (rotatingPacket s u v 1))*
          Real.exp (K * T * s) := by
  obtain ⟨a, ha, K, hK, stable⟩ := live_packet_binding_stability
  obtain ⟨b, hb, background⟩ := packet_source_exists
  refine ⟨min a b, lt_min ha hb, K, hK, fun s hs => ?_⟩
  have bg := background s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  refine ⟨bg, fun u v N T window step => ?_⟩
  have h := stable s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ bg (rotatingPacket s u v)
    N T 0 le_rfl window (fun n hn => by
      rw [native_step_zero_rotating_residual bg u v n (step n hn)]
      simp)
  simpa using h

/-- Advance a packet in the carrier frame using two adjacent layers. -/
def nextRotatingPacket {s : ℝ} (bg : PacketSource s) (n : ℕ) (old now : Packet) : Packet :=
  let z := coreCarrier s
  let F := packetResponse bg n now
  (conj z • ((2 : ℝ) • now.1 - conj z • old.1-
      ((1 / 19 : ℝ) ^ 2) • (F.1 + matterRate s 0 • now.1)),
    (2 : ℝ) • now.2 - old.2 - ((1 / 19 : ℝ) ^ 2) • F.2)

theorem next_rotating_packet_exact {s : ℝ} (bg : PacketSource s) (n : ℕ) (old now : Packet) :
    centeredResidual bg n old now (nextRotatingPacket bg n old now) = 0 := by
  let z := coreCarrier s
  have hz : Complex.normSq z = 1 := (V2.harmonic_phase_step_laws _ _ (bg.phase 0)).1
  have inverse : z * conj z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
  have each (i : CubicSite) :
      (centeredResidual bg n old now (nextRotatingPacket bg n old now)).1 i = 0 ∧
      (centeredResidual bg n old now (nextRotatingPacket bg n old now)).2 i = 0 := by
    obtain ⟨h₁, h₂⟩ := centered_residual_sites bg n old now (nextRotatingPacket bg n old now) i
    obtain ⟨hm, hv⟩ := packet_response_sites bg n now i
    constructor
    · rw [h₁]
      change z * (nextRotatingPacket bg n old now).1 i - 2 * now.1 i + conj z * old.1 i+
        ((1 / 19 : ℝ) ^ 2 : ℂ) * Native.matter (rotatingResident s n) (radialProfile s) now.1
          now.2 i = 0
      simp only [nextRotatingPacket, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub,
        Pi.smul_apply,
        Pi.add_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul, hm]
      change z * (conj z * _) - 2 * now.1 i + conj z * old.1 i + _ = 0
      rw [← mul_assoc z (conj z), inverse, one_mul, sub_add_cancel]
      norm_num
      ring
    · rw [h₂]
      simp only [nextRotatingPacket, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
        Complex.real_smul, hv]
      norm_num
      ring
  apply Prod.ext
  · apply lp.ext
    funext i
    exact (each i).1
  · apply lp.ext
    funext i
    exact (each i).2

/-- Adjacent pairs of the exact transverse trajectory generated from its first two layers. -/
def packetPairs {s : ℝ} (bg : PacketSource s) (u₀ u₁ : Packet) : ℕ → Packet × Packet
  | 0 => (u₀, u₁)
  | n + 1 => let prev := packetPairs bg u₀ u₁ n
           (prev.2, nextRotatingPacket bg (n + 1) prev.1 prev.2)

/-- The entire two-field trajectory determined by the two prepared layers. -/
def livePacket {s : ℝ} (bg : PacketSource s) (u₀ u₁ : Packet) (n : ℕ) : Packet :=
  (packetPairs bg u₀ u₁ n).1

theorem live_packet_launch {s : ℝ} (bg : PacketSource s) (u₀ u₁ : Packet) :
    livePacket bg u₀ u₁ 0 = u₀ ∧ livePacket bg u₀ u₁ 1 = u₁ := ⟨rfl, rfl⟩

theorem live_packet_next {s : ℝ} (bg : PacketSource s) (u₀ u₁ : Packet) (n : ℕ) :
    livePacket bg u₀ u₁ (n + 2) =
      nextRotatingPacket bg (n + 1) (livePacket bg u₀ u₁ n) (livePacket bg u₀ u₁ (n + 1)) := rfl

theorem live_packet_residual_zero {s : ℝ} (bg : PacketSource s) (u₀ u₁ : Packet) (n : ℕ) :
    centeredResidual bg (n + 1) (livePacket bg u₀ u₁ n) (livePacket bg u₀ u₁ (n + 1))
      (livePacket bg u₀ u₁ (n + 2)) = 0 :=
  next_rotating_packet_exact bg (n + 1) (packetPairs bg u₀ u₁ n).1 (packetPairs bg u₀ u₁ n).2

/-- The exact live update exists and obeys one uniform stability
bound for any launches on this source. Both trial packets use this
same construction and the same constants. -/
theorem stability_of_launches_on_same_source :
    ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∃ bg : PacketSource s,
      ∀ (u₀ u₁ : Packet) (N : ℕ) (T : ℝ), (N : ℝ) * s ^ 2 ≤ T →
        Real.sqrt (packetEnergy bg N (livePacket bg u₀ u₁ N) (livePacket bg u₀ u₁ (N + 1))) ≤
          Real.sqrt (packetEnergy bg 0 u₀ u₁) * Real.exp (K * T * s) := by
  obtain ⟨a, ha, K, hK, stable⟩ := live_packet_binding_stability
  obtain ⟨b, hb, background⟩ := packet_source_exists
  refine ⟨min a b, lt_min ha hb, K, hK, fun s hs => ?_⟩
  have bg := background s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  refine ⟨bg, fun u₀ u₁ N T window => ?_⟩
  have h := stable s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ bg (livePacket bg u₀ u₁)
    N T 0 le_rfl window (fun j _ => by rw [live_packet_residual_zero]; simp)
  simpa only [mul_zero, add_zero, (live_packet_launch bg u₀ u₁).1,
    (live_packet_launch bg u₀ u₁).2] using h

end
end Rydberg.Quiet
