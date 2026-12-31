/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.HilbertStencil
public import LeanPool.C19RydbergBinding.QuietCoreGap
public import LeanPool.C19RydbergBinding.RotatingEnergy

/-! # The coupled point-source packet operator -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein LeanEinstein.Stage2 Filter
open scoped BigOperators ComplexConjugate Topology
noncomputable section

/-- The exact quiet point-source history and the bounds needed for live evolution. -/
structure PacketSource (s : ℝ) : Prop where
  strength : s ∈ Set.Ioc (0 : ℝ) 1
  radius : ∀ i, dentRadius s i ∈ Set.Icc 18 19
  population : ∀ i, pointPopulation s i ∈ Set.Icc 0 2
  phase : ∀ i, 0 ≤ V2.centeredPhaseRateSq (1 / 19) (matterRate s i)
  reading : ∀ n i, density ((history s n).psi i) = pointPopulation s i
  gap : ∀ i : CubicSite, i ≠ 0 → s / 2 ≤ matterRate s i - matterRate s 0

theorem packet_source_exists :
    ∃ ε > 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, PacketSource s := by
  obtain ⟨a, ha, adm⟩ := quiet_admissible
  obtain ⟨b, hb, historyProof⟩ := quiet_point_history
  obtain ⟨c, hc, spaceGap⟩ := quiet_core_matter_gap
  refine ⟨min 1 (min a (min b c)), lt_min zero_lt_one (lt_min ha (lt_min hb hc)), ?_⟩
  intro s hs
  have h1 := hs.2.le.trans (min_le_left _ _)
  have habc := hs.2.le.trans (min_le_right _ _)
  have hbc := habc.trans (min_le_right _ _)
  have hA := adm s ⟨hs.1.le, habc.trans (min_le_left _ _)⟩
  have hB := (historyProof s ⟨hs.1.le, hbc.trans (min_le_left _ _)⟩).2
  exact ⟨⟨hs.1, h1⟩, fun i => (hA i).1, fun i => (hA i).2.1,
    fun i => (hA i).2.2, fun n i => (hB n i).1, spaceGap s ⟨hs.1.le, hbc.trans (min_le_right _ _)⟩⟩

theorem packet_rate_interval {s : ℝ} (bg : PacketSource s) (i : CubicSite) :
    matterRate s i ∈ Set.Icc 324 363 := by
  obtain ⟨lo, hi⟩ := bg.radius i
  have lower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) lo 2
  have upper := pow_le_pow_left₀ (by linarith : 0 ≤ dentRadius s i) hi 2
  constructor <;> unfold matterRate <;>
    nlinarith only [lower, upper, (bg.population i).1, (bg.population i).2]

/-- Resident axial matter profile with the reference core phase removed. -/
def rotatingResident (s : ℝ) (n : ℕ) : Native.Profile := rotateOut (coreCarrier s) n (resident s n)

theorem rotating_resident_density {s : ℝ} (bg : PacketSource s) (n : ℕ) (i : CubicSite) :
    Complex.normSq (rotatingResident s n i) = pointPopulation s i := by
  have hz : Complex.normSq (coreCarrier s) = 1 :=
    (V2.harmonic_phase_step_laws _ _ (bg.phase 0)).1
  unfold rotatingResident rotateOut
  rw [Complex.normSq_mul, Complex.normSq_conj, map_pow, hz, one_pow, one_mul,
    resident_normSq s n i (bg.reading n i)]

/-- Onsite matter rate measured relative to the source cube. -/
def shiftedRate (s : ℝ) (i : CubicSite) : ℝ := matterRate s i - matterRate s 0

/-- Onsite regulator pin rate supplied by the occupied reference. -/
def pinRate (s : ℝ) (i : CubicSite) : ℝ := 12 * s * (if i = 0 then 1 else 0) / dentRadius s i

theorem shifted_rate_interval {s : ℝ} (bg : PacketSource s) (i : CubicSite) :
    shiftedRate s i ∈ Set.Icc 0 39 := by
  constructor
  · by_cases h : i = 0
    · simp [shiftedRate, h]
    · exact (by linarith [bg.strength.1] : 0 ≤ s / 2).trans (bg.gap i h)
  · unfold shiftedRate
    linarith [(packet_rate_interval bg i).2, (packet_rate_interval bg 0).1]

theorem pin_rate_interval {s : ℝ} (bg : PacketSource s) (i : CubicSite) :
    pinRate s i ∈ Set.Icc 0 1 := by
  have hr : 0 < dentRadius s i := by linarith [(bg.radius i).1]
  by_cases h : i = 0
  · simp only [pinRate, ite_eq_left h, mul_one]
    exact ⟨by positivity [bg.strength.1], (div_le_one hr).2 (by linarith [bg.strength.2,
      (bg.radius i).1])⟩
  · simp [pinRate, h]

theorem physical_clock_lower {s : ℝ} (bg : PacketSource s) : (1 : ℝ) / 3 ≤ (coreCarrier s).re := by
  change (1 : ℝ) / 3 ≤ 1 - (1 / 19 : ℝ) ^ 2 * matterRate s 0 / 2
  nlinarith only [(packet_rate_interval bg 0).2]

private theorem radiusBound {s : ℝ} (bg : PacketSource s) : BoundedField (radialProfile s) := by
  refine ⟨361, by norm_num, fun i => ?_⟩
  rw [radialProfile, Complex.normSq_ofReal]
  nlinarith only [(bg.radius i).1, (bg.radius i).2,
    mul_nonneg (sub_nonneg.mpr (bg.radius i).2)
      (show 0 ≤ dentRadius s i + 19 by linarith [(bg.radius i).1])]

private theorem residentBound {s : ℝ} (bg : PacketSource s) (n : ℕ) : BoundedField
  (rotatingResident s n) :=
  ⟨2, by norm_num, fun i => (rotating_resident_density bg n i).trans_le (bg.population i).2⟩

private theorem rateBound {f : CubicSite → ℝ} (B : ℝ) (_hb : 0 ≤ B)
    (bound : ∀ i, f i ∈ Set.Icc 0 B) : BoundedField (fun i => (f i : ℂ)) := by
  refine ⟨B ^ 2, sq_nonneg _, fun i => ?_⟩
  rw [Complex.normSq_ofReal, ← pow_two]
  exact pow_le_pow_left₀ (bound i).1 (bound i).2 _

/-- The two transverse square-summable perturbation fields. -/
abbrev Packet := L2 × L2

/-- The operator of multiplication by the shifted matter rate. -/
def matterShift {s : ℝ} (bg : PacketSource s) : L2 →ₗ[ℝ] L2 :=
  multiply (fun i => (shiftedRate s i : ℂ))
    (by exact rateBound 39 (by norm_num) (shifted_rate_interval bg))

/-- The regulator pin acting through the prepared occupancy. -/
def sourcePin {s : ℝ} (bg : PacketSource s) : L2 →ₗ[ℝ] L2 :=
  multiply (fun i => (pinRate s i : ℂ))
    (by exact rateBound 1 zero_le_one (pin_rate_interval bg))

/-- The transverse exterior-area variation written as a Hilbert-space operator. -/
def areaOp {s : ℝ} (bg : PacketSource s) (n : ℕ) : Packet →ₗ[ℝ] L2 :=
  (multiply (radialProfile s) (by exact radiusBound bg)).comp (LinearMap.fst _ _ _) -
    (multiply (rotatingResident s n) (by exact residentBound bg n)).comp (LinearMap.snd _ _ _)

@[simp] theorem area_op_apply {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) (i : CubicSite) :
    areaOp bg n u i = Native.area (rotatingResident s n) (radialProfile s) u.1 u.2 i := rfl

@[simp] theorem area_op_profile {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) :
    (areaOp bg n u : Native.Profile) = Native.area (rotatingResident s n) (radialProfile s) u.1
      u.2 :=
  funext (area_op_apply bg n u)

/-- Real stiffness pairing of two packets on a common source layer. -/
def realForm {X : Type*} [AddCommGroup X] [Module ℝ X] (a b : X →ₗ[ℝ] L2) :
    RotatingEnergy.Form X :=
  LinearMap.mk₂ ℝ (fun x y => work (a x) (b y))
    (by intros; simp only [map_add, work_add_left]) (by intros; simp only [map_smul,
      work_smul_left, smul_eq_mul])
    (by intros; simp only [map_add, work_add_right]) (by intros; simp only [map_smul,
      work_smul_right, smul_eq_mul])

@[simp] theorem real_form_apply {X : Type*} [AddCommGroup X] [Module ℝ X] (a b : X →ₗ[ℝ] L2)
    (x y : X) : realForm a b x y = work (a x) (b y) := rfl

/-- Quadratic stiffness of one packet on a fixed source layer. -/
def diagonal (a : ℝ) : RotatingEnergy.Form Packet :=
  a • realForm (LinearMap.fst _ _ _) (LinearMap.fst _ _ _) +
    realForm (LinearMap.snd _ _ _) (LinearMap.snd _ _ _)

/-- Assembled shifted stiffness operator on the two transverse fields. -/
def packetStiffness {s : ℝ} (bg : PacketSource s) (n : ℕ) : RotatingEnergy.Form Packet :=
  (1 / 19 : ℝ) ^ 2 • (realForm ((matterShift bg).comp (LinearMap.fst _ _ _)) (LinearMap.fst _ _ _) +
    realForm ((sourcePin bg).comp (LinearMap.snd _ _ _)) (LinearMap.snd _ _ _) +
    (2 : ℝ) • realForm (stencilOp.comp (LinearMap.snd _ _ _)) (LinearMap.snd _ _ _) +
    (2 / 361 : ℝ) • realForm (stencilOp.comp (areaOp bg n)) (areaOp bg n))

theorem diagonal_self (a : ℝ) (u : Packet) :
    diagonal a u u = a * ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
  simp [diagonal, work_self]

theorem packet_stiffness_diagonal {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) :
    packetStiffness bg n u u =
      (1 / 19 : ℝ) ^ 2 * (work (matterShift bg u.1) u.1 + work (sourcePin bg u.2) u.2+
        springWork u.2 u.2 + springWork (areaOp bg n u) (areaOp bg n u) / 361) := by
  simp only [packetStiffness, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    real_form_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    spring_work_eq_stencil]
  ring

theorem real_multiplier_work (f : CubicSite → ℝ) (hf : BoundedField (fun i => (f i : ℂ)))
    (u : L2) : work (multiply (fun i => (f i : ℂ)) hf u) u = ∑' i, f i * Complex.normSq (u i) := by
  rw [work_sum]
  congr with i
  simp only [multiply_apply, map_mul, Complex.conj_ofReal, mul_assoc]
  have h := Complex.mul_conj (u i)
  rw [mul_comm (conj (u i)), h]
  simp

theorem real_multiplier_work_bounds (f : CubicSite → ℝ) (hf : BoundedField (fun i => (f i : ℂ)))
    (u : L2) (B : ℝ) (bound : ∀ i, f i ∈ Set.Icc 0 B) :
    work (multiply (fun i => (f i : ℂ)) hf u) u ∈ Set.Icc 0 (B * ‖u‖ ^ 2) := by
  rw [real_multiplier_work]
  have nonneg (i : CubicSite) : 0 ≤ f i * Complex.normSq (u i) :=
    mul_nonneg (bound i).1 (Complex.normSq_nonneg _)
  have major := (mass_summable u).mul_left B
  have le (i : CubicSite) : f i * Complex.normSq (u i) ≤ B * Complex.normSq (u i) :=
    mul_le_mul_of_nonneg_right (bound i).2 (Complex.normSq_nonneg _)
  have hs := major.of_nonneg_of_le nonneg le
  exact ⟨tsum_nonneg nonneg, (hs.tsum_le_tsum le major).trans_eq
    (by rw [(mass_summable u).tsum_mul_left, mass_eq])⟩

theorem area_mass_bound {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) :
    ‖areaOp bg n u‖ ^ 2 ≤ 722 * ‖u.1‖ ^ 2 + 4 * ‖u.2‖ ^ 2 := by
  let x := multiply (radialProfile s) (radiusBound bg) u.1
  let y := multiply (rotatingResident s n) (residentBound bg n) u.2
  change ‖x - y‖ ^ 2 ≤ _
  have hx : ‖x‖ ^ 2 ≤ 361 * ‖u.1‖ ^ 2 := by
    obtain ⟨_, _, _⟩ := radiusBound bg
    apply multiply_mass_bound
    intro i
    rw [radialProfile, Complex.normSq_ofReal, ← pow_two]
    simpa only [show (19 : ℝ) ^ 2 = 361 by norm_num] using
      pow_le_pow_left₀ (by linarith [(bg.radius i).1]) (bg.radius i).2 2
  have hy : ‖y‖ ^ 2 ≤ 2 * ‖u.2‖ ^ 2 :=
    multiply_mass_bound _ _ _ _ (fun i => (rotating_resident_density bg n i).trans_le
      (bg.population i).2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith only [hx, hy, h, sq_nonneg (‖x‖ - ‖y‖)]

/-- A uniform centered-step margin holds for every whole-lattice
packet in the exact quiet source, including both transverse rows. -/
theorem packet_stiffness_cfl {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) :
    0 ≤ packetStiffness bg n u u ∧
      packetStiffness bg n u u ≤ 2 * diagonal (coreCarrier s).re u u := by
  have hm : work (matterShift bg u.1) u.1 ∈ Set.Icc 0 (39 * ‖u.1‖ ^ 2) :=
    real_multiplier_work_bounds _ _ _ _ (shifted_rate_interval bg)
  have hp : work (sourcePin bg u.2) u.2 ∈ Set.Icc 0 (1 * ‖u.2‖ ^ 2) :=
    real_multiplier_work_bounds _ _ _ _ (pin_rate_interval bg)
  have hA := (spring_upper (areaOp bg n u)).trans
    (mul_le_mul_of_nonneg_left (area_mass_bound bg n u) (by norm_num))
  constructor
  · rw [packet_stiffness_diagonal]
    positivity [hm.1, hp.1, spring_nonnegative u.2, spring_nonnegative (areaOp bg n u)]
  · rw [packet_stiffness_diagonal, diagonal_self]
    nlinarith only [hm.2, hp.2, spring_upper u.2, hA,
      mul_le_mul_of_nonneg_right (physical_clock_lower bg) (sq_nonneg ‖u.1‖), sq_nonneg ‖u.1‖,
      sq_nonneg ‖u.2‖]

theorem source_pin_work {s : ℝ} (bg : PacketSource s) (v : L2) :
    work (sourcePin bg v) v = (12 * s / dentRadius s 0) * Complex.normSq (v 0) := by
  unfold sourcePin
  rw [real_multiplier_work]
  have site (i : CubicSite) : pinRate s i * Complex.normSq (v i) =
      if i = 0 then (12 * s / dentRadius s 0) * Complex.normSq (v 0) else 0 := by
    by_cases h : i = 0 <;> simp [pinRate, h]
  simp_rw [site]
  simp

theorem source_pin_lower {s : ℝ} (bg : PacketSource s) (v : L2) :
    (s / 2) * Complex.normSq (v 0) ≤ work (sourcePin bg v) v := by
  rw [source_pin_work]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  apply (le_div_iff₀ (by linarith [(bg.radius 0).1])).2
  nlinarith only [mul_le_mul_of_nonneg_left (bg.radius 0).2 bg.strength.1.le, bg.strength.1.le]

theorem matter_shift_controls_exterior {s : ℝ} (bg : PacketSource s) (u : L2) :
    (s / 2) * (‖u‖ ^ 2 - Complex.normSq (u 0)) ≤ work (matterShift bg u) u := by
  let w (i : CubicSite) := if i = 0 then 0 else Complex.normSq (u i)
  let q (i : CubicSite) := shiftedRate s i * Complex.normSq (u i)
  have h₀ (i) : 0 ≤ w i := by
    unfold w
    split
    · exact le_rfl
    · exact Complex.normSq_nonneg _
  have hw : Summable w := (mass_summable u).of_nonneg_of_le h₀ (fun i => by
    unfold w
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl)
  have hq : Summable q := by
    apply ((mass_summable u).mul_left 39).of_nonneg_of_le
    · intro i
      exact mul_nonneg (shifted_rate_interval bg i).1 (Complex.normSq_nonneg _)
    · intro i
      exact mul_le_mul_of_nonneg_right (shifted_rate_interval bg i).2 (Complex.normSq_nonneg _)
  have partition : ∑' i, w i = ‖u‖ ^ 2 - Complex.normSq (u 0) := by
    let core (i : CubicSite) := if i = 0 then Complex.normSq (u 0) else 0
    have hc : Summable core := summable_of_ne_finset_zero (s := {0})
      (by intro i hi; simp [core, Finset.notMem_singleton.mp hi])
    have splitMass (i : CubicSite) : Complex.normSq (u i) = w i + core i := by
      by_cases hi : i = 0 <;> simp [w, core, hi]
    have hcSum : ∑' i, core i = Complex.normSq (u 0) := by simp [core]
    have total : (∑' i, Complex.normSq (u i)) = (∑' i, w i) + (∑' i, core i) :=
      (tsum_congr splitMass).trans (hw.tsum_add hc)
    rw [mass_eq, hcSum] at total
    linarith
  have bound (i : CubicSite) : (s / 2) * w i ≤ q i := by
    by_cases hi : i = 0
    · simp [w, q, shiftedRate, hi]
    · simp only [w, ite_eq_right hi, q, shiftedRate]
      exact mul_le_mul_of_nonneg_right (bg.gap i hi) (Complex.normSq_nonneg (u i))
  unfold matterShift
  rw [real_multiplier_work, ← partition, ← hw.tsum_mul_left]
  exact (hw.mul_left (s / 2)).tsum_le_tsum bound hq

theorem packet_stiffness_symm {s : ℝ} (bg : PacketSource s) (n : ℕ) (u v : Packet) :
    packetStiffness bg n u v = packetStiffness bg n v u := by
  have realSymm (f : CubicSite → ℝ) (hf : BoundedField (fun i => (f i : ℂ))) (x y : L2) :
      work (multiply (fun i => (f i : ℂ)) hf x) y = work (multiply (fun i => (f i : ℂ)) hf y) x
        := by
    have h := multiply_work (fun i => (f i : ℂ)) hf
      (by simpa only [Complex.conj_ofReal] using hf) x y
    simpa only [Complex.conj_ofReal, work_comm (multiply (fun i => (f i : ℂ)) hf y) x] using h
  have springSymm (x y : L2) : work (stencilOp x) y = work (stencilOp y) x := by
    have h : springWork x y = springWork y x := by simp [springWork, work_comm]
    rw [spring_work_eq_stencil, spring_work_eq_stencil] at h
    linarith only [h]
  simp only [packetStiffness, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    real_form_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  rw [show work (matterShift bg u.1) v.1 = work (matterShift bg v.1) u.1 from realSymm _ _ _ _,
    show work (sourcePin bg u.2) v.2 = work (sourcePin bg v.2) u.2 from realSymm _ _ _ _,
    springSymm u.2 v.2, springSymm (areaOp bg n u) (areaOp bg n v)]

theorem packet_spatial_budgets {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) :
    work (matterShift bg u.1) u.1 ≤ 361 * packetStiffness bg n u u ∧
    (s / 2) * Complex.normSq (u.2 0) ≤ 361 * packetStiffness bg n u u ∧
    springWork u.2 u.2 ≤ 361 * packetStiffness bg n u u ∧
    springWork (areaOp bg n u) (areaOp bg n u) ≤ 361 ^ 2 * packetStiffness bg n u u := by
  have hm : 0 ≤ work (matterShift bg u.1) u.1 :=
    (real_multiplier_work_bounds _ (rateBound 39 (by norm_num) (shifted_rate_interval bg))
      u.1 39 (shifted_rate_interval bg)).1
  have hp : 0 ≤ work (sourcePin bg u.2) u.2 :=
    (real_multiplier_work_bounds _ (rateBound 1 zero_le_one (pin_rate_interval bg))
      u.2 1 (pin_rate_interval bg)).1
  rw [packet_stiffness_diagonal]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith only [hm, hp, source_pin_lower bg u.2, spring_nonnegative u.2,
      spring_nonnegative (areaOp bg n u)]

/-- The nearest site to the origin along the positive first axis. -/
def firstFace : CubicSite := infiniteGeometry.neighbor 0 (0 : C19Neighbor)

private theorem first_face_ne_zero : firstFace ≠ 0 := by
  intro h
  have he := congrFun h (0 : Fin 3)
  change (0 : ℤ) + 1 = 0 at he
  omega

theorem core_face_control (v : L2) :
    2 * Complex.normSq (v firstFace - v 0) ≤ springWork v v := by
  rw [spring_diagonal]
  have h := mul_le_mul_of_nonneg_left (mass_at_site (delta 0 v) 0) (by norm_num : (0 : ℝ) ≤ 2)
  change 2 * Complex.normSq (v firstFace - v 0) ≤ 2 * ‖delta 0 v‖ ^ 2 at h
  exact h.trans (Finset.single_le_sum (f := fun d : C19Neighbor => c19Weight d * ‖delta d v‖ ^ 2)
    (fun d _ => mul_nonneg (by exact (LeanDirac.c19_weight_positive _).le) (sq_nonneg _))
      (Finset.mem_univ 0))

private theorem four_normSq (a b c d : ℂ) :
    Complex.normSq (a + b + c + d) ≤ 4 * (Complex.normSq a + Complex.normSq b + Complex.normSq c
      + Complex.normSq d) := by
  simp only [Complex.normSq_eq_norm_sq]
  have triangle : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith only [norm_add_le a b, norm_add_le (a + b) c, norm_add_le (a + b + c) d]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) triangle 2,
    sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- The core has zero shifted onsite coefficient, but its adjacent
reciprocal area bond and the regulator pin close the matter norm
estimate without a Dirichlet wall or a fitted mass. -/
theorem packet_matter_mass_control {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) :
    s * ‖u.1‖ ^ 2 ≤ 20 * (361 * packetStiffness bg n u u) := by
  let E := 361 * packetStiffness bg n u u
  let p := rotatingResident s n
  let r := radialProfile s
  let A := areaOp bg n u
  obtain ⟨hm, hpin, hv, ha⟩ := packet_spatial_budgets bg n u
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (by norm_num) (packet_stiffness_cfl bg n u).1
  have strength := bg.strength.1.le
  have se : s * Complex.normSq (u.1 firstFace) ≤ 2 * E := by
    have hext := (matter_shift_controls_exterior bg u.1).trans hm
    have remaining : Complex.normSq (u.1 firstFace) ≤ ‖u.1‖ ^ 2 - Complex.normSq (u.1 0) := by
      have h := (mass_summable u.1).sum_le_tsum ({0, firstFace} : Finset CubicSite)
        (fun i _ => Complex.normSq_nonneg (u.1 i))
      rw [Finset.sum_insert (by simp [first_face_ne_zero, ne_comm]), Finset.sum_singleton,
        mass_eq] at h
      linarith only [h]
    change _ ≤ E at hext
    nlinarith only [mul_le_mul_of_nonneg_left remaining strength, hext]
  have vh : s * Complex.normSq (u.2 firstFace) ≤ 5 * E := by
    have triangle := pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [sub_add_cancel] using
        norm_add_le (u.2 firstFace - u.2 0) (u.2 0)) 2
    have vd := (core_face_control u.2).trans hv
    have pair : Complex.normSq (u.2 firstFace) ≤
        2 * Complex.normSq (u.2 firstFace - u.2 0) + 2 * Complex.normSq (u.2 0) := by
      simp only [Complex.normSq_eq_norm_sq]
      nlinarith only [triangle, sq_nonneg (‖u.2 firstFace - u.2 0‖ - ‖u.2 0‖)]
    change 2 * Complex.normSq (u.2 firstFace - u.2 0) ≤ E at vd
    change (s / 2) * Complex.normSq (u.2 0) ≤ E at hpin
    have vd' := mul_le_mul_of_nonneg_right bg.strength.2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Complex.normSq_nonneg (u.2 firstFace - u.2 0)))
    nlinarith only [mul_le_mul_of_nonneg_left pair strength, vd, vd', hpin]
  have pnorm (i) : Complex.normSq (p i) ≤ 2 :=
    (rotating_resident_density bg n i).trans_le (bg.population i).2
  have rnorm (i) : Complex.normSq (r i) ≤ 361 := by
    change Complex.normSq (dentRadius s i : ℂ) ≤ 361
    rw [Complex.normSq_ofReal, ← pow_two]
    simpa only [show (19 : ℝ) ^ 2 = 361 by norm_num] using
      pow_le_pow_left₀ (by linarith [(bg.radius i).1]) (bg.radius i).2 2
  have rzero : 324 ≤ Complex.normSq (r 0) := by
    change 324 ≤ Complex.normSq (dentRadius s 0 : ℂ)
    rw [Complex.normSq_ofReal, ← pow_two]
    simpa only [show (18 : ℝ) ^ 2 = 324 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) (bg.radius 0).1 2
  have recovery : r 0 * u.1 0 = (A 0 - A firstFace) + r firstFace * u.1 firstFace+
      p 0 * u.2 0 - (p firstFace * u.2 firstFace) := by
    simp only [A, area_op_apply, Native.area, r, p]
    ring
  have areaDifference : s * Complex.normSq (A 0 - A firstFace) ≤ (361 / 2) * E := by
    rw [show A 0 - A firstFace = -(A firstFace - A 0) by ring, Complex.normSq_neg]
    have face := (core_face_control A).trans ha
    have smaller := mul_le_mul_of_nonneg_right bg.strength.2 (Complex.normSq_nonneg (A firstFace
      - A 0))
    dsimp [E] at *
    nlinarith only [face, smaller]
  have recoverBound := four_normSq (A 0 - A firstFace) (r firstFace * u.1 firstFace)
    (p 0 * u.2 0) (-(p firstFace * u.2 firstFace))
  rw [← sub_eq_add_neg, ← recovery, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_mul] at recoverBound
  have first := (mul_le_mul_of_nonneg_right (rnorm firstFace)
    (mul_nonneg strength (Complex.normSq_nonneg (u.1 firstFace)))).trans
      (mul_le_mul_of_nonneg_left se (by norm_num))
  have core := (mul_le_mul_of_nonneg_right (pnorm 0)
    (mul_nonneg strength (Complex.normSq_nonneg (u.2 0))))
  have last := (mul_le_mul_of_nonneg_right (pnorm firstFace)
    (mul_nonneg strength (Complex.normSq_nonneg (u.2 firstFace)))).trans
      (mul_le_mul_of_nonneg_left vh (by norm_num))
  have lower := mul_le_mul_of_nonneg_right rzero
    (mul_nonneg strength (Complex.normSq_nonneg (u.1 0)))
  have origin : s * Complex.normSq (u.1 0) ≤ 18 * E := by
    change (s / 2) * Complex.normSq (u.2 0) ≤ E at hpin
    nlinarith only [mul_le_mul_of_nonneg_left recoverBound strength, first, core, last, lower,
      hpin, hE, areaDifference]
  have rest := (matter_shift_controls_exterior bg u.1).trans hm
  change _ ≤ E at rest
  nlinarith only [rest, origin]

/-- The centered full-lattice stiffness stays relatively close
between adjacent layers of this same live point-source history. -/
theorem packet_stiffness_variation :
    ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε,
      ∀ (bg : PacketSource s) (n : ℕ) (u : Packet),
        |packetStiffness bg (n + 1) u u - packetStiffness bg n u u| ≤
          K * s ^ 3 * packetStiffness bg n u u := by
  obtain ⟨ε, hε, K, hK, drift⟩ := quiet_area_form_relative_drift
  refine ⟨ε, hε, K, hK, fun s hs bg n u => ?_⟩
  let B := springWork u.2 u.2
  let E := 361 ^ 2 * packetStiffness bg n u u
  let A := areaOp bg n u
  let A' := areaOp bg (n + 1) u
  obtain ⟨_, hp, hB, hA⟩ := packet_spatial_budgets bg n u
  have pos := (packet_stiffness_cfl bg n u).1
  have bpos : 0 ≤ B := spring_nonnegative _
  have Bbound : B ≤ E := by dsimp [B, E]; nlinarith only [hB, pos]
  have coreBound : s * Complex.normSq (u.2 0) ≤ E := by
    dsimp [E]
    nlinarith only [hp, pos]
  have springBound := face_budget_from_native_spring u.2 B (directed_form_le_spring u.2)
  have localBound (sites : Finset CubicSite) :
      |directedBondForm A' sites - directedBondForm A sites| ≤ K * s ^ 3 * E := by
    have areaBound := (directed_form_le_spring A sites).trans hA
    have bound := drift s hs n u.1 u.2 B E sites bpos Bbound springBound coreBound areaBound
    exact bound
  have hlim := continuous_abs.continuousAt.tendsto.comp
    ((directed_form_limit A').sub (directed_form_limit A))
  have global : |springWork A' A'-springWork A A| ≤ K * s ^ 3 * E :=
    le_of_tendsto hlim (Eventually.of_forall localBound)
  conv_lhs => rw [packet_stiffness_diagonal, packet_stiffness_diagonal]
  change |(1 / 19 : ℝ) ^ 2 * (work (matterShift bg u.1) u.1 + work (sourcePin bg u.2) u.2+
    springWork u.2 u.2 + springWork A' A'/361) -
    (1 / 19 : ℝ) ^ 2 * (work (matterShift bg u.1) u.1 + work (sourcePin bg u.2) u.2+
      springWork u.2 u.2 + springWork A A / 361)| ≤ _
  rw [show (1 / 19 : ℝ) ^ 2 * (work (matterShift bg u.1) u.1 + work (sourcePin bg u.2) u.2+
      springWork u.2 u.2 + springWork A' A'/361) -
      (1 / 19 : ℝ) ^ 2 * (work (matterShift bg u.1) u.1 + work (sourcePin bg u.2) u.2+
        springWork u.2 u.2 + springWork A A / 361) =
      ((1 : ℝ) / 361 ^ 2) * (springWork A' A'-springWork A A) by ring,
    abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 361 ^ 2)]
  exact (mul_le_mul_of_nonneg_left global (by norm_num)).trans_eq (by dsimp [E]; ring)

private theorem conjResidentBound {s : ℝ} (bg : PacketSource s) (n : ℕ) :
    BoundedField (fun i => conj (rotatingResident s n i)) := by
  obtain ⟨B, hB, h⟩ := residentBound bg n
  exact ⟨B, hB, fun i => (Complex.normSq_conj _).trans_le (h i)⟩

/-- Action of the packet stiffness in the native centered evolution. -/
def packetResponse {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) : Packet :=
  let W := stencilOp (areaOp bg n u)
  (matterShift bg u.1 + (2 / 361 : ℝ) • multiply (radialProfile s) (by exact radiusBound bg) W,
    sourcePin bg u.2 + (2 : ℝ) • stencilOp u.2 -
      (2 / 361 : ℝ) • multiply (fun i => conj (rotatingResident s n i))
        (by exact conjResidentBound bg n) W)

theorem packet_stiffness_work {s : ℝ} (bg : PacketSource s) (n : ℕ) (u v : Packet) :
    packetStiffness bg n u v = (1 / 19 : ℝ) ^ 2*
      (work (packetResponse bg n u).1 v.1 + work (packetResponse bg n u).2 v.2) := by
  let W := stencilOp (areaOp bg n u)
  have matterAdjoint : work (multiply (radialProfile s) (radiusBound bg) W) v.1 =
      work W (multiply (radialProfile s) (radiusBound bg) v.1) := by
    have he : (fun i => conj (radialProfile s i)) = radialProfile s := by
      funext i
      simp [radialProfile]
    have h := multiply_work (radialProfile s) (radiusBound bg)
      (by rw [he]; exact radiusBound bg) W v.1
    simpa only [he] using h
  have chiAdjoint :
      work (multiply (fun i => conj (rotatingResident s n i)) (conjResidentBound bg n) W) v.2 =
        work W (multiply (rotatingResident s n) (residentBound bg n) v.2) := by
    simpa only [Complex.conj_conj] using multiply_work (fun i => conj (rotatingResident s n i))
      (conjResidentBound bg n) (by simpa only [Complex.conj_conj] using residentBound bg n) W v.2
  simp only [packetStiffness, packetResponse, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul, real_form_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    work_add_left, work_sub_left, work_smul_left]
  change _ = (1 / 19 : ℝ) ^ 2*
    (work (matterShift bg u.1) v.1 + (2 / 361 : ℝ) * work (multiply (radialProfile s)
      (radiusBound bg) W) v.1+
      (work (sourcePin bg u.2) v.2 + 2 * work (stencilOp u.2) v.2-
        (2 / 361 : ℝ) * work (multiply (fun i => conj (rotatingResident s n i))
          (conjResidentBound bg n) W) v.2))
  rw [matterAdjoint, chiAdjoint]
  change (1 / 19 : ℝ) ^ 2*
    (work (matterShift bg u.1) v.1 + work (sourcePin bg u.2) v.2 + 2 * work (stencilOp u.2) v.2+
      (2 / 361 : ℝ) * work W (areaOp bg n v)) = _
  simp only [areaOp, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, work_sub_right]
  ring

/-- The Hilbert-space force is the native pair at every site, with
the exact core rotation subtracting its onsite matter rate. -/
theorem packet_response_sites {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : Packet) (i : CubicSite) :
    (packetResponse bg n u).1 i =
      Native.matter (rotatingResident s n) (radialProfile s) u.1 u.2 i - (matterRate s 0 : ℂ) *
        u.1 i ∧
    (packetResponse bg n u).2 i =
      Native.restoring (rotatingResident s n) (radialProfile s) u.1 u.2 i := by
  have radiusNorm : Complex.normSq (radialProfile s i) = dentRadius s i ^ 2 := by
    simp [radialProfile, Complex.normSq_ofReal, pow_two]
  have realRadius : conj (radialProfile s i) = radialProfile s i := by simp [radialProfile]
  have onsite : pointPopulation s i + 3 * (dentRadius s i ^ 2 - 361) ^ 5 / 19 ^ 8 = pinRate s i
    := by
    unfold pointPopulation w pinRate
    norm_num
  constructor
  · simp only [packetResponse, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul, multiply_apply, stencil_op_native, Native.matter,
        rotating_resident_density bg,
      radiusNorm, realRadius, matterShift, area_op_profile]
    unfold shiftedRate matterRate
    push_cast
    norm_num
    ring
  · simp only [packetResponse, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply,
      Pi.smul_apply, Complex.real_smul, multiply_apply, stencil_op_native, Native.restoring,
      rotating_resident_density bg, radiusNorm, onsite, sourcePin, area_op_profile]
    norm_num
    ring

/-- A matter overlap tests the scalar defect and the reciprocal χ
force of the same trial. This identity avoids using the full matter
error norm as a bound on the phase error. -/
theorem native_projection_defect {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (u : Packet) (trial : L2) (rate : ℝ) :
    work (packetResponse bg n u).1 trial - rate * work u.1 trial =
      work ((packetResponse bg n (trial, 0)).1 - rate • trial) u.1+
        work (packetResponse bg n (trial, 0)).2 u.2 := by
  have h := packet_stiffness_symm bg n u (trial, 0)
  rw [packet_stiffness_work, packet_stiffness_work] at h
  have zero : work (packetResponse bg n u).2 (0 : L2) = 0 := by simp [work]
  change (1 / 19 : ℝ) ^ 2 * (work (packetResponse bg n u).1 trial + work (packetResponse bg n
    u).2 0) =
    (1 / 19 : ℝ) ^ 2 * (work (packetResponse bg n (trial, 0)).1 u.1+
      work (packetResponse bg n (trial, 0)).2 u.2) at h
  rw [zero, add_zero] at h
  have proj : work (packetResponse bg n u).1 trial =
      work (packetResponse bg n (trial, 0)).1 u.1+
        work (packetResponse bg n (trial, 0)).2 u.2 := by nlinarith only [h]
  rw [proj, work_sub_left, work_smul_left, work_comm u.1 trial]
  ring

end
end Rydberg.Quiet
