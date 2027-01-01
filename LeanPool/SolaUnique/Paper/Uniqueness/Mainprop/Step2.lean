/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Mainprop.Step1
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Intro.Ssol.ExtendPairing
import LeanPool.SolaUnique.Paper.Prelim.Poincare
import LeanPool.SolaUnique.Paper.Pure.LemJh
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.DualLoads
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Neumann
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Mainprop: Step2 -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace PLaplace.Paper.mainprop

variable {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
  (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
  (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "W" => SobolevSpace Ω p
local notation "V(" P ")" => (Problem.testSubmodule P Ω p)

/-- The signed measure (J_h\lambda\,dx) on the carrier of the fixed problem. -/
noncomputable abbrev SmoothedMeasure (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω))
    (h : ℝ) (hh : 0 < h) : SignedMeasure ↥(P.carrier Ω) :=
  (volume.comap (Subtype.val : ↥(P.carrier Ω) → X)).withDensityᵥ
    (fun x => (smoothMeasureDiscretization Ω hΩb h hh).val P μ (x : X))

/-- The prescribed trace or zero mean of an energy solution. -/
def EnergyNormalized (P : Problem) (g : PrescribedTrace P Ω hΩb hΩL p) (U : W) : Prop :=
  match P, g with
  | .dirichlet, g => Submodule.Quotient.mk U = g
  | .neumann, _ => ∫ x, U.value x ∂mΩ = 0

/-- An energy difference with homogeneous boundary condition or zero mean. -/
def HomogeneousBoundary (P : Problem) (w : W) : Prop :=
  match P with
  | .dirichlet => w ∈ zeroTraceSubspace Ω p
  | .neumann => ∫ x, w.value x ∂mΩ = 0

private theorem difference_normalized (P : Problem) (g : PrescribedTrace P Ω hΩb hΩL p)
    {U₁ U₂ : W} (h₁ : EnergyNormalized Ω hΩb hΩL p P g U₁)
    (h₂ : EnergyNormalized Ω hΩb hΩL p P g U₂) :
    HomogeneousBoundary Ω p P (U₁ - U₂) := by
  cases P
  · have h₁' : (zeroTraceSubspace Ω p).mkQ U₁ = g := h₁
    have h₂' : (zeroTraceSubspace Ω p).mkQ U₂ = g := h₂
    exact (Submodule.Quotient.mk_eq_zero _).1 (by
      change (zeroTraceSubspace Ω p).mkQ (U₁ - U₂) = 0
      rw [map_sub, h₁', h₂', sub_self])
  · let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hp₁ : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 Fact.out
    have hi (U : W) : Integrable U.value mΩ := (Lp.memLp U.value).integrable hp₁
    change (∫ x, ((U₁ - U₂ : W).value) x ∂mΩ) = 0
    rw [show (U₁ - U₂ : W).value = U₁.value - U₂.value from rfl,
      integral_congr_ae (Lp.coeFn_sub U₁.value U₂.value)]
    simp only [Pi.sub_apply]
    rw [integral_sub (hi U₁) (hi U₂)]
    simp only [show ∫ x, U₁.value x ∂mΩ = 0 from h₁,
      show ∫ x, U₂.value x ∂mΩ = 0 from h₂, sub_zero]

omit [Fact (1 ≤ p)] in
private theorem grad_difference (w₁ w₂ : W) :
    (fun x => WithLp.ofLp ((w₁ - w₂ : W).grad x)) =ᵐ[mΩ]
      fun x => WithLp.ofLp (w₁.grad x) - WithLp.ofLp (w₂.grad x) := by
  have he : (w₁ - w₂ : W).grad = w₁.grad - w₂.grad := rfl
  rw [he]
  filter_upwards [Lp.coeFn_sub w₁.grad w₂.grad] with x hx
  simpa only [Pi.sub_apply, WithLp.ofLp_sub] using congrArg (WithLp.ofLp (p := 2)) hx

private theorem energy_of_pairing (P : Problem) {μ : SignedMeasure ↥(P.carrier Ω)}
    {F : V(P) →L[ℝ] ℝ} (hF : IsEnergyPairing P Ω hΩb hΩL p μ F) :
    IsEnergyMeasure P Ω hΩb p μ := by
  let : NormedAddCommGroup (V(P)) := inferInstance
  let : NormedSpace ℝ (V(P)) := inferInstance
  refine ⟨‖F‖, fun ψ hψ => ?_⟩
  obtain ⟨w, hw, hi, he⟩ := hF ψ hψ
  refine ⟨w, hw, hi, ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(V(P)) ℝ
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance F w

private theorem mass_pairing (P : Problem) (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {μ : SignedMeasure ↥(P.carrier Ω)}
    {F₁ F₂ : V(P) →L[ℝ] ℝ}
    (h₁ : IsEnergyPairing P Ω hΩb hΩL p μ F₁) (h₂ : IsEnergyPairing P Ω hΩb hΩL p μ F₂) :
    F₁ = F₂ := by
  obtain ⟨_, _, huniq⟩ := ssol.extend_pairing P Ω hΩb hΩc hΩL p hp hpn μ
    (energy_of_pairing Ω hΩb hΩL p P h₁)
  exact (huniq F₁ h₁).trans (huniq F₂ h₂).symm

private theorem bounded_dot [IsFiniteMeasure mΩ] (hp : 1 < p)
    {B : X → X} (hm : AEStronglyMeasurable B mΩ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂mΩ, len (B x) ≤ M) (w : W) :
    Integrable (fun x => dot (B x) (WithLp.ofLp (w.grad x))) mΩ ∧
    ‖∫ x, dot (B x) (WithLp.ofLp (w.grad x)) ∂mΩ‖ ≤
      M * volume.real (Ω : Set X) ^ (1 / (p / (p - 1))) * ‖w.grad‖ := by
  let r := p / (p - 1)
  have hc : r.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  let : (ENNReal.ofReal r).HolderTriple (ENNReal.ofReal p) 1 := hc.ennrealOfReal
  have hw : MemLp (fun x => ‖w.grad x‖) (ENNReal.ofReal p) mΩ := (Lp.memLp w.grad).norm
  have hdom := (memLp_const (μ := mΩ) (p := ENNReal.ofReal r) M).integrable_mul hw
  have hz : ∀ᵐ x ∂mΩ, ‖dot (B x) (WithLp.ofLp (w.grad x))‖ ≤ M * ‖w.grad x‖ := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, norm_ofLp_eq_len]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hx (len_nonneg _))
  have hi := hdom.mono'
    (continuous_dot.comp_aestronglyMeasurable (hm.prodMk
      ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable w.grad)))) hz
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (ae_of_all mΩ fun _ => hM) (ae_of_all mΩ fun x => norm_nonneg (w.grad x))
    (memLp_const (μ := mΩ) M) hw
  have hr : 0 < r := div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)
  have hh : (∫ _ : X, M ^ r ∂mΩ) ^ (1 / r) =
      M * volume.real (Ω : Set X) ^ (1 / r) := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
      Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hM _),
      ← Real.rpow_mul hM, mul_one_div_cancel hr.ne', Real.rpow_one, mul_comm]
    rfl
  have hg : (∫ x, ‖w.grad x‖ ^ p ∂mΩ) ^ (1 / p) = ‖w.grad‖ := by
    rw [integral_Lp_norm_rpow, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (zero_lt_one.trans hp).ne', Real.rpow_one]
  rw [hh, hg] at hH
  exact ⟨hi, (norm_integral_le_of_norm_le hdom hz).trans hH⟩

private theorem shifted_dot [IsFiniteMeasure mΩ] (hp : 1 < p)
    (Pf : X → X → X) (hPf : IsCaratheodory Ω Pf) {C_P : ℝ} (hC : 0 ≤ C_P)
    (hbd : ∀ᵐ x ∂mΩ, ∀ z, len (Pf x z) ≤ C_P)
    {G₁ G₂ : X → X} (hG₁ : AEStronglyMeasurable G₁ mΩ) (hG₂ : AEStronglyMeasurable G₂ mΩ)
    (w : W) :
    let f := fun x => dot (Pf x (G₁ x) - Pf x (G₂ x)) (WithLp.ofLp (w.grad x))
    Integrable f mΩ ∧ ‖∫ x, f x ∂mΩ‖ ≤
      2 * C_P * volume.real (Ω : Set X) ^ (1 / (p / (p - 1))) * ‖w.grad‖ := by
  refine bounded_dot Ω p hp
    ((aestronglyMeasurable_caratheodory_comp hPf hG₁).sub
      (aestronglyMeasurable_caratheodory_comp hPf hG₂)) (mul_nonneg (by norm_num) hC) ?_ w
  filter_upwards [hbd] with x hx
  refine (len_sub_le _ 0 _).trans ?_
  simp only [sub_zero, zero_sub, len_neg]
  linarith [hx (G₁ x), hx (G₂ x)]

private theorem integral_shift_difference [IsFiniteMeasure mΩ] (P : Problem) (hp : 1 < p)
    (Pf : X → X → X) (hPf : IsCaratheodory Ω Pf) {C_P : ℝ} (hC : 0 ≤ C_P)
    (hbd : ∀ᵐ x ∂mΩ, ∀ z, len (Pf x z) ≤ C_P)
    {G₁ G₂ : X → X} (hG₁ : AEStronglyMeasurable G₁ mΩ) (hG₂ : AEStronglyMeasurable G₂ mΩ)
    {L₁ L₂ : V(P) →L[ℝ] ℝ}
    (hL₁ : IsShiftLoad Ω p P Pf G₁ L₁) (hL₂ : IsShiftLoad Ω p P Pf G₂ L₂) (φ : V(P)) :
    (L₁ - L₂) φ = -∫ x, dot (Pf x (G₁ x) - Pf x (G₂ x))
      (WithLp.ofLp ((φ : W).grad x)) ∂mΩ := by
  have hi (G : X → X) (hG : AEStronglyMeasurable G mΩ) :=
    (bounded_dot Ω p hp (aestronglyMeasurable_caratheodory_comp hPf hG) hC
      (hbd.mono fun x hx => hx (G x)) (φ : W)).1
  rw [sub_apply, hL₁ φ, hL₂ φ, neg_sub_neg]
  simp only [dot_sub_left]
  rw [integral_sub (hi G₁ hG₁) (hi G₂ hG₂)]
  ring

include hΩb hΩL in
private theorem grad_poincare (hΩc : IsConnected (Ω : Set X)) (hp : 2 < p) (hpn : p < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Problem) (w : W), HomogeneousBoundary Ω p P w →
      ‖w‖ ≤ (C + 1) * ‖w.grad‖ := by
  obtain ⟨C, hC, hP⟩ := eq_poincare Ω hΩb hΩc hΩL p
  refine ⟨C, hC, fun P w hw => ?_⟩
  have he : eLpNorm (⇑w.value) (ENNReal.ofReal p) mΩ ≤
      ENNReal.ofReal C * eLpNorm (⇑w.grad) (ENNReal.ofReal p) mΩ := by
    cases P
    · exact (hP p hp hpn le_rfl).1 w hw
    · exact (hP p hp hpn le_rfl).2 w hw
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top
      w.grad)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC), ← Lp.norm_def, ←
      Lp.norm_def] at hto
  exact (sobolev_norm_le_add w).trans (by rw [add_mul, one_mul]; exact add_le_add hto le_rfl)

private theorem comparison_at_scale (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b Pf : X → X → X) (ν₁ Λ₁ C_P : ℝ)
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC_P : 0 ≤ C_P)
    (hPfbd : ∀ᵐ x ∂mΩ, ∀ z : X, len (Pf x z) ≤ C_P)
    {G₁ G₂ : X → X} (hG₁ : AEStronglyMeasurable G₁ mΩ) (hG₂ : AEStronglyMeasurable G₂ mΩ)
    {L₁ L₂ : V(P) →L[ℝ] ℝ} (hL₁ : IsShiftLoad Ω p P Pf G₁ L₁) (hL₂ : IsShiftLoad Ω p P Pf G₂ L₂)
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) {U₁ U₂ : W}
    (h₁ : SatisfiesEnergyEquation P Ω hΩb hΩL p b μ (ℒ + L₁) U₁ ∧
      EnergyNormalized Ω hΩb hΩL p P g U₁)
    (h₂ : SatisfiesEnergyEquation P Ω hΩb hΩL p b μ (ℒ + L₂) U₂ ∧
      EnergyNormalized Ω hΩb hΩL p P g U₂) :
    let w := U₁ - U₂
    let K := 2 * C_P * volume.real (Ω : Set X) ^ (1 / conjExponent n p hp hpn)
    let defect := fun x => dot (b x (WithLp.ofLp (U₁.grad x)) - b x (WithLp.ofLp (U₂.grad x)))
      (WithLp.ofLp (w.grad x))
    ∃ φ : V(P), (φ : W) = w ∧ HomogeneousBoundary Ω p P w ∧ Integrable defect mΩ ∧
      ν₁ * ‖w.grad‖ ^ p ≤ (∫ x, defect x ∂mΩ) ∧
      (∫ x, defect x ∂mΩ) = (L₁ - L₂) φ ∧ (L₁ - L₂) φ ≤ K * ‖w.grad‖ := by
  intro w K defect
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hw := difference_normalized Ω hΩb hΩL p P g h₁.2 h₂.2
  have hmem : w ∈ V(P) := by
    cases P
    · exact hw
    · exact Submodule.mem_top
  let φ : V(P) := ⟨w, hmem⟩
  obtain ⟨F₁, hF₁, hEq₁⟩ := h₁.1
  obtain ⟨F₂, hF₂, hEq₂⟩ := h₂.1
  have hF := mass_pairing Ω hΩb hΩL p P hΩc hp hpn hF₁ hF₂
  have hdef (x : X) : defect x =
      dot (b x (WithLp.ofLp (U₁.grad x))) (WithLp.ofLp (w.grad x)) -
      dot (b x (WithLp.ofLp (U₂.grad x))) (WithLp.ofLp (w.grad x)) := dot_sub_left _ _ _
  have hi : Integrable defect mΩ :=
    ((hEq₁ φ).1.sub (hEq₂ φ).1).congr (ae_of_all _ fun x => (hdef x).symm)
  refine ⟨φ, rfl, hw, hi, ?_, ?_, ?_⟩
  · have hmono : ∀ᵐ x ∂mΩ, ν₁ * ‖w.grad x‖ ^ p ≤ defect x := by
      filter_upwards [hb.2.2.2.2, grad_difference Ω p U₁ U₂] with x hx hDx
      change WithLp.ofLp (w.grad x) = _ at hDx
      change ν₁ * ‖w.grad x‖ ^ p ≤ dot _ (WithLp.ofLp (w.grad x))
      rw [norm_ofLp_eq_len, hDx]
      exact (hx 0 _ _).2
    have h := integral_mono_ae
      ((integrable_norm_rpow w.grad).const_mul ν₁) hi hmono
    rwa [integral_const_mul, integral_Lp_norm_rpow] at h
  · rw [integral_congr_ae (ae_of_all _ hdef),
      integral_sub (hEq₁ φ).1 (hEq₂ φ).1, (hEq₁ φ).2, (hEq₂ φ).2, hF]
    simp only [add_apply, sub_apply]
    ring
  · have hp₁ : 1 < p := one_lt_two.trans hp
    have hC : 0 ≤ C_P := hC_P
    rw [integral_shift_difference Ω p P hp₁ Pf hPf hC hPfbd hG₁ hG₂ hL₁ hL₂]
    exact (neg_le_abs _).trans (by
      rw [← Real.norm_eq_abs]
      exact (shifted_dot Ω p hp₁ Pf hPf hC hPfbd hG₁ hG₂ w).2)

private theorem grad_bound {p ν K t : ℝ} (hp : 2 < p) (hν : 0 < ν)
    (h : ν * t ^ p ≤ K * t) : t ≤ max 1 (K / ν) := by
  by_cases h₁ : t ≤ 1
  · exact h₁.trans (le_max_left _ _)
  · have ht₁ : 1 ≤ t := (lt_of_not_ge h₁).le
    have h₂ : t ^ (2 : ℝ) ≤ t ^ p := Real.rpow_le_rpow_of_exponent_le ht₁ hp.le
    have ht₂ : ν * t * t ≤ K * t := by
      rw [mul_assoc, ← pow_two, ← Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_left h₂ hν.le).trans h
    exact (le_div_iff₀ hν).2 (by
      rw [mul_comm t ν]
      exact le_of_mul_le_mul_right ht₂ (zero_lt_one.trans_le ht₁)) |>.trans (le_max_right _ _)

private theorem signed_density_integral {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f φ : α → ℝ} (hf : Integrable f m) (hφ : Measurable φ)
    {C : ℝ} (hb : ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂<• m.withDensityᵥ f) = ∫ x, f x * φ x ∂m := by
  let mPos := m.withDensity fun x => ENNReal.ofReal (f x)
  let mNeg := m.withDensity fun x => ENNReal.ofReal (-f x)
  let : IsFiniteMeasure mPos := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure mNeg := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hp : mPos.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hb)
  have hn : mNeg.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hb)
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf,
    VectorMeasure.integral_sub_vectorMeasure hp hn,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  have haePos := hf.aemeasurable.ennreal_ofReal
  have haeNeg : AEMeasurable (fun x => ENNReal.ofReal (-f x)) m :=
    hf.aemeasurable.neg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ haePos
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ haeNeg
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hreal (t : ℝ) : (ENNReal.ofReal t).toReal = max t 0 := by
    by_cases ht : 0 ≤ t
    · rw [ENNReal.toReal_ofReal ht, max_eq_left ht]
    · have ht' := (lt_of_not_ge ht).le
      rw [ENNReal.ofReal_eq_zero.2 ht', ENNReal.toReal_zero, max_eq_right ht']
  have hiPos : Integrable (fun x => (ENNReal.ofReal (f x)).toReal * φ x) m := by
    simpa only [hreal] using
      hf.pos_part.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
  have hiNeg : Integrable (fun x => (ENNReal.ofReal (-f x)).toReal * φ x) m := by
    simpa only [hreal] using
      hf.neg_part.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
  simp only [smul_eq_mul]
  rw [← integral_sub hiPos hiNeg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp
  rw [← sub_mul, hreal, hreal]
  congr 1
  by_cases hx : 0 ≤ f x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), sub_zero]
  · have hx' := (lt_of_not_ge hx).le
    rw [max_eq_right hx', max_eq_left (neg_nonneg.2 hx'), zero_sub, neg_neg]

include hΩb in
private theorem bounded_smooth_class (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ w : W, w.value =ᵐ[mΩ] φ := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let G (x : X) (i : Fin n) : ℝ := fderiv ℝ φ x (Pi.single i 1)
  have hG : Continuous G :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmem {E : Type} [NormedAddCommGroup E] (f : X → E) (hf : Continuous f) :
      MemLp f (ENNReal.ofReal p) mΩ := by
    obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x hx => hC x (subset_closure
          hx)))
  obtain ⟨w, hw, _⟩ := exists_sobolev_of_memSobolev_fact
    (show MemSobolev Ω p Fact.out φ G from ⟨hmem φ hφ.continuous, hmem G hG,
        hasWeakGradient_of_contDiff hφ⟩)
  exact ⟨w, hw⟩

private theorem density_energy (P : Problem) (f : X → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ (Ω : Set X)) :
    let m := volume.comap (Subtype.val : ↥(P.carrier Ω) → X)
    let μ : SignedMeasure ↥(P.carrier Ω) := m.withDensityᵥ (fun x => f (x : X))
    IsEnergyMeasure P Ω hΩb p μ ∧ μ Set.univ = ∫ x, f x ∂mΩ := by
  intro m μ
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hcarrier : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hsubset : (Ω : Set X) ⊆ P.carrier Ω := by
    cases P
    · exact le_rfl
    · exact subset_closure
  let : IsFiniteMeasure m := ⟨by
    change (volume.comap (Subtype.val : ↥(P.carrier Ω) → X)) Set.univ < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtypeVal hcarrier).measurableSet_image' hs) _
          MeasurableSet.univ]
    rw [Set.image_univ, Subtype.range_coe]
    exact (measure_mono (carrier_subset_closure P Ω)).trans_lt hΩb.isCompact_closure.measure_lt_top⟩
  let : IsFiniteMeasure μ.variation := SignedMeasure.totalVariation_eq_variation μ ▸ inferInstance
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hfint : Integrable (fun x : P.carrier Ω => f x) m :=
    Integrable.of_bound (hf.continuous.comp continuous_subtypeVal).aestronglyMeasurable
      B (ae_of_all _ fun x => hB x)
  have hrestrict (ψ : X → ℝ) :
      (∫ x in P.carrier Ω, f x * ψ x) = ∫ x, f x * ψ x ∂mΩ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hfs h)), zero_mul]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsubset (hfs h))), zero_mul]
  obtain ⟨C, hC, hnorm⟩ := exists_integral_abs_le_Lp_norm hΩb.measure_lt_top.ne p
  refine ⟨⟨B * C, ?_⟩, ?_⟩
  · intro φ hφ
    have hφd : ContDiff ℝ ∞ φ := by
      cases P
      · exact hφ.1
      · exact hφ
    obtain ⟨w, hw⟩ := bounded_smooth_class Ω hΩb p φ hφd
    obtain ⟨Bφ, hBφ⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
        hφd.continuous.continuousOn
    have hφcm : Measurable (fun x : P.carrier Ω => φ x) :=
      (hφd.continuous.comp continuous_subtypeVal).measurable
    have hφb (x : P.carrier Ω) : ‖φ x‖ ≤ Bφ := hBφ x (carrier_subset_closure P Ω x.property)
    refine ⟨w, hw, Integrable.of_bound hφcm.aestronglyMeasurable Bφ (ae_of_all _ hφb), ?_⟩
    rw [signed_density_integral hfint hφcm hφb]
    have hcomp := integral_subtype_comap (μ := volume) hcarrier (fun x => f x * φ x)
    change |∫ x : P.carrier Ω, f (x : X) * φ (x : X) ∂(volume.comap Subtype.val)| ≤ _
    rw [hcomp, hrestrict, ← Real.norm_eq_abs]
    have he : (fun x => f x * φ x) =ᵐ[mΩ] fun x => f x * w.value x :=
      hw.symm.mono fun x hx => congrArg (f x * ·) hx
    have hi : Integrable w.value mΩ :=
      (Lp.memLp w.value).integrable (ENNReal.one_le_ofReal.2 Fact.out)
    rw [integral_congr_ae he]
    calc
      ‖∫ x, f x * w.value x ∂mΩ‖ ≤ ∫ x, B * |w.value x| ∂mΩ :=
        norm_integral_le_of_norm_le (hi.abs.const_mul B) (ae_of_all _ fun x => by
          rw [norm_mul, Real.norm_eq_abs (w.value x)]
          exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
      _ = B * ∫ x, |w.value x| ∂mΩ := integral_const_mul _ _
      _ ≤ B * (C * ‖w.value‖) := mul_le_mul_of_nonneg_left (hnorm w.value) hB0
      _ ≤ B * C * ‖w‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sobolev_norm_value_le _) hC) hB0
  · rw [show μ = m.withDensityᵥ (fun x : P.carrier Ω => f x) from rfl,
      withDensityᵥ_apply hfint MeasurableSet.univ, setIntegral_univ, integral_subtype_comap
          hcarrier]
    simpa only [mul_one] using hrestrict (fun _ => 1)

include hΩL in
private theorem smoothing_data (hΩc : IsConnected (Ω : Set X))
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (h : ℝ) (hh : 0 < h) :
    IsEnergyMeasure P Ω hΩb p (SmoothedMeasure Ω hΩb P μ h hh) ∧
      (SmoothedMeasure Ω hΩb P μ h hh) Set.univ = μ Set.univ := by
  obtain ⟨⟨hd, hc, hsub⟩, _, hm, _⟩ := (lem_Jh Ω hΩb hΩc hΩL P μ).1 h hh
  obtain ⟨he, heq⟩ := density_energy Ω hΩb p P _ hd hc hsub
  exact ⟨he, heq.trans hm⟩

private theorem smooth_family (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : X → X → X) (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (hbal : Balanced Ω hΩb p P μ ℒ) :
    ∀ h hh, ∃ U : W,
      SatisfiesEnergyEquation P Ω hΩb hΩL p a (SmoothedMeasure Ω hΩb P μ h hh) ℒ U ∧
      EnergyNormalized Ω hΩb hΩL p P g U := by
  intro h hh
  let μh := SmoothedMeasure Ω hΩb P μ h hh
  obtain ⟨hμ, hmass⟩ := smoothing_data Ω hΩb hΩL p hΩc P μ h hh
  obtain ⟨F, hF, _⟩ := ssol.extend_pairing P Ω hΩb hΩc hΩL p hp hpn μh hμ
  cases P
  · obtain ⟨U, hU, _⟩ := (energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg (F + ℒ) g).2
    exact ⟨U, ⟨F, hF, hU.2⟩, hU.1⟩
  · let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    let one : V(Problem.neumann) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    have hone : (one : W).value =ᵐ[mΩ] (fun _ => (1 : ℝ)) :=
      (memLp_const (1 : ℝ)).coeFn_toLp
    obtain ⟨z, hz, _, hFz⟩ := hF (fun _ => 1)
      (show ContDiff ℝ ∞ (fun _ : X => (1 : ℝ)) from contDiff_const)
    have hzo : (z : W) = one := by
      have hgrad := sobolev_grad_ae_eq (hz.trans hone.symm)
      apply Subtype.ext
      apply WithLp.ofLp_injective
      exact Prod.ext (Lp.ext (hz.trans hone.symm)) (Lp.ext hgrad)
    have hFone : F one = μh Set.univ := by
      have hne : z = one := Subtype.ext hzo
      let : IsFiniteMeasure μh.variation := μh.totalVariation_eq_variation ▸ inferInstance
      rw [hne, VectorMeasure.integral_const] at hFz
      simpa using hFz
    let ι : W →L[ℝ] V(Problem.neumann) :=
      { toLinearMap :=
          { toFun := fun w => ⟨w, Submodule.mem_top⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := continuous_id.subtype_mk _ }
    let ℱ := (F + ℒ).comp ι
    have hℱ : ℱ (oneSobolev Ω hΩb p) = 0 := by
      change F one + ℒ one = 0
      rw [hFone, hmass]
      exact hbal
    obtain ⟨U, hU, _⟩ := ((energylem.neumann Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg ℱ).1 hℱ).1
    refine ⟨U, ⟨F, hF, fun φ => ⟨?_, hU.2 (φ : W)⟩⟩, hU.1⟩
    have hp₁ : 1 < p := one_lt_two.trans hp
    let : (ENNReal.ofReal (p / (p - 1))).HolderTriple (ENNReal.ofReal p) 1 :=
      (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
    have hA := memLp_flux hp₁ ha.1 ha.2 (memLp_const (1 : ℝ))
      (hg.mono fun x hx z => (hx z z z).1) (Lp.memLp U.grad)
    let coord := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    exact integrable_dot (coord.comp_memLp' hA) (coord.comp_memLp' (Lp.memLp (φ : W).grad))

private theorem smooth_strict_approximation (hΩc : IsConnected (Ω : Set X))
    (P : Problem) (a : X → X → X) (μ : SignedMeasure ↥(P.carrier Ω))
    (ℒ : V(P) →L[ℝ] ℝ) (g : PrescribedTrace P Ω hΩb hΩL p) (hbal : Balanced Ω hΩb p P μ ℒ)
    (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) {U : ℕ → W}
    (hU : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p a (SmoothedMeasure Ω hΩb P μ (h j) (hh j))
      ℒ (U j) ∧ EnergyNormalized Ω hΩb hΩL p P g (U j)) :
    StrictApproximation Ω hΩb hΩL p P a μ ℒ g
      (fun j => SmoothedMeasure Ω hΩb P μ (h j) (hh j)) (fun _ => ℒ) (fun _ => g) U := by
  have hμs (j : ℕ) := smoothing_data Ω hΩb hΩL p hΩc P μ (h j) (hh j)
  have hs := ((lem_Jh Ω hΩb hΩc hΩL P μ).2 h hh ht).2.2
  cases P
  · exact ⟨fun j => (hμs j).1, fun j => ⟨(hU j).1, (hU j).2⟩, hs, tendsto_const_nhds,
      tendsto_const_nhds⟩
  · refine ⟨fun j => (hμs j).1, fun j => (hU j).1, hs, tendsto_const_nhds, ?_, fun j => (hU j).2⟩
    intro j
    unfold IsNeumannBalanced
    rw [(hμs j).2]
    exact hbal

/-- The normalized energy solutions for the fixed discretization `J_h λ dx` and load
`ℒ`, together with strictness along every sequence of scales tending to zero. -/
@[no_expose] noncomputable def smoothedEnergyFamily (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : X → X → X) (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (hbal : Balanced Ω hΩb p P μ ℒ) :
    { Z : (h : ℝ) → 0 < h → W //
      (∀ h hh, SatisfiesEnergyEquation P Ω hΩb hΩL p a (SmoothedMeasure Ω hΩb P μ h hh) ℒ (Z h hh) ∧
        EnergyNormalized Ω hΩb hΩL p P g (Z h hh)) ∧
      ∀ (h : ℕ → ℝ) (hh : ∀ j, 0 < h j), Tendsto h atTop (𝓝 0) →
        let μh j := SmoothedMeasure Ω hΩb P μ (h j) (hh j)
        ∀ U : ℕ → W, (∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p a (μh j) ℒ (U j) ∧
          EnergyNormalized Ω hΩb hΩL p P g (U j)) →
          StrictApproximation Ω hΩb hΩL p P a μ ℒ g μh (fun _ => ℒ) (fun _ => g) U } := by
  have hex := smooth_family Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ a ha hg P μ ℒ g hbal
  exact ⟨fun h hh => (hex h hh).choose, fun h hh => (hex h hh).choose_spec,
    fun h hh ht _ hU => smooth_strict_approximation Ω hΩb hΩL p hΩc P a μ ℒ g hbal h hh ht hU⟩

private theorem weak_image_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {v : ℕ → E} {w : E} {y : F}
    (hweak : ∀ L : StrongDual ℝ E, Tendsto (fun j => L (v j)) atTop (𝓝 (L w)))
    (hstrong : Tendsto (fun j => T (v j)) atTop (𝓝 y)) :
    T w = y := by
  obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ (T w - y)
  have he := tendsto_nhds_unique (hweak (L.comp T)) ((L.continuous.tendsto y).comp hstrong)
  apply sub_eq_zero.1
  apply norm_eq_zero.1
  have hzero : L (T w - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 he
  exact hL.symm.trans hzero

private noncomputable def lpOne {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [IsFiniteMeasure m] [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ENNReal) [Fact (1 ≤ r)] :
    Lp E r m →L[ℝ] Lp E 1 m := by
  let t (u : Lp E r m) := (Lp.memLp u).mono_exponent (Fact.out : 1 ≤ r)
  let L : Lp E r m →ₗ[ℝ] Lp E 1 m :=
    { toFun := fun u => (t u).toLp u
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(t (u + v)).coeFn_toLp, (t u).coeFn_toLp, (t v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((t u).toLp u) ((t v).toLp v)] with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₄, h₅, Pi.add_apply, h₂, h₃]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(t (c • u)).coeFn_toLp, (t u).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c ((t u).toLp u)] with x h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply] at h₄ ⊢
        simp only [h₁, h₃, h₄, Pi.smul_apply, h₂] }
  let C := (m Set.univ) ^ (1 / (1 : ENNReal).toReal - 1 / r.toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
    rcases eq_or_ne r ⊤ with rfl | hr
    · simp
    · have hrt : 1 ≤ r.toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono hr Fact.out
      simp only [ENNReal.toReal_one, div_one, sub_nonneg]
      simpa using one_div_le_one_div_of_le one_pos hrt) (measure_ne_top m _)
  refine L.mkContinuous C.toReal fun u => ?_
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ r) (Lp.aestronglyMeasurable u)
  rw [mul_comm] at h
  change ‖(t u).toLp u‖ ≤ C.toReal * ‖u‖
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top u)) h

private theorem lpOne_apply_ae {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [IsFiniteMeasure m] [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ENNReal) [Fact (1 ≤ r)]
    (v : Lp E r m) :
    lpOne r v =ᵐ[m] v :=
  ((Lp.memLp v).mono_exponent (Fact.out : 1 ≤ r)).coeFn_toLp

private theorem strong_L1_of_representatives {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] {z : ℕ → Lp E 1 m} {f : ℕ → α → E} {u : α → E}
    (hu : MemLp u 1 m) (he : ∀ j, z j =ᵐ[m] f j)
    (hconv : Tendsto (fun j => eLpNorm (fun x => f j x - u x) 1 m) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 (hu.toLp u)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  exact hconv.congr fun j => eLpNorm_congr_ae
    ((he j).symm.sub hu.coeFn_toLp.symm)

private theorem uniquely_determined_gradient {u : X → ℝ} {D G : X → X}
    (hD : MemSobolev Ω 1 le_rfl u D) (hG : MemSobolev Ω 1 le_rfl u G) :
    D =ᵐ[mΩ] G := by
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  obtain ⟨v, hv, hvg⟩ := exists_sobolev_of_memSobolev le_rfl hD
  obtain ⟨w, hw, hwg⟩ := exists_sobolev_of_memSobolev le_rfl hG
  exact hvg.symm.trans ((sobolev_ofLp_grad_ae_eq (hv.trans hw.symm)).trans hwg)

include hΩb in
private theorem weak_difference_limit (hp : 2 < p) (P : Problem)
    {U₁ U₂ : ℕ → W} {u₁ u₂ : X → ℝ} {G₁ G₂ : X → X}
    (hU : ∀ j, HomogeneousBoundary Ω p P (U₁ j - U₂ j))
    (hbound : ∃ M : ℝ, ∀ j, ‖U₁ j - U₂ j‖ ≤ M)
    (hmem₁ : MemSobolev Ω 1 le_rfl u₁ G₁) (hmem₂ : MemSobolev Ω 1 le_rfl u₂ G₂)
    (hv₁ : Tendsto (fun j => eLpNorm (fun x => (U₁ j).value x - u₁ x) 1 mΩ) atTop (𝓝 0))
    (hv₂ : Tendsto (fun j => eLpNorm (fun x => (U₂ j).value x - u₂ x) 1 mΩ) atTop (𝓝 0))
    (hg₁ : Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U₁ j).grad x) - G₁ x) 1 mΩ) atTop
        (𝓝 0))
    (hg₂ : Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U₂ j).grad x) - G₂ x) 1 mΩ) atTop
        (𝓝 0)) :
    ∃ (w : V(P)) (k : ℕ → ℕ), StrictMono k ∧ HomogeneousBoundary Ω p P (w : W) ∧
      (w : W).value =ᵐ[mΩ] (fun x => u₁ x - u₂ x) ∧
      (fun x => WithLp.ofLp ((w : W).grad x)) =ᵐ[mΩ] (fun x => G₁ x - G₂ x) ∧
      ∃ (wk : ℕ → V(P)), (∀ j, (wk j : W) = U₁ (k j) - U₂ (k j)) ∧
        ∀ L : StrongDual ℝ (V(P)), Tendsto (fun j => L (wk j)) atTop (𝓝 (L w)) := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 Fact.out⟩
  let A : W →L[ℝ] Lp ℝ 1 mΩ :=
    (lpOne _).comp ((WithLp.fstL (ENNReal.ofReal p) ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL)
  let grad := (WithLp.sndL (ENNReal.ofReal p) ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL
  let coordinate := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
  let B : W →L[ℝ] Lp X 1 mΩ :=
    (lpOne _).comp ((coordinate.compLpL (ENNReal.ofReal p) mΩ).comp grad)
  have hA (w : W) : A w =ᵐ[mΩ] w.value := lpOne_apply_ae _ _
  have hB (w : W) : B w =ᵐ[mΩ] (fun x => WithLp.ofLp (w.grad x)) :=
    (lpOne_apply_ae _ _).trans (coordinate.coeFn_compLpL (grad w))
  let mean : W →L[ℝ] ℝ := L1.integralCLM.comp A
  have hmean (w : W) : mean w = ∫ x, w.value x ∂mΩ := by
    change L1.integralCLM (A w) = _
    rw [← L1.integral_eq, L1.integral_eq_integral]
    exact integral_congr_ae (hA w)
  let S : Submodule ℝ W := match P with
    | .dirichlet => zeroTraceSubspace Ω p
    | .neumann => mean.ker
  have hS : IsClosed (S : Set W) := by
    cases P
    · exact Submodule.isClosed_topologicalClosure _
    · exact mean.isClosed_ker
  have hSiff (w : W) : w ∈ S ↔ HomogeneousBoundary Ω p P w := by
    cases P
    · rfl
    · change mean w = 0 ↔ _
      rw [hmean]
      rfl
  have hSV : S ≤ P.testSubmodule Ω p := by
    cases P
    · exact le_rfl
    · exact le_top
  let : CompleteSpace W := (W1_isClosed_sobolevSubmodule Ω p).completeSpace_coe
  let : CompleteSpace S := hS.completeSpace_coe
  let v (j : ℕ) : S := ⟨U₁ j - U₂ j, (hSiff _).2 (hU j)⟩
  let : NormedAddCommGroup S := inferInstance
  let : NormedSpace ℝ S := inferInstance
  have href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) :=
    reflexive_of_isClosed_submodule (reflexive_w1p Ω p (one_lt_two.trans hp)) S hS
  obtain ⟨w, k, hk, hweak⟩ := @exists_weakly_convergent_subseq ↥S
    inferInstance inferInstance href v hbound
  let Z : S →L[ℝ] V(P) :=
    { toLinearMap := Submodule.inclusion hSV, cont := continuous_subtypeVal.subtype_mk _ }
  have ha₁ := strong_L1_of_representatives
    (by simpa using hmem₁.1 : MemLp u₁ 1 mΩ) (fun j => hA (U₁ j)) hv₁
  have ha₂ := strong_L1_of_representatives
    (by simpa using hmem₂.1 : MemLp u₂ 1 mΩ) (fun j => hA (U₂ j)) hv₂
  have hb₁ := strong_L1_of_representatives
    (by simpa using hmem₁.2.1 : MemLp G₁ 1 mΩ) (fun j => hB (U₁ j)) hg₁
  have hb₂ := strong_L1_of_representatives
    (by simpa using hmem₂.2.1 : MemLp G₂ 1 mΩ) (fun j => hB (U₂ j)) hg₂
  have hva := weak_image_eq (A.comp S.subtypeL) hweak
    (((ha₁.sub ha₂).comp hk.tendsto_atTop).congr fun j => (A.map_sub _ _).symm)
  have hvb := weak_image_eq (B.comp S.subtypeL) hweak
    (((hb₁.sub hb₂).comp hk.tendsto_atTop).congr fun j => (B.map_sub _ _).symm)
  refine ⟨Z w, k, hk, (hSiff _).1 w.property, ?_, ?_, fun j => Z (v (k j)), fun _ => rfl,
    fun L => hweak (L.comp Z)⟩
  · refine (hA (w : W)).symm.trans ?_
    rw [show A (w : W) = _ from hva]
    exact (Lp.coeFn_sub _ _).trans ((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _))
  · refine (hB (w : W)).symm.trans ?_
    rw [show B (w : W) = _ from hvb]
    exact (Lp.coeFn_sub _ _).trans ((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _))

private theorem fatou_integral {f : ℕ → X → ℝ} {g : X → ℝ} {L : ℝ}
    (hf : ∀ j, Integrable (f j) mΩ) (hn : ∀ j, 0 ≤ᵐ[mΩ] f j)
    (hg : AEStronglyMeasurable g mΩ) (hgn : 0 ≤ᵐ[mΩ] g)
    (hpt : ∀ᵐ x ∂mΩ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hlim : Tendsto (fun j => ∫ x, f j x ∂mΩ) atTop (𝓝 L)) :
    Integrable g mΩ ∧ 0 ≤ (∫ x, g x ∂mΩ) ∧ (∫ x, g x ∂mΩ) ≤ L := by
  have hL : 0 ≤ L := ge_of_tendsto' hlim fun j => integral_nonneg_of_ae (hn j)
  have hpt' : (fun x => ENNReal.ofReal (g x)) =ᵐ[mΩ]
      fun x => atTop.liminf (fun j => ENNReal.ofReal (f j x)) :=
    hpt.mono fun x hx => ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
  have hfatou := lintegral_liminf_le' (μ := mΩ) (u := atTop) (f := fun j x => ENNReal.ofReal (f
      j x))
    (fun j => (hf j).aemeasurable.ennreal_ofReal)
  have hbound : (∫⁻ x, ENNReal.ofReal (g x) ∂mΩ) ≤ ENNReal.ofReal L := by
    rw [lintegral_congr_ae hpt']
    refine hfatou.trans ?_
    have he (j : ℕ) : (∫⁻ x, ENNReal.ofReal (f j x) ∂mΩ) =
        ENNReal.ofReal (∫ x, f j x ∂mΩ) :=
      (ofReal_integral_eq_lintegral_ofReal (hf j) (hn j)).symm
    simp_rw [he]
    have ht : Tendsto (fun j => ENNReal.ofReal (∫ x, f j x ∂mΩ)) atTop
        (𝓝 (ENNReal.ofReal L)) := (ENNReal.continuous_ofReal.tendsto L).comp hlim
    exact ht.liminf_eq.le
  have hi := (lintegral_ofReal_ne_top_iff_integrable hg hgn).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hgn] at hbound
  exact ⟨hi, integral_nonneg_of_ae hgn, (ENNReal.ofReal_le_ofReal_iff hL).1 hbound⟩

private theorem recombine (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a b Pf : X → X → X) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hab : ∀ᵐ x ∂mΩ, ∀ z, a x z = b x z + Pf x z)
    (G₁ G₂ : X → X) (w : W)
    (hgrad : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[mΩ] fun x => G₁ x - G₂ x)
    (hb : Integrable (fun x => dot (b x (G₁ x) - b x (G₂ x)) (WithLp.ofLp (w.grad x))) mΩ)
    (hP : Integrable (fun x => dot (Pf x (G₁ x) - Pf x (G₂ x)) (WithLp.ofLp (w.grad x))) mΩ)
    (hs : (∫ x, dot (b x (G₁ x) - b x (G₂ x)) (WithLp.ofLp (w.grad x)) ∂mΩ) ≤
      -∫ x, dot (Pf x (G₁ x) - Pf x (G₂ x)) (WithLp.ofLp (w.grad x)) ∂mΩ) :
    let f := fun x => dot (a x (G₁ x) - a x (G₂ x)) (WithLp.ofLp (w.grad x))
    Integrable f mΩ ∧ ν * ‖w.grad‖ ^ p ≤ (∫ x, f x ∂mΩ) ∧ (∫ x, f x ∂mΩ) ≤ 0 ∧ w.grad = 0 := by
  intro f
  have he : f =ᵐ[mΩ] fun x =>
      dot (b x (G₁ x) - b x (G₂ x)) (WithLp.ofLp (w.grad x)) +
      dot (Pf x (G₁ x) - Pf x (G₂ x)) (WithLp.ofLp (w.grad x)) := by
    filter_upwards [hab] with x hx
    dsimp [f]
    rw [hx, hx, add_sub_add_comm]
    simp [dot, add_mul, Finset.sum_add_distrib]
  have hi : Integrable f mΩ := (hb.add hP).congr he.symm
  have ha0 : ∫ x, f x ∂mΩ ≤ 0 := by
    rw [integral_congr_ae he, integral_add hb hP]
    linarith
  have hm : ∀ᵐ x ∂mΩ, ν * ‖w.grad x‖ ^ p ≤ f x := by
    filter_upwards [hgrowth, hgrad] with x hx hDx
    dsimp [f]
    rw [norm_ofLp_eq_len, hDx]
    exact (hx 0 _ _).2
  have hnon := integral_mono_ae
    ((integrable_norm_rpow w.grad).const_mul ν) hi hm
  rw [integral_const_mul, integral_Lp_norm_rpow] at hnon
  refine ⟨hi, hnon, ha0, ?_⟩
  apply norm_eq_zero.1
  by_contra ht
  exact (mul_pos hν (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)) p)).not_ge
    (hnon.trans ha0)

private theorem defect_fatou (hp : 2 < p) (hpn : p < n) (b : X → X → X) (ν₁ Λ₁ : ℝ)
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (P : Problem) (G₁ G₂ : X → X) (hG₁ : AEStronglyMeasurable G₁ mΩ)
    (hG₂ : AEStronglyMeasurable G₂ mΩ) (U₁ U₂ : ℕ → W) (φ : ℕ → V(P))
    (hφs : ∀ j, (φ j : W) = U₁ j - U₂ j) (w : V(P))
    (hwg : (fun x => WithLp.ofLp ((w : W).grad x)) =ᵐ[mΩ] fun x => G₁ x - G₂ x)
    (hae : ∀ᵐ x ∂mΩ, Tendsto (fun j => WithLp.ofLp ((U₁ j).grad x)) atTop (𝓝 (G₁ x)) ∧
      Tendsto (fun j => WithLp.ofLp ((U₂ j).grad x)) atTop (𝓝 (G₂ x)))
    (L : V(P) →L[ℝ] ℝ)
    (hweak : Tendsto (fun j => L (φ j)) atTop (𝓝 (L w)))
    (f : ℕ → X → ℝ)
    (hf : ∀ j, f j = fun x =>
      dot (b x (WithLp.ofLp ((U₁ j).grad x)) - b x (WithLp.ofLp ((U₂ j).grad x)))
        (WithLp.ofLp ((φ j : W).grad x)))
    (hfi : ∀ j, Integrable (f j) mΩ)
    (hEq : ∀ j, (∫ x, f j x ∂mΩ) = L (φ j)) :
    let F (x : X) := dot (b x (G₁ x) - b x (G₂ x)) (WithLp.ofLp ((w : W).grad x))
    Integrable F mΩ ∧ 0 ≤ (∫ x, F x ∂mΩ) ∧ (∫ x, F x ∂mΩ) ≤ L w := by
  intro F
  have hfgrad : ∀ᵐ x ∂mΩ, ∀ j, WithLp.ofLp ((φ j : W).grad x) =
      WithLp.ofLp ((U₁ j).grad x) - WithLp.ofLp ((U₂ j).grad x) := by
    rw [ae_all_iff]
    intro j
    rw [hφs j]
    exact grad_difference Ω p _ _
  have hn : ∀ᵐ x ∂mΩ, ∀ z z' : X, 0 ≤ dot (b x z - b x z') (z - z') := by
    filter_upwards [hb.2.2.2.2] with x hx z z'
    exact (mul_nonneg hb.2.1.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx 0 z z').2
  have hfn (j : ℕ) : 0 ≤ᵐ[mΩ] f j := by
    filter_upwards [hn, hfgrad] with x hx hDx
    rw [hf j]
    simp only [Pi.zero_apply, hDx j]
    exact hx _ _
  have hFn : 0 ≤ᵐ[mΩ] F := by
    filter_upwards [hn, hwg] with x hx hDx
    change 0 ≤ dot _ (WithLp.ofLp ((w : W).grad x))
    rw [hDx]
    exact hx _ _
  have hm (G : X → X) (hG : AEStronglyMeasurable G mΩ) :
      AEStronglyMeasurable (fun x => b x (G x)) mΩ :=
    aestronglyMeasurable_caratheodory_comp hb.1 hG
  have hFm : AEStronglyMeasurable F mΩ := continuous_dot.comp_aestronglyMeasurable
    (((hm G₁ hG₁).sub (hm G₂ hG₂)).prodMk
      ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
  have hfF : ∀ᵐ x ∂mΩ, Tendsto (fun j => f j x) atTop (𝓝 (F x)) := by
    filter_upwards [hae, hfgrad, hb.1.2, hwg] with x hx he hbx hDx
    change Tendsto (fun j => f j x) atTop
      (𝓝 (dot (b x (G₁ x) - b x (G₂ x)) (WithLp.ofLp ((w : W).grad x))))
    rw [hDx]
    refine ((continuous_dot.tendsto _).comp
      ((((hbx.tendsto _).comp hx.1).sub ((hbx.tendsto _).comp hx.2)).prodMk_nhds
        (hx.1.sub hx.2))).congr fun j => ?_
    simp only [Function.comp_def, hf j, he j]
  have hlim := hweak.congr fun j => (hEq j).symm
  exact fatou_integral Ω hfi hfn hFm hFn hfF hlim

/-- The common subsequence of the energy differences, its limit and the limiting comparison
inequality of Step 2. -/
def SmoothingDifferenceLimit (P : Problem) (ν : ℝ) (a b Pf : X → X → X) (u₁ u₂ : X → ℝ)
    (G₁ G₂ : X → X) (L : V(P) →L[ℝ] ℝ) (U₁ U₂ : ℕ → W) (w : V(P)) (k : ℕ → ℕ) : Prop :=
    StrictMono k ∧ HomogeneousBoundary Ω p P (w : W) ∧
      (w : W).value =ᵐ[mΩ] (fun x => u₁ x - u₂ x) ∧
      (fun x => WithLp.ofLp ((w : W).grad x)) =ᵐ[mΩ] (fun x => G₁ x - G₂ x) ∧
      (∀ H : StrongDual ℝ W, Tendsto (fun j => H (U₁ (k j) - U₂ (k j))) atTop (𝓝 (H w))) ∧
      (∃ wk : ℕ → V(P), (∀ j, (wk j : W) = U₁ (k j) - U₂ (k j)) ∧
        Tendsto (fun j => L (wk j)) atTop (𝓝 (L w))) ∧
      (∀ᵐ x ∂mΩ, Tendsto (fun j => WithLp.ofLp ((U₁ (k j)).grad x)) atTop (𝓝 (G₁ x)) ∧
        Tendsto (fun j => WithLp.ofLp ((U₂ (k j)).grad x)) atTop (𝓝 (G₂ x))) ∧
      let defect := fun x => dot (b x (G₁ x) - b x (G₂ x)) (WithLp.ofLp ((w : W).grad x))
      let perturbation := fun x => dot (Pf x (G₁ x) - Pf x (G₂ x)) (WithLp.ofLp ((w : W).grad x))
      let original := fun x => dot (a x (G₁ x) - a x (G₂ x)) (WithLp.ofLp ((w : W).grad x))
      Integrable defect mΩ ∧ Integrable perturbation mΩ ∧
      0 ≤ (∫ x, defect x ∂mΩ) ∧ (∫ x, defect x ∂mΩ) ≤ L w ∧
      L w = -(∫ x, perturbation x ∂mΩ) ∧ Integrable original mΩ ∧
      ν * ‖(w : W).grad‖ ^ p ≤ (∫ x, original x ∂mΩ) ∧ (∫ x, original x ∂mΩ) ≤ 0 ∧
      (w : W).grad = 0

omit [Fact (1 ≤ p)] in
private theorem selection_L1 (hp : 2 < p) (hpn : p < n) (b : X → X → X)
    {U : ℕ → W} {u : X → ℝ} {G : X → X}
    (hs : Selects Ω hΩb p hp hpn b U u) (hG : MemSobolev Ω 1 le_rfl u G) :
    Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) 1 mΩ) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x) 1 mΩ) atTop (𝓝 0) := by
  have hcrit : 1 < sStar n p hp hpn := by
    have := (sStar_spec n p hp hpn).1
    linarith
  obtain ⟨D, hsD, _⟩ := hs
  obtain ⟨hD, hv, hg⟩ := hsD 1 le_rfl hcrit
  have h : Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - D x) 1 mΩ)
      atTop (𝓝 0) := by simpa using hg
  refine ⟨by simpa using hv, h.congr fun j => eLpNorm_congr_ae ?_⟩
  exact (uniquely_determined_gradient Ω hD hG).mono fun x hx => by dsimp; rw [hx]

include hΩb hΩL in
private theorem compare_limit (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a b Pf : X → X → X) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hab : ∀ᵐ x ∂mΩ, ∀ z, a x z = b x z + Pf x z)
    (ν₁ Λ₁ C_P : ℝ) (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC : 0 ≤ C_P)
    (hbd : ∀ᵐ x ∂mΩ, ∀ z, len (Pf x z) ≤ C_P)
    (P : Problem) (u₁ u₂ : X → ℝ) (G₁ G₂ : X → X)
    (hG₁ : MemSobolev Ω 1 le_rfl u₁ G₁) (hG₂ : MemSobolev Ω 1 le_rfl u₂ G₂)
    (L₁ L₂ : V(P) →L[ℝ] ℝ)
    (hL₁ : IsShiftLoad Ω p P Pf G₁ L₁) (hL₂ : IsShiftLoad Ω p P Pf G₂ L₂)
    (U₁ U₂ : ℕ → W) (hs₁ : Selects Ω hΩb p hp hpn b U₁ u₁)
    (hs₂ : Selects Ω hΩb p hp hpn b U₂ u₂)
    (hbound : ∃ M : ℝ, ∀ j, ‖U₁ j - U₂ j‖ ≤ M)
    (hcmp : ∀ j, ∃ φ : V(P), (φ : W) = U₁ j - U₂ j ∧
      HomogeneousBoundary Ω p P (φ : W) ∧
      let f := fun x => dot (b x (WithLp.ofLp ((U₁ j).grad x)) - b x (WithLp.ofLp ((U₂ j).grad x)))
        (WithLp.ofLp ((φ : W).grad x))
      Integrable f mΩ ∧ (∫ x, f x ∂mΩ) = (L₁ - L₂) φ) :
    (∃ (w : V(P)) (k : ℕ → ℕ),
      SmoothingDifferenceLimit Ω p P ν a b Pf u₁ u₂ G₁ G₂ (L₁ - L₂) U₁ U₂ w k) ∧ u₁ =ᵐ[mΩ] u₂ := by
  classical
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  choose φ hφs using hcmp
  obtain ⟨hv₁, hgrad₁⟩ := selection_L1 Ω hΩb p hp hpn b hs₁ hG₁
  obtain ⟨hv₂, hgrad₂⟩ := selection_L1 Ω hΩb p hp hpn b hs₂ hG₂
  obtain ⟨w, k, hk, hw, hwv, hwg, wks, hwks, hl⟩ :=
    weak_difference_limit Ω hΩb p hp P
      (fun j => (hφs j).1 ▸ (hφs j).2.1) hbound hG₁ hG₂
      hv₁ hv₂ hgrad₁ hgrad₂
  have ht₁ := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hgrad₁
  have ht₂ := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hgrad₂
  obtain ⟨k₁, hk₁, hk₁ae⟩ := (ht₁.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k₂, hk₂, hk₂ae⟩ :=
    ((ht₂.comp hk.tendsto_atTop).comp hk₁.tendsto_atTop).exists_seq_tendsto_ae
  let l j := k (k₁ (k₂ j))
  have hlmono : StrictMono l := hk.comp (hk₁.comp hk₂)
  have hweak (L : StrongDual ℝ (V(P))) :
      Tendsto (fun j => L (φ (l j))) atTop (𝓝 (L w)) := by
    refine ((hl L).comp (hk₁.comp hk₂).tendsto_atTop).congr fun j => congrArg L ?_
    apply Subtype.ext
    exact (hwks _).trans (hφs _).1.symm
  have hae : ∀ᵐ x ∂mΩ,
      Tendsto (fun j => WithLp.ofLp ((U₁ (l j)).grad x)) atTop (𝓝 (G₁ x)) ∧
      Tendsto (fun j => WithLp.ofLp ((U₂ (l j)).grad x)) atTop (𝓝 (G₂ x)) := by
    filter_upwards [hk₁ae, hk₂ae] with x hx hy
    exact ⟨hx.comp hk₂.tendsto_atTop, hy⟩
  obtain ⟨hFi, hF0, hFbd⟩ := defect_fatou Ω p hp hpn b ν₁ Λ₁ hb P G₁ G₂
    hG₁.2.1.aestronglyMeasurable hG₂.2.1.aestronglyMeasurable
    (fun j => U₁ (l j)) (fun j => U₂ (l j)) (fun j => φ (l j))
    (fun j => (hφs (l j)).1) w hwg hae (L₁ - L₂) (hweak (L₁ - L₂))
    _ (fun _ => rfl) (fun j => (hφs (l j)).2.2.1) (fun j => (hφs (l j)).2.2.2)
  have hP := (shifted_dot Ω p (one_lt_two.trans hp) Pf hPf hC hbd
    hG₁.2.1.aestronglyMeasurable hG₂.2.1.aestronglyMeasurable (w : W)).1
  have hPe := integral_shift_difference Ω p P (one_lt_two.trans hp) Pf hPf hC
    hbd hG₁.2.1.aestronglyMeasurable hG₂.2.1.aestronglyMeasurable hL₁ hL₂ w
  obtain ⟨hAi, hAlow, hA0, hz⟩ := recombine Ω p hp hpn ν Λ hν hνΛ a b Pf hgrowth hab G₁ G₂ w
    hwg hFi hP (hFbd.trans_eq hPe)
  have hwweak (L : StrongDual ℝ W) :
      Tendsto (fun j => L (U₁ (l j) - U₂ (l j))) atTop (𝓝 (L w)) :=
    (hweak (L.comp (P.testSubmodule Ω p).subtypeL)).congr fun j => congrArg L (hφs (l j)).1
  refine ⟨⟨w, l, ?_⟩, ?_⟩
  · exact ⟨hlmono, hw, hwv, hwg, hwweak,
      ⟨fun j => φ (l j), fun j => (hφs (l j)).1, hweak (L₁ - L₂)⟩,
      hae, hFi, hP, hF0, hFbd, hPe, hAi, hAlow, hA0, hz⟩
  · obtain ⟨C, _, hc⟩ := grad_poincare Ω hΩb hΩL p hΩc hp hpn
    have h0 := hc P w hw
    rw [hz, norm_zero, mul_zero] at h0
    have hzero : (w : W) = 0 := norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))
    apply (hwv.symm.trans ?_).mono
    · intro x hx
      exact sub_eq_zero.1 hx
    · rw [hzero, show (0 : W).value = 0 from rfl]
      exact Lp.coeFn_zero _ _ _

/-- `mainprop#step2`. For the two shifted selections supplied by Step 1,
use energy solutions with the same smoothed measure at each scale. For every uniform essential
bound `C_P` of `Pf`, their differences satisfy (eq:wh) and are uniformly bounded. Along a common
subsequence the weak limit is the difference of the selections with homogeneous data. Fatou's
inequality and monotonicity of the recombined field give zero gradient and equality almost
everywhere. -/
theorem step2 (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a b Pf : X → X → X) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hab : ∀ᵐ x ∂mΩ, ∀ z, a x z = b x z + Pf x z)
    (ν₁ Λ₁ C_P : ℝ) (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC : 0 ≤ C_P)
    (hbd : ∀ᵐ x ∂mΩ, ∀ z, len (Pf x z) ≤ C_P)
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (u₁ u₂ : X → ℝ) (G₁ G₂ : X → X)
    (hG₁ : MemSobolev Ω 1 le_rfl u₁ G₁) (hG₂ : MemSobolev Ω 1 le_rfl u₂ G₂)
    (L₁ L₂ : V(P) →L[ℝ] ℝ)
    (hL₁ : IsShiftLoad Ω p P Pf G₁ L₁) (hL₂ : IsShiftLoad Ω p P Pf G₂ L₂)
    (hs₁ : IsSelection Ω hΩb hΩL p hp hpn P b μ (ℒ + L₁) g u₁)
    (hs₂ : IsSelection Ω hΩb hΩL p hp hpn P b μ (ℒ + L₂) g u₂)
    (hbal₁ : Balanced Ω hΩb p P μ (ℒ + L₁)) (hbal₂ : Balanced Ω hΩb p P μ (ℒ + L₂)) :
    let Properties (W₁ W₂ : (h : ℝ) → 0 < h → W) :=
      let K := 2 * C_P * volume.real (Ω : Set X) ^ (1 / conjExponent n p hp hpn)
      (∀ h hh,
        let w := W₁ h hh - W₂ h hh
        let defect := fun x => dot (b x (WithLp.ofLp ((W₁ h hh).grad x)) - b x (WithLp.ofLp ((W₂
            h hh).grad x)))
          (WithLp.ofLp (w.grad x))
        ∃ φ : V(P), (φ : W) = w ∧ HomogeneousBoundary Ω p P w ∧ Integrable defect mΩ ∧
          ν₁ * ‖w.grad‖ ^ p ≤ (∫ x, defect x ∂mΩ) ∧
          (∫ x, defect x ∂mΩ) = (L₁ - L₂) φ ∧ (L₁ - L₂) φ ≤ K * ‖w.grad‖ ∧
          ‖w.grad‖ ≤ max 1 (K / ν₁)) ∧
      (∃ M : ℝ, ∀ h hh, ‖W₁ h hh - W₂ h hh‖ ≤ M) ∧
      (∀ (h : ℕ → ℝ) (hh : ∀ j, 0 < h j), Tendsto h atTop (𝓝 0) →
        let U₁ j := W₁ (h j) (hh j)
        let U₂ j := W₂ (h j) (hh j)
        Selects Ω hΩb p hp hpn b U₁ u₁ ∧ Selects Ω hΩb p hp hpn b U₂ u₂ ∧
        ∃ (w : V(P)) (k : ℕ → ℕ),
          SmoothingDifferenceLimit Ω p P ν a b Pf u₁ u₂ G₁ G₂ (L₁ - L₂) U₁ U₂ w k)
    (∀ W₁ W₂,
      (∀ h hh, SatisfiesEnergyEquation P Ω hΩb hΩL p b (SmoothedMeasure Ω hΩb P μ h hh) (ℒ + L₁)
        (W₁ h hh) ∧ EnergyNormalized Ω hΩb hΩL p P g (W₁ h hh)) →
      (∀ h hh, SatisfiesEnergyEquation P Ω hΩb hΩL p b (SmoothedMeasure Ω hΩb P μ h hh) (ℒ + L₂)
        (W₂ h hh) ∧ EnergyNormalized Ω hΩb hΩL p P g (W₂ h hh)) →
      Properties W₁ W₂) ∧
    u₁ =ᵐ[mΩ] u₂ := by
  intro Properties
  have hcompare
      (W₁ W₂ : (h : ℝ) → (hh : 0 < h) → W)
      (hW₁ : ∀ h hh, SatisfiesEnergyEquation P Ω hΩb hΩL p b (SmoothedMeasure Ω hΩb P μ h hh) (ℒ
          + L₁)
        (W₁ h hh) ∧ EnergyNormalized Ω hΩb hΩL p P g (W₁ h hh))
      (hW₂ : ∀ h hh, SatisfiesEnergyEquation P Ω hΩb hΩL p b (SmoothedMeasure Ω hΩb P μ h hh) (ℒ
          + L₂)
        (W₂ h hh) ∧ EnergyNormalized Ω hΩb hΩL p P g (W₂ h hh)) :
      Properties W₁ W₂ ∧ u₁ =ᵐ[mΩ] u₂ := by
    let K := 2 * C_P * volume.real (Ω : Set X) ^ (1 / conjExponent n p hp hpn)
    have hcmp (h : ℝ) (hh : 0 < h) :=
      comparison_at_scale Ω hΩb hΩL p hΩc hp hpn P b Pf ν₁ Λ₁ C_P hb hPf hC hbd
        hG₁.2.1.aestronglyMeasurable hG₂.2.1.aestronglyMeasurable hL₁ hL₂
        (SmoothedMeasure Ω hΩb P μ h hh) ℒ g (hW₁ h hh) (hW₂ h hh)
    have hgrad (h : ℝ) (hh : 0 < h) : ‖(W₁ h hh - W₂ h hh).grad‖ ≤ max 1 (K / ν₁) := by
      obtain ⟨_, _, _, _, hlow, he, hup⟩ := hcmp h hh
      exact grad_bound hp hb.2.1 (hlow.trans (he.trans_le hup))
    obtain ⟨C, hC₀, hP⟩ := grad_poincare Ω hΩb hΩL p hΩc hp hpn
    let M := (C + 1) * max 1 (K / ν₁)
    have hM (h : ℝ) (hh : 0 < h) : ‖W₁ h hh - W₂ h hh‖ ≤ M :=
      (hP P _ (difference_normalized Ω hΩb hΩL p P g (hW₁ h hh).2 (hW₂ h hh).2)).trans
        (mul_le_mul_of_nonneg_left (hgrad h hh) (by linarith))
    have hlimit (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) := by
      let U₁ j := W₁ (h j) (hh j)
      let U₂ j := W₂ (h j) (hh j)
      have hsel₁ := hs₁ _ _ _ _ (smooth_strict_approximation Ω hΩb hΩL p hΩc P b μ (ℒ + L₁) g
          hbal₁ h hh ht
        (fun j => hW₁ (h j) (hh j)))
      have hsel₂ := hs₂ _ _ _ _ (smooth_strict_approximation Ω hΩb hΩL p hΩc P b μ (ℒ + L₂) g
          hbal₂ h hh ht
        (fun j => hW₂ (h j) (hh j)))
      have hlimit := compare_limit Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ a b Pf hgrowth hab ν₁ Λ₁ C_P hb
        hPf hC hbd P u₁ u₂ G₁ G₂ hG₁ hG₂ L₁ L₂ hL₁ hL₂ U₁ U₂ hsel₁ hsel₂
        ⟨M, fun j => hM (h j) (hh j)⟩ (fun j => by
          obtain ⟨φ, he, hn, hi, _, hEq, _⟩ := hcmp (h j) (hh j)
          refine ⟨φ, he, he ▸ hn, ?_⟩
          rw [he]
          exact ⟨hi, hEq⟩)
      exact And.intro hsel₁ (And.intro hsel₂ hlimit)
    refine ⟨⟨fun h hh => ?_, ⟨M, hM⟩, fun h hh ht => ?_⟩, ?_⟩
    · obtain ⟨φ, hφ, hnorm, hi, hlow, he, hup⟩ := hcmp h hh
      exact ⟨φ, hφ, hnorm, hi, hlow, he, hup, hgrad h hh⟩
    · obtain ⟨h₁, h₂, hc, _⟩ := hlimit h hh ht
      exact ⟨h₁, h₂, hc⟩
    · let h (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
      have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
      have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      exact (hlimit h hh ht).2.2.2
  have hνb : 0 < ν₁ / 2 := half_pos hb.2.1
  have hνΛb : ν₁ / 2 < Λ₁ := by linarith [hb.2.2.1, hb.2.2.2.1]
  have hbg : SatisfiesGrowth Ω p hp hpn (ν₁ / 2) Λ₁ hνb hνΛb b := by
    filter_upwards [hb.2.2.2.2] with x hx z z₁ z₂
    exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (zero_le_one.trans hb.2.2.2.1)),
      (mul_le_mul_of_nonneg_right (by linarith [hb.2.1]) (Real.rpow_nonneg (len_nonneg _) _)).trans
        (hx z z₁ z₂).2⟩
  let Z₁ := smoothedEnergyFamily Ω hΩb hΩL p hΩc hp hpn _ _ hνb hνΛb b hb.1 hbg P μ (ℒ + L₁) g hbal₁
  let Z₂ := smoothedEnergyFamily Ω hΩb hΩL p hΩc hp hpn _ _ hνb hνΛb b hb.1 hbg P μ (ℒ + L₂) g hbal₂
  exact ⟨fun W₁ W₂ hW₁ hW₂ => (hcompare W₁ W₂ hW₁ hW₂).1,
      (hcompare Z₁.val Z₂.val Z₁.property.1 Z₂.property.1).2⟩

end PLaplace.Paper.mainprop

end
