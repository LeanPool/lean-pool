/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BoettR
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Douady’s rule for rays at the critical value component

The boundary-ray statement for a center is `SibRay.DouadyFact`.

Paper proof: `notes-review/TunRays-proof.md`, section D. The center `c` is in the copy that it
defines (`Tn.inCopy`), its class is `y₁ = 0`, and the conjugacy `ψ` of `f_c^n` on the little set
at the critical value to `z^2` satisfies `ψ ∘ β₁ = id` on the closed disk (`disk_id`: `ψ ∘ β₁` is
an injective holomorphic
map of the disk to itself that commutes with `z^2`). So the angle formula `TnI.angle_T` is the
assertion.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnI
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.FinOrb MLC.ParamFacts MLC.Centers
open MLC.Prim (fill)
open MLC.Btt (Rb Phi Yb)

/-! ## 1. The inverse Böttcher map of a center -/

/-- **The map `φ` of `SibRays.Center` is the inverse Böttcher map.** -/
theorem boett_of {c : ℂ} {n : ℕ} {φ : ℂ → ℂ} {β : ℕ → ℂ → ℂ} (C : SibRays.Center c n φ β)
    (hφ : DifferentiableOn ℂ φ {w | 1 < ‖w‖}) : ArcOrder.Boettcher c φ :=
  by
  refine ⟨hφ, C.φ_inj, C.φ_conj, ?_⟩
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero
  have ho : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 1 < ‖z⁻¹‖ := fun z hz h => by
    rw [norm_inv]
    exact
      (one_lt_inv₀ (norm_pos_iff.2 h)).2
        (mem_ball_zero_iff.1 hz)
          -- a small disk where `φ(1/z) ≠ 0`
  obtain ⟨ρ, hρ, hρ1, h0⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → φ z⁻¹ ≠ 0 :=
    by
    have h1 : ∀ᶠ z : ℂ in 𝓝[≠] 0, φ z⁻¹ ≠ 0 :=
      (C.φ_infty.comp hinv).eventually (Bornology.eventually_ne_cobounded 0)
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
    exact
      ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun z hz hz' =>
        h2 z (ball_subset_ball (min_le_left _ _) hz) hz'⟩
  set F : ℂ → ℂ := fun z => if z = 0 then 0 else (φ z⁻¹)⁻¹ with hF
  have hF1 : ∀ z, z ≠ 0 → F z = (φ z⁻¹)⁻¹ := fun z h => by
    simp only [hF, ite_eq_right h]
  have hF0 : F 0 = 0 := by simp [hF]
  have hlim : Tendsto F (𝓝[≠] 0) (𝓝 0) :=
    by
    have h1 : Tendsto (fun z : ℂ => (φ z⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
      (tendsto_inv₀_cobounded (α := ℂ)).comp (C.φ_infty.comp hinv)
    exact
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (hF1 z hz).symm)
  have hd1 : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → DifferentiableAt ℂ F z := fun z hz h =>
    by
    have h1 := ho z (ball_subset_ball hρ1 hz) h
    have h2 : DifferentiableAt ℂ φ z⁻¹ :=
      hφ.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds h1)
    have h3 : DifferentiableAt ℂ (fun z => (φ z⁻¹)⁻¹) z :=
      (h2.comp z (differentiableAt_inv h)).inv (h0 z hz h)
    exact
      h3.congr_of_eventuallyEq
        (by filter_upwards [isOpen_ne.mem_nhds h] with x hx using hF1 x hx)
  have hc0 : ContinuousAt F 0 := by rw [continuousAt_iff_punctured_nhds, hF0]; exact hlim
  have hd : DifferentiableOn ℂ F (ball 0 ρ) := fun z hz =>
    by
    by_cases h : z = 0
    · subst h
      refine
        (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
            hc0).differentiableAt.differentiableWithinAt
      rw [eventually_nhdsWithin_iff]
      filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz hz' using hd1 z hz hz'
    · exact (hd1 z hz h).differentiableWithinAt
  have hi : InjOn F (ball 0 ρ) := fun z hz x hx e =>
    by
    by_cases h : z = 0
    · by_contra hne
      have h' : x ≠ 0 := fun e' => hne (h.trans e'.symm)
      rw [h, hF0, hF1 x h'] at e
      exact h0 x hx h' (inv_eq_zero.1 e.symm)
    · by_cases h' : x = 0
      · rw [h', hF0, hF1 z h] at e; exact absurd (inv_eq_zero.1 e) (h0 z hz h)
      · rw [hF1 z h, hF1 x h'] at e
        exact
          inv_injective
            (C.φ_inj (ho z (ball_subset_ball hρ1 hz) h) (ho x (ball_subset_ball hρ1 hx) h')
              (inv_injective e))
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have ha : deriv F 0 ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h00
  have hder : HasDerivAt F (deriv F 0) 0 :=
    (hd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hs : Tendsto (fun z => F z / z) (𝓝[≠] 0) (𝓝 (deriv F 0)) :=
    by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hder
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [slope_def_field, hF0, sub_zero, sub_zero]
      -- `F (z^2) = F z ^ 2 / (1 + c F z ^ 2)`
  have hsq : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => z ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using pow_ne_zero 2 hz
  have h1 :
    Tendsto (fun z => (F z / z) ^ 2 / (1 + c * F z ^ 2)) (𝓝[≠] 0)
      (𝓝 (deriv F 0 ^ 2 / (1 + c * 0 ^ 2))) :=
    (hs.pow 2).div (tendsto_const_nhds.add ((hlim.pow 2).const_mul c)) (by simp)
  have h2 : Tendsto (fun z => (F z / z) ^ 2 / (1 + c * F z ^ 2)) (𝓝[≠] 0) (𝓝 (deriv F 0)) :=
    by
    refine (hs.comp hsq).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ)] with
      z hz hzb
    have hz : z ≠ 0 := hz
    have hb := ball_subset_ball hρ1 hzb
    have e1 := C.φ_conj z⁻¹ (ho z hb hz)
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have e2 := h0 z hzb hz
    simp only [Function.comp]
    rw [hF1 _ hz2, hF1 _ hz, show (z ^ 2)⁻¹ = z⁻¹ ^ 2 by rw [inv_pow], ← e1]
    unfold f
    clear e1
    generalize φ z⁻¹ = v at e2 ⊢
    have e3 : 1 + c * v⁻¹ ^ 2 = (v ^ 2 + c) / v ^ 2 := by
      rw [inv_pow, add_div, div_self (pow_ne_zero 2 e2), div_eq_mul_inv]
    rw [e3, div_pow, div_div_eq_mul_div, inv_pow, div_mul_eq_mul_div,
      inv_mul_cancel₀ (pow_ne_zero 2 e2), div_div, div_eq_mul_inv, mul_comm (z ^ 2), ←
      div_eq_mul_inv, ← div_div, one_div]
  have h3 : deriv F 0 = 1 :=
    by
    have h4 := tendsto_nhds_unique h1 h2
    rw [zero_pow two_ne_zero, mul_zero, add_zero, div_one] at h4
    have h5 : deriv F 0 * (deriv F 0 - 1) = 0 := by linear_combination h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left ha)
  rw [h3] at hs
  have hinv' : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_inv₀_cobounded, by
        filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with w hw using
          inv_ne_zero hw⟩
  have h4 := (hs.comp hinv').inv₀ one_ne_zero
  rw [inv_one] at h4
  refine h4.congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with w hw
  simp only [Function.comp]
  rw [hF1 _ (inv_ne_zero hw), inv_inv]; field_simp

/-- the two definitions of landing agree -/
theorem lands_iff {c : ℂ} (hc : c ∈ M) {φ : ℂ → ℂ} (hφ : ArcOrder.Boettcher c φ) {x : ℝ}
    {p : ℂ} : SibRays.Lands φ x p ↔ Ld (Rb c) x p :=
  by
  have e : ∀ u : ℝ, 0 < u → φ ((Real.exp u : ℝ) * SibRays.e x) = Rb c x u := fun u hu =>
    by
    have h1 : ((Real.exp u : ℝ) : ℂ) * SibRays.e x = exp (u + 2 * Real.pi * I * x) := by
      rw [SibRays.e, exp_add, ofReal_exp]
    rw [h1]
    have h2 : 1 < ‖exp (u + 2 * Real.pi * I * x)‖ := by rw [norm_exp]; simpa using hu
    exact ArmWire.boettcher_unique hφ (Btt.boett hc) h2
  have h1 : Tendsto Real.exp (𝓝[>] 0) (𝓝[>] 1) := tendsto_nhdsWithin_iff.2 ⟨by
    have := Real.continuous_exp.tendsto 0; rw [Real.exp_zero] at this;
        exact this.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with u hu using Real.one_lt_exp_iff.2 hu⟩
  have h2 : Tendsto Real.log (𝓝[>] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
    have := (Real.continuousAt_log one_ne_zero).tendsto; rw [Real.log_one] at this;
        exact this.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with u hu using Real.log_pos hu⟩
  constructor
  · intro h
    exact
      (h.comp h1).congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using e u hu)
  · intro h
    refine (h.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 1 < s := hs
    simp only [Function.comp]
    rw [← e _ (Real.log_pos hs), Real.exp_log (one_pos.trans hs)]

/-! ## 2. Self-maps of the disk that commute with the square -/

/--
**An injective holomorphic self-map of the disk that commutes with `z^2` is the identity.**
-/
theorem disk_id {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) (hi : InjOn h (ball 0 1))
    (hm : MapsTo h (ball 0 1) (closedBall 0 1)) (h0 : h 0 = 0)
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, h (z ^ 2) = h z ^ 2) : ∀ z ∈ ball (0 : ℂ) 1, h z = z :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ho : IsOpen (h '' ball 0 1) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball hd.continuousOn hi
      rfl
  have hm' : MapsTo h (ball 0 1) (ball 0 1) := fun z hz =>
    by
    have h1 : h '' ball 0 1 ⊆ interior (closedBall (0 : ℂ) 1) :=
      interior_maximal (image_subset_iff.2 hm) ho
    rw [interior_closedBall _ one_ne_zero] at h1
    exact h1 (mem_image_of_mem h hz)
  have ha : deriv h 0 ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h00
  have hder : HasDerivAt h (deriv h 0) 0 :=
    (hd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hs : Tendsto (fun z => h z / z) (𝓝[≠] 0) (𝓝 (deriv h 0)) :=
    by
    refine (hasDerivAt_iff_tendsto_slope.1 hder).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [slope_def_field, h0, sub_zero, sub_zero]
  have hsq' : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => z ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using pow_ne_zero 2 hz
  have h2 : Tendsto (fun z => (h z / z) ^ 2) (𝓝[≠] 0) (𝓝 (deriv h 0)) :=
    by
    refine (hs.comp hsq').congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz
    simp only [Function.comp]; rw [hsq z hz, div_pow]
  have h3 : deriv h 0 = 1 :=
    by
    have h4 := tendsto_nhds_unique (hs.pow 2) h2
    have h5 : deriv h 0 * (deriv h 0 - 1) = 0 := by linear_combination h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left ha)
  exact AMap.CB.h_id hd hm' h0 h00 (by rw [dslope_same, h3])

end MLC.TnI
