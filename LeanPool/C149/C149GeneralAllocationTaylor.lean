/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralAllocationAdjacent
public import LeanPool.C149.C149QubitAllocationTaylor

/-! Generic contact Taylor analysis for the exact allocation fraction. Only
the actual source curve's C3 regularity and tangent-through-product identity
are used. The uniform constants are derived from one reference Taylor bound;
no input-dependent remainder premise or desired asymptotic is assumed. -/

@[expose] public section


noncomputable section
open Filter
open scoped Topology
namespace C149.GeneralAllocationTaylor
open C149.GeneralAllocationAdjacent

/-- Subtract `a * beta` from the tangent to `H` at `y` evaluated at `beta`. -/
def tangentResidual (H : ℝ → ℝ) (a beta y : ℝ) : ℝ :=
  H y+(beta-y)*deriv H y-a*beta
/-- Evaluate at `xi` the line through `(beta, a * beta)` with slope `deriv H contact`. -/
def contactLine (H : ℝ → ℝ) (a beta contact xi : ℝ) : ℝ :=
  a*beta-deriv H contact*(beta-xi)
/-- Scale the negative contact second derivative by the squared gap divided by twice the
allocation fraction. -/
def coefficient (H : ℝ → ℝ) (beta contact xi : ℝ) : ℝ :=
  -deriv (deriv H) contact*(beta-contact)^2/(2*theta beta contact xi)

theorem hasDerivAt_fractionInput (beta xi u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fractionInput beta xi) ((beta-xi)/u^2) u := by
  have h := (hasDerivAt_const u beta).sub
    ((hasDerivAt_const u (beta-xi)).div (hasDerivAt_id u) hu)
  convert h using 1
  · rfl
  · dsimp
    ring

theorem hasDerivAt_fractionValue (H : ℝ → ℝ) (a beta xi u : ℝ) (hu : u ≠ 0)
    (hH : DifferentiableAt ℝ H (fractionInput beta xi u)) :
    HasDerivAt (fractionValue H a beta xi)
      (tangentResidual H a beta (fractionInput beta xi u)) u := by
  have h := (((hasDerivAt_const u 1).sub (hasDerivAt_id u)).mul_const (a*beta)).add
    ((hasDerivAt_id u).mul (hH.hasDerivAt.comp u (hasDerivAt_fractionInput beta xi u hu)))
  convert h using 1
  · ext w
    dsimp [fractionValue,Function.comp_def]
    ring
  · dsimp [tangentResidual,fractionInput]
    field_simp [hu]
    ring

theorem hasDerivAt_tangentResidual (H : ℝ → ℝ) (a beta y : ℝ)
    (hH : DifferentiableAt ℝ H y) (hD : DifferentiableAt ℝ (deriv H) y) :
    HasDerivAt (tangentResidual H a beta) ((beta-y)*deriv (deriv H) y) y := by
  have h := (hH.hasDerivAt.add
    (((hasDerivAt_const y beta).sub (hasDerivAt_id y)).mul hD.hasDerivAt)).sub_const (a*beta)
  convert h using 1
  · rfl
  · dsimp
    ring

theorem fractionInput_reference (beta contact : ℝ) : fractionInput beta contact 1=contact := by
  unfold fractionInput
  ring

theorem contDiffAt_fractionValue (H : ℝ → ℝ) (a beta xi u : ℝ) (hu : u ≠ 0)
    (hH : ContDiffAt ℝ 3 H (fractionInput beta xi u)) :
    ContDiffAt ℝ 3 (fractionValue H a beta xi) u := by
  have hi : ContDiffAt ℝ 3 (fractionInput beta xi) u :=
    contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hu)
  exact (((contDiffAt_const.sub contDiffAt_id).mul contDiffAt_const).mul contDiffAt_const).add
    (contDiffAt_id.mul (hH.comp u hi))

theorem deriv_reference_zero (H : ℝ → ℝ) (a beta contact : ℝ)
    (hH : ContDiffAt ℝ 3 H contact)
    (ht : H contact + (beta - contact) * deriv H contact = a * beta) :
    deriv (fractionValue H a beta contact) 1=0 := by
  have hd : DifferentiableAt ℝ H (fractionInput beta contact 1) := by
    rw [fractionInput_reference]
    exact hH.differentiableAt (by norm_num)
  rw [(hasDerivAt_fractionValue H a beta contact 1 one_ne_zero hd).deriv,
    fractionInput_reference,tangentResidual,ht]
  ring

theorem deriv2_reference (H : ℝ → ℝ) (a beta contact : ℝ)
    (hH : ContDiffAt ℝ 3 H contact) :
    deriv (deriv (fractionValue H a beta contact)) 1=
      (beta-contact)^2*deriv (deriv H) contact := by
  have hD : DifferentiableAt ℝ (deriv H) contact :=
    (hH.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hHdiff : DifferentiableAt ℝ H contact := hH.differentiableAt (by norm_num)
  have hevent : ∀ᶠ y in 𝓝 contact, DifferentiableAt ℝ H y :=
    (hH.eventually (by norm_num)).mono (fun _ h => h.differentiableAt (by norm_num))
  have hinput := (hasDerivAt_fractionInput beta contact 1 one_ne_zero).continuousAt
  change Tendsto (fractionInput beta contact) (𝓝 (1:ℝ)) (𝓝 (fractionInput beta contact 1)) at hinput
  rw [fractionInput_reference] at hinput
  have hnear : ∀ᶠ u in 𝓝 (1:ℝ), DifferentiableAt ℝ H (fractionInput beta contact u) :=
    hinput hevent
  have hune : ∀ᶠ u in 𝓝 (1:ℝ), u ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have heq : deriv (fractionValue H a beta contact) =ᶠ[𝓝 (1:ℝ)]
      fun u => tangentResidual H a beta (fractionInput beta contact u) := by
    filter_upwards [hnear,hune] with u hu hun
    exact (hasDerivAt_fractionValue H a beta contact u hun hu).deriv
  have hres := hasDerivAt_tangentResidual H a beta contact hHdiff hD
  have hres' : HasDerivAt (tangentResidual H a beta)
      ((beta-contact)*deriv (deriv H) contact) (fractionInput beta contact 1) := by
    simpa only [fractionInput_reference] using hres
  have hcomp : HasDerivAt
      (fun u => tangentResidual H a beta (fractionInput beta contact u))
      (((beta-contact)*deriv (deriv H) contact)*((beta-contact)/1^2)) 1 := by
    have hh := hres'.comp 1 (hasDerivAt_fractionInput beta contact 1 one_ne_zero)
    convert! hh using 1
  have hh := (hcomp.congr_of_eventuallyEq heq).deriv
  rw [hh]
  ring

/-- Exact dilation is the reason compact-input uniformity needs only one
local reference Taylor theorem. The total real division convention at u=0
is included algebraically. -/
theorem fractionValue_dilation (H : ℝ → ℝ) (a beta contact xi u : ℝ)
    (hcb : contact < beta) (hxb : xi < beta) :
    fractionValue H a beta xi u=a*beta+theta beta contact xi*
      (fractionValue H a beta contact (u/theta beta contact xi)-a*beta) := by
  have ht : theta beta contact xi ≠ 0 :=
    (div_pos (sub_pos.mpr hxb) (sub_pos.mpr hcb)).ne'
  have hcap : (beta-contact)*theta beta contact xi=beta-xi := by
    unfold theta
    field_simp [(sub_pos.mpr hcb).ne']
  by_cases hu : u=0
  · simp [hu,fractionValue]
  have hi : fractionInput beta contact (u/theta beta contact xi)=fractionInput beta xi u := by
    unfold fractionInput
    field_simp [hu,ht]
    nlinarith [hcap]
  rw [fractionValue,fractionValue,hi]
  field_simp [ht]
  ring

theorem fractionValue_theta (H : ℝ → ℝ) (a beta contact xi : ℝ)
    (hcb : contact < beta) (hxb : xi < beta)
    (ht : H contact + (beta - contact) * deriv H contact = a * beta) :
    fractionValue H a beta xi (theta beta contact xi)=contactLine H a beta contact xi := by
  rw [fractionValue,fractionInput_theta beta contact xi hcb hxb]
  unfold theta contactLine
  field_simp [(sub_pos.mpr hcb).ne']
  nlinarith

theorem coefficient_pos (H : ℝ → ℝ) (beta contact xi : ℝ)
    (hcb : contact < beta) (hxb : xi < beta) (hneg : deriv (deriv H) contact < 0) :
    0 < coefficient H beta contact xi := by
  unfold coefficient
  exact div_pos (mul_pos (neg_pos.mpr hneg) (sq_pos_of_pos (sub_pos.mpr hcb)))
    (mul_pos (by norm_num) (div_pos (sub_pos.mpr hxb) (sub_pos.mpr hcb)))

theorem coefficient_le (H : ℝ → ℝ) (beta contact xi U : ℝ)
    (hcb : contact < beta) (hU : U < beta) (hxiU : xi ≤ U)
    (hneg : deriv (deriv H) contact ≤ 0) :
    coefficient H beta contact xi ≤ coefficient H beta contact U := by
  have htU : 0 < theta beta contact U := div_pos (sub_pos.mpr hU) (sub_pos.mpr hcb)
  have ht : theta beta contact U ≤ theta beta contact xi :=
    div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hcb).le
  unfold coefficient
  apply div_le_div_of_nonneg_left
    (mul_nonneg (neg_nonneg.mpr hneg) (sq_nonneg _)) (mul_pos (by norm_num) htU)
  nlinarith

/-- Uniform local cubic remainder with the manuscript's explicit coefficient
Q=-H''(contact)*(beta-contact)^2/(2 theta), derived on every compact interval
below `beta` from `C³` regularity at the contact. -/
theorem uniform_cubic (H : ℝ → ℝ) (a beta contact L U : ℝ)
    (hH : ContDiffAt ℝ 3 H contact) (hcb : contact < beta)
    (ht : H contact + (beta - contact) * deriv H contact = a * beta)
    (hU : U < beta) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ xi ∈ Set.Icc L U, ∀ u : ℝ,
      |u-theta beta contact xi| < δ →
      |fractionValue H a beta xi u-contactLine H a beta contact xi+
        coefficient H beta contact xi*(u-theta beta contact xi)^2| ≤
          C*|u-theta beta contact xi|^3 := by
  have hfr : ContDiffAt ℝ 3 (fractionValue H a beta contact) 1 := by
    apply contDiffAt_fractionValue H a beta contact 1 one_ne_zero
    rwa [fractionInput_reference]
  obtain ⟨δ0,hδ0,C0,hC0,hbound⟩ := C149.QubitAllocationTaylor.local_cubic_of_contDiffAt
    hfr (deriv_reference_zero H a beta contact hH ht)
  have htU : 0 < theta beta contact U := div_pos (sub_pos.mpr hU) (sub_pos.mpr hcb)
  refine ⟨δ0*theta beta contact U,mul_pos hδ0 htU,C0/(theta beta contact U)^2,by positivity,?_⟩
  intro xi hxi u hu
  have hxb : xi < beta := hxi.2.trans_lt hU
  have hθ : 0 < theta beta contact xi := div_pos (sub_pos.mpr hxb) (sub_pos.mpr hcb)
  have hθU : theta beta contact U ≤ theta beta contact xi :=
    div_le_div_of_nonneg_right (by linarith [hxi.2]) (sub_pos.mpr hcb).le
  have hclose : |u-theta beta contact xi| ≤ δ0*theta beta contact xi :=
    hu.le.trans (mul_le_mul_of_nonneg_left hθU hδ0.le)
  have hquot : |u/theta beta contact xi-1|=|u-theta beta contact xi|/theta beta contact xi := by
    rw [div_sub_one hθ.ne',abs_div,abs_of_pos hθ]
  have hb := hbound (u/theta beta contact xi) (by rw [hquot]; exact (div_le_iff₀ hθ).mpr hclose)
  have hrem : fractionValue H a beta xi u-contactLine H a beta contact xi+
        coefficient H beta contact xi*(u-theta beta contact xi)^2=
      theta beta contact xi*(fractionValue H a beta contact (u/theta beta contact xi)-
        fractionValue H a beta contact 1-
        (deriv (deriv (fractionValue H a beta contact)) 1/2)*(u/theta beta contact xi-1)^2) := by
    rw [fractionValue_dilation H a beta contact xi u hcb hxb,
      ← fractionValue_theta H a beta contact xi hcb hxb ht,
      fractionValue_dilation H a beta contact xi (theta beta contact xi) hcb hxb,
      div_self hθ.ne',deriv2_reference H a beta contact hH]
    unfold coefficient
    field_simp [hθ.ne']
    ring
  rw [hrem,abs_mul,abs_of_pos hθ]
  calc
    theta beta contact xi*|fractionValue H a beta contact (u/theta beta contact xi)-
      fractionValue H a beta contact 1-
      (deriv (deriv (fractionValue H a beta contact)) 1/2)*(u/theta beta contact xi-1)^2|
      ≤ theta beta contact xi*(C0*|u/theta beta contact xi-1|^3) :=
        mul_le_mul_of_nonneg_left hb hθ.le
    _ = (C0/(theta beta contact xi)^2)*|u-theta beta contact xi|^3 := by
      rw [hquot]
      field_simp [hθ.ne']
    _ ≤ (C0/(theta beta contact U)^2)*|u-theta beta contact xi|^3 := by
      apply mul_le_mul_of_nonneg_right ?_ (by positivity)
      apply div_le_div_of_nonneg_left hC0 (sq_pos_of_pos htU)
      nlinarith

end C149.GeneralAllocationTaylor
