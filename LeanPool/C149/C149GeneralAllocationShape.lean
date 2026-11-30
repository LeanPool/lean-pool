/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralAllocationQuantization

/-! Generic global fraction shape from one concave scalar interval and the
actual product tail. This avoids a new piecewise derivative-gluing proof for
the allocation relaxation. The contact tangent is derived from concavity. -/

@[expose] public section


noncomputable section
namespace C149.GeneralAllocationShape
open C149.GeneralAllocationAdjacent C149.GeneralAllocationTaylor
open C149.GeneralAllocationQuantization

theorem tangent_of_concave (H : ℝ → ℝ) (ys contact lambda : ℝ)
    (hconc : ConcaveOn ℝ (Set.Icc 0 ys) H) (hc : contact ∈ Set.Icc 0 ys)
    (hd : HasDerivAt H lambda contact) :
    ∀ y ∈ Set.Icc 0 ys, H y ≤ H contact+lambda*(y-contact) := by
  intro y hy
  rcases lt_trichotomy y contact with h | h | h
  · have hs := hconc.le_slope_of_hasDerivAt hy hc h hd
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · subst y
    simp
  · have hs := hconc.slope_le_of_hasDerivAt hc hy h hd
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

/-- The exact perspective Jensen inequality, proved directly for the source
real-fraction input and value. No concavity of an unrelated model is used. -/
theorem fraction_jensen (H : ℝ → ℝ) (a beta xi ys u v r s w : ℝ)
    (hconc : ConcaveOn ℝ (Set.Icc 0 ys) H)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hyu : fractionInput beta xi u ∈ Set.Icc 0 ys)
    (hyv : fractionInput beta xi v ∈ Set.Icc 0 ys)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1) (he : w = r * u + s * v) :
    r*fractionValue H a beta xi u+s*fractionValue H a beta xi v ≤
      fractionValue H a beta xi w := by
  have hru : 0 ≤ r*u/w := div_nonneg (mul_nonneg hr hu.le) hw.le
  have hsv : 0 ≤ s*v/w := div_nonneg (mul_nonneg hs hv.le) hw.le
  have hweights : r*u/w+s*v/w=1 := by
    rw [←add_div,div_eq_iff hw.ne']
    linarith
  have harg : (r*u/w)*fractionInput beta xi u+(s*v/w)*fractionInput beta xi v=
      fractionInput beta xi w := by
    unfold fractionInput
    field_simp [hu.ne',hv.ne',hw.ne']
    nlinarith [congrArg (fun z : ℝ => z*(beta-xi)) hrs,
      congrArg (fun z : ℝ => z*beta) he]
  have hh := hconc.2 hyu hyv hru hsv hweights
  simp only [smul_eq_mul] at hh
  rw [harg] at hh
  have hm := mul_le_mul_of_nonneg_left hh hw.le
  have hcancel : w*((r*u/w)*H (fractionInput beta xi u)+(s*v/w)*H (fractionInput beta xi v))=
      r*u*H (fractionInput beta xi u)+s*v*H (fractionInput beta xi v) := by
    field_simp [hw.ne']
  rw [hcancel] at hm
  dsimp [fractionValue]
  nlinarith [congrArg (fun z : ℝ => z*(a*beta)) hrs,
    congrArg (fun z : ℝ => z*(a*beta)) he]

theorem fractionValue_tangent_upper (H : ℝ → ℝ) (a beta contact lambda xi u : ℝ)
    (hu : 0 < u)
    (ht : H contact + (beta - contact) * lambda = a * beta)
    (hy : H (fractionInput beta xi u) ≤ H contact + lambda * (fractionInput beta xi u - contact)) :
    fractionValue H a beta xi u ≤ a*beta-lambda*(beta-xi) := by
  have hh := mul_le_mul_of_nonneg_left hy hu.le
  have hi : u*fractionInput beta xi u=beta*u-(beta-xi) := by
    unfold fractionInput
    field_simp [hu.ne']
  dsimp [fractionValue]
  nlinarith [congrArg (fun z : ℝ => u*z) ht,congrArg (fun z : ℝ => lambda*z) hi]

theorem fractionValue_ge_product (H : ℝ → ℝ) (a beta xi u : ℝ) (hu : 0 < u)
    (hy : a * fractionInput beta xi u ≤ H (fractionInput beta xi u)) :
    a*xi ≤ fractionValue H a beta xi u := by
  have hh := mul_le_mul_of_nonneg_left hy hu.le
  have hi : u*fractionInput beta xi u=beta*u-(beta-xi) := by
    unfold fractionInput
    field_simp [hu.ne']
  dsimp [fractionValue]
  nlinarith [congrArg (fun z : ℝ => a*z) hi]

/-- The global monotonicity required by the exact adjacent formula follows
from the true H's concavity up to its last capacity and its true product tail.
Only scalar branch facts and the actual contact are inputs. -/
theorem fractionShape_of_concave (H : ℝ → ℝ) (a beta ys contact lambda : ℝ)
    (hc0 : 0 < contact) (hcys : contact < ys) (hysb : ys < beta)
    (hconc : ConcaveOn ℝ (Set.Icc 0 ys) H) (hd : HasDerivAt H lambda contact)
    (ht : H contact + (beta - contact) * lambda = a * beta)
    (hp : ∀ y, 0 ≤ y → y ≤ beta → a * y ≤ H y)
    (htail : ∀ y, ys ≤ y → y ≤ beta → H y = a * y) :
    FractionShape H a beta contact := by
  have hc : contact ∈ Set.Icc 0 ys := ⟨hc0.le,hcys.le⟩
  have hcb : contact < beta := hcys.trans hysb
  have htan := tangent_of_concave H ys contact lambda hconc hc hd
  constructor
  · intro xi hxc hxb u v hu hyu huv hvtheta
    have hθ := (theta_mem beta contact xi hxc hxb).1
    have hv : 0 < v := hu.trans_le huv
    have hui : fractionInput beta xi u ≤ contact := by
      have hh := fractionInput_mono beta xi hxb.le hu (huv.trans hvtheta)
      rwa [fractionInput_theta beta contact xi hcb hxb] at hh
    have hyui : fractionInput beta xi u ∈ Set.Icc 0 ys := ⟨hyu,hui.trans hcys.le⟩
    have hmaxu := fractionValue_tangent_upper H a beta contact lambda xi u hu ht (htan _ hyui)
    have hFθ : fractionValue H a beta xi (theta beta contact xi)=a*beta-lambda*(beta-xi) := by
      rw [fractionValue,fractionInput_theta beta contact xi hcb hxb]
      unfold theta
      field_simp [(sub_pos.mpr hcb).ne']
      nlinarith
    by_cases he : u=theta beta contact xi
    · have hvu : v=u := le_antisymm (by simpa [he] using hvtheta) huv
      rw [hvu]
    have hgu : 0 < theta beta contact xi-u := sub_pos.mpr (lt_of_le_of_ne (huv.trans hvtheta) he)
    let r := (theta beta contact xi-v)/(theta beta contact xi-u)
    let s := (v-u)/(theta beta contact xi-u)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hvtheta) hgu.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr huv) hgu.le
    have hrs : r+s=1 := by dsimp [r,s]; field_simp [hgu.ne']; ring
    have hew : v=r*u+s*theta beta contact xi := by dsimp [r,s]; field_simp [hgu.ne']; ring
    have hh := fraction_jensen H a beta xi ys u (theta beta contact xi) r s v
      hconc hu hθ hv hyui (by rw [fractionInput_theta beta contact xi hcb hxb]; exact hc)
      hr hs hrs hew
    rw [hFθ] at hh
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hmaxu),
      congrArg (fun z : ℝ => z*fractionValue H a beta xi u) hrs]
  · intro xi hxc hxb u v htheta huv
    have hθ := (theta_mem beta contact xi hxc hxb).1
    have hu : 0 < u := hθ.trans_le htheta
    have hv : 0 < v := hu.trans_le huv
    have hui : contact ≤ fractionInput beta xi u := by
      have hh := fractionInput_mono beta xi hxb.le hθ htheta
      rwa [fractionInput_theta beta contact xi hcb hxb] at hh
    have hyu0 : 0 ≤ fractionInput beta xi u := hc0.le.trans hui
    have hvb : fractionInput beta xi v < beta := by
      unfold fractionInput
      linarith [div_pos (sub_pos.mpr hxb) hv]
    have huvb := fractionInput_mono beta xi hxb.le hu huv
    by_cases hlate : ys ≤ fractionInput beta xi v
    · have hvprod : fractionValue H a beta xi v=a*xi := by
        rw [fractionValue,htail _ hlate hvb.le]
        unfold fractionInput
        field_simp [hv.ne']
        ring
      rw [hvprod]
      exact fractionValue_ge_product H a beta xi u hu (hp _ hyu0 (huvb.trans hvb.le))
    have hyvi : fractionInput beta xi v ∈ Set.Icc 0 ys :=
      ⟨hyu0.trans huvb,le_of_not_ge hlate⟩
    have hmaxv := fractionValue_tangent_upper H a beta contact lambda xi v hv ht (htan _ hyvi)
    have hFθ : fractionValue H a beta xi (theta beta contact xi)=a*beta-lambda*(beta-xi) := by
      rw [fractionValue,fractionInput_theta beta contact xi hcb hxb]
      unfold theta
      field_simp [(sub_pos.mpr hcb).ne']
      nlinarith
    by_cases he : v=theta beta contact xi
    · have huv' : u=v := le_antisymm huv (by simpa [he] using htheta)
      rw [huv']
    have hgv : 0 < v-theta beta contact xi :=
      sub_pos.mpr (lt_of_le_of_ne (htheta.trans huv) (Ne.symm he))
    let r := (v-u)/(v-theta beta contact xi)
    let s := (u-theta beta contact xi)/(v-theta beta contact xi)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr huv) hgv.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr htheta) hgv.le
    have hrs : r+s=1 := by dsimp [r,s]; field_simp [hgv.ne']; ring
    have hew : u=r*theta beta contact xi+s*v := by dsimp [r,s]; field_simp [hgv.ne']; ring
    have hh := fraction_jensen H a beta xi ys (theta beta contact xi) v r s u
      hconc hθ hv hu (by rw [fractionInput_theta beta contact xi hcb hxb]; exact hc) hyvi
      hr hs hrs hew
    rw [hFθ] at hh
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hmaxv),
      congrArg (fun z : ℝ => z*fractionValue H a beta xi v) hrs]

end C149.GeneralAllocationShape
