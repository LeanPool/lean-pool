/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Thick

/-!
# `FinOrb.GaussBonnet` from the hyperbolic area of the plane without finitely many points

A holomorphic covering `p : ℍ → Y` is a local isometry from `|dz| / Im z` to `λ_Y |dz|`
(`lam_dh`). So a measurable set on which `p` is injective has the area of its image (`volume_eq`),
which is at most the area of `Y`.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real UpperHalfPlane ENNReal

namespace MLC.Gauss
open MLC.FinOrb

variable {Y : Set ℂ} {p : ℍ → ℂ}

/-- the covering is a local isometry -/
lemma lam_dh (h : Cov Y p) (hY : IsOpen Y) (z : ℍ) :
    Cusp.lam Y (p z) * ‖dh p z‖ = 1 / z.im :=
  by
  have h1 := (Cov.univ h z).lam_mul hY (mem_ball_self one_pos)
  have h2 : HasDerivAt (disk p z) (dh p z * (2 * I * z.im)) 0 :=
    by
    have h3 : HasDerivAt (p ∘ UpperHalfPlane.ofComplex) (dh p z) (cay z 0) := by
      rw [cay_zero]; exact h.hol.hd z
    exact h3.comp 0 (hd_cay z)
  have hz := z.im_pos
  rw [disk_zero, h2.deriv, norm_zero, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg hz.le] at h1
  rw [eq_div_iff hz.ne']
  norm_num at h1
  linarith

/-- the area of a set on which the covering is injective is the area of its image -/
theorem volume_eq (h : Cov Y p) (hY : IsOpen Y) {E : Set ℍ} (hE : MeasurableSet E)
    (hi : InjOn p E) : volume E = ∫⁻ w in p '' E, ENNReal.ofReal (Cusp.lam Y w ^ 2) :=
  by
  set G := p ∘ UpperHalfPlane.ofComplex
  have hG : ∀ z : ℍ, G z = p z := fun z => by simp [G]
  set M : Set ℂ := (↑) '' E
  have hM : MeasurableSet M :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 hE
  have hGM : p '' E = G '' M := by rw [image_image]; exact image_congr fun z _ => (hG z).symm
  have hinj : InjOn G M := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hG, hG] at h
    rw [hi hz hw h]
  rw [UpperHalfPlane.volume_eq_lintegral, hGM,
    Cusp.lintegral_image_holo hM (by rintro _ ⟨z, _, rfl⟩; exact h.hol z) hinj]
  refine setLIntegral_congr_fun hM ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 := lam_dh h hY z
  beta_reduce
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, hG, mul_comm ‖_‖,
    show deriv G z = dh p z from rfl, h1, ENNReal.ofReal, ENNReal.coe_inj, ← NNReal.coe_inj,
    Real.coe_toNNReal _ (by positivity)]
  push_cast
  rw [UpperHalfPlane.coe_im, Real.norm_of_nonneg z.im_pos.le]

/-- **`GaussBonnet`** from the bound `≤` for the area -/
theorem gaussBonnet
    (hA :
      ∀ E : Finset ℂ,
        (E : Set ℂ).Nontrivial →
          ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (Cusp.lam (E : Set ℂ)ᶜ z ^ 2) ≤
            ENNReal.ofReal (2 * π * (E.card - 1))) :
    GaussBonnet := fun S hS p hp E hE hi =>
  by
  rw [volume_eq hp S.finite_toSet.isClosed.isOpen_compl hE hi]
  exact
    (lintegral_mono_set (by rintro _ ⟨z, _, rfl⟩; exact hp.maps z)).trans
      (hA S (by rwa [Finset.nontrivial_coe, ← Finset.one_lt_card_iff_nontrivial]))

end MLC.Gauss
