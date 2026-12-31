/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.TimeModes
public import LeanPool.C19Core.Extensions.CoarseGraining.CarrierRotation

/-! # What the density readout measures -/
@[expose] public section
namespace C19Jeans

open BigOperators C19Core.CoarseGraining LeanDirac Complex
noncomputable section

variable {Site : Type}

/-- Recombine the radial and angular matter tangent into its complex amplitude. -/
def complexMatter (u : Components ℝ) : ℂ := ⟨u.matterRadial, u.matterAngular⟩
/-- Recombine the radial and angular regulator tangent into its complex amplitude. -/
def complexChi (u : Components ℝ) : ℂ := ⟨u.chiRadial, u.chiAngular⟩

/-- A background amplitude plus a spatial ripple with a real strength parameter. -/
def affineWave (p : ℝ) (φ : Site → ℝ) (v : ℂ) (x : ℝ) (i : Site) : ℂ :=
  (p:ℂ) + (x:ℂ)*(v*(φ i:ℂ))

@[simp] theorem affine_wave_zero (p : ℝ) (φ : Site → ℝ) (v : ℂ) :
    affineWave p φ v 0 = fun _ => (p : ℂ) := by
  funext i
  simp [affineWave]

theorem affine_wave_derivative (p : ℝ) (φ : Site → ℝ) (v : ℂ) (i : Site) :
    HasDerivAt (fun x => affineWave p φ v x i) (v*(φ i:ℂ)) 0 := by
  simpa [affineWave] using
    (((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const (v*(φ i:ℂ))).const_add (p:ℂ)

/-- Read a matter-density derivative from a mode tangent at the rotating background. -/
theorem matter_density_from_tangent {b : ℝ} (hb : Background b) (n : ℕ)
    {a : ℝ → ℂ} {v : ℂ} {s : ℝ} (h₀ : a 0 = (matterAmplitude b : ℂ))
    (ha : HasDerivAt a (v * (s : ℂ)) 0) :
    HasDerivAt (fun x => normSq (carrier b ^ n * a x)) (2 * matterAmplitude b * v.re * s) 0 := by
  have hn : normSq (carrier b ^ n) = 1 := by rw [map_pow, carrier_unit hb, one_pow]
  simp_rw [normSq_mul, hn, one_mul]
  simpa only [h₀, population_real_mode] using population_derivative ha

/-- Density is measured by the native onsite Ψ population. Carrier phase does not change it. -/
theorem matter_density_derivative {b : ℝ} (hb : Background b) (φ : Site → ℝ)
    (i : Site) (v : ℂ) (n : ℕ) :
    HasDerivAt (fun x => normSq (carrier b ^ n * affineWave (matterAmplitude b) φ v x i))
      (2*matterAmplitude b*v.re*φ i) 0 := by
  exact matter_density_from_tangent hb n (congrFun (affine_wave_zero _ _ _) i)
    (affine_wave_derivative _ φ v i)

/-- Differentiate the polarized forces along a mode tangent at the rotating background. -/
theorem ripple_force_derivative {g : C19Lattice Site} {b k : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) {a c : ℝ → Site → ℂ} {u v : ℂ}
    (ha₀ : a 0 = fun _ => (matterAmplitude b : ℂ))
    (hc₀ : c 0 = fun _ => (chiAmplitude b : ℂ))
    (ha : ∀ j, HasDerivAt (fun x => a x j) (u * (φ j : ℂ)) 0)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (v * (φ j : ℂ)) 0) (i : Site) :
    HasDerivAt (fun x => polarizedPsiForce g (a x) (c x) (fun _ => 0) i)
      (psiRippleForce b k u v * φ i) 0 ∧
    HasDerivAt (fun x => polarizedChiForce g (a x) (c x) (fun _ => 0) i)
      (chiRippleForce b k u v * φ i) 0 := by
  obtain ⟨hpsi, hchi, _⟩ := polarized_force_derivative g
    (a := a) (b := c) (c := fun _ _ => 0) (t := 0)
    ha hc (fun _ => hasDerivAt_const 0 (0 : ℂ)) i
  rw [ha₀, hc₀, psi_variation_mode hb hm] at hpsi
  rw [ha₀, hc₀, chi_variation_mode hb hm] at hchi
  exact ⟨hpsi, hchi⟩

theorem force_derivative_in_mode {g : C19Lattice Site} {b k : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) (u v : ℂ) (i : Site) :
    let a := affineWave (matterAmplitude b) φ u
    let c := affineWave (chiAmplitude b) φ v
    HasDerivAt (fun x => polarizedPsiForce g (a x) (c x) (fun _ => 0) i)
      (psiRippleForce b k u v * φ i) 0 ∧
    HasDerivAt (fun x => polarizedChiForce g (a x) (c x) (fun _ => 0) i)
      (chiRippleForce b k u v * φ i) 0 := by
  exact ripple_force_derivative hb hm (affine_wave_zero _ φ u) (affine_wave_zero _ φ v)
    (affine_wave_derivative _ φ u) (affine_wave_derivative _ φ v) i

/-- Residual of the exact centered matter equation in the carrier frame. -/
def psiResidual (g : C19Lattice Site) (b : ℝ) (a c : ℕ → Site → ℂ) (n : ℕ) (i : Site) : ℂ :=
  carrier b*(a (n + 2) i-a (n + 1) i)-star (carrier b)*(a (n + 1) i-a n i) -
    (timeStep:ℂ)^2*(polarizedPsiForce g (a (n + 1)) (c (n + 1)) (fun _ => 0) i+
      (restRate b:ℂ)*a (n + 1) i)

/-- Residual of the exact centered regulator equation in the carrier frame. -/
def chiResidual (g : C19Lattice Site) (c a : ℕ → Site → ℂ) (n : ℕ) (i : Site) : ℂ :=
  c (n + 2) i - 2*c (n + 1) i + c n i -
    (timeStep:ℂ)^2*polarizedChiForce g (a (n + 1)) (c (n + 1)) (fun _ => 0) i

theorem native_residual_zero [Fintype Site] (g : C19Lattice Site) {b : ℝ}
    (hb : Background b) (a c : ℕ → Site → ℂ) (n : ℕ) (i : Site)
    (h : LeanGauge.advance timeStep (c19Bond g) (carrierLayer (carrier b ^ n) (layer (a n) (c n)))
      (carrierLayer (carrier b ^ (n + 1)) (layer (a (n + 1)) (c (n + 1)))) =
        carrierLayer (carrier b ^ (n + 2)) (layer (a (n + 2)) (c (n + 2)))) :
    psiResidual g b a c n i = 0 ∧ chiResidual g c a n i = 0 := by
  have ha := (native_carrier_removed_pair g timeStep (restRate b) (carrier_stable hb)
    n _ _ _ h i 0).1
  have hc := (native_carrier_removed_pair g timeStep (restRate b) (carrier_stable hb)
    n _ _ _ h i 1).2
  unfold layer at ha hc
  rw [vectorLayer_stateOfLayer, polarized_vector_force] at ha hc
  exact ⟨sub_eq_zero.mpr ha, sub_eq_zero.mpr hc⟩

theorem mode_tangent_residual {b k : ℝ} (u : ℕ → Components ℝ) (n : ℕ)
    (h : RippleRows b k u n) :
    let a := fun j => complexMatter (u j)
    let c := fun j => complexChi (u j)
    carrier b*(a (n + 2)-a (n + 1))-star (carrier b)*(a (n + 1)-a n) -
      (timeStep:ℂ)^2*(psiRippleForce b k (a (n + 1)) (c (n + 1)) +
        (restRate b:ℂ)*a (n + 1)) = 0 ∧
    c (n + 2)-2*c (n + 1)+c n -
      (timeStep:ℂ)^2*chiRippleForce b k (a (n + 1)) (c (n + 1)) = 0 := by
  obtain ⟨ha, hs, hc, he⟩ := h
  dsimp only
  constructor
  · rw [centered_carrier_split]
    apply Complex.ext
    · simp [complexMatter, complexChi, Complex.mul_re, Complex.mul_im, psiRippleForce,
        carrier_re, pow_two]
      unfold FirstDifference SecondDifference at ha
      linear_combination ha
    · simp [complexMatter, complexChi, Complex.mul_re, Complex.mul_im, psiRippleForce,
        carrier_re, pow_two]
      unfold FirstDifference SecondDifference at hs
      linear_combination hs
  · apply Complex.ext
    · simp [complexMatter, complexChi, Complex.mul_re, Complex.mul_im, chiRippleForce, pow_two]
      unfold SecondDifference at hc
      linear_combination hc
    · simp [complexMatter, complexChi, Complex.mul_re, Complex.mul_im, chiRippleForce, pow_two]
      unfold SecondDifference at he
      linear_combination he

/-- An infinitesimal ripple satisfies the derivatives of both exact rotating native residuals. -/
theorem native_ripple_tangent {g : C19Lattice Site} {b k : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) (u : ℕ → Components ℝ) (n : ℕ)
    (ht : RippleRows b k u n) (i : Site) :
    let a := fun x j => affineWave (matterAmplitude b) φ (complexMatter (u j)) x
    let c := fun x j => affineWave (chiAmplitude b) φ (complexChi (u j)) x
    HasDerivAt (fun x => psiResidual g b (a x) (c x) n i) 0 0 ∧
      HasDerivAt (fun x => chiResidual g (c x) (a x) n i) 0 0 := by
  dsimp only
  have a (j : ℕ) := affine_wave_derivative (matterAmplitude b) φ (complexMatter (u j)) i
  have c (j : ℕ) := affine_wave_derivative (chiAmplitude b) φ (complexChi (u j)) i
  obtain ⟨fa, fc⟩ := force_derivative_in_mode hb hm
    (complexMatter (u (n + 1))) (complexChi (u (n + 1))) i
  obtain ⟨ea, ec⟩ := mode_tangent_residual u n ht
  dsimp only at ea ec
  have da := (((a (n + 2)).sub (a (n + 1))).const_mul (carrier b)).sub
      (((a (n + 1)).sub (a n)).const_mul (star (carrier b)))
  have da' := da.sub ((fa.add ((a (n + 1)).const_mul (restRate b:ℂ))).const_mul ((timeStep:ℂ)^2))
  have dc := (((c (n + 2)).sub ((c (n + 1)).const_mul 2)).add (c n)).sub
    (fc.const_mul ((timeStep:ℂ)^2))
  constructor
  · convert da' using 1
    · rfl
    · linear_combination -(φ i:ℂ)*ea
  · convert dc using 1
    · rfl
    · linear_combination -(φ i:ℂ)*ec

end
end C19Jeans
