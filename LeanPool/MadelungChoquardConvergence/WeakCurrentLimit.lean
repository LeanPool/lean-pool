/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.NeighborMomentum

/-! # A scaled weak-current estimate from the native neighbor energy -/

@[expose] public section

namespace C19Madelung

open Complex LeanDirac C19SchrodingerPoisson Stage1Native.SharedAction
open LeanGauge.Matter (cross)
noncomputable section

/-- Oriented phase pairing of the exterior-area field along one bond. -/
def phaseBond (w : Profile CubicSite) (i : CubicSite) (d : C19Neighbor) : ℝ :=
  cross (w i) (edge w i d)

theorem areaCurrent_eq_phaseBond (w : Profile CubicSite) (i : CubicSite) (d : C19Neighbor) :
    areaCurrent w i d = (2 * c19Weight d / 361) * phaseBond w i d := by
  have hzero : cross (w i) (w i) = 0 := by
    simp [cross, Complex.mul_im]
    ring
  unfold areaCurrent phaseBond
  congr 1
  have hd : cross (w i) (edge w i d) =
      cross (w i) (w (infiniteC19.neighbor i d)) - cross (w i) (w i) := by
    simp only [edge, edgeDifference, cross, mul_sub, sub_im]
  rw [hd, hzero, sub_zero]

/-- Subtract bond currents while retaining the derivative on a difference
profile. This avoids subtracting two noisy endpoint values after scaling. -/
theorem phaseBond_sub (w r : Profile CubicSite) (i : CubicSite) (d : C19Neighbor) :
    phaseBond w i d - phaseBond r i d =
      cross (w i) (edge (fun j => w j - r j) i d) +
      cross (w i - r i) (edge r i d) := by
  simp [phaseBond, edge, edgeDifference, cross, Complex.mul_im]
  ring

private theorem abs_phaseBond_sub_le (w r : Profile CubicSite) (i : CubicSite)
    (d : C19Neighbor) :
    |phaseBond w i d - phaseBond r i d| ≤
      ‖w i‖ * ‖edge (fun j => w j - r j) i d‖ + ‖w i - r i‖ * ‖edge r i d‖ := by
  rw [phaseBond_sub]
  exact (abs_add_le _ _).trans (add_le_add (abs_cross_le _ _) (abs_cross_le _ _))

/-- The strong lattice square bound on the current difference. Its two factors
control the bond error and the value error independently. -/
theorem bondCurrent_error_of_area_bounds {w r : Profile CubicSite} {F G X Y : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hw : ∀ i, ‖w i‖ ≤ F)
    (hr : ∀ i d, ‖edge r i d‖ ≤ G)
    (hX : SpatialBound 2 (fun i => w i - r i) X)
    (hY : BondBound 2 (fun i => w i - r i) Y) (d : C19Neighbor) :
    SpatialBound 2 (fun i => ((phaseBond w i d - phaseBond r i d : ℝ) : ℂ))
      (F * Y + G * X) := by
  have h₁ := (hY d).mul_const (F : ℂ)
  have h₂ := hX.mul_const (G : ℂ)
  rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hF] at h₁
  rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hG] at h₂
  refine SpatialBound.sq_of_norm_add h₁ h₂ ?_
  intro i
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hF, abs_of_nonneg hG]
  apply (abs_phaseBond_sub_le w r i d).trans
  rw [mul_comm ‖w i - r i‖ ‖edge r i d‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hr i d) (norm_nonneg _))

/-- Uniform-in-space square norm of the actual area-current error given the
incoming energy and a slow Lipschitz reference. The χ value and spatial error
both occur in the area estimates. -/
theorem incoming_controls_bond_current {h ε : ℝ} {z : ℂ}
    {p c : ℕ → Profile CubicSite} {n : ℕ} {K M F G : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hM : 0 < M) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hin : IncomingEnergyBounds h ε z p c n K)
    (a b : Profile CubicSite)
    (ha : SpatialBound 3 a (M * ε)) (hb : ∀ i, ‖b i - 19 + c (n + 1) i‖ ≤ ε ^ 2)
    (hw : ∀ i, ‖(b i + c (n + 1) i) * (a i + p (n + 1) i)‖ ≤ F * ε ^ 2)
    (hr : ∀ i d, ‖edge (fun j => b j * a j) i d‖ ≤ G * ε ^ 3)
    (d : C19Neighbor) :
    let w := fun i => (b i + c (n + 1) i) * (a i + p (n + 1) i)
    let r := fun i => b i * a i
    SpatialBound 2 (fun i => ((phaseBond w i d - phaseBond r i d : ℝ) : ℂ))
      ((F * (104 + 30 * M) + G * (40 + 15 * M)) * ε ^ 2 * K) := by
  intro w r
  obtain ⟨hX, hY⟩ := incoming_controls_area_error he he₁ hM hin a b ha hb
  have ht := bondCurrent_error_of_area_bounds (w := w) (r := r)
    (by positivity : 0 ≤ F * ε ^ 2) (by positivity : 0 ≤ G * ε ^ 3) hw hr hX hY d
  rw [show F * ε ^ 2 * ((104 + 30 * M) * K) + G * ε ^ 3 * ((40 + 15 * M) * K / ε) =
      (F * (104 + 30 * M) + G * (40 + 15 * M)) * ε ^ 2 * K by field_simp [he.ne']] at ht
  exact ht

/-- A finite spatial test pairs with a lattice square norm. Stating the test
norm explicitly covers compact windows and general localized test weights. -/
theorem abs_test_sum_le {f test : CubicSite → ℝ} {F H : ℝ}
    (hf : SpatialBound 2 (fun i => (f i : ℂ)) F)
    (ht : SpatialBound 2 (fun i => (test i : ℂ)) H) (s : Finset CubicSite) :
    |∑ i ∈ s, test i * f i| ≤ H * F := by
  have h₁ := ht.2 s
  have h₂ := hf.2 s
  simp only [Complex.norm_real, Real.norm_eq_abs] at h₁ h₂
  have hs₁ : Real.sqrt (∑ i ∈ s, |test i|^2) ≤ H := by
    simpa only [Real.sqrt_sq ht.1] using Real.sqrt_le_sqrt h₁
  have hs₂ : Real.sqrt (∑ i ∈ s, |f i|^2) ≤ F := by
    simpa only [Real.sqrt_sq hf.1] using Real.sqrt_le_sqrt h₂
  calc
    _ ≤ ∑ i ∈ s, |test i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |test i| * |f i| := by simp only [abs_mul]
    _ ≤ Real.sqrt (∑ i ∈ s, |test i|^2) * Real.sqrt (∑ i ∈ s, |f i|^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := mul_le_mul hs₁ hs₂ (Real.sqrt_nonneg _) ht.1

/-- At mesh t², the volume factor is t⁶ and the single-bond phase current
uses scale t¹⁰. An incoming energy norm of order t⁵ controls the tested
scaled current to order t². The proof works for moving reference histories. -/
theorem incoming_controls_scaled_weak_current {h t : ℝ} {z : ℂ}
    {p c : ℕ → Profile CubicSite} {n : ℕ} {L M F G H : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hM : 0 < M) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hin : IncomingEnergyBounds h (t ^ 2) z p c n (L * t ^ 5))
    (a b : Profile CubicSite) (ha : SpatialBound 3 a (M * t ^ 2))
    (hb : ∀ i, ‖b i - 19 + c (n + 1) i‖ ≤ (t ^ 2) ^ 2)
    (hw : ∀ i, ‖(b i + c (n + 1) i) * (a i + p (n + 1) i)‖ ≤ F * (t ^ 2) ^ 2)
    (hr : ∀ i d, ‖edge (fun j => b j * a j) i d‖ ≤ G * (t ^ 2) ^ 3)
    (test : CubicSite → ℝ) (hTest : SpatialBound 2 (fun i => (test i : ℂ)) (H / t ^ 3))
    (s : Finset CubicSite) (d : C19Neighbor) :
    let w := fun i => (b i + c (n + 1) i) * (a i + p (n + 1) i)
    let r := fun i => b i * a i
    |(t ^ 6 / t ^ 10) * ∑ i ∈ s, test i * (phaseBond w i d - phaseBond r i d)| ≤
      H * (F * (104 + 30 * M) + G * (40 + 15 * M)) * L * t ^ 2 := by
  intro w r
  have hε₁ : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht₁ 2
  have hj := incoming_controls_bond_current (sq_pos_of_pos ht) hε₁ hM hF hG
    hin a b ha hb hw hr d
  change SpatialBound 2 (fun i => ((phaseBond w i d - phaseBond r i d : ℝ) : ℂ)) _ at hj
  have h := abs_test_sum_le hj hTest s
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 6 / t ^ 10)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp [ht.ne']

end
end C19Madelung
