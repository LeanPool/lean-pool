/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.SpatialWork

/-! # Spatial estimates for the reciprocal exterior-area force -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- An upper bound on a spatial norm, expressed on all finite subsets.
    For a positive exponent it implies summability of that norm power. -/
def SpatialBound (p : ℕ) (f : Profile CubicSite) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ s : Finset CubicSite, (∑ i ∈ s, ‖f i‖ ^ p) ≤ M ^ p

namespace SpatialBound

theorem mono {p : ℕ} {f : Profile CubicSite} {A B : ℝ}
    (hf : SpatialBound p f A) (h : A ≤ B) : SpatialBound p f B :=
  ⟨hf.1.trans h, fun s => (hf.2 s).trans (pow_le_pow_left₀ hf.1 h p)⟩

theorem site_le {p : ℕ} {f : Profile CubicSite} {A : ℝ}
    (hf : SpatialBound p f A) (hp : p ≠ 0) (i : CubicSite) : ‖f i‖ ≤ A := by
  classical
  apply le_of_pow_le_pow_left₀ hp hf.1
  simpa only [sum_singleton] using hf.2 {i}

theorem sixth_of_sq {f : Profile CubicSite} {A : ℝ} (hf : SpatialBound 2 f A) :
    SpatialBound 6 f A := by
  refine ⟨hf.1, fun s => ?_⟩
  have he (r : ℝ) : r ^ 6 = r ^ 4 * r ^ 2 := by ring
  calc
    _ ≤ ∑ i ∈ s, A ^ 4 * ‖f i‖ ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hf.site_le (by decide) i) 4) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, he A]
      exact mul_le_mul_of_nonneg_left (hf.2 s) (by positivity)

theorem mul_const {p : ℕ} {f : Profile CubicSite} {A : ℝ} (hf : SpatialBound p f A) (c : ℂ) :
    SpatialBound p (fun i => c * f i) (‖c‖ * A) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.1, fun s => ?_⟩
  simp only [norm_mul, mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (hf.2 s) (by positivity)

theorem mul_bounded_left {p : ℕ} {f g : Profile CubicSite} {A B : ℝ}
    (hA : 0 ≤ A) (hf : ∀ i, ‖f i‖ ≤ A) (hg : SpatialBound p g B) :
    SpatialBound p (fun i => f i * g i) (A * B) := by
  refine ⟨mul_nonneg hA hg.1, fun s => ?_⟩
  simp only [norm_mul, mul_pow]
  calc
    _ ≤ ∑ i ∈ s, A ^ p * ‖g i‖ ^ p :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hf i) p) (by positivity)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hg.2 s) (by positivity)

theorem sq_of_norm_add {f g v : Profile CubicSite} {A B : ℝ}
    (hf : SpatialBound 2 f A) (hg : SpatialBound 2 g B)
    (hv : ∀ i, ‖v i‖ ≤ ‖f i‖ + ‖g i‖) : SpatialBound 2 v (A + B) := by
  refine ⟨add_nonneg hf.1 hg.1, fun s => ?_⟩
  have hfg := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖f i‖) (fun i => ‖g i‖)
  have hA : Real.sqrt (∑ i ∈ s, ‖f i‖ ^ 2) ≤ A := by
    simpa only [Real.sqrt_sq hf.1] using Real.sqrt_le_sqrt (hf.2 s)
  have hB : Real.sqrt (∑ i ∈ s, ‖g i‖ ^ 2) ≤ B := by
    simpa only [Real.sqrt_sq hg.1] using Real.sqrt_le_sqrt (hg.2 s)
  have hcross := hfg.trans (mul_le_mul hA hB (Real.sqrt_nonneg _) hf.1)
  calc
    _ ≤ ∑ i ∈ s, (‖f i‖ + ‖g i‖) ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
    _ = (∑ i ∈ s, ‖f i‖ ^ 2) + 2 * (∑ i ∈ s, ‖f i‖ * ‖g i‖) +
        (∑ i ∈ s, ‖g i‖ ^ 2) := by simp only [_root_.add_sq, sum_add_distrib, mul_assoc, mul_sum]
    _ ≤ _ := by nlinarith only [hf.2 s, hg.2 s, hcross]

theorem add_sq {f g : Profile CubicSite} {A B : ℝ}
    (hf : SpatialBound 2 f A) (hg : SpatialBound 2 g B) :
    SpatialBound 2 (f + g) (A + B) :=
  sq_of_norm_add hf hg fun i => norm_add_le (f i) (g i)

private theorem sum_sq {I : Type*} (s : Finset I) (f : I → Profile CubicSite) (A : I → ℝ)
    (hf : ∀ j ∈ s, SpatialBound 2 (f j) (A j)) :
    SpatialBound 2 (∑ j ∈ s, f j) (∑ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SpatialBound]
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (hf j (mem_insert_self _ _)).add_sq (ih fun k hk => hf k (mem_insert_of_mem hk))

/-- The L3-L6 product estimate in squared norm form. -/
theorem mul_three_six {f g : Profile CubicSite} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : SpatialBound 3 f A) (hg : SpatialBound 6 g B) :
    SpatialBound 2 (fun i => f i * g i) (A * B) := by
  refine ⟨mul_nonneg hA.le hB.le, fun s => ?_⟩
  have h₃ : (∑ i ∈ s, (‖f i‖ / A) ^ 3) ≤ 1 := by
    simp only [div_pow, ← sum_div]
    exact (div_le_one (by positivity)).mpr (hf.2 s)
  have h₆ : (∑ i ∈ s, (‖g i‖ / B) ^ 6) ≤ 1 := by
    simp only [div_pow, ← sum_div]
    exact (div_le_one (by positivity)).mpr (hg.2 s)
  have young (x y : ℝ) (hx : 0 ≤ x) : (x * y) ^ 2 ≤ (2 * x ^ 3 + y ^ 6) / 3 := by
    have hh := mul_nonneg (sq_nonneg (y ^ 2 - x)) (show 0 ≤ y ^ 2 + 2 * x by positivity)
    nlinarith only [hh]
  have hm := sum_le_sum (s := s) fun i _ => young (‖f i‖ / A) (‖g i‖ / B)
    (div_nonneg (norm_nonneg _) hA.le)
  simp only [← sum_div, sum_add_distrib, ← mul_sum] at hm
  have hsum : (∑ i ∈ s, (‖f i‖ / A * (‖g i‖ / B)) ^ 2) ≤ 1 := by
    linarith only [hm, h₃, h₆]
  simp only [div_mul_div_comm, ← norm_mul, div_pow, ← sum_div] at hsum
  exact (div_le_one (by positivity)).mp hsum

theorem div_real {f : Profile CubicSite} {A r : ℝ} (hf : SpatialBound 2 f A) (hr : 0 < r) :
    SpatialBound 2 (fun i => f i / (r : ℂ)) (A / r) := by
  simpa only [div_eq_mul_inv, mul_comm _ ((r : ℂ)⁻¹), norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_comm _ r⁻¹] using hf.mul_const ((r : ℂ)⁻¹)

theorem abs_pair_sum {f g : Profile CubicSite} {A B : ℝ}
    (hf : SpatialBound 2 f A) (hg : SpatialBound 2 g B) :
    Summable (fun i => |realPair (f i) (g i)|) ∧
      (∑' i, |realPair (f i) (g i)|) ≤ A * B := by
  have h (s : Finset CubicSite) : (∑ i ∈ s, |realPair (f i) (g i)|) ≤ A * B := by
    refine (sum_le_sum fun i _ => abs_realPair_le (f i) (g i)).trans ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    exact mul_le_mul (by simpa only [Real.sqrt_sq hf.1] using Real.sqrt_le_sqrt (hf.2 s))
      (by simpa only [Real.sqrt_sq hg.1] using Real.sqrt_le_sqrt (hg.2 s))
      (Real.sqrt_nonneg _) hf.1
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) h, Real.tsum_le_of_sum_le (fun _ => abs_nonneg
    _) h⟩

end SpatialBound

/-- A uniform bound on the norm of each directed difference profile. -/
def BondBound (p : ℕ) (f : Profile CubicSite) (M : ℝ) : Prop :=
  ∀ d : C19Neighbor, SpatialBound p (fun i => edgeDifference infiniteC19 f i d) M

theorem bond_bound_from_energy {f : Profile CubicSite} {K : ℝ} (hK : 0 ≤ K)
    (hf : Summable (fun i => bondPair infiniteC19 f f i))
    (hE : (∑' i, bondPair infiniteC19 f f i) ≤ K ^ 2) : BondBound 2 f K := by
  intro d
  refine ⟨hK, fun s => ?_⟩
  refine (sum_le_sum fun i _ => ?_).trans
    ((hf.sum_le_tsum s fun i _ => native_bond_energy_nonneg f i).trans hE)
  rw [bondPair_self]
  have hw : 1 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  calc
    _ ≤ c19Weight d * ‖edgeDifference infiniteC19 f i d‖ ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ ≤ _ := single_le_sum (f := fun e => c19Weight e * ‖edgeDifference infiniteC19 f i e‖ ^ 2)
      (fun e _ => mul_nonneg (c19_weight_positive e).le (sq_nonneg _)) (mem_univ d)

theorem sixth_bound_from_energy {f : Profile CubicSite} {K : ℝ} (hK : 0 ≤ K)
    (hfar : Filter.Tendsto f Filter.cofinite (nhds 0))
    (hf : Summable (fun i => bondPair infiniteC19 f f i))
    (hE : (∑' i, bondPair infiniteC19 f f i) ≤ K ^ 2) : SpatialBound 6 f (3 * K) := by
  have hs := native_sobolev_sixth f hfar hf
  refine ⟨by positivity, fun s => ?_⟩
  calc
    _ ≤ ∑' i, ‖f i‖ ^ 6 := hs.1.sum_le_tsum s fun _ _ => by positivity
    _ ≤ 512 * (∑' i, bondPair infiniteC19 f f i) ^ 3 := hs.2
    _ ≤ 512 * (K ^ 2) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (tsum_nonneg (native_bond_energy_nonneg f)) hE 3) (by norm_num)
    _ ≤ (3 * K) ^ 6 := by
      rw [← pow_mul, mul_pow]
      norm_num only [Nat.reduceMul]
      linarith only [show 0 ≤ K ^ 6 by positivity]

theorem stencil_bound_of_bonds {f : Profile CubicSite} {A : ℝ} (hf : BondBound 2 f A) :
    SpatialBound 2 (stencil infiniteC19 f) (48 * A) := by
  have hw : ∑ d : C19Neighbor, (2 * c19Weight d : ℝ) = 48 := by
    norm_num [Fin.sum_univ_succ, c19Weight]
  have hm d := (hf d).mul_const ((2 * c19Weight d : ℝ) : ℂ)
  have hn d : ‖((2 * c19Weight d : ℝ) : ℂ)‖ = 2 * c19Weight d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by norm_num) (c19_weight_positive d).le
  have hsum := SpatialBound.sum_sq univ
    (fun d i => ((2 * c19Weight d : ℝ) : ℂ) * edgeDifference infiniteC19 f i d)
    (fun d => (2 * c19Weight d) * A) (fun d _ => by simpa only [hn d] using hm d)
  rw [← sum_mul, hw] at hsum
  have he : (∑ d : C19Neighbor, fun i => ((2 * c19Weight d : ℝ) : ℂ) *
      edgeDifference infiniteC19 f i d) = stencil infiniteC19 f := by
    funext i
    simp only [Finset.sum_apply, edgeDifference, stencil, spectralRulerForce, Complex.real_smul]
  rwa [he] at hsum

private theorem edge_product (f g : Profile CubicSite) (i : CubicSite) (d : C19Neighbor) :
    edgeDifference infiniteC19 (fun j => f j * g j) i d =
      f (infiniteC19.neighbor i d) * edgeDifference infiniteC19 g i d +
        edgeDifference infiniteC19 f i d * g i := by
  unfold edgeDifference
  ring

theorem bond_product_mixed {f g : Profile CubicSite} {F G : ℝ}
    (hF : 0 < F) (hG : 0 < G) (hf : ∀ i, ‖f i‖ ≤ F)
    (hdf : BondBound 3 f F) (hdg : BondBound 2 g G) (hg : SpatialBound 6 g G) :
    BondBound 2 (fun i => f i * g i) (2 * F * G) := by
  intro d
  have h₁ := SpatialBound.mul_bounded_left hF.le (fun i => hf (infiniteC19.neighbor i d)) (hdg d)
  have h₂ := SpatialBound.mul_three_six hF hG (hdf d) hg
  have he : (fun i => edgeDifference infiniteC19 (fun j => f j * g j) i d) =
      (fun i => f (infiniteC19.neighbor i d) * edgeDifference infiniteC19 g i d) +
      (fun i => edgeDifference infiniteC19 f i d * g i) := funext fun i => edge_product f g i d
  rw [he, show 2 * F * G = F * G + F * G by ring]
  exact h₁.add_sq h₂

theorem bond_product_bounded {f g : Profile CubicSite} {F G : ℝ}
    (hF : 0 ≤ F) (hf : ∀ i, ‖f i‖ ≤ F) (hg : ∀ i, ‖g i‖ ≤ F)
    (hdf : BondBound 2 f G) (hdg : BondBound 2 g G) :
    BondBound 2 (fun i => f i * g i) (2 * F * G) := by
  intro d
  have h₁ := SpatialBound.mul_bounded_left hF (fun i => hf (infiniteC19.neighbor i d)) (hdg d)
  have h₂ := SpatialBound.mul_bounded_left hF hg (hdf d)
  have he : (fun i => edgeDifference infiniteC19 (fun j => f j * g j) i d) =
      (fun i => f (infiniteC19.neighbor i d) * edgeDifference infiniteC19 g i d) +
      (fun i => g i * edgeDifference infiniteC19 f i d) := by
    funext i
    rw [edge_product, mul_comm (edgeDifference infiniteC19 f i d)]
    rfl
  rw [he, show 2 * F * G = F * G + F * G by ring]
  exact h₁.add_sq h₂

end
end C19SchrodingerPoisson
