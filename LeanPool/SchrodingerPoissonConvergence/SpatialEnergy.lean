/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ReciprocalWork

/-! # Spatial control for localized relative energy in three dimensions -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset
noncomputable section

/-- Sum on the box `0 ≤ x,y,z < n`, in lattice units. -/
def boxSum (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n ×ˢ (range n ×ˢ range n), f i.1 i.2.1 i.2.2

theorem boxSum_le (n : ℕ) {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ x < n, ∀ y < n, ∀ z < n, f x y z ≤ g x y z) : boxSum n f ≤ boxSum n g := by
  simp only [boxSum, sum_product]
  exact sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum fun z hz =>
    h x (mem_range.mp hx) y (mem_range.mp hy) z (mem_range.mp hz)

private theorem boxSum_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ x y z, 0 ≤ f x y z) : 0 ≤ boxSum n f :=
  sum_nonneg fun i _ => h i.1 i.2.1 i.2.2

private theorem boxSum_cauchy (n : ℕ) (a b : ℕ → ℕ → ℕ → ℝ) :
    boxSum n (fun x y z => a x y z * b x y z) ≤
      Real.sqrt (boxSum n (fun x y z => a x y z ^ 2)) *
        Real.sqrt (boxSum n (fun x y z => b x y z ^ 2)) :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem boxSum_swap (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    boxSum n (fun x y z => f y x z) = boxSum n f := by
  simp only [boxSum, sum_product]
  exact sum_comm

private theorem boxSum_cycle (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    boxSum n (fun x y z => f y z x) = boxSum n f := by
  simp only [boxSum, sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_comm

private theorem variation_to_endpoint (f : ℕ → ℝ) (n : ℕ) :
    ∀ j < n, f j - f n ≤ ∑ i ∈ range n, |f (i + 1) - f i| := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro j hj
    rw [sum_range_succ]
    have hlast : f n - f (n + 1) ≤ |f (n + 1) - f n| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    by_cases hjn : j < n
    · have hb := ih j hjn
      linarith only [hb, hlast]
    · have he : j = n := by omega
      subst j
      exact hlast.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))

/-- Apply Cauchy-Schwarz first along the third coordinate and then to
    the remaining two coordinates. Each factor can be constant along
    one lattice direction without introducing a box-volume factor. -/
private theorem coordinate_product (n : ℕ) (a b c : ℕ → ℕ → ℝ)
    (ha : ∀ x y, 0 ≤ a x y) :
    boxSum n (fun x y z => a x y * b x z * c y z) ≤
      Real.sqrt (∑ x ∈ range n, ∑ y ∈ range n, a x y ^ 2) *
        Real.sqrt (∑ x ∈ range n, ∑ z ∈ range n, b x z ^ 2) *
        Real.sqrt (∑ y ∈ range n, ∑ z ∈ range n, c y z ^ 2) := by
  let R x := Real.sqrt (∑ z ∈ range n, b x z ^ 2)
  let S y := Real.sqrt (∑ z ∈ range n, c y z ^ 2)
  have hline (x y : ℕ) : ∑ z ∈ range n, a x y * b x z * c y z ≤ a x y * (R x * S y) := by
    simp_rw [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (ha x y)
  have h₁ : boxSum n (fun x y z => a x y * b x z * c y z) ≤
      ∑ x ∈ range n, ∑ y ∈ range n, a x y * (R x * S y) := by
    simp only [boxSum, sum_product]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => hline x y
  have h₂ := Real.sum_mul_le_sqrt_mul_sqrt (range n ×ˢ range n)
    (fun i => a i.1 i.2) (fun i => R i.1 * S i.2)
  simp only [sum_product] at h₂
  have h₃ : (∑ x ∈ range n, ∑ y ∈ range n, (R x * S y) ^ 2) =
      (∑ x ∈ range n, R x ^ 2) * (∑ y ∈ range n, S y ^ 2) := by
    simp only [mul_pow, ← mul_sum, ← sum_mul]
  have hR (x : ℕ) : R x ^ 2 = ∑ z ∈ range n, b x z ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hS (y : ℕ) : S y ^ 2 = ∑ z ∈ range n, c y z ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  rw [h₃, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] at h₂
  simp only [hR, hS] at h₂
  rw [mul_assoc]
  exact h₁.trans h₂

private theorem fourth_difference_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ 4 - b ^ 4| ≤ 2 * (a ^ 3 + b ^ 3) * |a - b| := by
  rw [show a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 by positivity)]
  have h := mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))
  rw [mul_comm |a - b|]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [h]) (abs_nonneg _)

private theorem boxSum_first_last (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    boxSum n f = ∑ y ∈ range n, ∑ z ∈ range n, ∑ x ∈ range n, f x y z := by
  simp only [boxSum, sum_product]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem shifted_sixth_le (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (h : ∀ y z, f n y z = 0) :
    boxSum n (fun x y z => f (x + 1) y z ^ 6) ≤ boxSum n (fun x y z => f x y z ^ 6) := by
  rw [boxSum_first_last, boxSum_first_last]
  apply sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  let f₆ x := f x y z ^ 6
  have hs := (sum_range_succ f₆ n).symm.trans (sum_range_succ' f₆ n)
  have hn : f₆ n = 0 := by simp [f₆, h]
  rw [hn, add_zero] at hs
  change (∑ x ∈ range n, f₆ (x + 1)) ≤ ∑ x ∈ range n, f₆ x
  rw [hs]
  exact le_add_of_nonneg_right (by dsimp [f₆]; positivity)

private theorem fourth_variation_le (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ x y z, 0 ≤ f x y z) (hx : ∀ y z, f n y z = 0) :
    boxSum n (fun x y z => |f (x + 1) y z ^ 4 - f x y z ^ 4|) ≤
      4 * Real.sqrt (boxSum n (fun x y z => f x y z ^ 6)) *
        Real.sqrt (boxSum n (fun x y z => (f (x + 1) y z - f x y z) ^ 2)) := by
  let d x y z := |f (x + 1) y z - f x y z|
  let S := Real.sqrt (boxSum n (fun x y z => f x y z ^ 6))
  let D := Real.sqrt (boxSum n (fun x y z => (f (x + 1) y z - f x y z) ^ 2))
  have h₀ := boxSum_le n fun x _ y _ z _ =>
    fourth_difference_le (f (x + 1) y z) (f x y z) (hf _ _ _) (hf _ _ _)
  have hp : boxSum n (fun x y z => (f (x + 1) y z) ^ 3 * d x y z) ≤ S * D := by
    have hc := boxSum_cauchy n (fun x y z => (f (x + 1) y z) ^ 3) d
    have he (t : ℝ) : (t ^ 3) ^ 2 = t ^ 6 := by ring
    simp only [he, d, sq_abs] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (shifted_sixth_le n f hx))
      (Real.sqrt_nonneg _))
  have hm : boxSum n (fun x y z => (f x y z) ^ 3 * d x y z) ≤ S * D := by
    have hc := boxSum_cauchy n (fun x y z => (f x y z) ^ 3) d
    have he (t : ℝ) : (t ^ 3) ^ 2 = t ^ 6 := by ring
    simpa only [S, D, he, d, sq_abs] using hc
  change _ ≤ 4 * S * D
  refine h₀.trans ?_
  simp_rw [mul_assoc (2 : ℝ), add_mul]
  simp only [boxSum, ← mul_sum, sum_add_distrib] at hp hm ⊢
  linarith only [hp, hm]

/-- Squared face differences in all three coordinate directions. -/
def faceGradientSq (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  boxSum n (fun x y z => (f (x + 1) y z - f x y z) ^ 2) +
  boxSum n (fun x y z => (f x (y + 1) z - f x y z) ^ 2) +
  boxSum n (fun x y z => (f x y (z + 1) - f x y z) ^ 2)

/-- A volume-independent three-dimensional discrete Sobolev inequality.
    The profile has zero upper face values, as for a translated box
    containing the support of a compact profile. The constant is explicit. -/
theorem box_sobolev_sixth (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (hf : ∀ x y z, 0 ≤ f x y z)
    (hx : ∀ y z, f n y z = 0) (hy : ∀ x z, f x n z = 0)
    (hz : ∀ x y, f x y n = 0) :
    boxSum n (fun x y z => f x y z ^ 6) ≤ 4096 * faceGradientSq n f ^ 3 := by
  let A y z := ∑ x ∈ range n, |f (x + 1) y z ^ 4 - f x y z ^ 4|
  let B x z := ∑ y ∈ range n, |f x (y + 1) z ^ 4 - f x y z ^ 4|
  let C x y := ∑ z ∈ range n, |f x y (z + 1) ^ 4 - f x y z ^ 4|
  let A₀ := ∑ y ∈ range n, ∑ z ∈ range n, A y z
  let B₀ := ∑ x ∈ range n, ∑ z ∈ range n, B x z
  let C₀ := ∑ x ∈ range n, ∑ y ∈ range n, C x y
  let M := boxSum n (fun x y z => f x y z ^ 6)
  let G := faceGradientSq n f
  let L := 4 * Real.sqrt M * Real.sqrt G
  have hA (y z : ℕ) : 0 ≤ A y z := sum_nonneg fun _ _ => abs_nonneg _
  have hB (x z : ℕ) : 0 ≤ B x z := sum_nonneg fun _ _ => abs_nonneg _
  have hC (x y : ℕ) : 0 ≤ C x y := sum_nonneg fun _ _ => abs_nonneg _
  have hA₀ : 0 ≤ A₀ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hA _ _
  have hB₀ : 0 ≤ B₀ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hB _ _
  have hC₀ : 0 ≤ C₀ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hC _ _
  have hM : 0 ≤ M := boxSum_nonneg n _ fun x y z => by positivity
  have hG : 0 ≤ G := by
    dsimp [G, faceGradientSq]
    exact add_nonneg (add_nonneg (boxSum_nonneg n _ fun _ _ _ => sq_nonneg _)
      (boxSum_nonneg n _ fun _ _ _ => sq_nonneg _)) (boxSum_nonneg n _ fun _ _ _ => sq_nonneg _)
  have he₁ : M ≤ boxSum n (fun x y z => Real.sqrt (C x y) *
      Real.sqrt (B x z) * Real.sqrt (A y z)) := by
    apply boxSum_le
    intro x hxn y hyn z hzn
    have hx' : f x y z ^ 4 ≤ A y z := by
      have ht := variation_to_endpoint (fun s => f s y z ^ 4) n x hxn
      norm_num [hx] at ht
      exact ht
    have hy' : f x y z ^ 4 ≤ B x z := by
      have ht := variation_to_endpoint (fun s => f x s z ^ 4) n y hyn
      norm_num [hy] at ht
      exact ht
    have hz' : f x y z ^ 4 ≤ C x y := by
      have ht := variation_to_endpoint (fun s => f x y s ^ 4) n z hzn
      norm_num [hz] at ht
      exact ht
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (hC x y), Real.sq_sqrt (hB x z), Real.sq_sqrt (hA y z),
      show (f x y z ^ 6) ^ 2 = f x y z ^ 4 * f x y z ^ 4 * f x y z ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hz' hy' (by positivity) (hC x y)) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_left hx' (mul_nonneg (hC x y) (hB x z)))
  have he₂ := coordinate_product n (fun x y => Real.sqrt (C x y))
    (fun x z => Real.sqrt (B x z)) (fun y z => Real.sqrt (A y z)) (fun _ _ => Real.sqrt_nonneg _)
  simp only [Real.sq_sqrt (hA _ _), Real.sq_sqrt (hB _ _), Real.sq_sqrt (hC _ _)] at he₂
  have hMsq : M ^ 2 ≤ C₀ * B₀ * A₀ := by
    have hb : M ≤ Real.sqrt C₀ * Real.sqrt B₀ * Real.sqrt A₀ := he₁.trans he₂
    simpa only [mul_pow, Real.sq_sqrt hA₀, Real.sq_sqrt hB₀, Real.sq_sqrt hC₀] using
      pow_le_pow_left₀ hM hb 2
  have hAeq : A₀ = boxSum n (fun x y z => |f (x + 1) y z ^ 4 - f x y z ^ 4|) :=
    (boxSum_first_last n _).symm
  have hBeq : B₀ = boxSum n (fun x y z => |f x (y + 1) z ^ 4 - f x y z ^ 4|) := by
    simp only [B₀, B, boxSum, sum_product]
    exact sum_congr rfl fun _ _ => sum_comm
  have hCeq : C₀ = boxSum n (fun x y z => |f x y (z + 1) ^ 4 - f x y z ^ 4|) := by
    simp only [C₀, C, boxSum, sum_product]
  have toL {V E : ℝ} (hV : V ≤ 4 * Real.sqrt M * Real.sqrt E) (hE : E ≤ G) : V ≤ L :=
    hV.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity))
  have hDx := boxSum_nonneg n (fun x y z => (f (x + 1) y z - f x y z) ^ 2) fun _ _ _ => sq_nonneg _
  have hDy := boxSum_nonneg n (fun x y z => (f x (y + 1) z - f x y z) ^ 2) fun _ _ _ => sq_nonneg _
  have hDz := boxSum_nonneg n (fun x y z => (f x y (z + 1) - f x y z) ^ 2) fun _ _ _ => sq_nonneg _
  have hAL : A₀ ≤ L := by
    rw [hAeq]
    exact toL (fourth_variation_le n f hf hx) (by dsimp [G, faceGradientSq]; linarith only [hDy,
      hDz])
  have hBL : B₀ ≤ L := by
    have hb := fourth_variation_le n (fun x y z => f y x z) (fun _ _ _ => hf _ _ _) hy
    rw [boxSum_swap n (fun x y z => |f x (y + 1) z ^ 4 - f x y z ^ 4|),
      boxSum_swap n (fun x y z => f x y z ^ 6),
      boxSum_swap n (fun x y z => (f x (y + 1) z - f x y z) ^ 2)] at hb
    rw [hBeq]
    exact toL hb (by dsimp [G, faceGradientSq]; linarith only [hDx, hDz])
  have hCL : C₀ ≤ L := by
    have hb := fourth_variation_le n (fun x y z => f y z x) (fun _ _ _ => hf _ _ _) hz
    rw [boxSum_cycle n (fun x y z => |f x y (z + 1) ^ 4 - f x y z ^ 4|),
      boxSum_cycle n (fun x y z => f x y z ^ 6),
      boxSum_cycle n (fun x y z => (f x y (z + 1) - f x y z) ^ 2)] at hb
    rw [hCeq]
    exact toL hb (by dsimp [G, faceGradientSq]; linarith only [hDx, hDy])
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsum : M ^ 2 ≤ L ^ 3 := hMsq.trans (by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul hCL hBL hB₀ hL) hAL hA₀ (mul_nonneg hL hL))
  have hpow : M ^ 4 ≤ 4096 * M ^ 3 * G ^ 3 := calc
    M ^ 4 = (M ^ 2) ^ 2 := by ring
    _ ≤ (L ^ 3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsum 2
    _ = 4096 * M ^ 3 * G ^ 3 := by
      dsimp [L]
      rw [← pow_mul]
      norm_num only [Nat.reduceMul, mul_pow, show (4 : ℝ) ^ 6 = 4096 by norm_num]
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul (Real.sqrt M), pow_mul (Real.sqrt G),
        Real.sq_sqrt hM, Real.sq_sqrt hG]
  change M ≤ 4096 * G ^ 3
  by_cases hc : M = 0
  · simp only [hc]
    positivity
  · apply (mul_le_mul_iff_of_pos_left (pow_pos (lt_of_le_of_ne hM (Ne.symm hc)) 3)).mp
    convert hpow using 1 <;> ring

end
end C19SchrodingerPoisson
