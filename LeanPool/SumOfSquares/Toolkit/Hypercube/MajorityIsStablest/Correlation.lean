/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.ReverseHypercontractivity

/-!
# Correlated pairs of points of the hypercube

For `ρ`-correlated points `x, y` of the cube `ι → Bool` (`SoS.Cube.corrWeight`), `n = |ι|`, with
weights `w(x, y) ≥ 0` for `|ρ| ≤ 1` summing to `1` (`SoS.Cube.corrWeight_nonneg`,
`SoS.Cube.sum_sum_corrWeight`):

* the marginals are uniform: `∑_y w(x, y) = 2⁻ⁿ` (`SoS.Cube.sum_corrWeight_right`,
  `SoS.Cube.sum_corrWeight_left`);
* `E[χ_S(x) χ_T(y)] = ρ^{|S|} [S = T]` (`SoS.Cube.sum_corrWeight_mul_chi_mul_chi`), so
  `E[F(x) G(y)] = ∑_S ρ^{|S|} F̂(S) G_hat(S)` for functions given by their Fourier coefficients
  in any `ℝ`-algebra (`SoS.Cube.sum_corrWeight_mul_fourier`);
* resampling one coordinate pair (`SoS.Cube.sum_corrWeight_resample`): the average of `Φ(x, y)`
  equals the average of `E_{(b, b')} Φ(x^{i ↦ b}, y^{i ↦ b'})` over a fresh `ρ`-correlated pair of
  bits.
-/

@[expose] public section

namespace SoS

namespace Cube

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum `∑_{b'} (1 + ρ (-1)^b (-1)^{b'})/4 = 1/2` over one bit. -/
private theorem sum_pairWeight (ρ : ℝ) (b : Bool) :
    ∑ b' : Bool, (1 + ρ * sgn b * sgn b') / 4 = 2⁻¹ := by
  cases b <;> simp [sgn] <;> ring

/-- The weights of a `ρ`-correlated pair of bits sum to `1`. -/
private theorem sum_sum_pairWeight (ρ : ℝ) :
    ∑ b : Bool, ∑ b' : Bool, (1 + ρ * sgn b * sgn b') / 4 = 1 := by
  simp_rw [sum_pairWeight]
  norm_num

omit [DecidableEq ι] in
private theorem corrWeight_comm (ρ : ℝ) (x y : ι → Bool) : corrWeight ρ x y = corrWeight ρ y x :=
  prod_congr rfl fun _ _ ↦ by ring

/-- Three sums commute: `∑ₐ ∑_b ∑_c = ∑_b ∑_c ∑ₐ`. -/
private theorem sum_comm₃ {α β γ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (f : α → β → γ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ b ∈ t, ∑ c ∈ u, ∑ a ∈ s, f a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- The involution `(x, b) ↦ (x^{i ↦ b}, xᵢ)` of `(ι → Bool) × Bool`. -/
private def swapAt (i : ι) : (ι → Bool) × Bool ≃ (ι → Bool) × Bool where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

/-- Reindexing by the involution `(x, b) ↦ (x^{i ↦ b}, xᵢ)`:
`∑ₓ ∑_b h(x^{i ↦ b}, xᵢ) = ∑ₓ ∑_b h(x, b)`. -/
private theorem sum_sum_update {M : Type*} [AddCommMonoid M] (i : ι) (h : (ι → Bool) → Bool → M) :
    ∑ x : ι → Bool, ∑ b : Bool, h (Function.update x i b) (x i) =
      ∑ x : ι → Bool, ∑ b : Bool, h x b := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (swapAt i).sum_comp fun p ↦ h p.1 p.2

/-- Splitting off the coordinate `i` of the weight:
`w(x, y) q(b, b') = q(xᵢ, yᵢ) w(x^{i ↦ b}, y^{i ↦ b'})`. -/
private theorem corrWeight_mul_pairWeight (ρ : ℝ) (i : ι) (x y : ι → Bool) (b b' : Bool) :
    corrWeight ρ x y * ((1 + ρ * sgn b * sgn b') / 4) =
      (1 + ρ * sgn (x i) * sgn (y i)) / 4 *
        corrWeight ρ (Function.update x i b) (Function.update y i b') := by
  have hP : ∏ j ∈ univ.erase i,
      (1 + ρ * sgn (Function.update x i b j) * sgn (Function.update y i b' j)) / 4 =
        ∏ j ∈ univ.erase i, (1 + ρ * sgn (x j) * sgn (y j)) / 4 :=
    prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
  unfold corrWeight
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), hP]
  simp only [Function.update_self]
  ring

theorem sum_corrWeight_right (ρ : ℝ) (x : ι → Bool) :
    ∑ y : ι → Bool, corrWeight ρ x y = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  have h : ∑ y : ι → Bool, corrWeight ρ x y =
      ∏ i, ∑ b : Bool, (1 + ρ * sgn (x i) * sgn b) / 4 := by
    rw [Fintype.prod_sum]
    rfl
  simp_rw [h, sum_pairWeight, prod_const, card_univ, inv_pow]

theorem sum_corrWeight_left (ρ : ℝ) (y : ι → Bool) :
    ∑ x : ι → Bool, corrWeight ρ x y = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  simp_rw [corrWeight_comm ρ _ y]
  exact sum_corrWeight_right ρ y

theorem sum_corrWeight_mul_chi_mul_chi (ρ : ℝ) (S T : Finset ι) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, corrWeight ρ x y * chi S x * chi T y =
      if S = T then ρ ^ S.card else 0 := by
  let g : ι → Bool → Bool → ℝ := fun i b b' ↦ (1 + ρ * sgn b * sgn b') / 4 *
    (if i ∈ S then sgn b else 1) * (if i ∈ T then sgn b' else 1)
  have h1 : ∀ x y : ι → Bool, corrWeight ρ x y * chi S x * chi T y = ∏ i, g i (x i) (y i) := by
    intro x y
    rw [corrWeight, chi_eq_prod_univ, chi_eq_prod_univ, ← prod_mul_distrib, ← prod_mul_distrib]
  have h2 : ∀ x : ι → Bool, ∑ y : ι → Bool, ∏ i, g i (x i) (y i) = ∏ i, ∑ b', g i (x i) b' :=
    fun x ↦ (Fintype.prod_sum fun i b' ↦ g i (x i) b').symm
  have h3 : ∀ i, ∑ b, ∑ b', g i b b' =
      if i ∈ S then (if i ∈ T then ρ else 0) else (if i ∈ T then 0 else 1) := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [g, hS, hT, sgn] <;> ring
  simp_rw [h1, h2]
  rw [← Fintype.prod_sum fun i b ↦ ∑ b', g i b b']
  simp_rw [h3]
  split_ifs with hST
  · subst hST
    calc (∏ i, if i ∈ S then (if i ∈ S then ρ else 0) else (if i ∈ S then 0 else 1)) =
          ∏ i, if i ∈ S then ρ else 1 :=
          prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]
      _ = ρ ^ S.card := by rw [prod_ite_mem, univ_inter, prod_const]
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra h
      push Not at h
      exact hST (Finset.ext h)
    exact prod_eq_zero (mem_univ i) (by by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all)

theorem sum_corrWeight_mul_fourier {R : Type*} [CommRing R] [Algebra ℝ R] (ρ : ℝ)
    (F G : Finset ι → R) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, algebraMap ℝ R (corrWeight ρ x y) *
        ((∑ S, algebraMap ℝ R (chi S x) * F S) * (∑ T, algebraMap ℝ R (chi T y) * G T)) =
      ∑ S, algebraMap ℝ R (ρ ^ S.card) * (F S * G S) := by
  have h1 : ∀ x y : ι → Bool, algebraMap ℝ R (corrWeight ρ x y) *
      ((∑ S, algebraMap ℝ R (chi S x) * F S) * (∑ T, algebraMap ℝ R (chi T y) * G T)) =
      ∑ S, ∑ T, algebraMap ℝ R (corrWeight ρ x y * chi S x * chi T y) * (F S * G T) := by
    intro x y
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    simp only [map_mul]
    ring
  simp_rw [h1]
  calc ∑ x : ι → Bool, ∑ y : ι → Bool, ∑ S, ∑ T,
        algebraMap ℝ R (corrWeight ρ x y * chi S x * chi T y) * (F S * G T) =
        ∑ x : ι → Bool, ∑ S, ∑ T, ∑ y : ι → Bool,
          algebraMap ℝ R (corrWeight ρ x y * chi S x * chi T y) * (F S * G T) :=
        sum_congr rfl fun x _ ↦ sum_comm₃ _ _ _ _
    _ = ∑ S, ∑ T, ∑ x : ι → Bool, ∑ y : ι → Bool,
          algebraMap ℝ R (corrWeight ρ x y * chi S x * chi T y) * (F S * G T) :=
        sum_comm₃ _ _ _ _
    _ = ∑ S, algebraMap ℝ R (ρ ^ S.card) * (F S * G S) := by
        simp_rw [← sum_mul, ← map_sum, sum_corrWeight_mul_chi_mul_chi]
        simp [apply_ite]

theorem sum_corrWeight_resample {R : Type*} [CommRing R] [Algebra ℝ R] (ρ : ℝ) (i : ι)
    (Φ : (ι → Bool) → (ι → Bool) → R) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, algebraMap ℝ R (corrWeight ρ x y) * Φ x y =
      ∑ x : ι → Bool, ∑ y : ι → Bool, algebraMap ℝ R (corrWeight ρ x y) *
        ∑ b : Bool, ∑ b' : Bool, algebraMap ℝ R ((1 + ρ * sgn b * sgn b') / 4) *
          Φ (Function.update x i b) (Function.update y i b') := by
  let q : Bool → Bool → R := fun b b' ↦ algebraMap ℝ R ((1 + ρ * sgn b * sgn b') / 4)
  let W : (ι → Bool) → (ι → Bool) → R := fun u v ↦ algebraMap ℝ R (corrWeight ρ u v) * Φ u v
  have hq : ∑ b : Bool, ∑ b' : Bool, q b b' = 1 := by
    simp only [q, ← map_sum, sum_sum_pairWeight, map_one]
  symm
  calc ∑ x : ι → Bool, ∑ y : ι → Bool, algebraMap ℝ R (corrWeight ρ x y) *
        ∑ b : Bool, ∑ b' : Bool, q b b' * Φ (Function.update x i b) (Function.update y i b')
      = ∑ x : ι → Bool, ∑ b : Bool, ∑ y : ι → Bool, ∑ b' : Bool,
          q (x i) (y i) * W (Function.update x i b) (Function.update y i b') := by
        refine sum_congr rfl fun x _ ↦ ?_
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun b' _ ↦ ?_
        simp only [q, W]
        rw [← mul_assoc, ← map_mul, corrWeight_mul_pairWeight, map_mul, mul_assoc]
    _ = ∑ x : ι → Bool, ∑ b : Bool, ∑ y : ι → Bool, ∑ b' : Bool,
          q (x i) b' * W (Function.update x i b) y :=
        sum_congr rfl fun x _ ↦ sum_congr rfl fun b _ ↦
          sum_sum_update i fun v c ↦ q (x i) c * W (Function.update x i b) v
    _ = ∑ x : ι → Bool, ∑ b : Bool, ∑ y : ι → Bool, ∑ b' : Bool, q b b' * W x y :=
        sum_sum_update i fun u c ↦ ∑ y : ι → Bool, ∑ b' : Bool, q c b' * W u y
    _ = ∑ x : ι → Bool, ∑ y : ι → Bool, W x y := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        simp_rw [← sum_mul, hq, one_mul]

end Cube

end SoS
