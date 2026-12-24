/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Best

/-! # Crossing the two bands through the common upper length

The ordered-prime recurrence holds for the entire complex pairing.
The underlying substitution also identifies the two doubly marked
pairings in the preceding ladder, with different lower lengths.
-/

@[expose] public section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic
open Band

/-- The operator adjoint to lowering in harmonic weights. -/
def transport (P : Finset ℕ) (f : Word) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n then -(mass P : ℂ)⁻¹ * f (n / p) else 0

private theorem transport_term (P : Finset ℕ) {p : ℕ} (hp : 0 < p) (f a : Word) :
    (∑' n : ℕ, (if p ∣ n then -(mass P : ℂ)⁻¹ * f (n / p) else 0) *
      conj (a n) / (n : ℂ)) =
      ∑' n : ℕ, f n * conj ((-weight P p) • a (p * n)) / (n : ℂ) := by
  let g (n : ℕ) := (if p ∣ n then -(mass P : ℂ)⁻¹ * f (n / p) else 0) *
    conj (a n) / (n : ℂ)
  have hinj : Injective (fun m : ℕ => p * m) := fun _ _ e => Nat.mul_left_cancel hp e
  have hs : support g ⊆ Set.range (fun m : ℕ => p * m) := by
    intro n hn
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact ⟨m, rfl⟩
    · exact (hn (by simp [g, hd])).elim
  rw [← hinj.tsum_eq hs]
  refine tsum_congr fun n => ?_
  simp only [g, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n hp, Nat.cast_mul,
    Complex.real_smul, map_mul, Complex.conj_ofReal, weight, div_eq_mul_inv, mul_inv_rev]
  push_cast
  ring

theorem ip_summable (f : Word) {a : Word} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => f n * conj (a n) / (n : ℂ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

variable {P Q : Finset ℕ} {a f : Word}

theorem ip_transport (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a) :
    ip (transport P f) a = ip f (U P a) := by
  let g (p n : ℕ) := if p ∣ n then -(mass P : ℂ)⁻¹ * f (n / p) else 0
  have hl (p : ℕ) (_ : p ∈ P) :
      Summable fun n : ℕ => g p n * conj (a n) / (n : ℂ) := ip_summable (g p) ha
  have hr (p : ℕ) (hmem : p ∈ P) :
      Summable fun n : ℕ => f n * conj ((-weight P p) • a (p * n)) / (n : ℂ) := by
    have hinj : Injective (fun n : ℕ => p * n) := fun _ _ e => Nat.mul_left_cancel (hp p hmem).pos e
    have hfin : HasFiniteSupport fun n : ℕ => (-weight P p) • a (p * n) :=
      HasFiniteSupport.smul_right (fun _ => -weight P p) (ha.fun_comp_of_injective hinj)
    exact ip_summable f hfin
  calc
    _ = ∑' n : ℕ, ∑ p ∈ P, g p n * conj (a n) / (n : ℂ) := by
      refine tsum_congr fun n => ?_
      simp only [g, transport, Finset.sum_mul, Finset.sum_div]
    _ = ∑ p ∈ P, ∑' n : ℕ, g p n * conj (a n) / (n : ℂ) :=
      Summable.tsum_finsetSum hl
    _ = ∑ p ∈ P, ∑' n : ℕ, f n * conj ((-weight P p) • a (p * n)) / (n : ℂ) :=
      Finset.sum_congr rfl fun p hm => transport_term P (hp p hm).pos f a
    _ = ∑' n : ℕ, ∑ p ∈ P, f n * conj ((-weight P p) • a (p * n)) / (n : ℂ) :=
      (Summable.tsum_finsetSum hr).symm
    _ = _ := by
      refine tsum_congr fun n => ?_
      simp only [U, map_sum, Finset.mul_sum, Finset.sum_div]

/-- Full complex version of the exact ordered-prime recurrence. -/
theorem ip_recurrence (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (j : ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => (F P (mark Q) (j + 1) n : ℂ)) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  rw [F_succ hp (fun _ hm => mark_mul hp hq hd hm), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp

/-- A single mark can be moved onto any sign-changing sequence. -/
theorem ip_mark (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a)
    (hf : ∀ p ∈ P, ∀ n, f (p * n) = -f n) :
    ip (fun n => f n * (mark P n : ℂ)) a = ip f (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  simp only [mark, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    Finset.mul_sum, transport]
  refine Finset.sum_congr rfl fun p hm => ?_
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd]
    obtain ⟨m, rfl⟩ := hd
    rw [hf p hm, Nat.mul_div_cancel_left m (hp p hm).pos]
    push_cast
    ring
  · simp [hd]

/-- Different lower levels have the same doubly marked pairing. -/
theorem ip_two_marks (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (ha : HasFiniteSupport a)
    (hf : ∀ p ∈ P, ∀ n, f (p * n) = -f n) (hf' : ∀ q ∈ Q, ∀ n, f (q * n) = -f n) :
    ip (fun n => f n * (mark Q n : ℂ)) (U P a) =
      ip (fun n => f n * (mark P n : ℂ)) (U Q a) := by
  have h₁ : ∀ p ∈ P, ∀ n, f (p * n) * (mark Q (p * n) : ℂ) = -(f n * mark Q n) := by
    intro p hm n
    rw [mark_mul hp hq hd hm n, hf p hm, neg_mul]
  have h₂ : ∀ p ∈ Q, ∀ n, f (p * n) * (mark P (p * n) : ℂ) = -(f n * mark P n) := by
    intro p hm n
    rw [mark_mul hq hp hd.symm hm n, hf' p hm, neg_mul]
  rw [← ip_mark hp ha h₁, ← ip_mark hq ha h₂]
  congr 1
  funext n
  ring

theorem ip_mark_diff (P : Finset ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => f n * ((mark P n : ℂ) - 1)) a =
      ip (fun n => f n * (mark P n : ℂ)) a - ip f a := by
  unfold ip
  rw [← (ip_summable (fun n => f n * (mark P n : ℂ)) ha).tsum_sub (ip_summable f ha)]
  refine tsum_congr fun n => ?_
  ring

/-- Geometric data for one step, allowing two different lower lengths
with the same upper length. -/
structure Edge (P : Finset ℕ) (X Y : ℝ) (h N : ℕ) (ξ : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonempty : P.Nonempty
  center_pos : 0 < X
  upper_pos : 0 < N
  width : 0 ≤ ξ
  size : ∀ p ∈ P, p * h ≤ 2 * N
  range : ∀ p ∈ P, Y ≤ (p : ℝ) * X ∧ (p : ℝ) * X ≤ Y * (2 : ℝ) ^ ξ

variable {W : Waves} {X X' Y ξ k r ε : ℝ} {h h' N : ℕ}

theorem Edge.of_band {B : ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (hx : 0 < X) (hh : 0 < h) (hB : 0 < B) (hY : Y = (B : ℝ) * X) (hN : N = B * h)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hb : ∀ p ∈ P, (B : ℝ) ≤ p ∧ (p : ℝ) ≤ (B : ℝ) * (2 : ℝ) ^ ξ) :
    Edge P X Y h N ξ where
  prime := hp
  nonempty := hne
  center_pos := hx
  upper_pos := by rw [hN]; positivity
  width := hξ
  size := by
    intro p hm
    have he : (2 : ℝ) ^ ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ'
    have hle := (hb p hm).2.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    rw [mul_comm] at hle
    have hsize : p ≤ 2 * B := by exact_mod_cast hle
    rw [hN, ← mul_assoc]
    exact Nat.mul_le_mul_right h hsize
  range := by
    intro p hm
    rw [hY]
    exact ⟨mul_le_mul_of_nonneg_right (hb p hm).1 hx.le,
      (mul_le_mul_of_nonneg_right (hb p hm).2 hx.le).trans_eq (by ring)⟩

theorem Edge.lower (H : Edge P X Y h N ξ)
    (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    InWindow X (r + ξ) (U P a) ∧ W.Aligned h (3 * k) (U P a) := by
  refine ⟨hs.lower H.prime H.range H.center_pos H.width, ?_⟩
  rw [← lowerAverage_band]
  exact ha.lower_three H.upper_pos (fun _ _ => weight_nonneg _ _)
    (sum_weight H.prime H.nonempty) (fun p hm => ⟨(H.prime p hm).pos, H.size p hm⟩)

/-- A single mark-removal hypothesis on the specified lower level. -/
def Removes (W : Waves) (f : Word) (P : Finset ℕ) (X : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∀ {a : Word} {k : ℝ}, 1 ≤ k → InWindow X 4 a → W.Aligned h k a →
    ‖ip (fun n => f n * ((mark P n : ℂ) - 1)) a‖ ≤ k * ε

/-- The matching estimate from the two cross-removals. The main terms
agree exactly. Each error costs at most three times the upper cost. -/
theorem matching (H : Edge P X Y h N ξ) (H' : Edge Q X' Y h' N ξ)
    (hd : Disjoint P Q) (hf : ∀ p ∈ P, ∀ n, f (p * n) = -f n)
    (hf' : ∀ q ∈ Q, ∀ n, f (q * n) = -f n)
    (h₁ : Removes W f Q X h ε) (h₂ : Removes W f P X' h' ε)
    (hr : r + ξ ≤ 4) (hk : 1 ≤ k) (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    ‖ip f (U P a) - ip f (U Q a)‖ ≤ 6 * k * ε := by
  obtain ⟨hu, hc⟩ := H.lower hs ha
  obtain ⟨hu', hc'⟩ := H'.lower hs ha
  have hb := h₁ (by linarith : 1 ≤ 3 * k) (hu.mono H.center_pos hr) hc
  have hb' := h₂ (by linarith : 1 ≤ 3 * k) (hu'.mono H'.center_pos hr) hc'
  rw [ip_mark_diff Q hu.finite, ip_two_marks H.prime H'.prime hd hs.finite hf hf',
    norm_sub_rev] at hb
  rw [ip_mark_diff P hu'.finite] at hb'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb hb').trans_eq (by ring))

end Chowla.Levels.Harmonic
