/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapAlphabet
public import LeanPool.EffectiveBGT.GapReal

/-! Slow conjugation on an adapted finite generating set. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T W Y : Finset G}
variable {H : Subgroup G} {g : G} {u L M R : ℕ}


open Classical in
theorem small_ratio {n c : ℕ} (f : ℕ → ℕ) (np : 0 < n) (start : 1 ≤ f 0)
    (last : f n ≤ c ^ n) : ∃ i < n, f (i + 1) ≤ c * f i := by
  by_contra! h
  have t (i : ℕ) (hi : i < n) : c ^ (i + 1) < f (i + 1) := by
    induction i with
    | zero => rw [pow_one]; exact (Nat.le_mul_of_pos_right _ start).trans_lt (h 0 hi)
    | succ i ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (by omega)).le).trans_lt (h _ hi)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
  exact last.not_gt (t i (by omega))

open Classical in
theorem small_increment {n c : ℕ} (f : ℕ → ℕ) (pos : 0 < f 0)
    (last : f n ≤ n * c) : ∃ i < n, f (i + 1) < f i + c := by
  by_contra! h
  have t (i : ℕ) (hi : i ≤ n) : i * c < f i := by
    induction i with
    | zero => rwa [zero_mul]
    | succ i ih =>
      rw [Nat.succ_mul]
      exact (Nat.add_lt_add_right (ih (by omega)) c).trans_le (h _ hi)
  exact last.not_gt (t n le_rfl)

open Classical in
/-- The part of a word ball lying in the subgroup. -/
def sectionBall (S : Finset G) (H : Subgroup G) (r : ℕ) :=
  (S ^ r).filter (· ∈ H)

open Classical in
theorem section_spec {r : ℕ} {x : G} :
    x ∈ sectionBall S H r ↔ x ∈ S ^ r ∧ x ∈ H := mem_filter

open Classical in
theorem adapted_scale (h : Scale u L) (s : Alphabet S)
    (vol : (S ^ (L ^ interpolationPower)).card ≤ L ^ u) (H : Subgroup G) :
    ∃ R : ℕ, L ^ 4 ≤ R ∧
      (sectionBall S H (4 * R)).card ≤ 2 ^ u * (sectionBall S H R).card := by
  let f := fun i : ℕ => (sectionBall S H (4 ^ i * L ^ 4)).card
  have a : 1 ≤ f 0 := card_pos.mpr ⟨1, section_spec.mpr ⟨one_mem_pow s.unit, H.one_mem⟩⟩
  have r : 4 ^ (u ^ descentExponent) * L ^ 4 ≤ L ^ interpolationPower := by
    rw [show 4 ^ (u ^ descentExponent) = L ^ 2 by rw [h.exp, ← pow_mul, show 4 = 2 ^ 2 by decide,
      ← pow_mul, mul_comm], ← pow_add]
    exact Nat.pow_le_pow_right h.lp (by decide)
  have last : f (u ^ descentExponent) ≤ (2 ^ u) ^ (u ^ descentExponent) := by
    have e : (2 ^ u) ^ (u ^ descentExponent) = L ^ u := by rw [h.exp, ← pow_mul, ← pow_mul,
        mul_comm]
    rw [e]
    exact (card_le_card ((filter_subset _ _).trans (pow_subset_pow_right s.unit r))).trans vol
  obtain ⟨i, _, b⟩ := small_ratio f (by have := h.up; positivity) a last
  refine ⟨4 ^ i * L ^ 4, Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  unfold f at b
  rwa [pow_succ' 4 i, mul_assoc] at b

open Classical in
/-- The union of conjugates of a finite set by powers of `g` up to time `n`. -/
def conjugates (g : G) (W : Finset G) (n : ℕ) :=
  (range (n + 1)).biUnion fun i => W.image (fun y => g ^ i * y * (g ^ i)⁻¹)

open Classical in
theorem mem_conjugates {n : ℕ} {x : G} : x ∈ conjugates g W n ↔
    ∃ i ≤ n, ∃ y ∈ W, g ^ i * y * (g ^ i)⁻¹ = x := by
  simp only [conjugates, mem_biUnion, mem_range, Nat.lt_succ_iff, mem_image]

open Classical in
theorem sub_conjugates (g : G) (W : Finset G) (n : ℕ) : W ⊆ conjugates g W n :=
  fun x hx => mem_conjugates.mpr ⟨0, Nat.zero_le _, x, hx, by simp⟩

open Classical in
theorem alpha_conjugates (g : G) (w : Alphabet W) (n : ℕ) :
    Alphabet (conjugates g W n) := by
  refine ⟨sub_conjugates _ _ _ w.unit,?_⟩
  intro t ht
  obtain ⟨i, hi, y, hy, rfl⟩ := mem_conjugates.mp ht
  exact mem_conjugates.mpr ⟨i, hi, y⁻¹, w.inv _ hy, by group⟩

open Classical in
theorem longer_conjugate {i j : ℕ} (a : i ≤ M) {x : G} (hx : x ∈ conjugates g W (j * M)) :
    g ^ i * x * (g ^ i)⁻¹ ∈ conjugates g W ((j + 1) * M) := by
  obtain ⟨k, hk, y, hy, rfl⟩ := mem_conjugates.mp hx
  refine mem_conjugates.mpr ⟨i + k, by rw [Nat.succ_mul]; omega, y, hy,?_⟩
  rw [pow_add]
  group

open Classical in
theorem cover_next (w : Alphabet W) (sub : S ⊆ T)
    (b : (T * W).card < (S * W).card + W.card) : T ⊆ S * W * W := by
  intro x hx
  let V := W.image (fun y => x * y)
  have size : V.card = W.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  have inc : (S * W) ∪ V ⊆ T * W := by
    apply union_subset
    · intro a ha
      obtain ⟨z, hz, y, hy, rfl⟩ := mem_mul.mp ha
      exact mul_mem_mul (sub hz) hy
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    exact mul_mem_mul hx hz
  have nd : ¬ Disjoint (S * W) V := by
    intro d
    have l := card_le_card inc
    rw [card_union_of_disjoint d, size] at l
    exact b.not_ge l
  obtain ⟨z, hz, e⟩ := not_disjoint_iff.mp nd
  obtain ⟨y, hy, rfl⟩ := mem_image.mp e
  simpa using mul_mem_mul hz (w.inv _ hy)

open Classical in
theorem step_small (w : Alphabet W)
    (lim : ((conjugates g W (u * M)) * W).card ≤ u * W.card) :
    ∃ i < u, ∀ j ≤ M, ∀ x ∈ conjugates g W (i * M), g ^ j * x * (g ^ j)⁻¹ ∈ (conjugates g W (i *
        M)) ^ 3 := by
  let f := fun i => (conjugates g W (i * M) * W).card
  have pos : 0 < f 0 :=
    card_pos.mpr ⟨_, mul_mem_mul (sub_conjugates _ _ _ w.unit) w.unit⟩
  obtain ⟨i, hi, b⟩ := small_increment f pos lim
  have sub : conjugates g W (i * M) ⊆ conjugates g W ((i + 1) * M) := by
    intro x hx
    simpa using longer_conjugate (Nat.zero_le M) hx
  refine ⟨i, hi,?_⟩
  intro j hj x hx
  have t := cover_next w sub b (longer_conjugate hj hx)
  obtain ⟨z, hz, y, hy, eq⟩ := mem_mul.mp t
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_mul.mp hz
  rw [← eq, pow_succ, sq]
  exact mul_mem_mul (mul_mem_mul ha (sub_conjugates _ _ _ hc)) (sub_conjugates _ _ _ hy)

end BGT.Gap
