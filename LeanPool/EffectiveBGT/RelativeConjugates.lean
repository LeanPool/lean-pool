/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeWindow

/-! Products of conjugates, with the conjugating length and number of
factors kept as separate parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T U V W : Finset G}
variable {g x y : G} {a b i j k l m n p r : ℕ}

open Classical in
/-- The union of conjugates of the small alphabet by words of a fixed length. -/
def spin (S T : Finset G) (i : ℕ) :=
  (S ^ i).biUnion fun x => T.image (fun g => x * g * x⁻¹)

open Classical in
theorem mem_spin : y ∈ spin S T i ↔ ∃ x ∈ S ^ i, ∃ g ∈ T, x * g * x⁻¹ = y := by
  simp only [spin, mem_biUnion, mem_image]

open Classical in
theorem spin_base (s : Alphabet S) : T ⊆ spin S T i := by
  intro x hx
  exact mem_spin.mpr ⟨1, one_mem_pow s.unit, x, hx, by simp⟩

open Classical in
theorem spin_alpha (s : Alphabet S) (t : Alphabet T) (i : ℕ) : Alphabet (spin S T i) := by
  refine ⟨spin_base s t.unit,?_⟩
  intro x hx
  obtain ⟨y, hy, g, hg, rfl⟩ := mem_spin.mp hx
  exact mem_spin.mpr ⟨y, hy, g⁻¹, t.inv _ hg, by group⟩

open Classical in
theorem spin_mono (s : Alphabet S) (ij : i ≤ j) : spin S T i ⊆ spin S T j := by
  intro x hx
  obtain ⟨y, hy, g, hg, rfl⟩ := mem_spin.mp hx
  exact mem_spin.mpr ⟨y, s.pad hy ij, g, hg, rfl⟩

open Classical in
theorem spin_pow (s : Alphabet S) (t : Alphabet T) (ij : i ≤ j) (mn : m ≤ n) :
    (spin S T i) ^ m ⊆ (spin S T j) ^ n :=
  (pow_subset_pow_left (spin_mono s ij)).trans (pow_subset_pow_right (spin_alpha s t j).unit mn)

open Classical in
theorem spin_sub (s : Alphabet S) (sub : T ⊆ S ^ k) (i : ℕ) : spin S T i ⊆ S ^ (2 * i + k) := by
  intro x hx
  obtain ⟨y, hy, g, hg, rfl⟩ := mem_spin.mp hx
  exact mem_power_le s.unit (mem_power hy (sub hg)) (inv_power s.inv hy) (by omega)

open Classical in
theorem spin_conj (s : Alphabet S) (hx : x ∈ S ^ a) (hy : y ∈ spin S T i)
    (room : a + i ≤ j) : x * y * x⁻¹ ∈ spin S T j := by
  obtain ⟨z, hz, g, hg, rfl⟩ := mem_spin.mp hy
  exact mem_spin.mpr ⟨x * z, mem_power_le s.unit hx hz room, g, hg, by group⟩

open Classical in
theorem spin_conj_pow (s : Alphabet S) (hx : x ∈ S ^ a) (hy : y ∈ (spin S T i) ^ m)
    (room : a + i ≤ j) : x * y * x⁻¹ ∈ (spin S T j) ^ m := by
  induction m generalizing y with
  | zero =>
    rw [pow_zero, mem_one] at hy
    simp [hy]
  | succ m ih =>
    rw [pow_succ] at hy ⊢
    obtain ⟨y, hfirst, z, hz, rfl⟩ := mem_mul.mp hy
    rw [show x * (y * z) * x⁻¹ = x * y * x⁻¹ * (x * z * x⁻¹) by group]
    exact mul_mem_mul (ih hfirst) (spin_conj s hx hz room)

open Classical in
theorem spin_slide (s : Alphabet S) (hx : x ∈ S ^ a) (hy : y ∈ (spin S T i) ^ m)
    (room : a + i ≤ j) : ∃ w ∈ (spin S T j) ^ m, x * y = w * x :=
  ⟨x * y * x⁻¹, spin_conj_pow s hx hy room, by group⟩

open Classical in
/-- A word ball multiplied on both sides by powers of the conjugated alphabet. -/
def slab (S T : Finset G) (j r p : ℕ) :=
  (spin S T j) ^ p * S ^ r * (spin S T j) ^ p

open Classical in
theorem slab_alpha (s : Alphabet S) (t : Alphabet T) (j r p : ℕ) :
    Alphabet (slab S T j r p) := by
  have a := (spin_alpha s t j).power p
  refine ⟨by simpa [slab] using mul_mem_mul (mul_mem_mul a.unit ((s.power r).unit)) a.unit,?_⟩
  intro x hx
  obtain ⟨z, hz, y, hy, rfl⟩ := mem_mul.mp hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc]
  exact mul_mem_mul (mul_mem_mul (a.inv _ hy) (inv_power s.inv hv)) (a.inv _ hu)

open Classical in
theorem slab_mono (s : Alphabet S) (t : Alphabet T) (le : m ≤ n) :
    slab S T j r m ⊆ slab S T j r n := by
  have inc := spin_pow s t (le_refl j) le
  intro x hx
  obtain ⟨z, hz, y, hy, rfl⟩ := mem_mul.mp hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
  exact mul_mem_mul (mul_mem_mul (inc hu) hv) (inc hy)

open Classical in
theorem slab_base (s : Alphabet S) (t : Alphabet T) (ij : i ≤ j) (le : m ≤ n) :
    (spin S T i) ^ m * S ^ r ⊆ slab S T j r n := by
  intro x hx
  obtain ⟨z, hz, y, hy, rfl⟩ := mem_mul.mp hx
  exact mem_mul.mpr ⟨z * y, mul_mem_mul (spin_pow s t ij le hz) hy, 1,
    one_mem_pow (spin_alpha s t j).unit, mul_one _⟩

open Classical in
theorem slab_left (s : Alphabet S) (t : Alphabet T) (hx : x ∈ (spin S T j) ^ n)
    (hy : y ∈ slab S T j r p) : x * y ∈ slab S T j r (n + p) := by
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_mul.mp hy
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
  rw [← mul_assoc, ← mul_assoc]
  exact mul_mem_mul (mul_mem_mul (mem_power hx hu) hv) ((spin_alpha s t j).pad hw (by omega))

open Classical in
theorem slab_product (s : Alphabet S) (t : Alphabet T)
    (hx : x ∈ (slab S T j r p) ^ k) (room : k * r + j ≤ i) :
    x ∈ (spin S T i) ^ (2 * k * p) * S ^ (k * r) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, mem_one] at hx
    simp [hx]
  | succ k ih =>
    rw [pow_succ] at hx
    obtain ⟨x, hfirst, y, hy, rfl⟩ := mem_mul.mp hx
    obtain ⟨z, hz, c, hc, rfl⟩ := mem_mul.mp hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hz
    rw [Nat.succ_mul] at room
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp (ih hfirst (by omega))
    obtain ⟨d, hd, ed⟩ := spin_slide s hv ha (j := i) (by omega)
    obtain ⟨e, he, ee⟩ := spin_slide s (mem_power hv hb) hc (j := i) (by omega)
    have form : u * v * (a * b * c) = u * d * e * (v * b) := by
      rw [mul_assoc (u * d), ← ee]
      rw [← mul_assoc (u * d), ← mul_assoc (u * d), mul_assoc u d, ← ed]
      simp only [mul_assoc]
    rw [form, Nat.succ_mul k r]
    exact mul_mem_mul ((spin_alpha s t i).pad (mem_power (mem_power hu hd) he)
      (by rw [show 2 * (k + 1) * p = 2 * k * p + p + p by ring])) (mem_power hv hb)

open Classical in
theorem compress (p : Alphabet V) (w : Alphabet W) (sub : V ⊆ U)
    (b : (U ^ (m + n) * W).card < 2 * (V ^ n * W).card) :
    U ^ m ⊆ V ^ n * W ^ 2 * V ^ n := by
  intro x hx
  let A := V ^ n * W
  let X := A.image (x*·)
  have size : X.card = A.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  have e : A ∪ X ⊆ U ^ (m + n) * W := by
    intro z hz
    rcases mem_union.mp hz with a|a
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp a
      exact mul_mem_mul (pow_subset_pow_left sub (p.pad hu (by omega : n ≤ m + n))) hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp a
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hy
    rw [← mul_assoc]
    exact mul_mem_mul (mem_power hx (pow_subset_pow_left sub hu)) hv
  have nd : ¬ Disjoint A X := by
    intro d
    have le := card_le_card e
    rw [card_union_of_disjoint d, size, ← two_mul] at le
    exact b.not_ge le
  obtain ⟨z, hz, a⟩ := not_disjoint_iff.mp nd
  obtain ⟨y, hy, rfl⟩ := mem_image.mp a
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hy
  obtain ⟨d, hd, c, hc, eq⟩ := mem_mul.mp hz
  have form : x = d * (c * v⁻¹) * u⁻¹ := by rw [← mul_assoc, eq]; group
  rw [form, sq]
  exact mul_mem_mul (mul_mem_mul hd (mul_mem_mul hc (w.inv _ hv))) (inv_power p.inv hu)

end BGT.Gap
