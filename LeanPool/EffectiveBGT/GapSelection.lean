/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapAlphabet
public import LeanPool.EffectiveBGT.WalkDetector

/-! Small generating subsets and finite-index subgroups with small rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
variable {H : Subgroup G} {k L u : ℕ}

open Classical in
theorem extend_code {x : G} (outside : x ∉ H) {C : Finset G} (inside : ∀ c ∈ C, c ∈ H) :
    (C ∪ C.image (fun g => x * g)).card = 2 * C.card := by
  have dis : Disjoint C (C.image (fun g => x * g)) := by
    rw [disjoint_left]
    intro g hg h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    apply outside
    simpa using H.mul_mem (inside _ hg) (H.inv_mem (inside _ hy))
  rw [card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ h => mul_left_cancel h),
      two_mul]

open Classical in
theorem small_generators (h : Alphabet S) (vol : (S ^ k).card < 2 ^ k) :
    ∃ T ⊆ S, Alphabet T ∧ gen T = gen S ∧ T.card ≤ 2 * k + 1 := by
  by_contra bad
  have aux (i : ℕ) (hi : i ≤ k) : ∃ T ⊆ S, Alphabet T ∧ T.card ≤ 2 * i + 1 ∧
      ∃ C ⊆ S ^ i, (∀ c ∈ C, c ∈ gen T) ∧ C.card = 2 ^ i := by
    induction i with
    | zero =>
      refine ⟨{1}, singleton_subset_iff.mpr h.unit, ⟨by simp, by simp⟩, by simp,
        {1}, by simp,?_, by simp⟩
      simp
    | succ i ih =>
      obtain ⟨T, ts, a, sz, C, cs, g, c⟩ := ih (by omega)
      have ex : ∃ x ∈ S, x ∉ gen T := by
        by_contra! no
        exact bad ⟨T, ts, a, le_antisymm (gen_mono ts) (gen_le.mpr no), by omega⟩
      obtain ⟨x, hx, out⟩ := ex
      let U := insert x (insert x⁻¹ T)
      have sub : T ⊆ U := by intro y hy; simp [U, hy]
      have size : U.card ≤ 2 * (i + 1) + 1 :=
        (card_insert_le _ _).trans (by have := card_insert_le x⁻¹ T; omega)
      refine ⟨U, insert_subset hx (insert_subset (h.inv _ hx) ts), ⟨sub a.unit,?_⟩, size,
        C ∪ C.image (fun y => x * y),?_,?_,?_⟩
      · intro y hy
        simp only [U, mem_insert] at hy ⊢
        rcases hy with rfl|rfl|hy
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (inv_inv _)
        exact Or.inr (Or.inr (a.inv _ hy))
      · apply union_subset (cs.trans (pow_subset_pow_right h.unit (Nat.le_succ i)))
        intro y hy
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        rw [pow_succ']
        exact mul_mem_mul hx (cs hz)
      · intro y hy
        rcases mem_union.mp hy with e|e
        · exact gen_mono sub (g _ e)
        obtain ⟨z, hz, rfl⟩ := mem_image.mp e
        exact (gen U).mul_mem (letter (mem_insert_self _ _)) (gen_mono sub (g _ hz))
      rw [extend_code out g, c, pow_succ']
  obtain ⟨_, _, _, _, C, cs, _, size⟩ := aux k le_rfl
  exact vol.not_ge (size.symm.le.trans (card_le_card cs))

open Classical in
theorem colored_cover {β : Type} [Fintype β] (h : Alphabet S) (f : G → β)
    (bound : Fintype.card β ≤ k)
    (meet : ∀ x ∈ S ^ k, ∀ y ∈ S ^ k, f x = f y → x⁻¹ * y ∈ H) :
    Covers H (gen S) := by
  let q := QuotientGroup.mk (s := H)
  let A := (S ^ k).image q
  have pick (i : ↥A) : ∃ x ∈ S ^ k, q x = i.val := mem_image.mp i.property
  choose v hv e using pick
  have inj : Function.Injective (fun i => f (v i)) := by
    intro i j eq
    exact Subtype.ext ((e i).symm.trans ((QuotientGroup.eq.mpr
      (meet _ (hv i) _ (hv j) eq)).trans (e j)))
  have cap := (Fintype.card_le_of_injective _ inj).trans bound
  rw [Fintype.card_coe] at cap
  by_contra nc
  exact (Nat.not_succ_le_self k) ((coset_many h H nc k).trans cap)

open Classical in
theorem rotation_subgroup (h : Alphabet S) (d : Detector S L u) (room : 2 ^ (u ^ 50) ≤ L) :
    ∃ T ⊆ S ^ (2 * 2 ^ (u ^ 50)), Alphabet T ∧ Covers (gen T) (gen S) ∧
      ∀ t ∈ T, d.near t (1 / 100) := by
  obtain ⟨β, j, f, cap, close⟩ := d.paint
  let k := 2 ^ (u ^ 50)
  let T := (S ^ (2 * k)).filter (fun t => ∃ x ∈ S ^ k, ∃ y ∈ S ^ k, f x = f y ∧ x⁻¹ * y = t)
  have pair (x : G) (hx : x ∈ S ^ k) (y : G) (hy : y ∈ S ^ k) (e : f x = f y) :
      x⁻¹ * y ∈ T := mem_filter.mpr ⟨mem_power_le h.unit (inv_power h.inv hx) hy (by omega),
        x, hx, y, hy, e, rfl⟩
  refine ⟨T, filter_subset _ _, ⟨?_,?_⟩,
    colored_cover h f cap (fun x hx y hy e => letter (pair x hx y hy e)),?_⟩
  · simpa only [inv_mul_cancel] using pair 1 (one_mem_pow h.unit) 1 (one_mem_pow h.unit) rfl
  · intro t ht
    obtain ⟨x, hx, y, hy, e, rfl⟩ := (mem_filter.mp ht).2
    rw [mul_inv_rev, inv_inv]
    exact pair _ hy _ hx e.symm
  intro t ht
  obtain ⟨x, hx, y, hy, e, rfl⟩ := (mem_filter.mp ht).2
  exact close _ (h.pad hx room) _ (h.pad hy room) e

end BGT.Gap
