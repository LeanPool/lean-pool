/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.TorsionRemoval
public import LeanPool.EffectiveBGT.QuasipolyFew

/-! The projection of the intersection of a subgroup with a short
power still has small growth in the original covering parameter. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup
open scoped Pointwise

variable {G H : Type} [Group G] [Group H] {A X Y T : Finset G} {n i k : ℕ}

open Classical in
/-- The elements of a finite set lying in a subgroup, represented in that subgroup. -/
def sect (U : Subgroup G) (A : Finset G) : Finset U := A.subtype (· ∈ U)

open Classical in
theorem mem_sect {U : Subgroup G} {x : U} : x ∈ sect U A ↔ x.val ∈ A := mem_subtype

open Classical in
theorem sect_span (T : Finset G) : span (sect (span T) T) = ⊤ :=
  span_le _ (fun _ hx => Subgroup.subset_closure (mem_sect.mpr hx))

open Classical in
theorem sect_stable (h : Stable T T) (U : Subgroup G) :
    Stable (sect U T) (sect U T) := fun _ hx _ hy =>
  mem_sect.mpr (h _ (mem_sect.mp hx) _ (mem_sect.mp hy))

variable [DecidableEq G] [DecidableEq H] {U : Subgroup G} (f : U →* H)

open Classical in
omit [DecidableEq H] in
theorem sect_image (U : Subgroup G) (T : Finset G) :
    (sect U T).image U.subtype ⊆ T := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  exact mem_sect.mp hz

open Classical in
omit [DecidableEq H] in
theorem sect_pow {t : U} (ht : t ∈ (sect U T) ^ n) : t.val ∈ T ^ n := by
  have v := mem_image_of_mem U.subtype ht
  rw [image_pow] at v
  exact pow_subset_pow_left (sect_image U T) v

open Classical in
omit [DecidableEq H] in
theorem power_cover (cov : A ^ 2 ⊆ X * A) (n : ℕ) :
    ∃ B : Finset G, B.card ≤ X.card ^ n ∧ A ^ (n + 1) ⊆ B * A := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨B, h, b⟩ := ih
    refine ⟨B * X, card_mul_le.trans ((Nat.mul_le_mul_right _ h).trans_eq (pow_succ _ _).symm),?_⟩
    rw [pow_succ _ (n + 1), mul_assoc]
    apply (mul_subset_mul b (Subset.refl _)).trans
    rw [mul_assoc, ← sq]
    exact mul_subset_mul (Subset.refl _) cov

open Classical in
theorem image_cover (sym : ∀ a ∈ A, a⁻¹ ∈ A) (cov : Y ⊆ X * A) :
    ((sect U Y).image f).card ≤ X.card * ((sect U (A ^ 2)).image f).card := by
  let B := (sect U Y).image f
  let D := (sect U (A ^ 2)).image f
  choose v hv eq using fun b : ↥B => mem_image.mp b.property
  choose a ha t ht et using fun b => mem_mul.mp (cov (mem_sect.mp (hv b)))
  have diff (b c : ↥B) (e : a b = a c) : b.val⁻¹ * c.val ∈ D := by
    refine mem_image.mpr ⟨(v b)⁻¹ * v c, mem_sect.mpr ?_, by rw [map_mul, map_inv, eq, eq]⟩
    change (v b).val⁻¹ * (v c).val ∈ A ^ 2
    rw [← et, ← et, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left, sq]
    exact mul_mem_mul (sym _ (ht b)) (ht c)
  let F (x : G) := univ.filter (fun b : ↥B => a b = x)
  have size (x : G) : (F x).card ≤ D.card := by
    rcases (F x).eq_empty_or_nonempty with z|⟨b, hb⟩
    · simp [z]
    apply card_le_card_of_injOn (fun c : ↥B => b.val⁻¹ * c.val)
    · intro c hc
      exact diff b c ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm)
    exact fun _ _ _ _ e => Subtype.ext (mul_left_cancel e)
  have full : (univ : Finset ↥B) ⊆ X.biUnion F :=
    fun b _ => mem_biUnion.mpr ⟨a b, ha b, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have h := (card_le_card full).trans (card_biUnion_le.trans
    ((sum_le_sum (fun x _ => size x)).trans (by simp : ∑ _x ∈ X, D.card ≤ X.card * D.card)))
  simpa only [B, D, card_univ, Fintype.card_coe] using h

open Classical in
theorem image_sandwich (sym : ∀ a ∈ A, a⁻¹ ∈ A) (cov : A ^ 2 ⊆ X * A) (card : X.card ≤ k)
    (room : T ^ n ⊆ A ^ 4) :
    let E := (sect U (A ^ 2)).image f
    let B := (sect U T).image f
    (E * B ^ n * E).card ≤ k ^ 7 * E.card := by
  intro E B
  obtain ⟨Y, b, cover⟩ := power_cover cov 7
  have sub : E * B ^ n * E ⊆ (sect U (A ^ 8)).image f := by
    unfold E B
    rw [← image_pow, ← image_mul, ← image_mul]
    apply image_mono
    intro x hx
    obtain ⟨w, hw, t, ht, rfl⟩ := mem_mul.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hw
    exact mem_sect.mpr (show y.val * z.val * t.val ∈ A ^ (2 + 4 + 2) from
      by
        rw [pow_add, pow_add]
        exact mul_mem_mul
          (mul_mem_mul (mem_sect.mp hy) (room (sect_pow hz))) (mem_sect.mp ht))
  exact (card_le_card sub).trans ((image_cover f sym cover).trans
    (Nat.mul_le_mul_right _ (b.trans (Nat.pow_le_pow_left card _))))

end BGT.Layers
