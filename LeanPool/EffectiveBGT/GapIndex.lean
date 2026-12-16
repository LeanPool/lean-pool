/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.GroupTheory.Schreier
public import LeanPool.EffectiveBGT.GapCyclic

/-! Moving between a finite-index cover in the ambient group and a
finite-index subgroup in its own right. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset
open scoped Pointwise

variable {G : Type} [Group G] {H N : Subgroup G} {r : ℕ}

open Classical in
theorem Covers.index (c : Covers N H) (le : N ≤ H) : (N.subgroupOf H).FiniteIndex := by
  obtain ⟨S, h⟩ := c
  apply Covers.finiteIndex
  refine ⟨S.subtype (· ∈ H),?_⟩
  intro k _
  obtain ⟨t, ht, m⟩ := h k.val k.property
  have tH : t ∈ H := by
    simpa [mul_assoc] using H.mul_mem k.property (H.inv_mem (le m))
  exact ⟨⟨t, tH⟩, mem_subtype.mpr ht, m⟩

open Classical in
theorem of_index {A : Subgroup H} (fi : A.FiniteIndex) : Covers (A.map H.subtype) H := by
  have : Finite (H ⧸ A) := Subgroup.finiteIndex_iff_finite_quotient.mp fi
  have := Fintype.ofFinite (H ⧸ A)
  choose f hf using (QuotientGroup.mk_surjective (s := A))
  refine ⟨univ.image (fun i => (f i).val),?_⟩
  intro x hx
  let a := (⟨x, hx⟩ : H)
  let i := QuotientGroup.mk (s := A) a
  exact ⟨(f i).val, mem_image_of_mem _ (mem_univ i), (f i)⁻¹ * a, QuotientGroup.eq.mp (hf i), rfl⟩

open Classical in
theorem Covers.power (c : Covers N H) (le : N ≤ H) :
    ∃ p : ℕ, 0 < p ∧ ∀ x ∈ H, x ^ p ∈ N := by
  have t := c.index le
  refine ⟨(N.subgroupOf H).index.factorial, Nat.factorial_pos _,?_⟩
  intro x hx
  exact Subgroup.pow_mem_of_index_ne_zero_of_dvd t.index_ne_zero (⟨x, hx⟩ : H)
    (fun _ a b => Nat.dvd_factorial a b)

open Classical in
theorem Covers.reps (c : Covers N H) :
    ∃ R : Finset G, 1 ∈ R ∧ ∀ x ∈ H, ∃ t ∈ R, x * t⁻¹ ∈ N := by
  obtain ⟨S, h⟩ := c
  refine ⟨insert 1 (S.image Inv.inv), mem_insert_self _ _,?_⟩
  intro x hx
  obtain ⟨t, ht, e⟩ := h _ (H.inv_mem hx)
  refine ⟨t⁻¹, mem_insert_of_mem (mem_image_of_mem _ ht),?_⟩
  simpa using N.inv_mem e

open Classical in
theorem gen_fg (S : Finset G) : Group.FG (gen S) :=
  (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr ⟨S, rfl, S.finite_toSet⟩)

open Classical in
theorem Covers.fg [Group.FG H] (c : Covers N H) (le : N ≤ H) : Group.FG N := by
  have := c.index le
  have e := Subgroup.subgroupOfEquivOfLe le
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

open Classical in
theorem nilpotent_sub (le : N ≤ H) (nil : Group.IsNilpotent H) : Group.IsNilpotent N := by
  apply (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe le)).mp
  infer_instance

variable [DecidableEq G]

open Classical in
theorem PowerRank.detecting (rank : PowerRank H r) (sub : N ≤ H) (fi : Covers N H) :
    ∃ F : Finset G, (∀ x ∈ F, x ∈ N) ∧ F.card ≤ r ∧
      ∃ p : ℕ, 0 < p ∧ ∀ x ∈ N, x ^ p ∈ gen F := by
  obtain ⟨k, hk, pow⟩ := fi.power sub
  obtain ⟨T, ts, sz, f⟩ := rank
  let F := T.image (fun t => t ^ k)
  have ss : ∀ x ∈ F, x ∈ N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact pow y (ts y hy)
  obtain ⟨p, hp, b⟩ := (f k hk).power ((gen_le.mpr ss).trans sub)
  exact ⟨F, ss, card_image_le.trans sz, p, hp, fun _ e => b _ (sub e)⟩

end BGT.Gap
