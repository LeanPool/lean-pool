/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RankJoint

/-! Transfer the conjugation counts in a developed model to the
actual global subgroup, via a second map that kills the small kernel.
The kernel of the action descends into the centre. -/

@[expose] public noncomputable section
namespace BGT.Layers
open scoped commutatorElement
open Finset Subgroup

variable {U W H G : Type} [Group U] [Group W] [Group H] [Group G]
    {q : U →* W} {f : W →* H} {g : U →* G} {D : Finset W} {r : ℕ}
    {L : Subgroup U} {V K : Subgroup G}

open Classical in
theorem central_transfer (a : L.map q = span D) (b : L.map g = V)
    (kill : ∀ x ∈ L, q x = 1 → g x ∈ K) [hn : (K.subgroupOf V).Normal]
    (act : ∀ w, f w = 1 → ∀ y ∈ D, ⁅w, y⁆ = 1)
    (rank : RankLE ((span D).map f) r) (cls : (span D).map f ≤ upperCentralSeries H r) :
    let Q := V ⧸ K.subgroupOf V
    upperCentralSeries Q (r + 1) = ⊤ ∧ RankLE (⊤ : Subgroup (Q ⧸ center Q)) r := by
  intro Q
  let v : L →* V := (g.comp L.subtype).codRestrict V (fun x => b.le ⟨_, x.property, rfl⟩)
  let p : L →* Q := (QuotientGroup.mk' _).comp v
  have onto : Function.Surjective p := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x, hx, e⟩ := b.ge y.property
    exact ⟨⟨x, hx⟩, congrArg (QuotientGroup.mk' (K.subgroupOf V)) (Subtype.ext e : v ⟨x, hx⟩ = y)⟩
  let t := f.comp (q.comp L.subtype)
  have im : (⊤ : Subgroup L).map t = (span D).map f := by
    unfold t
    rw [← a, ← Subgroup.map_map, ← Subgroup.map_map, ← MonoidHom.range_eq_map, subtype_range]
  have ker (x : L) (_ : x ∈ (⊤ : Subgroup L)) (hx : t x = 1) : p x ∈ center Q := by
    have e : q x.val ∈ centralizer (span D : Set W) := by
      rw [span, centralizer_closure, mem_centralizer_iff]
      exact fun y hy => (commutatorElement_eq_one_iff_mul_comm.mp (act _ hx y hy)).symm
    apply mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := onto y
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff (v ⁅z, x⁆)).mpr
    change g (⁅z, x⁆ : L).val ∈ K
    apply kill _ (⁅z, x⁆ : L).property
    change q ⁅z.val, x.val⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mem_centralizer_iff.mp e _ (a.le ⟨_, z.property, rfl⟩)
  rw [← im] at rank cls
  let j := QuotientGroup.mk' (center Q)
  refine ⟨projected_class cls (map_top_of_surjective p onto) ker,?_⟩
  have sur : Function.Surjective (j.comp p) := (QuotientGroup.mk'_surjective _).comp onto
  rw [← map_top_of_surjective _ sur]
  exact rank.down (fun x hx z => (QuotientGroup.eq_one_iff _).mpr (ker x hx z))

end BGT.Layers
