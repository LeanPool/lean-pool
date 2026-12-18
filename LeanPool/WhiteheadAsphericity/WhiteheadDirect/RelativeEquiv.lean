/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RelativeAttach
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.AttachEquiv

/-!
# Restricting a change of attaching maps to subspaces

The lower homeomorphism identifies the retained lower skeleta. Interior
membership identifies the retained disks. These two tests also give the
closed set criterion for the target subspace. Restricting the tracks then
gives an equivalence of the two restricted attachments.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open WhiteheadDirect.RelativeAttach
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.AttachEquiv

variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a : Attachment X J 2} {b : Attachment Y J 2} (E : AttachEquiv a b)
    {A : Set X} {B : Set Y}

theorem reindex_quotient {P Q : J → Prop} (d : Attachment Y (Subtype Q) 2)
    (eq : ∀ j, P j ↔ Q j) :
    IsQuotientMap (Sum.elim (Subtype.val : d.lower → Y)
      (fun p : Σ _ : Subtype P, Disk 2 => d.chart ⟨p.1.val, (eq _).mp p.1.property⟩ p.2)) := by
  cases (funext fun j => propext (eq j))
  exact d.quotient

/-- Transport an attachment along equivalent predicates on the disk indices. -/
def reindex {P Q : J → Prop} (d : Attachment Y (Subtype Q) 2)
    (eq : ∀ j, P j ↔ Q j) : Attachment Y (Subtype P) 2 where
  lower := d.lower
  closed_lower := d.closed_lower
  chart i := d.chart ⟨i.val, (eq _).mp i.property⟩
  boundary i := d.boundary ⟨i.val, (eq _).mp i.property⟩
  interior i := d.interior ⟨i.val, (eq _).mp i.property⟩
  disjoint i j z w hz hw h := by
    obtain ⟨he, hz⟩ := d.disjoint ⟨i.val, (eq _).mp i.property⟩
      ⟨j.val, (eq _).mp j.property⟩ z w hz hw h
    exact ⟨Subtype.ext (congrArg (Subtype.val : Subtype Q → J) he), hz⟩
  quotient := reindex_quotient d eq

variable (ha : RelativeAttach a A)
    (h : ∀ j, (∀ z, a.chart j z ∈ A) → ∀ z, b.chart j z ∈ B)
    (base : ∀ x : a.lower, x.val ∈ A → (E.e x).val ∈ B)
    (rev : ∀ y : b.lower, y.val ∈ B → (E.e.symm y).val ∈ A)
    (slide : ∀ j, (∀ z, a.chart j z ∈ A) → ∀ t z, (E.slide j (t, z)).val ∈ B)
    (back : ∀ j (z : Disk 2), ‖z.val‖ < 1 → b.chart j z ∈ B → ∀ w, a.chart j w ∈ A)

include ha h base rev back in
theorem relativeTarget : RelativeAttach b B := by
  have stable (j : J) (z : Disk 2) (hz : ‖z.val‖ < 1) (hm : b.chart j z ∈ B) :=
    h j (back j z hz hm)
  refine ⟨?_, stable⟩
  have low : IsClosed ((Subtype.val : b.lower → Y) ⁻¹' B) := by
    convert ha.closed.preimage (continuous_subtype_val.comp E.e.symm.continuous) using 1
    ext y
    refine ⟨rev y, fun hy => ?_⟩
    change y.val ∈ B
    simpa only [E.e.apply_symm_apply] using base (E.e.symm y) hy
  have both : IsClosed (b.lower ∩ B) := by
    convert b.closed_lower.isClosedMap_subtype_val _ low using 1
    ext y
    exact ⟨fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩⟩
  apply b.quotient.isClosed_preimage.mp
  rw [isClosed_sum_iff, isClosed_sigma_iff]
  refine ⟨low, fun j => ?_⟩
  change IsClosed (b.chart j ⁻¹' B)
  by_cases hj : ∀ z, b.chart j z ∈ B
  · rw [Set.eq_univ_of_forall (show ∀ z, z ∈ b.chart j ⁻¹' B from hj)]
    exact isClosed_univ
  · convert both.preimage (b.chart j).continuous using 1
    ext z
    refine ⟨fun hz => ⟨?_, hz⟩, fun hz => hz.2⟩
    rcases (Attachment.disk_norm_le z).lt_or_eq with hlt|he
    · exact (hj (stable j z hlt hz)).elim
    · exact b.boundary j z he

include ha h base rev slide back in
/-- Extend the lower-space homotopy equivalence across the retained relative attachments. -/
def relativeEquiv : ContinuousMap.HomotopyEquiv A B := by
  let hb := E.relativeTarget ha h base rev back
  have kept (j : J) : (∀ z, a.chart j z ∈ A) ↔ (∀ z, b.chart j z ∈ B) :=
    ⟨h j, fun hj => back j (diskCenter 2)
      (by change ‖(0 : Fin 2 → ℝ)‖ < 1; rw [norm_zero]; exact zero_lt_one) (hj _)⟩
  let b' : Attachment B (Keep a A) 2 := reindex hb.restrict kept
  let r : R a A ≃ₜ R b B := E.e.subtype fun x =>
    ⟨base x, fun hx => by
      change x.val ∈ A
      simpa only [E.e.symm_apply_apply] using rev (E.e x) hx⟩
  let e : ha.restrict.lower ≃ₜ b'.lower :=
    (ha.lowerEquiv.symm.trans r).trans hb.lowerEquiv
  suffices d : AttachEquiv ha.restrict b' from d.equiv
  refine ⟨e, fun j => ?_⟩
  refine {
    toFun := fun p => hb.lowerEquiv ⟨E.slide j.val p, slide _ j.property p.1 p.2⟩
    continuous_toFun := hb.lowerEquiv.continuous.comp ((E.slide j.val).continuous.subtype_mk _)
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }
  · exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.lower → Y) ((E.slide
    j.val).apply_zero z)))
  · exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.lower → Y) ((E.slide
    j.val).apply_one z)))

include ha h base rev slide back in
theorem relative : ∃ f : C(A, B), ∃ g : C(B, A), (g.comp f).Homotopic (ContinuousMap.id A) := by
  let d := E.relativeEquiv ha h base rev slide back
  exact ⟨d.toFun, d.invFun, d.left_inv⟩

end WhiteheadDirect.AttachEquiv
