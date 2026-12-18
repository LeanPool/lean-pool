/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Selected
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqTest

/-!
# Restricting a presentation to its geometric support

Only pointwise containment of the selected boundary paths is needed.
The retraction of the bouquet kills the omitted edges. It carries the
original reading to the required reading on the selected subalphabet.
-/
@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose.Marking
universe u
variable {X : Type u} [TopologicalSpace X] {J L : Type}
  {a : Attachment X J 2} {r : J → FreeGroup L} (m : Marking a r)
variable (F : Finset J) (B : Finset L)

/-- The bouquet portion of the selected subcomplex. -/
def graphPart : Set (m.selected F B) := {y | y.val ∈ m.selectedGraph B}

/-- The bouquet base point regarded as a point of the selected graph. -/
def basePart : m.graphPart F B := ⟨⟨m.pt.val,.inl (.inl rfl)⟩,.inl rfl⟩

/-- A retained loop viewed as a path in the selected graph. -/
def edgePart (l : B) : Path (m.basePart F B) (m.basePart F B) where
  toFun t := ⟨⟨(m.b.edge l.val t).val,.inl (.inr ⟨l,t,rfl⟩)⟩,.inr ⟨l,t,rfl⟩⟩
  continuous_toFun := ((continuous_subtype_val.comp (m.b.edge l.val).continuous).subtype_mk
    _).subtype_mk _
  source' := Subtype.ext (Subtype.ext (congrArg (fun x : a.lower => x.val) (m.b.edge l.val).source))
  target' := Subtype.ext (Subtype.ext (congrArg (fun x : a.lower => x.val) (m.b.edge l.val).target))

variable [T2Space X]

/-- The bouquet consisting of the retained generator loops. -/
def bouquetPart : Bouquet B (m.basePart F B) where
  edge := m.edgePart F B
  quotient := by
    apply IsQuotientMap.of_surjective_continuous
    · intro x
      rcases x.property with h|⟨l,t,h⟩
      · exact ⟨.inl (),Subtype.ext (Subtype.ext h.symm)⟩
      · exact ⟨.inr ⟨l,t⟩,Subtype.ext (Subtype.ext h)⟩
    · exact continuous_sum_dom.mpr
        ⟨continuous_const,continuous_sigma fun l => (m.edgePart F B l).continuous⟩
  away := by
    intro l t h
    exact m.b.away l.val t (Subtype.ext (congrArg (fun y => y.val.val) h))
  disjoint := by
    intro l k s t ne h
    have ne' : m.b.edge l.val s ≠ m.pt :=
      fun he => ne (Subtype.ext (Subtype.ext (congrArg (fun x : a.lower => x.val) he)))
    obtain ⟨hl,ht⟩ := m.b.disjoint l.val k.val s t ne'
      (Subtype.ext (congrArg (fun y => y.val.val) h))
    exact ⟨Subtype.ext hl,ht⟩

/-- The characteristic chart of a retained disk with image in the selected subcomplex. -/
def facePart (j : F) : C(Disk 2,m.selected F B) :=
  ⟨fun z => ⟨a.chart j.val z,.inr ⟨j,z,rfl⟩⟩,(a.chart j.val).continuous.subtype_mk _⟩

/-- Present the selected subcomplex as the retained bouquet together with the retained disks. -/
def attachmentPart (h : m.Supported F B) : Attachment (m.selected F B) F 2 :=
  let b := m.bouquetPart F B
  letI : CompactSpace (m.graphPart F B) :=
    b.quotient.surjective.compactSpace b.quotient.continuous
  { lower := m.graphPart F B
    closed_lower := isCompact_iff_compactSpace.mpr inferInstance |>.isClosed
    chart := m.facePart F B
    boundary := by
      intro j z hz
      change a.chart j.val z ∈ m.selectedGraph B
      rw [← square_uv z]
      rcases boundary_square z hz with he|he
      · rw [he,m.bottom]
        exact h j _
      · rw [m.sides _ _ _ he]
        exact .inl rfl
    interior := by
      intro j z hz he
      apply a.interior j.val z hz
      change a.chart j.val z ∈ m.selectedGraph B at he
      rcases he with eq|⟨l,t,eq⟩
      · rw [eq]; exact m.pt.property
      · rw [← eq]; exact (m.b.edge l.val t).property
    disjoint := by
      intro j k z w hz hw eq
      obtain ⟨hj,he⟩ := a.disjoint j.val k.val z w hz hw (congrArg Subtype.val eq)
      exact ⟨Subtype.ext hj,he⟩
    quotient := by
      apply IsQuotientMap.of_surjective_continuous
      · intro x
        rcases x.property with hx|⟨j,z,eq⟩
        · exact ⟨.inl ⟨x,hx⟩,rfl⟩
        · exact ⟨.inr ⟨j,z⟩,Subtype.ext eq⟩
      · exact continuous_sum_dom.mpr
          ⟨continuous_subtype_val,continuous_sigma fun j => (m.facePart F B j).continuous⟩ }

omit [T2Space X] in
/-- The selected graph is a retract, and the retraction fixes
the entire attaching path of each selected face. -/
theorem retractPart (h : m.Supported F B) :
    ∃ (g : C(a.lower,m.graphPart F B)), g m.pt = m.basePart F B ∧
      (∀ l : B, ∀ t, g (m.b.edge l.val t) = m.edgePart F B l t) ∧
      ∀ j : F, ∀ t, (g (m.loop j.val t)).val.val = (m.loop j.val t).val := by
  classical
  let y := m.basePart F B
  let p : L → Path y y :=
    fun l => if hl : l ∈ B then m.edgePart F B ⟨l,hl⟩ else Path.refl y
  obtain ⟨g,hg,hp⟩ := m.b.glue y p
  have he (l : B) (t : I) : g (m.b.edge l.val t) = m.edgePart F B l t := by
    rw [hp]
    simp only [p,dite_eq_left l.property]
  refine ⟨g,hg,he,?_⟩
  intro j t
  rcases h j t with hz|⟨l,u,hu⟩
  · rw [show m.loop j.val t = m.pt from Subtype.ext hz,hg]
    rfl
  · rw [show m.loop j.val t = m.b.edge l.val u from Subtype.ext hu.symm,he]
    rfl

theorem restrictPart (h : m.Supported F B) (s : F → FreeGroup B)
    (compat : ∀ j, FreeGroup.map (Subtype.val : B → L) (s j) = r j.val) :
    Nonempty (Marking (m.attachmentPart F B h) s) := by
  obtain ⟨g,hg,he,hl⟩ := m.retractPart F B h
  let p (j : F) : Path (m.basePart F B) (m.basePart F B) :=
    ((m.loop j.val).map g.continuous).cast hg.symm hg.symm
  have hs : (FundamentalGroup.mapOfEq g hg).comp
      ((FreeGroup.lift fun l => cls (m.b.edge l)).comp
        (FreeGroup.map (Subtype.val : B → L))) =
      FreeGroup.lift (fun l => cls (m.edgePart F B l)) := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.map.of,
      FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,cls,FundamentalGroup.mapOfEq_apply]
    exact congrArg cls (Path.ext (funext (he l)))
  refine ⟨⟨m.basePart F B,m.bouquetPart F B,p,?_,?_,?_⟩⟩
  · intro j
    have eq := DFunLike.congr_fun hs (s j)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, compat, m.reads, cls,
      FundamentalGroup.mapOfEq_apply] at eq
    exact eq.symm
  · intro j t
    exact Subtype.ext ((m.bottom j.val t).trans (hl j t).symm)
  · intro j t u w
    exact Subtype.ext (m.sides j.val t u w)

open CyclicTowers.Presentation in
theorem selected_contractible (h : m.Supported F B) (s : F → FreeGroup B)
    (compat : ∀ j, FreeGroup.map (Subtype.val : B → L) (s j) = r j.val)
    (triv : Subsingleton (Old s)) (bij : Function.Bijective (boundary ℤ s)) :
    ContractibleSpace (m.selected F B) := by
  obtain ⟨n⟩ := m.restrictPart F B h s compat
  exact n.contractible_of_trivial triv bij

end WhiteheadDirect.Rose.Marking
