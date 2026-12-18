/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.DiskPort
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PeriodArcs
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.QuotientMoves

/-!
# Attaching a finite family of disks to a compact Hausdorff space

The relation on the disjoint sum is the union of the diagonal and the
image of the kernel pair of the boundary map. Both pieces are compact.
In particular the quotient is Hausdorff even for non-injective attaching
maps.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.DiskHEP
noncomputable section
namespace WhiteheadDirect.Reattachment
universe u

variable {G J : Type u} [TopologicalSpace G]

/-- A topological realization of the given family of disk attachments. -/
structure Realization (r : J → C(Period.S, G)) where
  /-- The underlying space of the attached disks and base. -/
  space : Type u
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [hausdorff : T2Space space]
  /-- The inclusion of the base into the attachment space. -/
  incl : C(G, space)
  injective : Function.Injective incl
  /-- The characteristic maps of the attached disks. -/
  disk : J → C(Disk 2, space)
  boundary : ∀ j s, disk j (boundaryInclusion 2 s) = incl (r j s)
  separate : ∀ j (z : Disk 2), ‖z.val‖ < 1 → ∀ g, disk j z ≠ incl g
  unique : ∀ j (z : Disk 2), ‖z.val‖ < 1 → ∀ k w, disk j z = disk k w → j = k ∧ z = w
  cover : ∀ x, (∃ g, incl g = x) ∨ ∃ j z, disk j z = x

attribute [instance] Realization.top Realization.compact Realization.hausdorff

namespace Gluing

/-- Representatives from the base and from the disjoint attaching disks. -/
abbrev Rep (G J : Type u) := G ⊕ Σ _ : J, Disk 2
/-- Representatives from the base and the disjoint disk boundaries. -/
abbrev Rim (G J : Type u) := G ⊕ Σ _ : J, Period.S

/-- Include the base and disk boundaries in the disjoint representative space. -/
def inc : C(Rim G J, Rep G J) :=
  ⟨Sum.elim Sum.inl (fun p => .inr ⟨p.1, boundaryInclusion 2 p.2⟩),
   continuous_sum_dom.mpr ⟨continuous_inl, continuous_sigma fun _ =>
    continuous_inr.comp (continuous_sigmaMk.comp (boundaryInclusion 2).continuous)⟩⟩

theorem inc_injective : Function.Injective (inc (G := G) (J := J)) := by
  rintro (g|⟨j, s⟩) (h|⟨k, t⟩) he
  · exact congrArg Sum.inl (Sum.inl.inj he)
  · cases he
  · cases he
  · obtain ⟨rfl, hst⟩ := Sigma.mk.inj (Sum.inr.inj he)
    have heq : boundaryInclusion 2 s = boundaryInclusion 2 t := eq_of_heq hst
    have hs : s = t := Subtype.ext (congrArg (fun z : Disk 2 => z.val) heq)
    rw [hs]

variable (r : J → C(Period.S, G))

/-- Evaluate each boundary representative at its attaching point in the base. -/
def value : C(Rim G J, G) :=
  ⟨Sum.elim id (fun p => r p.1 p.2),
    continuous_sum_dom.mpr ⟨continuous_id, continuous_sigma fun j => (r j).continuous⟩⟩

/-- Identify precisely the boundary representatives with the same attaching point. -/
def rel (x y : Rep G J) : Prop :=
  x = y ∨ ∃ a b : Rim G J, inc a = x ∧ inc b = y ∧ value r a = value r b

theorem equiv : Equivalence (rel r) where
  refl _ := .inl rfl
  symm := by
    rintro x y (rfl|⟨a, b, rfl, rfl, he⟩)
    · exact .inl rfl
    · exact .inr ⟨b, a, rfl, rfl, he.symm⟩
  trans := by
    rintro x y z (rfl|⟨a, b, rfl, rfl, he⟩) hc
    · exact hc
    rcases hc with rfl|⟨c, d, hc, rfl, hd⟩
    · exact .inr ⟨a, b, rfl, rfl, he⟩
    obtain rfl := inc_injective hc
    exact .inr ⟨a, d, rfl, rfl, he.trans hd⟩

variable [CompactSpace G] [T2Space G] [Finite J]

theorem closed : IsClosed {z : Rep G J × Rep G J | rel r z.1 z.2} := by
  let f : Rim G J × Rim G J → Rep G J × Rep G J := fun v => (inc v.1, inc v.2)
  have hf : Continuous f := (inc.continuous.comp continuous_fst).prodMk
    (inc.continuous.comp continuous_snd)
  let K := {v : Rim G J × Rim G J | value r v.1 = value r v.2}
  have hk : IsClosed K := isClosed_eq ((value r).continuous.comp continuous_fst)
    ((value r).continuous.comp continuous_snd)
  have he : {z : Rep G J × Rep G J | rel r z.1 z.2} =
      {z | z.1 = z.2} ∪ f '' K := by
    ext ⟨x, y⟩
    constructor
    · rintro (h|⟨a, b, rfl, rfl, h⟩)
      · exact .inl h
      · exact .inr ⟨(a, b), h, rfl⟩
    · rintro (h|⟨⟨a, b⟩, hab, hf'⟩)
      · exact .inl h
      · exact .inr ⟨a, b, congrArg Prod.fst hf', congrArg Prod.snd hf', hab⟩
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union (hk.isCompact.image hf).isClosed

omit [CompactSpace G] [T2Space G] [Finite J] in
theorem interior {j : J} {z : Disk 2} (hz : ‖z.val‖ < 1) {y : Rep G J}
    (h : rel r (.inr ⟨j, z⟩) y) : (.inr ⟨j, z⟩ : Rep G J) = y := by
  rcases h with he|⟨a, b, he, _⟩
  · exact he
  rcases a with g|⟨k, s⟩
  · cases he
  obtain ⟨rfl, hs⟩ := Sigma.mk.inj (Sum.inr.inj he)
  have eq : boundaryInclusion 2 s = z := eq_of_heq hs
  rw [← eq] at hz
  have hnorm : ‖s.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using s.property
  exact False.elim (hz.ne hnorm)

omit [CompactSpace G] [T2Space G] [Finite J] in
theorem at_graph {a : Rim G J} {g : G} (h : inc a = .inl g) : value r a = g :=
  congrArg (value r) (inc_injective (show inc a = inc (.inl g : Rim G J) from h))

/-- Construct the attachment space by taking the quotient by the boundary identifications. -/
def realize : Realization r := by
  let p := QuotientMoves.projectionOfClosed (rel r) (equiv r) (closed r)
  refine
    { space := p.space
      incl := ⟨fun g => p.proj (.inl g), p.proj.continuous.comp continuous_inl⟩
      injective := ?_
      disk := fun j => ⟨fun z => p.proj (.inr ⟨j, z⟩),
        p.proj.continuous.comp (continuous_inr.comp continuous_sigmaMk)⟩
      boundary := ?_
      separate := ?_
      unique := ?_
      cover := ?_ }
  · intro g h he
    rcases (p.fibers _ _).mp he with he|⟨a, b, ha, hb, hab⟩
    · exact Sum.inl.inj he
    · exact (at_graph r ha).symm.trans (hab.trans (at_graph r hb))
  · intro j s
    exact (p.fibers _ _).mpr (.inr ⟨.inr ⟨j, s⟩, .inl (r j s), rfl, rfl, rfl⟩)
  · intro j z hz g he
    cases interior r hz ((p.fibers _ _).mp he)
  · intro j z hz k w he
    obtain ⟨rfl, hw⟩ := Sigma.mk.inj (Sum.inr.inj (interior r hz ((p.fibers _ _).mp he)))
    exact ⟨rfl, eq_of_heq hw⟩
  · intro x
    obtain ⟨g|⟨j, z⟩, rfl⟩ := p.quotient.surjective x
    · exact .inl ⟨g, rfl⟩
    · exact .inr ⟨j, z, rfl⟩

end Gluing
end WhiteheadDirect.Reattachment
