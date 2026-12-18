/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortRoseData

/-!
# The one-vertex skeleton and its disk attachment

A CW complex with a single vertex realizes the abstract bouquet on any
numbering of its edges. The disk attachment of a finite complex can also
be indexed by any numbering of the two-cells. No assumptions on its
relators are needed for either construction.
-/
@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {J B : Type}

namespace EdgeMap
variable [Unique (vertex X)] (e : B ≃ edge X)

/-- The based loop associated with a retained edge of the shortened target. -/
def loopAt (a : B) : Path (point (default : vertex X)) (point default) where
  toFun := path (e a)
  continuous_toFun := (path (e a)).continuous
  source' := (path_zero _).trans (congrArg point (Subsingleton.elim _ _))
  target' := (path_one _).trans (congrArg point (Subsingleton.elim _ _))

theorem away_vertex (a : B) (t : I) (h : loopAt e a t = point default) :
    t = 0 ∨ t = 1 := by
  apply (path_notMem_openCell_iff (e a) t).mp
  change path (e a) t = point default at h
  have he : path (e a) t = path (e a) 0 :=
    h.trans (congrArg point (Subsingleton.elim default (left (e a))) |>.trans (path_zero _).symm)
  rw [he]
  exact (path_notMem_openCell_iff _ _).mpr (.inl rfl)

private theorem open_at (a : B) (t : I) (ht : loopAt e a t ≠ point default) :
    (loopAt e a t).val ∈ RelCWComplex.openCell 1 (e a) := by
  by_contra hn
  rcases (path_notMem_openCell_iff (e a) t).mp hn with rfl|rfl
  · exact ht (loopAt e a).source
  · exact ht (loopAt e a).target

private theorem index_open (a b : B) (s t : I) (hs : loopAt e a s ≠ point default)
    (he : loopAt e a s = loopAt e b t) : a = b := by
  have ht := open_at e b t (he ▸ hs)
  have ho := open_at e a s hs
  rw [he] at ho
  have hh := RelCWComplex.eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr ⟨_, ho, ht⟩)
  exact e.injective (eq_of_heq (Sigma.mk.inj hh).2)

private theorem parameter_open (a : B) (s : I) (hs : loopAt e a s ≠ point default) :
    (TwoSphere.pack (fun _ : Fin 1 => s)).val ∈ (RelCWComplex.map 1 (e a)).source := by
  let z := TwoSphere.pack (fun _ : Fin 1 => s)
  rw [RelCWComplex.source_eq, mem_ball]
  apply lt_of_le_of_ne (mem_closedBall.mp z.property)
  intro h
  have hb := Rose.Charts.time_boundary z h
  have hz : Rose.Charts.time z = s := congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0
  rw [hz] at hb
  rcases hb with rfl|rfl
  · exact hs (loopAt e a).source
  · exact hs (loopAt e a).target

/-- The bouquet of all retained generator loops. -/
def bouquet [Finite B] : Rose.Bouquet B (point (default : vertex X)) where
  edge := loopAt e
  away := away_vertex e
  disjoint := by
    intro a b s t hs he
    obtain rfl := index_open e a b s t hs he
    have ht : loopAt e a t ≠ point default := he ▸ hs
    have eq := (RelCWComplex.map 1 (e a)).injOn (parameter_open e a s hs)
      (parameter_open e a t ht) (congrArg Subtype.val he)
    have h : TwoSphere.pack (fun _ : Fin 1 => s) = TwoSphere.pack (fun _ : Fin 1 => t) :=
      Subtype.ext eq
    exact ⟨rfl, (congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0).symm.trans
      ((congrArg Rose.Charts.time h).trans (congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 =>
        t)) 0))⟩
  quotient := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_const, continuous_sigma fun a => (loopAt e a).continuous⟩)
    intro x
    rcases cover x with ⟨v, rfl⟩|⟨f, t, rfl⟩
    · exact ⟨.inl (), congrArg point (Subsingleton.elim default v)⟩
    · obtain ⟨a, rfl⟩ := e.surjective f
      exact ⟨.inr ⟨a, t⟩, rfl⟩

end EdgeMap

namespace Rose

/-- Present the shortened target as a numbered attachment of disks to its graph. -/
def numbered [CompactSpace X] [Finite J] (hd : DimLETwo (univ : Set X))
    (e : J ≃ RelCWComplex.cell (univ : Set X) 2) : Attachment X J 2 :=
  let a := actualAttachment 2 hd
  { lower := a.lower
    closed_lower := a.closed_lower
    chart := a.chart ∘ e
    boundary := fun j => a.boundary (e j)
    interior := fun j => a.interior (e j)
    disjoint := fun j k z w hz hw h => (a.disjoint (e j) (e k) z w hz hw h).imp_left fun he =>
      e.injective he
    quotient := by
      let : CompactSpace a.lower := isCompact_iff_compactSpace.mp a.closed_lower.isCompact
      refine IsQuotientMap.of_surjective_continuous ?_
        (continuous_sum_dom.mpr ⟨continuous_subtype_val,
          continuous_sigma fun j => (a.chart (e j)).continuous⟩)
      intro x
      obtain ⟨r, rfl⟩ := a.quotient.surjective x
      rcases r with y|⟨j, z⟩
      · exact ⟨.inl y, rfl⟩
      · obtain ⟨i, rfl⟩ := e.surjective j
        exact ⟨.inr ⟨i, z⟩, rfl⟩ }

/-- The bottom side of a characteristic square is a path in the lower
space with the prescribed endpoints whenever the other sides are fixed. -/
def bottomPath (a : Attachment X J 2) (p : a.lower) (j : J)
    (sides : ∀ s t, s = 0 ∨ s = 1 ∨ t = 1 → a.chart j (square s t) = p.val) :
    Path p p where
  toFun s := ⟨a.chart j (square s 0), a.boundary j _ (by
    have hb : (square s 0).val ∈ sphere 0 1 := TwoSphere.pack_rim ⟨1, .inl rfl⟩
    rwa [mem_sphere, dist_zero_right] at hb)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (a.chart j).continuous.comp (TwoSphere.pack.continuous.comp ?_)
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [hi, ite_true]; exact continuous_id
    · simp only [hi, ite_false]; exact continuous_const
  source' := Subtype.ext (sides _ _ (.inl rfl))
  target' := Subtype.ext (sides _ _ (.inr (.inl rfl)))

end Rose
end WhiteheadDirect
