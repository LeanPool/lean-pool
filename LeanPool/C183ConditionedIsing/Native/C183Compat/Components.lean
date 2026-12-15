/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Color.Symmetry

/-! Two actual bonds in contact cannot belong to distinct components
of the true cut quotient. Conversely a connected cut subset closed
under the literal dual contacts is a whole quotient fiber. -/

@[expose] public section

namespace C183Compat
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- No bond of the first set meets a bond of the second set. -/
def separated (E F : Finset (Bond L)) : Prop :=
  ∀ e∈E, ∀ f∈F, ¬meet e f

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem meet_refl (e : Bond L) : meet e e := ⟨e.2,Or.inl rfl,Or.inl rfl⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem meet_symm {e f : Bond L} (h : meet e f) : meet f e := by
  obtain ⟨p,hp,hq⟩ := h
  exact ⟨p,hq,hp⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem separated_symm {E F : Finset (Bond L)} (h : separated E F) :
    separated F E :=
  fun f hf e he m=>h e he f hf (meet_symm m)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem wall_closed_under_contact (s : Mark L) (c : Wall s) {e f : Bond L}
    (eC : e ∈ wallBonds s c) (fA : f ∈ cutBonds s) (m : meet e f) :
    f∈wallBonds s c := by
  obtain ⟨a,p⟩ := (mem_wall _ _ _).mp eC
  let b : Active s := ⟨f,(mem_cut _ _).mp fA⟩
  have eq : wallOf s ⟨e,a⟩=wallOf s b :=
    Quotient.sound (Relation.EqvGen.rel _ _ m)
  exact (mem_wall _ _ _).mpr ⟨b.property,eq.symm.trans p⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem wall_support_subset (s : Mark L) (c : Wall s) : wallBonds s c⊆cutBonds s :=
  fun _ h=>(mem_cut _ _).mpr ((mem_wall _ _ _).mp h).1

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem closed_connected_cut_is_wall (s : Mark L) (A : Finset (Bond L))
    (ne : A.Nonempty) (fr : Frontier (bondGraph L) A) (sub : A ⊆ cutBonds s)
    (closedUnder : ∀ e ∈ A, ∀ f ∈ cutBonds s, meet e f → f ∈ A) :
    ∃ c : Wall s,wallBonds s c=A := by
  obtain ⟨e,ea⟩ := ne
  let x : Active s := ⟨e,(mem_cut _ _).mp (sub ea)⟩
  let c := wallOf s x
  have ec : e∈wallBonds s c := (mem_wall _ _ _).mpr ⟨x.property,rfl⟩
  refine ⟨c,Finset.Subset.antisymm ?_ ?_⟩
  · intro f fc
    obtain ⟨fn,fq⟩ := (mem_wall _ _ _).mp fc
    let y : Active s := ⟨f,fn⟩
    have w : Relation.EqvGen (fun u v : Active s=>meet u.val v.val) x y :=
      Quotient.exact fq.symm
    have carry {a b : Active s}
        (h : Relation.EqvGen (fun u v : Active s=>meet u.val v.val) a b) :
        a.val∈A ↔ b.val∈A := by
      induction h with
      | rel u v m =>
        exact ⟨fun hu=>closedUnder _ hu _ ((mem_cut _ _).mpr v.property) m,
          fun hv=>closedUnder _ hv _ ((mem_cut _ _).mpr u.property) (meet_symm m)⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ij jk => exact ij.trans jk
    exact (carry w).mp ea
  · by_contra bad
    let I := A∩wallBonds s c
    have ine : I.Nonempty := ⟨e,mem_inter.mpr ⟨ea,ec⟩⟩
    have isum : I ⊆ A := inter_subset_left
    have less : I.card<A.card := by
      apply card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨isum,fun eq=>bad (by rw [←eq]; exact inter_subset_right)⟩
    obtain ⟨u,ui,v,va,nv,m⟩ := fr I ine isum less
    have vc := wall_closed_under_contact s c (mem_inter.mp ui).2 (sub va) m.2
    exact nv (mem_inter.mpr ⟨va,vc⟩)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem equal_wall_support_same_pocket {s v : Mark L} {c : Wall s} {d : Wall v}
    (h : wallBonds s c = wallBonds v d) (sc : (wallBonds s c).card < L)
    (sd : (wallBonds v d).card < L) : pocket s c sc=pocket v d sd := by
  have p := pocket_spec v d sd
  have eq (e : Bond L) : C183Walls.restrict v d e=C183Walls.restrict s c e := by
    unfold C183Walls.restrict
    rw [←h]
    by_cases ec : e∈wallBonds s c
    · rw [ite_eq_left ec,ite_eq_left ec,nonzero_bit_eq_one ((mem_wall v d _).mp (h ▸ ec)).1,
        nonzero_bit_eq_one ((mem_wall s c _).mp ec).1]
    · simp [ec]
  apply pocket_unique s c sc _ _ (pocket_spec s c sc)
  refine ⟨p.1.trans ?_,p.2.1.trans ?_,?_⟩
  · funext x y; exact eq (false,(x,y))
  · funext x y; exact eq (true,(x,y))
  · intro x y out
    exact p.2.2 x y (by simpa [columns,rows,←h] using out)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- Every wall of the background has bond count at least the cutoff. -/
def longOnly (R : ℕ) (B : Mark L) : Prop := ∀ c : Wall B,R≤(wallBonds B c).card

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem retained_long_wall {s : Mark L} {R : ℕ} (r : R ≤ L)
    (c : Wall s) (large : R ≤ (wallBonds s c).card) :
    ∃ d : Wall (longBackground s r),wallBonds (longBackground s r) d=wallBonds s c := by
  apply closed_connected_cut_is_wall _ _ (wall_nonempty s c) (wall_frontier s c)
  · intro e he
    obtain ⟨n,q⟩ := (mem_wall _ _ _).mp he
    rw [long_background_cuts]
    apply mem_filter.mpr
    exact ⟨mem_univ _,n,q ▸ large⟩
  · intro e ec f hf m
    rw [long_background_cuts] at hf
    exact wall_closed_under_contact s c ec (long_subset_cuts s R hf) m

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem long_background_has_no_short (s : Mark L) {R : ℕ} (r : R ≤ L) :
    longOnly R (longBackground s r) := by
  intro d
  obtain ⟨e,ed⟩ := wall_nonempty _ d
  have h := wall_support_subset _ d ed
  rw [long_background_cuts] at h
  obtain ⟨n,big⟩ := (mem_filter.mp h).2
  let c := wallOf s ⟨e,n⟩
  obtain ⟨k,kk⟩ := retained_long_wall r c big
  have ek : e∈wallBonds (longBackground s r) k := by
    rw [kk]
    exact (mem_wall _ _ _).mpr ⟨n,rfl⟩
  obtain ⟨_,d_eq⟩ := (mem_wall _ _ _).mp ed
  obtain ⟨_,k_eq⟩ := (mem_wall _ _ _).mp ek
  rw [d_eq.symm.trans k_eq,kk]
  exact big

end
end C183Compat
