/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Compat.Families

/-! A contour can be rooted without the random marks or a currently
restored spin. Choose a literal bond from its support, then the unique
incident primal spin in its compact pocket. Doubled-walk codes rooted
at that site have only four first-port choices, with no volume factor. -/

@[expose] public section

namespace C183Compat
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- A chosen cut bond of a grid, with the default horizontal origin bond for an empty cut set. -/
def gridRoot (u : Grid L) : Bond L :=
  if h : (gridCuts u).Nonempty then h.choose else (false,(0,0))

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem grid_root_mem {R : ℕ} {r : R ≤ L} {u : Grid L} (h : canonicalShort r u) :
    gridRoot u∈gridCuts u := by
  unfold gridRoot
  rw [dite_eq_left (canonical_support_nonempty h)]
  exact (canonical_support_nonempty h).choose_spec

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The endpoint reached by stepping forward along the bond axis from its launching site. -/
def primalHead (e : Bond L) : Point L :=
  if e.1 then (e.2.1,e.2.2+1) else (e.2.1+1,e.2.2)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The incident bond at a site specified by its axis and choice of endpoint. -/
def primalPort (x : Point L) (d : Bool × Bool) : Bond L :=
  (d.1,if d.2 then (if d.1 then (x.1,x.2-1) else (x.1-1,x.2)) else x)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem primal_port_complete {x : Point L} {e : Bond L} (h : x = e.2 ∨ x = primalHead e) :
    ∃ d,primalPort x d=e := by
  obtain ⟨b,X,Y⟩ := e
  rcases h with rfl|rfl
  · exact ⟨(b,false),rfl⟩
  · cases b
    · exact ⟨(false,true),by simp [primalPort,primalHead]⟩
    · exact ⟨(true,true),by simp [primalPort,primalHead]⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- Selects the root endpoint with binary value one when the root is a cut bond. -/
def physicalAnchor (u : Grid L) : Point L :=
  let e := gridRoot u
  if launch u e=1 then e.2 else primalHead e

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem physical_anchor_is_endpoint (u : Grid L) :
    physicalAnchor u=(gridRoot u).2 ∨ physicalAnchor u=primalHead (gridRoot u) := by
  by_cases h : launch u (gridRoot u)=1 <;> simp [physicalAnchor,h]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem gradient_head_minus_launch (u : Grid L) (e : Bond L) :
    gradient u e=u (primalHead e).1 (primalHead e).2-launch u e := by
  cases h : e.1 <;> simp [gradient,h,primalHead,horizontal,vertical,launch]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem physical_anchor_is_in_pocket {R : ℕ} {r : R ≤ L} {u : Grid L} (h : canonicalShort r u) :
    u (physicalAnchor u).1 (physicalAnchor u).2=1 := by
  unfold physicalAnchor
  by_cases hi : launch u (gridRoot u)=1
  · rw [ite_eq_left hi]
    exact hi
  · rw [ite_eq_right hi]
    have l : launch u (gridRoot u)=0 := by
      by_contra n
      exact hi (nonzero_bit_eq_one n)
    have g := (mem_grid_cuts _ _).mp (grid_root_mem h)
    rw [gradient_head_minus_launch,l,sub_zero] at g
    exact nonzero_bit_eq_one g

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem rooted_walk_code {A : Finset (Bond L)} (fa : Frontier (bondGraph L) A)
    {e : Bond L} (he : e ∈ A) {p : ℕ} (ha : A.card = p) :
    ∃ c : Fin (2*(p-1))→Step,scan bondStep (2*(p-1)) e c=A := by
  obtain ⟨w,hw,wl⟩ := whole_connected_walk fa he
  have len : w.length=2*(p-1) := by rw [wl,ha]
  obtain ⟨c,sc⟩ := walk_scan bondStep bond_step_complete w
  rw [←len]
  exact ⟨c,sc.trans hw⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- Connected bond supports of a given size containing the specified root bond. -/
def bondRootedSupports (e : Bond L) (p : ℕ) : Finset (Finset (Bond L)) :=
  univ.filter (fun A=>e∈A ∧ A.card=p ∧ Frontier (bondGraph L) A)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem bond_rooted_support_count (e : Bond L) (p : ℕ) :
    (bondRootedSupports e p).card≤64^(p-1) := by
  let Decode : (Fin (2*(p-1))→Step) → Finset (Bond L) :=
    fun c=>scan bondStep (2*(p-1)) e c
  have sub : bondRootedSupports e p⊆univ.image Decode := by
    intro E h
    obtain ⟨hr,hp,fr⟩ := (mem_filter.mp h).2
    obtain ⟨c,hc⟩ := rooted_walk_code fr hr hp
    exact mem_image.mpr ⟨c,mem_univ _,hc⟩
  have c8 : Fintype.card Step=8 := by decide
  apply (card_le_card sub).trans
  calc
    (univ.image Decode).card≤Fintype.card (Fin (2*(p-1))→Step) := card_image_le.trans_eq card_univ
    _=64^(p-1) := by simp [c8,show (64:ℕ)=8^2 from rfl,pow_mul]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- Canonical short pockets of a given perimeter and physical anchor. -/
def anchoredPockets {R : ℕ} (r : R ≤ L) (x : Point L) (p : ℕ) : Finset (Grid L) :=
  univ.filter (fun u=>canonicalShort r u ∧ physicalAnchor u=x ∧ (gridCuts u).card=p)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem original_anchored_pocket_count {R : ℕ} (r : R ≤ L) (x : Point L) (p : ℕ) :
    (anchoredPockets r x p).card≤4*64^(p-1) := by
  let Decode : ((Bool×Bool) × (Fin (2*(p-1))→Step)) →Finset (Bond L) :=
    fun z=>scan bondStep (2*(p-1)) (primalPort x z.1) z.2
  have one : Set.InjOn gridCuts (↑(anchoredPockets r x p) : Set (Grid L)) := by
    intro u hu v hv eq
    exact canonical_short_of_support_equality ((mem_filter.mp hu).2.1) ((mem_filter.mp hv).2.1) eq
  rw [←card_image_of_injOn one]
  have sub : (anchoredPockets r x p).image gridCuts⊆univ.image Decode := by
    intro A ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨can,hx,hcard⟩ := (mem_filter.mp hu).2
    have rt := grid_root_mem can
    have fr : Frontier (bondGraph L) (gridCuts u) := by
      obtain ⟨s,c,rfl⟩ := can
      rw [grid_cuts_short]
      exact wall_frontier s c.val
    obtain ⟨port,he⟩ := primal_port_complete (hx ▸ physical_anchor_is_endpoint u)
    obtain ⟨c,hc⟩ := rooted_walk_code fr rt hcard
    exact mem_image.mpr ⟨(port,c),mem_univ _,by simp [Decode,he,hc]⟩
  have c8 : Fintype.card Step=8 := by decide
  have c4 : Fintype.card (Bool×Bool)=4 := by decide
  apply (card_le_card sub).trans
  calc
    (univ.image Decode).card≤Fintype.card ((Bool×Bool)×(Fin (2*(p-1))→Step)) :=
      card_image_le.trans_eq card_univ
    _=4*64^(p-1) := by simp [Fintype.card_prod,c8,show (64:ℕ)=8^2 from rfl,pow_mul]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem original_anchor_count_at_most_64_power {R : ℕ} (r : R ≤ L) (x : Point L) (p : ℕ) :
    (anchoredPockets r x p).card≤64^p := by
  cases p with
  | zero =>
    have empty : anchoredPockets r x 0=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨can,_,h⟩ := (mem_filter.mp hu).2
      exact Nat.ne_of_gt (card_pos.mpr (canonical_support_nonempty can)) h
    simp [empty]
  | succ p =>
    apply (original_anchored_pocket_count r x (p+1)).trans
    rw [Nat.add_sub_cancel,pow_succ]
    rw [mul_comm (64^p) 64]
    exact Nat.mul_le_mul_right _ (by decide)

end
end C183Compat
