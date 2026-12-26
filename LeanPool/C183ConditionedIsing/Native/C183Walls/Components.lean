/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Walls.Pocket
public import LeanPool.C183ConditionedIsing.Native.C183Cold.Support

/-! Actual unsatisfied primal bonds, joined at their incident dual vertices.
Each connected wall separately satisfies the plaquette parity constraint. -/

@[expose] public section

namespace C183Walls
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183X C183Dipole in
/-- Encode the spin sign at each site as a bit field. -/
def bits (s : Mark L) : Grid L := fun x y=>bval (s x y)

open Classical Finset C183Cold C183X C183Dipole in
/-- The forward spin difference across the indicated primal bond. -/
def flux (s : Mark L) (e : Bond L) : F₂ :=
  if e.1 then vertical (bits s) e.2.1 e.2.2 else horizontal (bits s) e.2.1 e.2.2

open Classical Finset C183Cold C183X C183Dipole in
/-- A dual vertex is one of the two plaquettes adjacent to the primal bond. -/
def incident (e : Bond L) (p : Point L) : Prop :=
  p=e.2 ∨ p=if e.1 then (e.2.1-1,e.2.2) else (e.2.1,e.2.2-1)

open Classical Finset C183Cold C183X C183Dipole in
/-- Two bonds share a vertex when viewed as dual bonds. -/
def meet (e f : Bond L) : Prop := ∃ p,incident e p ∧ incident f p
open Classical Finset C183Cold C183X C183Dipole in
/-- The subtype of bonds across which the spin changes. -/
abbrev Active (s : Mark L) := {e : Bond L // flux s e ≠ 0}

open Classical Finset C183Cold C183X C183Dipole in
/-- The connectivity relation on active bonds, using shared dual vertices. -/
def wallSetoid (s : Mark L) : Setoid (Active s) :=
  Relation.EqvGen.setoid (fun e f : Active s=>meet e.val f.val)
open Classical Finset C183Cold C183X C183Dipole in
/-- A connected component of active bonds in the dual lattice. -/
def Wall (s : Mark L) := Quotient (wallSetoid s)
open Classical Finset C183Cold C183X C183Dipole in
instance wallFinite (s : Mark L) : Fintype (Wall s) :=
  Fintype.ofFinite (Quotient (wallSetoid s))
open Classical Finset C183Cold C183X C183Dipole in
/-- The wall component containing the given active bond. -/
def wallOf (s : Mark L) (e : Active s) : Wall s := Quotient.mk (wallSetoid s) e

open Classical Finset C183Cold C183X C183Dipole in
/-- The finite set of all bonds across which the spin changes. -/
def cutBonds (s : Mark L) : Finset (Bond L) := univ.filter (fun e=>flux s e≠0)
open Classical Finset C183Cold C183X C183Dipole in
/-- All cut bonds belonging to the specified wall component. -/
def wallBonds (s : Mark L) (c : Wall s) : Finset (Bond L) :=
  univ.filter (fun e=>∃ he : flux s e≠0,wallOf s ⟨e,he⟩=c)

open Classical Finset C183Cold C183X C183Dipole in
theorem mem_cut (s : Mark L) (e : Bond L) : e∈cutBonds s ↔ flux s e≠0 := by
  simp [cutBonds]
open Classical Finset C183Cold C183X C183Dipole in
theorem mem_wall (s : Mark L) (c : Wall s) (e : Bond L) :
    e∈wallBonds s c ↔ ∃ he : flux s e≠0,wallOf s ⟨e,he⟩=c := by simp [wallBonds]

open Classical Finset C183Cold C183X C183Dipole in
/-- The bond flux on the specified wall, extended by zero elsewhere. -/
def restrict (s : Mark L) (c : Wall s) (e : Bond L) : F₂ :=
  if e∈wallBonds s c then flux s e else 0
open Classical Finset C183Cold C183X C183Dipole in
/-- The horizontal bond flux of a wall written as a grid field. -/
def wallH (s : Mark L) (c : Wall s) : Grid L := fun x y=>restrict s c (false,(x,y))
open Classical Finset C183Cold C183X C183Dipole in
/-- The vertical bond flux of a wall written as a grid field. -/
def wallV (s : Mark L) (c : Wall s) : Grid L := fun x y=>restrict s c (true,(x,y))

open Classical Finset C183Cold C183X C183Dipole in
theorem keep_at_occupied_vertex (s : Mark L) (c : Wall s) {e f : Bond L} {p : Point L}
    (he : e ∈ wallBonds s c) (ie : incident e p) (ifu : incident f p) :
    restrict s c f=flux s f := by
  by_cases hf : flux s f=0
  · simp [restrict,hf]
  · obtain ⟨ea,ec⟩ := (mem_wall s c e).mp he
    have q : wallOf s ⟨f,hf⟩=wallOf s ⟨e,ea⟩ :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨p,ifu,ie⟩)
    exact ite_eq_left ((mem_wall s c f).mpr ⟨hf,q.trans ec⟩)

open Classical Finset C183Cold C183X C183Dipole in
theorem wall_is_closed (s : Mark L) (c : Wall s) : closed (wallH s c) (wallV s c) := by
  intro x y
  have a : incident (false,(x,y)) (x,y) := Or.inl rfl
  have b : incident (true,(x+1,y)) (x,y) := Or.inr (by simp)
  have d : incident (true,(x,y)) (x,y) := Or.inl rfl
  have e : incident (false,(x,y+1)) (x,y) := Or.inr (by simp)
  by_cases used : ∃ f∈wallBonds s c,incident f (x,y)
  · obtain ⟨f,hf,i⟩ := used
    have A g (ig : incident g (x,y)) := keep_at_occupied_vertex s c hf i ig
    unfold wallH wallV
    rw [A _ a,A _ b,A _ d,A _ e]
    exact field_closed (bits s) x y
  · have Z g (ig : incident g (x,y)) : restrict s c g=0 :=
      ite_eq_right (fun hg=>used ⟨g,hg,ig⟩)
    unfold wallH wallV
    rw [Z _ a,Z _ b,Z _ d,Z _ e]

open Classical Finset C183Cold C183X C183Dipole in
theorem wall_sum_flux (s : Mark L) (e : Bond L) :
    (∑ c : Wall s,restrict s c e)=flux s e := by
  by_cases hf : flux s e=0
  · simp [restrict,hf]
  · let w := wallOf s ⟨e,hf⟩
    rw [sum_eq_single w]
    · exact ite_eq_left ((mem_wall s w e).mpr ⟨hf,rfl⟩)
    · intro w' _ n
      apply ite_eq_right
      rintro h
      obtain ⟨_,rfl⟩ := (mem_wall s w' e).mp h
      exact n rfl
    · intro n; exact False.elim (n (mem_univ w))

open Classical Finset C183Cold C183X C183Dipole in
theorem wall_card_sum (s : Mark L) : (∑ c : Wall s,(wallBonds s c).card)=(cutBonds s).card := by
  have e : (univ:Finset (Wall s)).biUnion (wallBonds s)=cutBonds s := by
    ext b
    simp only [mem_biUnion,mem_univ,true_and,mem_wall,mem_cut]
    exact ⟨fun ⟨_,h,_⟩=>h,fun h=>⟨wallOf s ⟨b,h⟩,h,rfl⟩⟩
  rw [←e,card_biUnion]
  intro c _ d _ ne
  apply Finset.disjoint_left.mpr
  intro b hb hd
  obtain ⟨hc,ec⟩ := (mem_wall s c b).mp hb
  obtain ⟨hd',ed⟩ := (mem_wall s d b).mp hd
  exact ne (ec.symm.trans ed)

open Classical Finset C183Cold C183X C183Dipole in
/-- First coordinates of the primal bond labels in a wall. -/
def columns (s : Mark L) (c : Wall s) : Finset (ZMod L) := (wallBonds s c).image (fun e=>e.2.1)
open Classical Finset C183Cold C183X C183Dipole in
/-- Second coordinates of the primal bond labels in a wall. -/
def rows (s : Mark L) (c : Wall s) : Finset (ZMod L) := (wallBonds s c).image (fun e=>e.2.2)

open Classical Finset C183Cold C183X C183Dipole in
/-- The pocket has the wall's gradient and vanishes outside its row and column product. -/
def pocketSpec (s : Mark L) (c : Wall s) (u : Grid L) : Prop :=
  horizontal u=wallH s c ∧ vertical u=wallV s c ∧
    ∀ x y,x∉columns s c ∨ y∉rows s c → u x y=0

open Classical Finset C183Cold C183X C183Dipole in
theorem actual_wall_has_pocket (s : Mark L) (c : Wall s) (short : (wallBonds s c).card < L) :
    ∃ u,pocketSpec s c u := by
  refine compact_filling (wallH s c) (wallV s c) (wall_is_closed s c) (columns s c) (rows s c)
    (card_image_le.trans_lt short) (card_image_le.trans_lt short) ?_ ?_
  · intro x y ny
    exact ite_eq_right (fun e=>ny (mem_image_of_mem _ e))
  · intro x y nx
    exact ite_eq_right (fun e=>nx (mem_image_of_mem _ e))

open Classical Finset C183Cold C183X C183Dipole in
/-- Every wall component has fewer than `R` bonds. -/
def shortOnly (R : ℕ) (s : Mark L) : Prop := ∀ c : Wall s,(wallBonds s c).card<R

open Classical Finset C183Cold C183X C183Dipole in
/-- A grid potential with the prescribed wall gradient and support for a short wall. -/
def pocket (s : Mark L) (c : Wall s) (short : (wallBonds s c).card < L) : Grid L :=
  (actual_wall_has_pocket s c short).choose

open Classical Finset C183Cold C183X C183Dipole in
theorem pocket_spec (s : Mark L) (c : Wall s) (short : (wallBonds s c).card < L) :
    pocketSpec s c (pocket s c short) := (actual_wall_has_pocket s c short).choose_spec

open Classical Finset C183Cold C183X C183Dipole in
/-- A pocket is independent of any chosen reference seam: the actual
boundary and vanishing outside the wall's projections determine it. -/
theorem pocket_unique (s : Mark L) (c : Wall s) (short : (wallBonds s c).card < L)
    (u v : Grid L) (U : pocketSpec s c u) (V : pocketSpec s c v) : u=v := by
  obtain ⟨x,miss⟩ : ∃ x,x∉columns s c := by
    by_contra! h
    have eq : columns s c=univ := eq_univ_of_forall h
    have too : (columns s c).card<L := card_image_le.trans_lt short
    simp [eq,ZMod.card] at too
  have constDiff := gradient_constant u v (U.1.trans V.1.symm) (U.2.1.trans V.2.1.symm)
  have z := constDiff x 0
  rw [U.2.2 x 0 (Or.inl miss),V.2.2 x 0 (Or.inl miss),sub_self] at z
  funext x' y'
  exact sub_eq_zero.mp ((constDiff x' y').trans z.symm)

open Classical Finset C183Cold C183X C183Dipole in
/-- The sum of the pockets of all wall components of a short-wall word. -/
def filled (s : Mark L) {R : ℕ} (r : R ≤ L) (short : shortOnly R s) : Grid L :=
  ∑ c : Wall s,pocket s c ((short c).trans_le r)

open Classical Finset C183Cold C183X C183Dipole in
theorem filled_gradients (s : Mark L) {R : ℕ} (r : R ≤ L) (short : shortOnly R s) :
    horizontal (filled s r short)=horizontal (bits s) ∧
      vertical (filled s r short)=vertical (bits s) := by
  have q c := pocket_spec s c ((short c).trans_le r)
  have point (x y : ZMod L) : filled s r short x y=
      ∑ c : Wall s,pocket s c ((short c).trans_le r) x y := by simp [filled,Finset.sum_apply]
  constructor
  · funext x y
    unfold horizontal
    rw [point,point,←sum_sub_distrib]
    change (∑ c : Wall s,horizontal (pocket s c ((short c).trans_le r)) x y) =
      horizontal (bits s) x y
    have f (c : Wall s) := congrFun (congrFun (q c).1 x) y
    simp_rw [f]
    exact wall_sum_flux s (false,(x,y))
  · funext x y
    unfold vertical
    rw [point,point,←sum_sub_distrib]
    change (∑ c : Wall s,vertical (pocket s c ((short c).trans_le r)) x y) = vertical (bits s) x y
    have f (c : Wall s) := congrFun (congrFun (q c).2.1 x) y
    simp_rw [f]
    exact wall_sum_flux s (true,(x,y))

open Classical Finset C183Cold C183X C183Dipole in
/-- Convert a field bit back to its Boolean sign. -/
def decode (x : F₂) : Bool := if x=1 then true else false

open Classical Finset C183Cold C183X C183Dipole in
theorem bval_decode (x : F₂) : bval (decode x)=x := by
  fin_cases x
  · change bval (decode 0)=0; simp [decode,bval]
  · change bval (decode 1)=1; simp [decode,bval]

open Classical Finset C183Cold C183X C183Dipole in
theorem bval_inj : Function.Injective bval := by intro a b; cases a <;> cases b <;> simp [bval]

open Classical Finset C183Cold C183X C183Dipole in
/-- The constant spin reconstructed by subtracting the pocket sum at the origin. -/
def background (s : Mark L) {R : ℕ} (r : R ≤ L) (short : shortOnly R s) : Bool :=
  decode (bits s 0 0-filled s r short 0 0)

open Classical Finset C183Cold C183X C183Dipole in
theorem spin_reconstruct (s : Mark L) {R : ℕ} (r : R ≤ L) (short : shortOnly R s)
    (x y : ZMod L) : bits s x y=bval (background s r short)+filled s r short x y := by
  rw [background,bval_decode]
  exact sub_eq_iff_eq_add.mp
    (gradient_constant _ _ (filled_gradients s r short).1.symm
      (filled_gradients s r short).2.symm x y)

open Classical Finset C183Cold C183X C183Dipole in
/-- The product of the columns and rows of the wall's bond labels. -/
def footprint (s : Mark L) (c : Wall s) : Finset (Point L) := (columns s c) ×ˢ (rows s c)

open Classical Finset C183Cold C183X C183Dipole in
theorem footprint_bound (s : Mark L) (c : Wall s) :
    (footprint s c).card≤(wallBonds s c).card^2 := by
  rw [footprint,card_product,pow_two]
  exact Nat.mul_le_mul card_image_le card_image_le

open Classical Finset C183Cold C183X C183Dipole in
theorem disagreement_inside (s : Mark L) {R : ℕ} (r : R ≤ L) (short : shortOnly R s) :
    colorSites s (!(background s r short)) ⊆ (univ:Finset (Wall s)).biUnion (footprint s) := by
  intro p hp
  obtain ⟨x,y⟩ := p
  rw [color_site_iff] at hp
  by_contra no
  have vanishes (c : Wall s) : pocket s c ((short c).trans_le r) x y=0 := by
    have miss : (x,y)∉footprint s c := fun h=>no (mem_biUnion.mpr ⟨c,mem_univ _,h⟩)
    exact (pocket_spec s c ((short c).trans_le r)).2.2 x y (by
      by_cases h : x∈columns s c
      · exact Or.inr (fun k=>miss (mem_product.mpr ⟨h,k⟩))
      · exact Or.inl h)
  have sum0 : filled s r short x y=0 := by simp [filled,Finset.sum_apply,vanishes]
  have eq := spin_reconstruct s r short x y
  rw [sum0,add_zero] at eq
  have b : s x y=background s r short := bval_inj eq
  change s x y= !(background s r short) at hp
  rw [b] at hp
  cases he : background s r short <;> simp [he] at hp

open Classical Finset C183Cold C183X C183Dipole in
/-- A tie or opposite majority in an empty family already costs a macroscopic
total number of actual bond cuts. No independence of pockets is assumed. -/
theorem wrong_empty_perimeter (s : Mark L) {R : ℕ} (r : R ≤ L) (short : shortOnly R s)
    (wrong : spin (background s r short) * magnet s ≤ 0) :
    L*L≤2*R*(cutBonds s).card := by
  have h1 := (card_le_card (disagreement_inside s r short)).trans card_biUnion_le
  have h2 : (colorSites s (!(background s r short))).card≤R*(cutBonds s).card := by
    apply h1.trans
    rw [←wall_card_sum s,mul_sum]
    apply sum_le_sum
    intro c _
    exact (footprint_bound s c).trans (by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (short c).le)
  have m := magnet_card_formula s (!(background s r short))
  have negsign : spin (!(background s r short))= -spin (background s r short) := by
    cases background s r short <;> norm_num [C183X.spin]
  rw [negsign,neg_mul] at m
  have hr : ((colorSites s (!(background s r short))).card:ℝ)≤(R:ℝ)*((cutBonds s).card:ℝ) := by
    exact_mod_cast h2
  have e : (L:ℝ)*(L:ℝ)≤2*(R:ℝ)*((cutBonds s).card:ℝ) := by rw [←pow_two]; linarith
  exact_mod_cast e

end
end C183Walls
