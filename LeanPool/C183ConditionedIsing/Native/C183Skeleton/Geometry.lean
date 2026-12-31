/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Skeleton.Traversal

/-! Literal torus dual bonds, with eight local step labels and the native
compact-filling lower count of four bonds in a nonempty wall. -/

@[expose] public section

namespace C183Skeleton
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The graph joining distinct bonds that meet at a vertex. -/
def bondGraph (L : ℕ) : SimpleGraph (Bond L) where
  Adj a b := a≠b ∧ meet a b
  symm := ⟨by intro a b h; obtain ⟨p,ha,hb⟩ := h.2; exact ⟨h.1.symm,p,hb,ha⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- A bond endpoint choice together with a two-bit choice of an incident bond. -/
abbrev Step := Bool × (Bool × Bool)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The incident bond selected at `p` by an orientation and a side bit. -/
def vertexPort (p : Point L) (d : Bool × Bool) : Bond L :=
  if d.1 then (true,if d.2 then (p.1+1,p.2) else p)
  else (false,if d.2 then (p.1,p.2+1) else p)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- Follow the incident-bond choice at the selected endpoint of `e`. -/
def bondStep (e : Bond L) (d : Step) : Bond L :=
  vertexPort (if d.1 then (if e.1 then (e.2.1-1,e.2.2) else (e.2.1,e.2.2-1)) else e.2) d.2

open Classical Finset C183Cold C183Walls C183X C183Dipole in
omit [NeZero L] in
theorem port_complete {e : Bond L} {p : Point L} (i : incident e p) :
    ∃ c, vertexPort p c=e := by
  obtain ⟨d,x,y⟩ := e
  cases d
  · rcases i with eq|eq
    · exact ⟨(false,false),by rw [eq]; rfl⟩
    · exact ⟨(false,true),by rw [eq]; simp [vertexPort]⟩
  · rcases i with eq|eq
    · exact ⟨(true,false),by rw [eq]; rfl⟩
    · exact ⟨(true,true),by rw [eq]; simp [vertexPort]⟩

open Classical Finset C183Cold C183Walls C183X C183Dipole in
omit [NeZero L] in
theorem bond_step_complete {e f : Bond L} (h : (bondGraph L).Adj e f) :
    ∃ c : Step, bondStep e c=f := by
  obtain ⟨p,he,hf⟩ := h.2
  obtain ⟨port,hp⟩ := port_complete hf
  rcases he with eq|eq
  · exact ⟨(false,port),by simpa [bondStep,eq] using hp⟩
  · exact ⟨(true,port),by simpa [bondStep,eq] using hp⟩

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem wall_nonempty (s : Mark L) (c : Wall s) : (wallBonds s c).Nonempty := by
  exact Quotient.inductionOn (motive:=fun d : Wall s => (wallBonds s d).Nonempty) c
    (fun e => ⟨e.val,(mem_wall _ _ _).mpr ⟨e.property,rfl⟩⟩)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem wall_frontier (s : Mark L) (c : Wall s) : Frontier (bondGraph L) (wallBonds s c) := by
  intro A ne sub less
  by_contra! no
  obtain ⟨u,hu⟩ := ne
  obtain ⟨v,hv,hvm⟩ : ∃ v∈wallBonds s c,v∉A := by
    by_contra! fail
    exact (not_le_of_gt less) (card_le_card fail)
  obtain ⟨ua,uc⟩ := (mem_wall s c u).mp (sub hu)
  obtain ⟨va,vc⟩ := (mem_wall s c v).mp hv
  let U : Active s := ⟨u,ua⟩
  let V : Active s := ⟨v,va⟩
  have related : Relation.EqvGen (fun e f : Active s=>meet e.val f.val) U V :=
    Quotient.exact (uc.trans vc.symm)
  have step (e f : Active s) (hf : meet e.val f.val) (hA : e.val∈A) : f.val∈A := by
    have em := sub hA
    obtain ⟨_,emc⟩ := (mem_wall _ _ _).mp em
    have qc : wallOf s f=wallOf s e := Quotient.sound
      (Relation.EqvGen.rel _ _ (by obtain ⟨p,a,b⟩ := hf; exact ⟨p,b,a⟩))
    have fw : f.val∈wallBonds s c := (mem_wall _ _ _).mpr ⟨f.property,qc.trans emc⟩
    by_contra nf
    have ne' : e.val≠f.val := fun eq => nf (eq ▸ hA)
    exact no _ hA _ fw nf ⟨ne',hf⟩
  have propagate (e f : Active s)
      (hf : Relation.EqvGen (fun e f : Active s=>meet e.val f.val) e f) : e.val∈A ↔ f.val∈A := by
    induction hf with
    | rel e f h =>
      refine ⟨step e f h,step f e ?_⟩
      obtain ⟨p,h1,h2⟩ := h
      exact ⟨p,h2,h1⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hvm ((propagate U V related).mp hu)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem short_pocket_true_cuts (s : Mark L) (c : Wall s) (sh : (wallBonds s c).card < L) :
    cutBonds (fun x y=>decode (pocket s c sh x y))=wallBonds s c := by
  let u := pocket s c sh
  let v : Mark L := fun x y=>decode (u x y)
  have hb : bits v=u := by funext x y; exact bval_decode _
  have spec := pocket_spec s c sh
  ext e
  have prop : flux v e=C183Walls.restrict s c e := by
    unfold flux
    rw [hb,spec.1,spec.2.1]
    cases e with
    | mk d p => cases d <;> simp [wallH,wallV]
  rw [mem_cut,prop]
  by_cases he : e∈wallBonds s c
  · simp only [C183Walls.restrict,he,iff_true]
    exact ((mem_wall _ _ _).mp he).1
  · simp [C183Walls.restrict,he]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem wall_at_least_four (L4 : 4 ≤ L) (s : Mark L) (c : Wall s) :
    4≤(wallBonds s c).card := by
  by_contra! small
  have sh : (wallBonds s c).card<L := lt_of_lt_of_le small L4
  let v : Mark L := fun x y=>decode (pocket s c sh x y)
  have cnt : ((wallBonds s c).card:ℝ)=totalCut v := by
    rw [←short_pocket_true_cuts s c sh]
    exact actual_perimeter v
  have pos : 0<totalCut v := by
    rw [←cnt]
    exact_mod_cast card_pos.mpr (wall_nonempty s c)
  have lt4 : totalCut v < 4 := by rw [←cnt]; exact_mod_cast small
  have l4 : (4:ℝ)≤(L:ℝ) := by exact_mod_cast L4
  unfold totalCut at pos lt4
  by_cases x0 : cutX v=0
  · have p : 0<cutY v := by linarith
    linarith [vertical_winding_wall x0 p]
  · have xp : 0<cutX v := lt_of_le_of_ne (cutX_nonneg v) (Ne.symm x0)
    by_cases y0 : cutY v=0
    · linarith [horizontal_winding_wall y0 xp]
    · have yp : 0<cutY v := lt_of_le_of_ne (cutY_nonneg v) (Ne.symm y0)
      linarith [horizontal_positive_two xp,vertical_positive_two yp]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- Candidate wall sets with at least four bonds satisfying the adjacency frontier condition. -/
def possibleWalls (L : ℕ) [NeZero L] : Finset (Finset (Bond L)) :=
  univ.filter (fun E=>4≤E.card ∧ Frontier (bondGraph L) E)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem actual_wall_in_universe (L4 : 4 ≤ L) (s : Mark L) (c : Wall s) :
    wallBonds s c∈possibleWalls L := by
  exact mem_filter.mpr ⟨mem_univ _,wall_at_least_four L4 s c,wall_frontier s c⟩

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem possible_by_size (p : ℕ) :
    ((possibleWalls L).filter (fun E=>E.card=p)).card ≤ (2*(L*L))*64^p := by
  have sub : (possibleWalls L).filter (fun E=>E.card=p) ⊆ eligible (bondGraph L) p := by
    intro E h
    obtain ⟨hw,eq⟩ := mem_filter.mp h
    obtain ⟨_,non,fr⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,eq,card_pos.mp (by omega),fr⟩
  apply (card_le_card sub).trans
  have e := connected_code_bound (G:=bondGraph L) bondStep bond_step_complete p
  have cB : Fintype.card (Bond L)=2*(L*L) := by
    simp [Bond,Fintype.card_prod,Fintype.card_bool,ZMod.card]
  have cs : Fintype.card Step=8 := by decide
  rw [cB,cs] at e
  apply e.trans
  apply Nat.mul_le_mul_left
  rw [show (64:ℕ)=8^2 by norm_num,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end
end C183Skeleton
