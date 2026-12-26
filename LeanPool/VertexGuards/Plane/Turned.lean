/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Loops

/-! # The polygons of a region, directed so that the region is on the left

`Loops.turn` reverses the direction of some polygons. `IsRegion.loops`: the polygons that bound a
region `P` can be directed so that `P` lies on the left of every edge. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

/-- the next corner if the polygons with `s = false` are run through in the reverse direction -/
def turnPerm {V : Type*} (σ : Equiv.Perm V) (s : V → Bool) (hs : ∀ v, s (σ v) = s v) : Equiv.Perm
  V :=
  have hs' : ∀ v, s (σ.symm v) = s v := fun v => by rw [← hs (σ.symm v), Equiv.apply_symm_apply]
  { toFun := fun v => if s v then σ v else σ.symm v
    invFun := fun v => if s v then σ.symm v else σ v
    left_inv := fun v => by cases h : s v <;> simp [h, hs, hs']
    right_inv := fun v => by cases h : s v <;> simp [h, hs, hs'] }

theorem turnPerm_apply {V : Type*} (σ : Equiv.Perm V) (s : V → Bool) (hs : ∀ v, s (σ v) = s v) (v
  : V) :
    turnPerm σ s hs v = if s v then σ v else σ.symm v := rfl

namespace Loops

variable {V : Type*} (O : Loops V)

/-- reverse the direction of the polygons with `s = false` -/
def turn (s : V → Bool) (hs : ∀ v, s (O.σ v) = s v) : Loops V :=
  have hs' : ∀ v, s (O.σ.symm v) = s v := fun v => by rw [← hs (O.σ.symm v), Equiv.apply_symm_apply]
  have e : ∀ v, segment ℝ (O.p v) (O.p (if s v then O.σ v else O.σ.symm v)) =
      segment ℝ (O.p (if s v then v else O.σ.symm v)) (O.p (O.σ (if s v then v else O.σ.symm v)))
        := by
    intro v; cases s v
    · simp [segment_symm]
    · simp
  have e' : ∀ v, openSegment ℝ (O.p v) (O.p (if s v then O.σ v else O.σ.symm v)) =
      openSegment ℝ (O.p (if s v then v else O.σ.symm v)) (O.p (O.σ (if s v then v else O.σ.symm
        v))) := by
    intro v; cases s v
    · simp [openSegment_symm]
    · simp
  { p := O.p
    σ := turnPerm O.σ s hs
    inj := O.inj
    two := fun v => by
      rw [turnPerm_apply, turnPerm_apply]
      cases h : s v
      · simp only [Bool.false_eq_true, ite_false, hs', h]
        intro h1
        have : v = O.σ (O.σ v) := by
          have := congrArg (fun x => O.σ (O.σ x)) h1
          simpa using this
        exact O.two v this.symm
      · simp only [ite_true, hs, h]; exact O.two v
    on := fun u v h => by
      change O.p u ∈ segment ℝ (O.p v) (O.p (if s v then O.σ v else O.σ.symm v)) at h
      change u = v ∨ u = if s v then O.σ v else O.σ.symm v
      rw [e] at h
      have h1 := O.on _ _ h
      cases h2 : s v
      · simp only [h2, Bool.false_eq_true, ite_false, Equiv.apply_symm_apply] at h1 ⊢; exact h1.symm
      · simp only [h2, ite_true] at h1 ⊢; exact h1
    dis := fun u v h => by
      change Disjoint (openSegment ℝ (O.p v) (O.p (if s v then O.σ v else O.σ.symm v)))
        (segment ℝ (O.p u) (O.p (if s u then O.σ u else O.σ.symm u)))
      rw [e, e']
      refine O.dis _ _ fun h1 => h ?_
      have h2 : s u = s v := by
        have := congrArg s h1
        cases h3 : s u <;> cases h4 : s v <;> simp [h3, h4, hs'] at this ⊢
      rw [h2] at h1
      cases h4 : s v
      · apply O.σ.symm.injective
        simpa only [h4, Bool.false_eq_true, ite_false] using h1
      · simpa only [h4, ite_true] using h1 }

theorem turn_p (s hs) : (O.turn s hs).p = O.p := rfl

theorem turn_σ (s hs) (v : V) : (O.turn s hs).σ v = if s v then O.σ v else O.σ.symm v := rfl

theorem turn_tr (s hs) : (O.turn s hs).tr = O.tr := by
  have hs' : ∀ v, s (O.σ.symm v) = s v := fun v => by rw [← hs (O.σ.symm v), Equiv.apply_symm_apply]
  ext z
  rw [mem_tr, mem_tr]
  simp only [turn_p, turn_σ]
  constructor
  · rintro ⟨v, hv⟩
    cases h : s v
    · refine ⟨O.σ.symm v, ?_⟩
      simp only [h, Bool.false_eq_true, ite_false] at hv
      rwa [Equiv.apply_symm_apply, segment_symm]
    · refine ⟨v, ?_⟩
      simpa [h] using hv
  · rintro ⟨v, hv⟩
    cases h : s v
    · refine ⟨O.σ v, ?_⟩
      simpa [hs, h, segment_symm] using hv
    · refine ⟨v, ?_⟩
      simpa [h] using hv

/-- reverse the direction of all polygons -/
def rev : Loops V := O.turn (fun _ => false) fun _ => rfl

theorem rev_p : O.rev.p = O.p := rfl
theorem rev_σ (v : V) : O.rev.σ v = O.σ.symm v := rfl
theorem rev_tr : O.rev.tr = O.tr := O.turn_tr _ _

/-- `P` lies on the left of every edge and not on its right -/
def LeftOf (P : Set Pt) : Prop := ∀ v, ∀ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)),
  (∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, y ∈ P) ∧ ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, y ∉ P

/-- `i` relates only corners on the same polygon: every function that is constant along the polygons
has the same value at both -/
def Same (i : V → V → Prop) : Prop := ∀ {α : Type} (g : V → α), (∀ v, g (O.σ v) = g v) →
  ∀ u v, i u v → g u = g v

end Loops

theorem lc_mem {P T : Set Pt} (h : frontier P = T) : LC (fun y => y ∈ P) Tᶜ := by
  intro z hz
  rw [← h] at hz
  by_cases h1 : z ∈ interior P
  · refine ⟨True, ?_⟩
    filter_upwards [nhds_gm (isOpen_interior.eventually_mem h1)] with y hy
    exact eq_true (interior_subset hy)
  · refine ⟨False, ?_⟩
    have h2 : z ∈ (closure P)ᶜ := fun h2 => hz ⟨h2, h1⟩
    filter_upwards [nhds_gm (isClosed_closure.isOpen_compl.eventually_mem h2)] with y hy
    exact eq_false fun h3 => hy (subset_closure h3)

/-- exactly one side of an edge belongs to the region -/
theorem one_side {P : Set Pt} (hP : closure (interior P) = P) {m a b : Pt} (hm : m ∈ frontier P)
    (hab : a ≠ b) {A B : Prop} (h1 : ∀ᶠ y in GmL a b m, (y ∈ P) = A)
    (h2 : ∀ᶠ y in GmL b a m, (y ∈ P) = B) : A ↔ ¬ B := by
  have hcl : IsClosed P := by rw [← hP]; exact isClosed_closure
  constructor
  · intro hA hB
    have h3 : ∀ᶠ y in Gm m, y ∈ P := by
      rw [gm_split hab]
      exact mem_sup.2 ⟨h1.mono fun _ hy => by rwa [hy],
        h2.mono fun _ hy => by rwa [hy]⟩
    obtain ⟨u, hu, t, ht, h4⟩ := mem_inf_iff.1 h3
    obtain ⟨U, hU, ho, hmU⟩ := mem_nhds_iff.1 hu
    have h5 : U ⊆ P := by
      have hd : Dense {x : Pt | x ∈ t} := dense_of_mem_residual ht
      refine (hd.open_subset_closure_inter ho).trans (hcl.closure_subset_iff.2 ?_)
      rintro y ⟨hy, hy'⟩
      have : y ∈ {y | y ∈ P} := by rw [h4]; exact ⟨hU hy, hy'⟩
      exact this
    exact hm.2 (mem_interior.2 ⟨U, h5, ho, hmU⟩)
  · intro hB
    by_contra hA
    have h3 : ∀ᶠ y in Gm m, y ∉ P := by
      rw [gm_split hab]
      exact mem_sup.2 ⟨h1.mono fun _ hy => by rwa [hy],
        h2.mono fun _ hy => by rwa [hy]⟩
    obtain ⟨u, hu, t, ht, h4⟩ := mem_inf_iff.1 h3
    obtain ⟨U, hU, ho, hmU⟩ := mem_nhds_iff.1 hu
    have h5 : m ∈ closure (interior P) := by rw [hP]; exact hcl.frontier_subset hm
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h5 U ho hmU
    have ht : ∀ᶠ y in Al, y ∈ t := ht
    obtain ⟨y, ⟨hy, hy'⟩, h6⟩ := exists_gm (ho.inter isOpen_interior) ⟨w, hw, hw'⟩ ht
    have : y ∈ {y | y ∉ P} := by rw [h4]; exact ⟨hU hy, h6⟩
    exact this (interior_subset hy')

/-- a set that is bounded by polygons lies on the left of all of them, after some have been reversed
-/
theorem Loops.exists_turn {V : Type*} [Finite V] (O : Loops V) {P : Set Pt}
    (hP : closure (interior P) = P) (hf : frontier P = O.tr) :
    ∃ s hs, (O.turn s hs).LeftOf P := by
  classical
  have hlc := lc_mem hf
  obtain ⟨g, hg, hg'⟩ := O.left_const hlc
  have key : ∀ v, ∀ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)),
      ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, (y ∈ P) = ¬ g v := by
    intro v m hm
    obtain ⟨r, hr⟩ := (O.germ hlc hm).2
    have h1 : m ∈ frontier P := by
      rw [hf]; exact O.mem_tr.2 ⟨v, openSegment_subset_segment _ _ _ hm⟩
    have h2 := one_side hP h1 (O.pne v) (hg' v m hm) hr
    have h3 : r = ¬ g v := by rw [propext h2, not_not]
    rw [← h3]; exact hr
  refine ⟨fun v => decide (g v), fun v => by simp only [hg], fun v m hm => ?_⟩
  simp only [turn_p, turn_σ] at hm ⊢
  by_cases h : g v
  · simp only [h, decide_true, ite_true] at hm ⊢
    refine ⟨(hg' v m hm).mono fun y hy => ?_, (key v m hm).mono fun y hy => ?_⟩
    · rw [hy]; exact h
    · rw [hy]; exact not_not.2 h
  · simp only [h, decide_false, Bool.false_eq_true, ite_false] at hm ⊢
    have h1 : ¬ g (O.σ.symm v) := by rw [← hg (O.σ.symm v), Equiv.apply_symm_apply]; exact h
    rw [openSegment_symm] at hm
    have h2 := key (O.σ.symm v) m (by rwa [Equiv.apply_symm_apply])
    have h3 := hg' (O.σ.symm v) m (by rwa [Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at h2 h3
    refine ⟨h2.mono fun y hy => ?_, h3.mono fun y hy => ?_⟩
    · rw [hy]; exact h1
    · rw [hy]; exact h1

/-- the corners of the polygons: the number of the polygon and the number of the corner -/
abbrev Cor {h : ℕ} (C : Fin (h + 1) → Polygon) := Σ i, ZMod (C i).N

/-- the point of a corner -/
def pt {h : ℕ} (C : Fin (h + 1) → Polygon) (v : Cor C) : Pt := (C v.1).corner v.2

namespace Polygon

theorem corner_inj (C : Polygon) : Function.Injective C.corner := by
  intro i j e
  by_contra hij
  by_cases h1 : i + 1 = j
  · subst h1; exact C.ne_next i e
  by_cases h2 : j + 1 = i
  · subst h2; exact C.ne_next j e.symm
  refine Set.disjoint_left.1 (C.simple i j hij h1 h2) (left_mem_segment ℝ _ _) ?_
  rw [e]; exact left_mem_segment ℝ _ _

theorem two_next (C : Polygon) (i : ZMod C.N) : i + 1 + 1 ≠ i := by
  intro e
  have h1 := C.consecutive i
  rw [e] at h1
  have h2 : C.corner i ∈ segment ℝ (C.corner i) (C.corner (i + 1)) ∩
      segment ℝ (C.corner (i + 1)) (C.corner i) := ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  rw [h1] at h2
  exact C.ne_next i h2

theorem on (C : Polygon) (u v : ZMod C.N) (h : C.corner u ∈ segment ℝ (C.corner v) (C.corner (v +
  1))) :
    u = v ∨ u = v + 1 := by
  by_contra h1
  push Not at h1
  by_cases h2 : u + 1 = v
  · subst h2
    have h3 : C.corner u ∈ segment ℝ (C.corner u) (C.corner (u + 1)) ∩
      segment ℝ (C.corner (u + 1)) (C.corner (u + 1 + 1)) := ⟨left_mem_segment ℝ _ _, h⟩
    rw [C.consecutive u] at h3
    exact C.ne_next u h3
  · exact Set.disjoint_left.1 (C.simple u v h1.1 h2 (Ne.symm h1.2)) (left_mem_segment ℝ _ _) h

theorem dis (C : Polygon) (u v : ZMod C.N) (h : u ≠ v) :
    Disjoint (openSegment ℝ (C.corner v) (C.corner (v + 1))) (segment ℝ (C.corner u) (C.corner (u
      + 1))) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hxs := openSegment_subset_segment _ _ _ hx
  by_cases h1 : u + 1 = v
  · subst h1
    have h3 : x ∈ segment ℝ (C.corner u) (C.corner (u + 1)) ∩
      segment ℝ (C.corner (u + 1)) (C.corner (u + 1 + 1)) := ⟨hx', hxs⟩
    rw [C.consecutive u] at h3
    rw [h3] at hx
    exact C.ne_next _ (left_mem_openSegment_iff.1 hx)
  by_cases h2 : v + 1 = u
  · subst h2
    have h3 : x ∈ segment ℝ (C.corner v) (C.corner (v + 1)) ∩
      segment ℝ (C.corner (v + 1)) (C.corner (v + 1 + 1)) := ⟨hxs, hx'⟩
    rw [C.consecutive v] at h3
    rw [h3] at hx
    exact C.ne_next _ (right_mem_openSegment_iff.1 hx)
  · exact Set.disjoint_left.1 (C.simple u v h h1 h2) hx' hxs

theorem corner_mem (C : Polygon) (i : ZMod C.N) : C.corner i ∈ C.carrier :=
  Set.mem_iUnion.2 ⟨i, left_mem_segment ℝ _ _⟩

theorem edge_mem (C : Polygon) (i : ZMod C.N) {x : Pt} (hx : x ∈ segment ℝ (C.corner i) (C.corner
  (i + 1))) :
    x ∈ C.carrier := Set.mem_iUnion.2 ⟨i, hx⟩

end Polygon

variable {h : ℕ} {C : Fin (h + 1) → Polygon}

/-- the polygons, with the directions in which they are given -/
def loops0 (hd : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier) : Loops (Cor C) where
  p := pt C
  σ := Equiv.sigmaCongrRight fun i => Equiv.addRight 1
  inj := by
    rintro ⟨i, u⟩ ⟨j, v⟩ e
    by_cases hij : i = j
    · subst hij
      have h1 : u = v := (C i).corner_inj e
      rw [h1]
    · refine (Set.disjoint_left.1 (hd i j hij) ((C i).corner_mem u) ?_).elim
      change (C i).corner u = (C j).corner v at e
      rw [e]; exact (C j).corner_mem v
  two := by
    rintro ⟨i, v⟩ e
    simp only [Equiv.sigmaCongrRight_apply, Equiv.coe_addRight, Sigma.mk.injEq,
      heq_eq_eq, true_and] at e
    exact (C i).two_next v e
  on := by
    rintro ⟨i, u⟩ ⟨j, v⟩ e
    change (C i).corner u ∈ segment ℝ ((C j).corner v) ((C j).corner (v + 1)) at e
    by_cases hij : i = j
    · subst hij
      rcases (C i).on u v e with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · exact (Set.disjoint_left.1 (hd i j hij) ((C i).corner_mem u) ((C j).edge_mem v e)).elim
  dis := by
    rintro ⟨i, u⟩ ⟨j, v⟩ hne
    change Disjoint (openSegment ℝ ((C j).corner v) ((C j).corner (v + 1)))
      (segment ℝ ((C i).corner u) ((C i).corner (u + 1)))
    by_cases hij : i = j
    · subst hij
      exact (C i).dis u v fun e => hne (by rw [e])
    · rw [Set.disjoint_left]; intro x hx hx'
      exact Set.disjoint_left.1 (hd i j hij) ((C i).edge_mem u hx')
        ((C j).edge_mem v (openSegment_subset_segment _ _ _ hx))

theorem loops0_tr (hd : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier) :
    (loops0 hd).tr = ⋃ i, (C i).carrier := by
  ext z
  rw [Loops.mem_tr, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, v⟩, hv⟩; exact ⟨i, (C i).edge_mem v hv⟩
  · rintro ⟨i, hi⟩
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hi
    exact ⟨⟨i, v⟩, hv⟩

/-- **The polygons that bound a region, directed so that the region lies on the left** -/
theorem IsRegion.loops {P : Set Pt} (hR : IsRegion C P) : ∃ O : Loops (Cor C), O.p = pt C ∧
    (∀ v, (O.σ v).1 = v.1) ∧ O.Same (fun u v => u.1 = v.1) ∧ O.tr = frontier P ∧ O.LeftOf P := by
  have hf : frontier P = (loops0 hR.disjoint).tr := by rw [loops0_tr, hR.boundary]
  obtain ⟨s, hs, hl⟩ := (loops0 hR.disjoint).exists_turn hR.regular hf
  refine ⟨(loops0 hR.disjoint).turn s hs, rfl, ?_, ?_, by rw [Loops.turn_tr, hf], hl⟩
  · rintro ⟨i, v⟩
    rw [Loops.turn_σ]
    split_ifs <;> rfl
  · intro α g hg
    have h1 : ∀ v, g ((loops0 hR.disjoint).σ v) = g v := by
      intro v
      cases h2 : s v
      · have := hg ((loops0 hR.disjoint).σ v)
        rw [Loops.turn_σ, hs, h2] at this
        simpa using this.symm
      · have := hg v
        rw [Loops.turn_σ, h2] at this
        simpa using this
    have h2 : ∀ i (n : ℕ) (v : ZMod (C i).N), g ⟨i, v + n⟩ = g ⟨i, v⟩ := by
      intro i n v
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, ← h1 ⟨i, v + n⟩]
        congr 1
        change _ = (⟨i, v + n + 1⟩ : Cor C)
        rw [Nat.cast_succ, add_assoc]
    rintro ⟨i, u⟩ ⟨j, v⟩ e
    change i = j at e
    subst e
    have := h2 i (v - u).val u
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
    exact this.symm

end VertexGuards
