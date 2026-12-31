/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.LocalCut
public import LeanPool.IndependentDominationExtremal.Upper

/-!
# The local covering inequality for the complement outside M

For a maximum-degree vertex p, C p is the set of outside vertices
missed by p. Every complement edge is contained in at least q such
blocks when all maximal independent sets have size at least 2 + q.
Only edges whose first endpoint belongs to the independent cut X
are counted. This makes each block pay for at most a * (c - a)
edges, where a is its intersection size with X.
-/

namespace MaxInd
variable {V : Type}

/-- Split non-neighbors of x into x itself, outside complement
neighbors and the vertices of M whose block contains x. -/
private theorem localPoint (L : List V) (A : V → V → Prop)
    (M : V → Prop) (Δ : Nat) (hn : L.Nodup) (hc : ∀ y, y ∈ L)
    (hs : ∀ x y, A x y → A y x) (hΔ : Δ ≤ sz L (fun y => ¬ M y))
    (x : V) (hx : ¬ M x) (hlt : sz L (A x) < Δ) :
    (sz L (fun y => ¬ M y) - Δ) + sz L M ≤
      sz L (fun y => ¬ M y ∧ compEdge A M x y) +
      sz L (fun p => M p ∧ (¬ M x ∧ ¬ A p x)) := by
  let R := fun y => ¬ M y ∧ compEdge A M x y
  let K := fun p => M p ∧ (¬ M x ∧ ¬ A p x)
  have hcover : sz L (fun y => ¬ A x y) ≤
      sz L (fun y => y = x ∨ R y ∨ K y) := by
    apply sz_mono
    intro y hy
    by_cases h : y = x
    · exact Or.inl h
    by_cases hm : M y
    · exact Or.inr (Or.inr ⟨hm, hx, fun e => hy (hs y x e)⟩)
    · exact Or.inr (Or.inl ⟨hm, hx, hm, fun e => h e.symm, hy⟩)
  have hu := sz_or_le L (fun y => y = x) (fun y => R y ∨ K y)
  rw [sz_singleton L hn hc x] at hu
  have hv := sz_or_le L R K
  have ht := sz_compl L (A x)
  have hm := sz_compl L M
  change (sz L (fun y => ¬ M y) - Δ) + sz L M ≤ sz L R + sz L K
  omega

/-- Count triples consisting of a cut edge and a block containing it.
The first endpoint must lie in X on both sides of the count. -/
private theorem coveredCutEdges (L : List V) (A : V → V → Prop)
    (M X : V → Prop) (q : Nat) (hX : ∀ x, X x → ¬ M x)
    (hmiss : ∀ x y, compEdge A M x y → q ≤ sz L (miss A M x y)) :
    let B := fun x => ¬ M x
    let H := compEdge A M
    let C := fun p x => B x ∧ ¬ A p x
    cutArcs L H X B * q ≤ tot L (fun p =>
      gate (M p) (cutArcs L H (fun x => C p x ∧ X x) (C p))) := by
  let B := fun x => ¬ M x
  let H := compEdge A M
  let C := fun p x => B x ∧ ¬ A p x
  let F := fun x y p => gate (X x ∧ B y ∧ H x y) (gate (miss A M x y p) 1)
  have lower : cutArcs L H X B * q ≤
      tot L (fun x => tot L (fun y => tot L (fun p => F x y p))) := by
    rw [cutArcs_weighted]
    apply tot_mono
    intro x
    apply tot_mono
    intro y
    dsimp only [F]
    rw [tot_gate_const]
    by_cases he : X x ∧ B y ∧ H x y
    · exact gate_mono (fun h => h) (hmiss x y he.2.2)
    · rw [gate_no he]
      exact Nat.zero_le _
  have regroup : ∀ x y p, F x y p =
      gate (M p) (gate ((C p x ∧ X x) ∧ C p y ∧ H x y) 1) := by
    intro x y p
    dsimp only [F, C, miss]
    rw [← gate_and, ← gate_and]
    apply congrArg (fun a : Prop => gate a 1)
    apply propext
    constructor
    · rintro ⟨⟨hx, hy, hxy⟩, hp, hpx, hpy⟩
      exact ⟨hp, ⟨⟨hX x hx, hpx⟩, hx⟩, ⟨hy, hpy⟩, hxy⟩
    · rintro ⟨hp, ⟨⟨_, hpx⟩, hx⟩, ⟨hy, hpy⟩, hxy⟩
      exact ⟨⟨hx, hy, hxy⟩, hp, hpx, hpy⟩
  have fiber : ∀ p, tot L (fun x => tot L (fun y => F x y p)) =
      gate (M p) (cutArcs L H (fun x => C p x ∧ X x) (C p)) := by
    intro p
    have hw := cutArcs_weighted L H (fun x => C p x ∧ X x) (C p) 1
    rw [Nat.mul_one] at hw
    simp only [regroup, tot_gate_const, hw]
  calc
    cutArcs L H X B * q ≤
        tot L (fun x => tot L (fun y => tot L (fun p => F x y p))) := lower
    _ = tot L (fun x => tot L (fun p => tot L (fun y => F x y p))) := by
      apply tot_congr
      intro x
      exact tot_swap L L (F x)
    _ = tot L (fun p => tot L (fun x => tot L (fun y => F x y p))) :=
      tot_swap L L (fun x p => tot L (fun y => F x y p))
    _ = tot L (fun p => gate (M p)
        (cutArcs L H (fun x => C p x ∧ X x) (C p))) := tot_congr L fiber

/-- The local inequality with arbitrary coverage multiplicity and
integer rounding performed separately for each block. The hypotheses
on the degrees assert that M is exactly the class of degree Δ. -/
public theorem localCoverRestriction (L : List V) (A : V → V → Prop)
    (M : V → Prop) (Δ q : Nat) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A M) (ha : alphaTwo A (fun x => ¬ M x))
    (hd : ∀ x, M x → sz L (A x) = Δ)
    (hlt : ∀ x, ¬ M x → sz L (A x) < Δ)
    (hΔ : Δ ≤ sz L (fun x => ¬ M x))
    (hmiss : ∀ x y, compEdge A M x y → q ≤ sz L (miss A M x y)) :
    let b := sz L (fun x => ¬ M x)
    let m := sz L M
    let c := b - Δ
    ∃ s : Nat, b*c + m*(b-c) ≤ b*s ∧
      q*(c+m)*s ≤ m*((c+q)*(c+q)/4) := by
  let B := fun x => ¬ M x
  let H := compEdge A M
  let C := fun p x => B x ∧ ¬ A p x
  let k := fun x => sz L (fun p => M p ∧ C p x)
  let b := sz L B
  let m := sz L M
  let c := b - Δ
  obtain ⟨X, hsub, hI, hcut⟩ := localCut L hc H (compEdge_no_common ha) B
  have hfloor : b*c + m*(b-c) ≤ arcs L H B := by
    have hdb : Δ ≤ b := hΔ
    have hdif : b-c = Δ := by unfold c; omega
    rw [hdif]
    exact degreeLower L A M Δ hn hc hs hlo hi hd hlt hΔ
  refine ⟨sz L X, Nat.le_trans hfloor hcut, ?_⟩
  have hp : ∀ x, X x → c+m ≤ sz L (fun y => B y ∧ H x y) + k x := by
    intro x hx
    exact localPoint L A M Δ hn hc hs hΔ x (hsub x hx) (hlt x (hsub x hx))
  have pressure := cutPressure L H X B k (c+m) q hp
  have incidence : tot L (fun x => gate (X x) (k x)) =
      tot L (fun p => gate (M p) (sz L (fun x => C p x ∧ X x))) :=
    cutIncidenceSwap L X M C
  rw [incidence] at pressure
  have edges : cutArcs L H X B * q ≤ tot L (fun p =>
      gate (M p) (cutArcs L H (fun x => C p x ∧ X x) (C p))) :=
    coveredCutEdges L A M X q hsub hmiss
  have card : ∀ p, M p → sz L (C p) = c :=
    fun p hp' => missedOutside_card L A M Δ hi hd p hp'
  calc
    q*(c+m)*sz L X ≤ cutArcs L H X B * q +
        q * tot L (fun p => gate (M p) (sz L (fun x => C p x ∧ X x))) :=
      pressure
    _ ≤ tot L (fun p => gate (M p) (cutArcs L H (fun x => C p x ∧ X x) (C p))) +
        q * tot L (fun p => gate (M p) (sz L (fun x => C p x ∧ X x))) :=
      Nat.add_le_add edges (Nat.le_refl _)
    _ ≤ sz L M * ((c+q)*(c+q)/4) := by
      rw [← tot_mul_left, ← tot_add, ← tot_gate L M ((c+q)*(c+q)/4)]
      apply tot_mono
      intro p
      rw [← gate_mul_left, ← gate_add]
      by_cases h : M p
      · have hblock := blockCut L H X (C p) hI q
        rw [card p h] at hblock
        exact gate_mono (fun e => e) hblock
      · simp only [gate_no h, Nat.le_refl]

/-- Specialization for the first threshold, in the form used by the
integer parameter lemma. Any maximum-degree vertex u gives the same c. -/
public theorem localGraph (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S)
    (u : V) (hu : maxSet L A u) :
    let b := sz L (fun x => ¬ maxSet L A x)
    let m := sz L (maxSet L A)
    let c := b - sz L (A u)
    ∃ s : Nat, b*c + m*(b-c) ≤ b*s ∧ 4*s*(c+m) ≤ m*((c+1)*(c+1)) := by
  let M := maxSet L A
  let Δ := sz L (A u)
  let b := sz L (fun x => ¬ M x)
  let m := sz L M
  let c := b - Δ
  have hd : ∀ x, M x → sz L (A x) = Δ :=
    fun x hx => Nat.le_antisymm (hu x) (hx u)
  have hlt : ∀ x, ¬ M x → sz L (A x) < Δ := by
    intro x hx
    exact Nat.lt_of_not_ge (fun h => hx (fun y => Nat.le_trans (hu y) h))
  have hΔ := maxDegree_le_outside L A M Δ hi hd u hu
  have hmiss : ∀ x y, compEdge A M x y → 1 ≤ sz L (miss A M x y) := by
    intro x y h
    have hp := hq (pairSet A M x y) (pairSet_maximal hs hlo hi ha h)
    rw [pairSet_size L hn hc h] at hp
    omega
  obtain ⟨s, hS, hL⟩ :=
    localCoverRestriction L A M Δ 1 hn hc hs hlo hi ha hd hlt hΔ hmiss
  refine ⟨s, hS, ?_⟩
  let T := (c+1)*(c+1)
  have hraw : 1*(c+m)*s ≤ m*(T/4) := hL
  have hdiv : 4*(T/4) ≤ T := by omega
  calc
    4*s*(c+m) = 4*(1*(c+m)*s) := by
      rw [Nat.one_mul, Nat.mul_assoc 4 s (c+m), Nat.mul_comm s (c+m)]
    _ ≤ 4*(m*(T/4)) := Nat.mul_le_mul_left 4 hraw
    _ = m*(4*(T/4)) := by
      rw [← Nat.mul_assoc 4 m (T/4), Nat.mul_comm 4 m, Nat.mul_assoc]
    _ ≤ m*T := Nat.mul_le_mul_left m hdiv

/-- No maximum-degree witness needs to be supplied by the caller.
The independent pair in the outside part provides a seed for the maximum. -/
public theorem localGraphExists (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S) :
    ∃ u : V, maxSet L A u ∧
      (let b := sz L (fun x => ¬ maxSet L A x)
       let m := sz L (maxSet L A)
       let c := b - sz L (A u)
       ∃ s : Nat, b*c + m*(b-c) ≤ b*s ∧ 4*s*(c+m) ≤ m*((c+1)*(c+1))) := by
  obtain ⟨seed, _, _⟩ := ha.1
  obtain ⟨u, hu⟩ := exists_max L hc seed (fun x => sz L (A x))
  exact ⟨u, hu, localGraph L A hn hc hs hlo hi ha hq u hu⟩

end MaxInd
