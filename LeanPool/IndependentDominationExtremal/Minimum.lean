/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.LocalGraph
public import LeanPool.IndependentDominationExtremal.SmallArithmetic

/-!
# The first order threshold, and integer necessary conditions for all q

The enumeration witnesses finiteness. The maximum-degree set is defined
from the original adjacency relation. No connectedness assumption is
needed for any lower bound in this file. Ordered edge counts are even,
which allows rounding the Mantel bound separately on each missed block.
-/

namespace MaxInd
variable {V : Type}

/-- Adding a vertex adds its incident edges in both orientations. -/
private theorem evenArcs (L : List V) (H : V → V → Prop)
    (hs : ∀ x y, H x y → H y x) (hlo : ∀ x, ¬ H x x) (S : V → Prop) :
    ∃ e : Nat, arcs L H S = 2*e := by
  induction L with
  | nil => exact ⟨0, by simp [arcs]⟩
  | cons a L ih =>
    obtain ⟨e, he⟩ := ih
    let w := gate (S a) (sz L (fun y => S y ∧ H a y))
    have hcross :
        tot L (fun x => gate (S x) (gate (S a ∧ H x a) 1)) = w := by
      unfold w sz
      rw [← tot_gate_const]
      apply tot_congr
      intro x
      have hi : (S x ∧ S a ∧ H x a) ↔ (S a ∧ S x ∧ H a x) :=
        ⟨fun h => ⟨h.2.1, h.1, hs x a h.2.2⟩,
         fun h => ⟨h.2.1, h.1, hs a x h.2.2⟩⟩
      rw [← gate_and, ← gate_and, propext hi]
    have hdeg : ∀ x, sz (a :: L) (fun y => S y ∧ H x y) =
        gate (S a ∧ H x a) 1 + sz L (fun y => S y ∧ H x y) := by
      intro x
      unfold sz
      rw [tot_cons]
    have hself : ¬ (S a ∧ H a a) := fun h => hlo a h.2
    have hstep : arcs (a :: L) H S = w + (w + arcs L H S) := by
      unfold arcs
      rw [tot_cons, hdeg a, gate_no hself, Nat.zero_add]
      change w + tot L (fun x => gate (S x) (sz (a :: L) (fun y => S y ∧ H x y))) =
        w + (w + tot L (fun x => gate (S x) (sz L (fun y => S y ∧ H x y))))
      simp only [hdeg, gate_add, tot_add, hcross]
    refine ⟨e+w, ?_⟩
    rw [hstep, he]
    omega

/-- Mantel's inequality rounded at the level of unordered edges. -/
public theorem mantelRounded (L : List V) (hc : ∀ x, x ∈ L) (seed : V)
    (H : V → V → Prop) (hs : ∀ x y, H x y → H y x) (hlo : ∀ x, ¬ H x x)
    (ht : ∀ x y z, H x y → H x z → ¬ H y z) (S : V → Prop) :
    arcs L H S ≤ 2 * (sz L S * sz L S / 4) := by
  obtain ⟨e, he⟩ := evenArcs L H hs hlo S
  have h := mantel L hc seed H hs ht S
  omega

/-- A uniform *integer* cap for ordered edges within each block can
be applied before summing the blocks. The count is over triples
(first endpoint, second endpoint, missed maximum-degree vertex). -/
public theorem coveredArcsCap (L : List V) (A : V → V → Prop) (M : V → Prop)
    (q T : Nat) (hmiss : ∀ x y, compEdge A M x y → q ≤ sz L (miss A M x y))
    (hcap : ∀ p, M p →
      arcs L (compEdge A M) (fun x => ¬ M x ∧ ¬ A p x) ≤ T) :
    arcs L (compEdge A M) (fun x => ¬ M x) * q ≤ sz L M * T := by
  let B := fun x => ¬ M x
  let H := compEdge A M
  let C := fun p x => B x ∧ ¬ A p x
  let F := fun x y p => gate (B x ∧ B y ∧ H x y) (gate (miss A M x y p) 1)
  have lower : cutArcs L H B B * q ≤
      tot L (fun x => tot L (fun y => tot L (fun p => F x y p))) := by
    rw [cutArcs_weighted]
    apply tot_mono
    intro x
    apply tot_mono
    intro y
    dsimp only [F]
    rw [tot_gate_const]
    by_cases he : B x ∧ B y ∧ H x y
    · exact gate_mono (fun h => h) (hmiss x y he.2.2)
    · rw [gate_no he]
      exact Nat.zero_le _
  have regroup : ∀ x y p, F x y p =
      gate (M p) (gate (C p x ∧ C p y ∧ H x y) 1) := by
    intro x y p
    dsimp only [F, C, miss]
    rw [← gate_and, ← gate_and]
    apply congrArg (fun a : Prop => gate a 1)
    apply propext
    constructor
    · rintro ⟨⟨hx, hy, hxy⟩, hp, hpx, hpy⟩
      exact ⟨hp, ⟨hx, hpx⟩, ⟨hy, hpy⟩, hxy⟩
    · rintro ⟨hp, ⟨hx, hpx⟩, ⟨hy, hpy⟩, hxy⟩
      exact ⟨⟨hx, hy, hxy⟩, hp, hpx, hpy⟩
  have fiber : ∀ p, tot L (fun x => tot L (fun y => F x y p)) =
      gate (M p) (cutArcs L H (C p) (C p)) := by
    intro p
    have hw := cutArcs_weighted L H (C p) (C p) 1
    rw [Nat.mul_one] at hw
    simp only [regroup, tot_gate_const, hw]
  change cutArcs L H B B * q ≤ sz L M * T
  calc
    cutArcs L H B B * q ≤
        tot L (fun x => tot L (fun y => tot L (fun p => F x y p))) := lower
    _ = tot L (fun x => tot L (fun p => tot L (fun y => F x y p))) := by
      apply tot_congr
      intro x
      exact tot_swap L L (F x)
    _ = tot L (fun p => tot L (fun x => tot L (fun y => F x y p))) :=
      tot_swap L L (fun x p => tot L (fun y => F x y p))
    _ ≤ sz L M * T := by
      rw [← tot_gate L M T]
      apply tot_mono
      intro p
      rw [fiber p]
      by_cases hp : M p
      · have cp : cutArcs L H (C p) (C p) ≤ T := hcap p hp
        exact gate_mono (fun h => h) cp
      · simp only [gate_no hp, Nat.le_refl]

/-- All counting restrictions with their original graph parameters.
They hold for any choice of a maximum-degree vertex u. D counts the
ordered complement edges on the b vertices outside the maximum set. -/
public theorem thresholdAt (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (q : Nat) (hq : ∀ S, maximalIndependent A S → 2+q ≤ sz L S)
    (u : V) (hu : maxSet L A u) :
    let M := maxSet L A
    let B := fun x => ¬ M x
    let b := sz L B
    let m := sz L M
    let c := b - sz L (A u)
    let D := arcs L (compEdge A M) B
    1 ≤ m ∧ 2 ≤ b ∧ c ≤ b ∧ m+b = L.length ∧
      b*c + m*(b-c) ≤ D ∧ D ≤ 2*(b*b/4) ∧ D*q ≤ m*(2*(c*c/4)) ∧
      ∃ s : Nat, b*c + m*(b-c) ≤ b*s ∧ q*(c+m)*s ≤ m*((c+q)*(c+q)/4) := by
  let M := maxSet L A
  let B := fun x => ¬ M x
  let H := compEdge A M
  let b := sz L B
  let m := sz L M
  let Δ := sz L (A u)
  let c := b - Δ
  let D := arcs L H B
  have hd : ∀ x, M x → sz L (A x) = Δ :=
    fun x hx => Nat.le_antisymm (hu x) (hx u)
  have hlt : ∀ x, ¬ M x → sz L (A x) < Δ := by
    intro x hx
    exact Nat.lt_of_not_ge (fun h => hx (fun y => Nat.le_trans (hu y) h))
  have hΔ : Δ ≤ b := maxDegree_le_outside L A M Δ hi hd u hu
  have hlow : b*c + m*(b-c) ≤ D := by
    have hsub : b-c = Δ := by unfold c; omega
    rw [hsub]
    exact degreeLower L A M Δ hn hc hs hlo hi hd hlt hΔ
  have hmiss : ∀ x y, H x y → q ≤ sz L (miss A M x y) := by
    intro x y h
    obtain ⟨S, hS, hsize⟩ := compEdge_maximal L hn hc hs hlo hi ha h
    exact Nat.le_of_add_le_add_left (Nat.le_trans (hq S hS) hsize)
  have hmantel : ∀ P, arcs L H P ≤ 2*(sz L P * sz L P / 4) :=
    mantelRounded L hc u H (compEdge_symm hs) (compEdge_irrefl A M)
      (compEdge_no_common ha)
  have hblock : ∀ p, M p →
      arcs L H (fun x => ¬ M x ∧ ¬ A p x) ≤ 2*(c*c/4) := by
    intro p hp
    have h := hmantel (fun x => ¬ M x ∧ ¬ A p x)
    rw [missedOutside_card L A M Δ hi hd p hp] at h
    exact h
  exact ⟨sz_pos L hn hc (P := M) (a := u) hu, alphaTwo_sz L hn hc ha,
    Nat.sub_le b Δ, sz_compl L M, hlow, hmantel B,
    coveredArcsCap L A M q (2*(c*c/4)) hmiss hblock,
    localCoverRestriction L A M Δ q hn hc hs hlo hi ha hd hlt hΔ hmiss⟩

/-- A graph-free tuple for screening any threshold 2+q. All quotients
are natural division. In particular the floor for c is taken before
multiplication by the number of blocks m. -/
public theorem thresholdNecessary (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (q : Nat) (hq : ∀ S, maximalIndependent A S → 2+q ≤ sz L S) :
    ∃ m b c s : Nat, m+b = L.length ∧ 1 ≤ m ∧ 2 ≤ b ∧ c ≤ b ∧
      b*c + m*(b-c) ≤ 2*(b*b/4) ∧ q*(b*c + m*(b-c)) ≤ 2*m*(c*c/4) ∧
      b*c + m*(b-c) ≤ b*s ∧ q*(c+m)*s ≤ m*((c+q)*(c+q)/4) := by
  obtain ⟨seed, _, _⟩ := ha.1
  obtain ⟨u, hu⟩ := exists_max L hc seed (fun x => sz L (A x))
  let M := maxSet L A
  let b := sz L (fun x => ¬ M x)
  let m := sz L M
  let c := b - sz L (A u)
  obtain ⟨hm, hb, hcb, hlen, hlow, hcap, hcov, s, hS, hL⟩ :=
    thresholdAt L A hn hc hs hlo hi ha q hq u hu
  refine ⟨m, b, c, s, hlen, hm, hb, hcb, Nat.le_trans hlow hcap, ?_, hS, hL⟩
  rw [Nat.mul_comm q, Nat.mul_comm 2 m, Nat.mul_assoc m 2]
  exact Nat.le_trans (Nat.mul_le_mul_right q hlow) hcov

/-- Convert the floor inequalities to the weaker polynomial bounds
used by the finite arithmetic check at q = 1. -/
private theorem firstArithmetic (m b c D s : Nat)
    (hm : 1 ≤ m) (hb : 2 ≤ b) (hcb : c ≤ b)
    (hlow : b*c + m*(b-c) ≤ D) (hcap : D ≤ 2*(b*b/4))
    (hcov : D*1 ≤ m*(2*(c*c/4)))
    (hS : b*c + m*(b-c) ≤ b*s) (hL : 4*s*(c+m) ≤ m*((c+1)*(c+1))) :
    45 ≤ m+b ∧ (m+b = 45 → m = 9 ∧ b = 36 ∧ c = 12 ∧ D = 648) := by
  have hM : 2*(b*c + m*(b-c)) ≤ b*b := by omega
  rw [Nat.mul_one] at hcov
  have hC : 2*(b*c + m*(b-c)) ≤ m*(c*c) := by
    calc
      _ ≤ 2*(m*(2*(c*c/4))) := Nat.mul_le_mul_left 2 (Nat.le_trans hlow hcov)
      _ = m*(2*(2*(c*c/4))) := by
        rw [← Nat.mul_assoc 2 m, Nat.mul_comm 2 m, Nat.mul_assoc]
      _ ≤ m*(c*c) := Nat.mul_le_mul_left m (show 2*(2*(c*c/4)) ≤ c*c by omega)
  refine ⟨smallLower m b c s hm hb hcb hM hS hL hC, ?_⟩
  intro h45
  obtain ⟨hm9, hb36, hc12, _⟩ :=
    smallParameters m b c s hm hb hcb (Nat.le_of_eq h45) hM hS hL hC
  refine ⟨hm9, hb36, hc12, ?_⟩
  rw [hm9, hb36, hc12] at hlow
  rw [hb36] at hcap
  omega

/-- The bound and equality parameters for an arbitrary maximizing u. -/
private theorem firstAt (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S)
    (u : V) (hu : maxSet L A u) :
    let M := maxSet L A
    let B := fun x => ¬ M x
    45 ≤ L.length ∧ (L.length = 45 →
      sz L M = 9 ∧ sz L B = 36 ∧ sz L B - sz L (A u) = 12 ∧
      arcs L (compEdge A M) B = 648) := by
  let M := maxSet L A
  let B := fun x => ¬ M x
  let b := sz L B
  let m := sz L M
  let c := b - sz L (A u)
  let D := arcs L (compEdge A M) B
  obtain ⟨hm, hb, hcb, _, hlow, hcap, hcov, _⟩ :=
    thresholdAt L A hn hc hs hlo hi ha 1 hq u hu
  obtain ⟨s, hS, hL⟩ := localGraph L A hn hc hs hlo hi ha hq u hu
  have h := firstArithmetic m b c D s hm hb hcb hlow hcap hcov hS hL
  have hlen : m+b = L.length := sz_compl L M
  rw [hlen] at h
  exact h

/-- If every maximal independent set has at least three vertices, the
graph has order at least 45. -/
public theorem minimum45 (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S) :
    45 ≤ L.length := by
  obtain ⟨seed, _, _⟩ := ha.1
  obtain ⟨u, hu⟩ := exists_max L hc seed (fun x => sz L (A x))
  exact (firstAt L A hn hc hs hlo hi ha hq u hu).1

/-- At equality the number of maximum vertices, the number of outside
vertices, the common missed-block size and the maximum degree are all
forced. The outside complement also attains Mantel's bound. -/
public theorem parameters45 (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S)
    (h45 : L.length = 45) :
    let M := maxSet L A
    let B := fun x => ¬ M x
    sz L M = 9 ∧ sz L B = 36 ∧ arcs L (compEdge A M) B = 648 ∧
      ∀ u, M u → sz L B - sz L (A u) = 12 ∧ sz L (A u) = 24 := by
  obtain ⟨seed, _, _⟩ := ha.1
  obtain ⟨v, hv⟩ := exists_max L hc seed (fun x => sz L (A x))
  obtain ⟨hm, hb, _, hD⟩ := (firstAt L A hn hc hs hlo hi ha hq v hv).2 h45
  refine ⟨hm, hb, hD, ?_⟩
  intro u hu
  obtain ⟨_, hb', hblock, _⟩ := (firstAt L A hn hc hs hlo hi ha hq u hu).2 h45
  exact ⟨hblock, by omega⟩

/-- The parameter c = 12 is the actual number of outside non-neighbors
of each maximum-degree vertex, including in nonisomorphic realizations. -/
public theorem blocks45 (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S)
    (h45 : L.length = 45) (u : V) (hu : maxSet L A u) :
    sz L (fun x => ¬ maxSet L A x ∧ ¬ A u x) = 12 := by
  have hd : ∀ x, maxSet L A x → sz L (A x) = sz L (A u) :=
    fun x hx => Nat.le_antisymm (hu x) (hx u)
  rw [missedOutside_card L A (maxSet L A) (sz L (A u)) hi hd u hu]
  obtain ⟨_, _, _, hp⟩ := parameters45 L A hn hc hs hlo hi ha hq h45
  exact (hp u hu).1

/-- The contrapositive in explicit existential form. -/
public theorem smallMaximal (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (h44 : L.length ≤ 44) :
    ∃ S, maximalIndependent A S ∧ sz L S ≤ 2 := by
  apply Classical.byContradiction
  intro hno
  have hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S := by
    intro S hS
    have h : ¬ sz L S ≤ 2 := fun e => hno ⟨S, hS, e⟩
    omega
  have hmin := minimum45 L A hn hc hs hlo hi ha hq
  omega

end MaxInd
