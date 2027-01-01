/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Upper
public import LeanPool.IndependentDominationExtremal.GridConnected
public import LeanPool.IndependentDominationExtremal.GridDegree
public import LeanPool.IndependentDominationExtremal.GridLower

/-! The sharpness witnesses have 384t vertices for each positive t.
The quantifiers include the enumeration, adjacency and an attaining set. -/

@[expose] public section
namespace MaxInd

/-- The actual minimum over all maximal independent sets, expressed without
a sentinel for an empty collection. -/
def hasIndependentDomination {V : Type} (L : List V) (A : V → V → Prop) (k : Nat) : Prop :=
  (∃ S, maximalIndependent A S ∧ sz L S = k) ∧
  (∀ S, maximalIndependent A S → k ≤ sz L S)

open Grid in
theorem sharpFamily (t : Nat) (ht : 1 ≤ t) :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 384*t ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A (9*t+2) := by
  have hM : maxSet (vertices t) adj = isGrid :=
    funext (fun x => propext (top_iff ht x))
  have hi : independent adj (maxSet (vertices t) adj) := by
    rw [hM]
    exact grid_independent t
  have ha : alphaTwo adj (fun x => ¬ maxSet (vertices t) adj x) := by
    rw [hM]
    exact grid_alpha ht
  refine ⟨Vertex t, vertices t, adj, enum_nodup t, enum_cover t, enum_length t,
    adj_symm t, adj_irrefl t, grid_connected ht, hi, ha, ?_, lower ht⟩
  obtain ⟨S,hS,hs⟩ := independentDomination (vertices t) adj (enum_nodup t)
    (enum_cover t) (adj_symm t) (adj_irrefl t) hi ha
  refine ⟨S,hS,?_⟩
  have hl := lower ht S hS
  rw [enum_length] at hs
  omega

/-- Equality in the rational upper bound is possible at exactly the
positive multiples of 384, also when connectedness is required. -/
theorem equalityOrders (n : Nat) (hn : 0 < n) :
    (∃ (V : Type) (L : List V) (A : V → V → Prop) (k : Nat),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = n ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A k ∧ 128*k = 256 + 3*n) ↔ 384 ∣ n := by
  constructor
  · rintro ⟨V,L,A,k,hnd,hc,hLen,hs,hlo,_,hi,ha,hmin,heq⟩
    have hq : ∀ S, maximalIndependent A S → 2 + (k-2) ≤ sz L S := by
      intro S hS
      exact Nat.le_trans (show 2+(k-2) ≤ k by omega) (hmin.2 S hS)
    rw [← hLen]
    exact (orderRestriction L A hnd hc hs hlo hi ha (k-2) hq).2 (by omega)
  · rintro ⟨t,ht⟩
    obtain ⟨V,L,A,hnd,hc,hLen,hs,hlo,hConn,hi,ha,hmin⟩ :=
      sharpFamily t (by omega)
    exact ⟨V,L,A,9*t+2,hnd,hc,hLen.trans ht.symm,hs,hlo,hConn,hi,ha,hmin,by omega⟩

end MaxInd
