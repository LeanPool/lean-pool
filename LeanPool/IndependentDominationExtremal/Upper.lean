/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Arithmetic
public import LeanPool.IndependentDominationExtremal.Degree
public import LeanPool.IndependentDominationExtremal.Count

/-! The high-degree class is the full set of degree maximizers. -/
@[expose] public section
namespace MaxInd
variable {V : Type}

/-- Membership in the set of vertices of maximum degree on the enumeration L. -/
def maxSet (L : List V) (A : V → V → Prop) (x : V) : Prop :=
  ∀ y, sz L (A y) ≤ sz L (A x)

/-- A lower bound valid for every maximal independent set forces two
numerical restrictions. For equality the order is divisible by 384. -/
theorem orderRestriction (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (Q : Nat) (hq : ∀ S, maximalIndependent A S → 2 + Q ≤ sz L S) :
    128 * Q ≤ 3 * L.length ∧ (128 * Q = 3 * L.length → 384 ∣ L.length) := by
  let M := maxSet L A
  let B := fun x => ¬ M x
  let H := compEdge A M
  let r := sz L B
  let m := sz L M
  obtain ⟨seed, _, _⟩ := ha.1
  obtain ⟨u, hu⟩ := exists_max L hc seed (fun x => sz L (A x))
  let Δ := sz L (A u)
  let d := r - Δ
  let D := arcs L H B
  have hum : M u := hu
  have hd : ∀ x, M x → sz L (A x) = Δ :=
    fun x hx => Nat.le_antisymm (hu x) (hx u)
  have hlt : ∀ x, ¬ M x → sz L (A x) < Δ := by
    intro x hx
    exact Nat.lt_of_not_ge (fun h => hx (fun y => Nat.le_trans (hu y) h))
  have hm : 1 ≤ m := sz_pos L hn hc (P := M) (a := u) hum
  have hr : 2 ≤ r := alphaTwo_sz L hn hc ha
  have hΔ : Δ ≤ r := maxDegree_le_outside L A M Δ hi hd u hum
  have hdle : d ≤ r := Nat.sub_le _ _
  have hsub : r - d = Δ := by unfold d; omega
  have hlow : r*d + m*(r-d) ≤ D := by
    rw [hsub]
    exact degreeLower L A M Δ hn hc hs hlo hi hd hlt hΔ
  have hpos : 0 < D := by
    by_cases h : d = 0
    · have hprod := Nat.mul_pos hm (show 0 < r-d by omega)
      omega
    · have hprod := Nat.mul_pos (show 0 < r by omega) (show 0 < d by omega)
      omega
  have symH : ∀ x y, H x y → H y x := compEdge_symm hs
  have noTri : ∀ x y z, H x y → H x z → ¬ H y z := compEdge_no_common ha
  have hcap : 2*D ≤ r*r := mantel L hc seed H symH noTri B
  have hmiss : ∀ x y, H x y → Q ≤ sz L (miss A M x y) := by
    intro x y h
    obtain ⟨S,hS,hsize⟩ := compEdge_maximal L hn hc hs hlo hi ha h
    exact Nat.le_of_add_le_add_left (Nat.le_trans (hq S hS) hsize)
  have hlocal : ∀ z, M z → 2 * arcs L H (fun x => ¬ M x ∧ ¬ A z x) ≤ d*d := by
    intro z hz
    have hcount := mantel L hc seed H symH noTri (fun x => ¬ M x ∧ ¬ A z x)
    rw [missedOutside_card L A M Δ hi hd z hz] at hcount
    exact hcount
  have hcount : 2 * D * Q ≤ m * (d*d) :=
    miss_double_count L A M d Q hmiss hlocal
  have hsum : m+r = L.length := sz_compl L M
  have hnum := sharpNat r m d D Q hr hm hdle hpos hlow hcap hcount
  constructor
  · omega
  · intro heq
    have hratio := sharpNat_eq r m d D Q hr hm hdle hpos hlow hcap hcount (by omega)
    omega

/-- A maximal independent set with at most 2 + 3n/128 vertices.
Connectedness is unnecessary. No premise bounds the maximum degree. -/
theorem independentDomination (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x)) :
    ∃ S, maximalIndependent A S ∧ 128 * sz L S ≤ 256 + 3 * L.length := by
  apply Classical.byContradiction
  intro hno
  let Q := 3 * L.length / 128 + 1
  have hq : ∀ S, maximalIndependent A S → 2 + Q ≤ sz L S := by
    intro S hS
    have hx : ¬ 128 * sz L S ≤ 256 + 3 * L.length :=
      fun hw => hno ⟨S, hS, hw⟩
    unfold Q
    omega
  have hlim := (orderRestriction L A hn hc hs hlo hi ha Q hq).1
  unfold Q at hlim
  omega

end MaxInd
