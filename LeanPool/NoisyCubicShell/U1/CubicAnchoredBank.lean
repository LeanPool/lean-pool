/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicAnchoredGeometry
public import LeanPool.NoisyCubicShell.U1.CubicShapeConnectivity

/-! # Cubic Anchored Bank -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- Original signed-site weighted relation, based at the designated site and
minimal on all its actual indices. A parameter n bounds the dyadic box. -/
def anchoredSolution {I : Type} [Fintype I] (c : I → RF) (a : I) (n : ℕ) (p : I → Site) :
    Prop :=
  p a = 0 ∧ (∀ i, inBox n (p i)) ∧ MinimalBlock (fun i => c i * siteM (p i)) univ

/-- A uniform finite catalog for one specified relative displacement. Its actual
entries may depend on coefficients and endpoints; the cardinality bound may not. -/
def orderCover (k n B : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I],
    Fintype.card I = k →
      ∀ (a b : I) (c : I → RF),
        c a = 1 →
          (∀ i, c i ≠ 0) →
            ∃ D : Finset Site, D.card ≤ B ∧ ∀ p, anchoredSolution c a n p → p b ∈ D

/-- Shorter-order coverage supplies a displacement catalog for any fixed pair
of endpoints in one row block; a zero coefficient or an unwanted support costs
no extra case. Translation by the first endpoint is made explicitly. -/
theorem smaller_row_menu {I : Type} (k n B : ℕ)
    (hsmall : ∀ m < k, orderCover m (n + 1) B) (w : I → RF) (u : Finset I) (i j : I) :
    ∃ D : Finset Site,
      D.card ≤ B ∧
        ∀ p : I → Site,
          (∀ z, inBox n (p z)) →
            u.card < k →
              2 ≤ u.card →
                i ∈ u → j ∈ u → MinimalBlock (fun z => w z * siteM (p z)) u → p j - p i ∈ D :=
  by
  classical
  by_cases good : u.card < k ∧ 2 ≤ u.card ∧ i ∈ u ∧ j ∈ u ∧ ∀ z ∈ u, w z ≠ 0
  · obtain ⟨lt, _, hi, hj, wn⟩ := good
    let a : ↥u := ⟨i, hi⟩
    let b : ↥u := ⟨j, hj⟩
    let c : ↥u → RF := fun z => w z.val / w i
    obtain ⟨D, hD, cov⟩ :=
      hsmall _ lt ↥u (Fintype.card_coe u) a b c (div_self (wn i hi))
        (fun z => div_ne_zero (wn z.val z.property) (wn i hi))
    refine ⟨D, hD, ?_⟩
    intro p hp _ _ _ _ hm
    let v : ↥u → Site := fun z => p z.val
    have hr := minimal_restrict hm
    have h := (minimal_translate_anchor (fun z : ↥u => w z.val) v a (wn i hi) univ).mp hr
    exact cov (fun z : ↥u => p z.val - p i) ⟨sub_self _, fun z => sub_box (hp _) (hp _), h⟩
  · refine ⟨∅, by simp, ?_⟩
    intro p _ lt h2 hi hj hm
    exfalso
    apply good ⟨lt, h2, hi, hj, ?_⟩
    intro z hz e
    apply minimal_nonzero_of_two hm h2 hz
    simp [e]

/-- The union over all possible rows, proper blocks and endpoint pairs costs
at most r·2ᵏ·k² smaller catalogs, regardless of the values of their coefficients. -/
theorem row_edge_bank {I : Type} [Fintype I] {J : Type} [Fintype J] (w : J → I → RF)
    (n B : ℕ) (hsmall : ∀ m < Fintype.card I, orderCover m (n + 1) B) :
    ∃ E : Finset Site, E.card ≤ (Fintype.card J * (2^(Fintype.card I) * (Fintype.card I)^2))*B ∧
      ∀ (j : J) (u : Finset I) (x y : I) (q : I → Site), (∀ i,inBox n (q i)) →
        u ⊂ univ → 2≤u.card → x∈u → y∈u → MinimalBlock (fun i => w j i * siteM (q i)) u →
        q y-q x∈E := by
  classical
  let A := J × (Finset I) × I × I
  have al (v:A) := smaller_row_menu (Fintype.card I) n B hsmall (w v.1) v.2.1 v.2.2.1 v.2.2.2
  choose D hD hc using al
  refine ⟨(univ:Finset A).biUnion D,?_,?_⟩
  · calc
      _ ≤ ∑ v : A, (D v).card := card_biUnion_le
      _ ≤ ∑ _ : A, B := Finset.sum_le_sum (fun v _ => hD v)
      _ = _ := by simp [A,Fintype.card_prod,Fintype.card_finset,pow_two,mul_assoc]
  · intro j u x y q hq lt h2 hx hy hm
    exact mem_biUnion.mpr ⟨(j,u,x,y),mem_univ _,
      hc _ q hq (by simpa using Finset.card_lt_card lt) h2 hx hy hm⟩

end
end U1.Chi.Descent
