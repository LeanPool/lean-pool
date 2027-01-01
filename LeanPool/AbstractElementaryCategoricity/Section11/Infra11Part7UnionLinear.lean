/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7UnionCoded

/-!
# Proposition 11.7, chain unions over arbitrary linear orders

`GLPreScheme.chain_union_arrows_of_cover` builds the coded union of a chain indexed by a
well-founded linear order. Definition 5.2(1) indexes its chains by an arbitrary nonempty linear
order, so this file removes the well-foundedness hypothesis.

Every linear order has a cofinal subset on which the order is well-founded
(`exists_cofinal_wellFoundedLT`). The chain is restricted to that subset, the well-founded
construction is applied there, and the inclusions of the remaining stages are obtained by first
mapping up into the cofinal subchain. No hypothesis is added to the chain-union clause.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Every linear order has a cofinal subset on which the order is well-founded.

Fix a well-ordering `r` of the underlying type and keep the points lying strictly above all of
their `r`-predecessors. On such points `<` implies `r`, and the `r`-least point above a given
`i` is one of them. -/
theorem exists_cofinal_wellFoundedLT (I : Type u) [LinearOrder I] :
    ∃ S : Set I, (∀ i, ∃ x ∈ S, i ≤ x) ∧ WellFoundedLT {x : I // x ∈ S} := by
  classical
  let r : I → I → Prop := WellOrderingRel
  have hwf : WellFounded r := (WellOrderingRel.isWellOrder (α := I)).wf
  refine ⟨{x | ∀ y, r y x → y < x}, ?_, ?_⟩
  · intro i
    have hne : ({x | i ≤ x} : Set I).Nonempty := ⟨i, le_rfl⟩
    refine ⟨hwf.min _ hne, ?_, hwf.min_mem _ hne⟩
    intro y hy
    have hiy : ¬ i ≤ y := fun h => hwf.not_lt_min {x | i ≤ x} (x := y) h hy
    exact lt_of_lt_of_le (not_le.mp hiy) (hwf.min_mem _ hne)
  · refine Subrelation.wf (r := fun a b : {x : I // ∀ y, r y x → y < x} => r a.val b.val) ?_
      (InvImage.wf (fun a : {x : I // ∀ y, r y x → y < x} => a.val) hwf)
    intro a b hab
    have hab' : a.val < b.val := hab
    rcases trichotomous_of r a.val b.val with h | h | h
    · exact h
    · exact absurd hab' (h ▸ lt_irrefl _)
    · exact absurd (a.property b.val h) (not_lt.mpr hab'.le)

/-- The chain-union construction with the system-arrow interface used by Definition 5.2, for a
chain indexed by an arbitrary nonempty linear order.

The chain is restricted to a cofinal well-founded subchain `J`, where
`GLPreScheme.chain_union_arrows_of_cover` applies. The representative cover is pushed into the
subchain, and the inclusion of a stage `i` is the chain map into a chosen stage `up i` of `J`
followed by the inclusion of that stage. -/
theorem GLPreScheme.chain_union_arrows_linear
    {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hL : Admissible n L)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hμ0 : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [Nonempty I]
    (obj : ∀ _i, P.Object μ hμ)
    (le : ∀ i j, i ≤ j →
      SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ (obj j)))
    (hle : ∀ i j h, P.permitted (obj i) (obj j) (le i j h))
    (hrefl : ∀ i, le i i le_rfl = SystemArrow.refl _)
    (htrans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (le i j hij) (le j k hjk) = le i k (hij.trans hjk))
    (hcover : ∀ v, ∃ A : Set (Σ i, ((P.asSystem hμ (obj i)).obj v).carrier),
      #A ≤ μ ∧ ∀ i (x : ((P.asSystem hμ (obj i)).obj v).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2) :
    ∃ U : P.Object μ hμ,
      ∃ incl : (i : I) →
        SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U),
        (∀ i, P.permitted (obj i) U (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (incl j) = incl i) ∧
        (∀ v (x : ((P.asSystem hμ U).obj v).carrier),
          ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ P.eligible) (Z : P.Object ν hν)
          (toZ : (i : I) →
            SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hν Z)),
          (∀ i, P.permitted (obj i) Z (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ toU : SystemArrow K (glShape n) (P.asSystem hμ U) (P.asSystem hν Z),
            P.permitted U Z toU ∧
            ∀ i, SystemArrow.comp (incl i) toU = toZ i := by
  classical
  obtain ⟨S, hScof, hSwf⟩ := exists_cofinal_wellFoundedLT I
  let J : Type u := {x : I // x ∈ S}
  have : WellFoundedLT J := hSwf
  have hupJ : ∀ i : I, ∃ j : J, i ≤ j.val := fun i =>
    let ⟨x, hx, hix⟩ := hScof i
    ⟨⟨x, hx⟩, hix⟩
  choose up hup using hupJ
  have : Nonempty J := ⟨up (Classical.arbitrary I)⟩
  have hassoc : ∀ {W X Y Z : SystemObject K (glShape n)}
      (a : SystemArrow K (glShape n) W X) (b : SystemArrow K (glShape n) X Y)
      (c : SystemArrow K (glShape n) Y Z),
      SystemArrow.comp (SystemArrow.comp a b) c =
        SystemArrow.comp a (SystemArrow.comp b c) :=
    fun _ _ _ => SystemArrow.ext fun _ => rfl
  have happ : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) v
      (x : ((P.asSystem hμ (obj i)).obj v).carrier),
      (le j k hjk).onVertex v ((le i j hij).onVertex v x) =
        (le i k (hij.trans hjk)).onVertex v x :=
    fun i j k hij hjk v x => congrArg (fun a => a.onVertex v x) (htrans i j k hij hjk)
  have hcoverJ : ∀ v, ∃ A : Set (Σ j : J, ((P.asSystem hμ (obj j.val)).obj v).carrier),
      #A ≤ μ ∧ ∀ (j : J) (x : ((P.asSystem hμ (obj j.val)).obj v).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : J) (hjk : j ≤ k) (hpk : p.1 ≤ k),
          (le j.val k.val hjk).onVertex v x = (le p.1.val k.val hpk).onVertex v p.2 := by
    intro v
    obtain ⟨A, hA, hAcover⟩ := hcover v
    let φ : (Σ i, ((P.asSystem hμ (obj i)).obj v).carrier) →
        (Σ j : J, ((P.asSystem hμ (obj j.val)).obj v).carrier) :=
      fun p => ⟨up p.1, (le p.1 (up p.1).val (hup p.1)).onVertex v p.2⟩
    refine ⟨φ '' A, Cardinal.mk_image_le.trans hA, ?_⟩
    intro j x
    obtain ⟨p, hp, k, hik, hpk, heq⟩ := hAcover j.val x
    let k' : J := max (up k) (up p.1)
    have hkk' : k ≤ k'.val := (hup k).trans (le_max_left (up k) (up p.1))
    have hpk' : up p.1 ≤ k' := le_max_right (up k) (up p.1)
    have hjk' : j ≤ k' := hik.trans hkk'
    refine ⟨φ p, Set.mem_image_of_mem φ hp, k', hjk', hpk', ?_⟩
    change (le j.val k'.val hjk').onVertex v x =
      (le (up p.1).val k'.val hpk').onVertex v ((le p.1 (up p.1).val (hup p.1)).onVertex v p.2)
    exact (happ j.val k k'.val hik hkk' v x).symm.trans
      ((congrArg (fun y => (le k k'.val hkk').onVertex v y) heq).trans
        ((happ p.1 k k'.val hpk hkk' v p.2).trans
          (happ p.1 (up p.1).val k'.val (hup p.1) hpk' v p.2).symm))
  obtain ⟨U, inclJ, hinclJ, hconeJ, hjointJ, hfactorJ⟩ :=
    P.chain_union_arrows_of_cover hD hls0 hL hμ hμ0 J (fun j => obj j.val)
      (fun j k h => le j.val k.val h) (fun j k h => hle j.val k.val h) (fun j => hrefl j.val)
      (fun i j k hij hjk => htrans i.val j.val k.val hij hjk) hcoverJ
  let incl : (i : I) → SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U) :=
    fun i => SystemArrow.comp (le i (up i).val (hup i)) (inclJ (up i))
  have hincl_eq : ∀ (i : I) (j : J) (h : i ≤ j.val),
      incl i = SystemArrow.comp (le i j.val h) (inclJ j) := by
    intro i j h
    let k : J := max (up i) j
    have hik : up i ≤ k := le_max_left (up i) j
    have hjk : j ≤ k := le_max_right (up i) j
    have h1 : incl i = SystemArrow.comp (le i k.val ((hup i).trans hik)) (inclJ k) :=
      (congrArg (SystemArrow.comp (le i (up i).val (hup i))) (hconeJ (up i) k hik).symm).trans
        ((hassoc _ _ _).symm.trans
          (congrArg (fun a => SystemArrow.comp a (inclJ k))
            (htrans i (up i).val k.val (hup i) hik)))
    have h2 : SystemArrow.comp (le i j.val h) (inclJ j) =
        SystemArrow.comp (le i k.val (h.trans hjk)) (inclJ k) :=
      (congrArg (SystemArrow.comp (le i j.val h)) (hconeJ j k hjk).symm).trans
        ((hassoc _ _ _).symm.trans
          (congrArg (fun a => SystemArrow.comp a (inclJ k)) (htrans i j.val k.val h hjk)))
    exact h1.trans h2.symm
  refine ⟨U, incl, ?_, ?_, ?_, ?_⟩
  · intro i
    exact P.comp _ _ (hle i (up i).val (hup i)) (hinclJ (up i))
  · intro i j h
    exact ((hassoc _ _ _).symm.trans
      (congrArg (fun a => SystemArrow.comp a (inclJ (up j)))
        (htrans i j (up j).val h (hup j)))).trans
      (hincl_eq i (up j) (h.trans (hup j))).symm
  · intro v x
    obtain ⟨j, y, hy⟩ := hjointJ v x
    refine ⟨j.val, y, ?_⟩
    have hj : incl j.val = inclJ j := hconeJ j (up j.val) (hup j.val)
    exact (congrArg (fun a => a.onVertex v y) hj).trans hy
  · intro ν hν Z toZ htoZ hcompat hμν
    obtain ⟨toU, htoU, hfac⟩ := hfactorJ hν Z (fun j => toZ j.val) (fun j => htoZ j.val)
      (fun j k h => hcompat j.val k.val h) hμν
    refine ⟨toU, htoU, ?_⟩
    intro i
    exact (hassoc _ _ _).trans
      ((congrArg (SystemArrow.comp (le i (up i).val (hup i))) (hfac (up i))).trans
        (hcompat i (up i).val (hup i)))

end
end AEC
