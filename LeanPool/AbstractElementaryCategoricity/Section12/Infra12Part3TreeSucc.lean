/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.StrictTree
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeSuccRef
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeSuccChildren
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:136-140
- step: (t1) the successor level i+1 over a stage of strict height i+1: the reference step R_i →
  R_{i+1} is the minus child of the return transport over R_i (arrow from X⁻ = R_0); the two
  children of each C_η are the return transport over C_η (arrow from C_∅ = X⁻); their boundary maps
  onto ∂R_{i+1} come from the plus-child boundary extension; the upper test and the opposite
  comparisons are those of the children.
- excerpt: aec.tex 4706 "Choose a reference step R_i → R_{i+1} of shape Q. Such a step exists:
  categoricity of G_L identifies R_i with X⁻, and we transport the given extension X⁻ → Y⁻ along
  that identification."; aec.tex 4710 "For each η ∈ 2, an isomorphism X⁻ ≃ C_η can be chosen to
  take f to f_η. ... Transport the minus and plus extensions along this return isomorphism, using e
  on the plus base. They give children ... over C_η, with opposite comparisons to f_η and with the
  given identification between their proper upper vertices."; 4714 "It remains to extend (14) to
  the children; merely choosing arbitrary isomorphisms of the new worlds would not suffice."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages
  `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2
  limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top
  level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn
  `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ε as a BranchTree
  `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own. Split
  (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_3_tree_succ_ref` (the reference step),
  `infra_12_3_tree_succ_children` (the children of each branch world for its copy of f) and this
  assembly (inclusions by composition, boundary maps from the plus-child boundary extension, the
  test and its opposite comparisons transported along the node identity (η⌢c)↾i = η, (η⌢c)(i) = c
  by congrArg).
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal


/-- Arrows with the same vertex maps are equal. -/
theorem GeometricArrow.ext_onVertex' {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} {g g' : GeometricArrow K X Y}
    (h : ∀ t x, g.onVertex t x = g'.onVertex t x) : g = g' := by
  obtain ⟨o, _, _, _, _⟩ := g
  obtain ⟨o', _, _, _, _⟩ := g'
  obtain rfl : o = o' := funext fun t => FirstOrder.Language.Embedding.ext (h t)
  rfl

/-- A composite of pointed arrows is pointed. -/
theorem GeometricArrow.IsPointed.compArrow' {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y Z : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} {PZ : Z.IsPointed D} {g : GeometricArrow K X Y} {h : GeometricArrow K Y Z}
    (hg : g.IsPointed PX PY) (hh : h.IsPointed PY PZ) : (g.compArrow h).IsPointed PX PZ := by
  intro t
  rw [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_assoc, hg t, hh t]

theorem infra_12_3_tree_succ (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    (hplus : ∀ {C : GeometricSystem K m L} {PC : C.IsPointed D}
      {f' : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
      ∀ (ch : BranchChildren D SD Q μ β PC f'), PlusBoundaryExt ch)
    {i : Ordinal.{u}} (T : StrictTree K D SD L Q μ (Order.succ i) β X PX f) :
    Nonempty T.TopData := by
  classical
  have hi : i < Order.succ i := Order.lt_succ i
  obtain ⟨R', PR', hR', r, hr, hrs⟩ := infra_12_3_tree_succ_ref K D SD PX hX f ch0 hret T i hi
  have chs : ∀ ρ : Set.Iio i → Bool, BranchChildren D SD Q μ β (T.PC i hi ρ) (T.copyF i hi ρ) :=
    fun ρ => Classical.choice (infra_12_3_tree_succ_children K D SD PX hX f ch0 hret T i hi ρ)
  have hb := fun ρ : Set.Iio i → Bool => hplus (T.C_uniform i hi ρ) (chs ρ) (T.R i hi) R'
    (T.PR i hi) PR' (T.R_uniform i hi) hR' r hr hrs (T.b i hi ρ) (T.b_pointed i hi ρ)
  choose bG hbP hbE hbT using hb
  have E : ∀ {k : Ordinal.{u}} (h : Order.succ k = Order.succ i) (η : Set.Iio k → Bool) (c : Bool),
      (branchRestrict (Order.le_succ i) (nodeCast h (branchSnoc η c)),
        (nodeCast h (branchSnoc η c)) ⟨i, hi⟩) = (nodeCast (Order.succ_injective h) η, c) := by
    intro k h η c
    obtain rfl := Order.succ_injective h
    refine Prod.ext (funext fun x => ?_) ?_
    · change branchSnoc η c ⟨x.val, _⟩ = η ⟨x.val, _⟩
      exact dite_eq_left (show (x : Ordinal.{u}) < k from x.property)
    · change branchSnoc η c ⟨k, _⟩ = c
      simp [branchSnoc]
  have trb : ∀ (p q : (Set.Iio i → Bool) × Bool) (E' : q = p) (s : Finset (Fin m))
      (hs : s ≠ Finset.univ) (x : (((chs q.1).child q.2).vertex s).carrier),
      (bG p.1 p.2).onFace s hs
        (cast (congrArg (fun p : (Set.Iio i → Bool) × Bool =>
          (((chs p.1).child p.2).vertex s).carrier) E') x) =
        (bG q.1 q.2).onFace s hs x := by
    intro p q E' s hs x
    subst E'
    rfl
  have trs : ∀ (ρ : Set.Iio i → Bool) (pf pt : (Set.Iio i → Bool) × Bool) (Ef : (ρ, false) = pf)
      (Et : (ρ, true) = pt),
      TopListsDiffer SD ((chs pf.1).child pf.2) ((chs pt.1).child pt.2)
        (topTestList _ (fun a => ((chs pf.1).inc pf.2).onVertex Finset.univ (T.copyF i hi pf.1 a))
          (chs ρ).testFace (fun j => cast (congrArg (fun p : (Set.Iio i → Bool) × Bool =>
            (((chs p.1).child p.2).vertex ((chs ρ).testFace j).val).carrier) Ef)
              ((chs ρ).test false j)))
        (topTestList _ (fun a => ((chs pt.1).inc pt.2).onVertex Finset.univ (T.copyF i hi pt.1 a))
          (chs ρ).testFace (fun j => cast (congrArg (fun p : (Set.Iio i → Bool) × Bool =>
            (((chs p.1).child p.2).vertex ((chs ρ).testFace j).val).carrier) Et)
              ((chs ρ).test true j))) := by
    intro ρ pf pt Ef Et
    subst Ef Et
    exact (chs ρ).opposite
  exact ⟨{
    C := fun θ => (chs (branchRestrict (Order.le_succ i) θ)).child (θ ⟨i, hi⟩)
    R := R'
    PC := fun θ => (chs _).P _
    PR := PR'
    C_uniform := fun θ => (chs _).uniform _
    R_uniform := hR'
    incC := fun hk θ => (T.incC (Order.lt_succ_iff.mp hk) hi (branchRestrict (Order.le_succ i)
      θ)).compArrow
      ((chs _).inc _)
    incR := fun hk => (T.incR (Order.lt_succ_iff.mp hk) hi).compArrow r
    incC_pointed := fun hk θ => (T.incC_pointed _ hi _).compArrow' ((chs _).inc_pointed _)
    incR_pointed := fun hk => (T.incR_pointed _ hi).compArrow' hr
    incC_comp := fun hkj hj θ t x => by
      simp only [GeometricArrow.compArrow_onVertex]
      exact congrArg _ (T.incC_comp hkj (Order.lt_succ_iff.mp hj) hi
        (branchRestrict (Order.le_succ i) θ) t x)
    incR_comp := fun hkj hj t x => by
      simp only [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_apply]
      exact congrArg _ (T.incR_comp hkj (Order.lt_succ_iff.mp hj) hi t x)
    copyF := fun θ a => ((chs _).inc _).onVertex Finset.univ (T.copyF i hi _ a)
    copyF_inc := fun hk θ a => by
      simp only [GeometricArrow.compArrow_onVertex]
      exact congrArg _ (T.copyF_inc _ hi (branchRestrict (Order.le_succ i) θ) a)
    b := fun θ => bG _ _
    b_pointed := fun θ => hbP _ _
    b_comm := fun hk θ s hs x => by
      simp only [GeometricArrow.compArrow_onVertex]
      exact (hbE _ _ s hs _).trans
        (congrArg _ (T.b_comm _ hi (branchRestrict (Order.le_succ i) θ) s hs x))
    R_step := fun k h => by
      obtain rfl := Order.succ_injective h
      have : (T.incR (le_refl k) hi).compArrow r = r :=
        GeometricArrow.ext_onVertex' fun t x => by
          rw [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_apply,
            T.incR_refl hi t x]
      simpa only [this] using hrs
    testFace := fun k h η j => (chs (nodeCast (Order.succ_injective h) η)).testFace j
    test := fun k h η c j => cast (congrArg (fun p : (Set.Iio i → Bool) × Bool =>
        (((chs p.1).child p.2).vertex ((chs (nodeCast (Order.succ_injective h) η)).testFace
          j).val).carrier)
        (E h η c).symm) ((chs (nodeCast (Order.succ_injective h) η)).test c j)
    test_same := fun k h η j => by
      refine (trb _ _ (E h η false).symm _ _ _).trans ?_
      refine Eq.trans ?_ (trb _ _ (E h η true).symm _ _ _).symm
      exact hbT _ j
    splits := fun k h η => trs _ _ _ (E h η false).symm (E h η true).symm }⟩

end
end AEC
