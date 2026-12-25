/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos
public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section11.GLComplementaryRank
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10LiMatch
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5RestrictSystems

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:645-654
- step: the root isomorphism W_∅ ≃ U_∅ over X_∅ from the second assertion for zero axes.
- excerpt: aec.tex 4500 "For a leaf W, its root marked coordinates and those in U are independent
  over P(X_∅). Both full root complements have size µ, and the prescribed match uses fewer than µ
  coordinates. Extend that match to a bijection of root complements. The already proved second
  assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅ carrying all root marked
  coordinates correctly."
- note: pre-decomposition of `infra_11_10_tb_leaf_iso` (Dec 8). The zero-axis systems are the
  restrictions of X, W, U to the empty set of axes (Lemma 11.5, 4364 "Restriction to any subset of
  axes preserves systems and arrows"); `hamal0` is the second assertion for zero axes (4549-4557).
  Interpretation, not a repair: the restriction is pointed under the standing Section 11 threshold
  `ls K ≤ λ₀` (4316 "All model sizes exceed the threshold of Corollary 10.10"; the hypothesis of
  Lemmas 11.4 and 11.5 and of `claim_11_10`), threaded through `infra_11_10_tb_leaf_iso`,
  `infra_11_10_tree_leaves`, `infra_11_10_tree` from `infra_11_10_remaining`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Root isomorphism of two root-rich leaves over `X_∅`, carrying the root marked coordinates
(aec.tex 4500). -/
theorem infra_11_10_li_root (K : AbstractElementaryClass.{u})
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (X V U : W.Object μ hμ) (gV : GeometricArrow K (Gb.G X) (Gb.G V))
    (gU : GeometricArrow K (Gb.G X) (Gb.G U))
    (hpV : gV.IsPointed (Gb.P X) (Gb.P V)) (hpU : gU.IsPointed (Gb.P X) (Gb.P U))
    (hrV : gV.RootRich μ) (hrU : gU.RootRich μ)
    {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n)) (hlab : ∀ i, lab i ∈ L)
    (mV : ∀ i, ((Gb.G V).vertex (lab i)).carrier) (mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier)
    (hfV : JointlyFreshIndexed gV lab hlab mV) (hfU : JointlyFreshIndexed gU lab hlab mU) :
    ∃ e0 : ((Gb.G V).vertex ∅).carrier ≃[K.τ] ((Gb.G U).vertex ∅).carrier,
      (∀ a, e0 ((Gb.P V).copy ∅ a) = (Gb.P U).copy ∅ a) ∧
      (∀ x, e0 (gV.onVertex ∅ x) = gU.onVertex ∅ x) ∧
      ∀ i (h : lab i = ∅), e0 (castCarrier h (mV i)) = castCarrier h (mU i) := by
  classical
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- the restriction to no axes (Lemma 11.5, aec.tex 4364, 4371)
  let ι0 : Fin 0 ↪o Fin n := OrderEmbedding.ofIsEmpty
  have hfam : restrictFamily ι0 L = ({∅} : Set (Finset (Fin 0))) := by
    ext s
    obtain rfl : s = ∅ := Finset.eq_empty_of_isEmpty s
    simp only [restrictFamily, Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
    exact hL.empty_mem
  have hA : Admissible 0 (restrictFamily ι0 L) := hfam ▸ Admissible.nil
  rw [← hfam] at hamal0
  have hcard : ∀ (Y : W.Object μ hμ) t, D.lam0 ≤ Model.card ((Gb.G Y).vertex t) := by
    intro Y t
    rw [← D.card_eq]
    exact Cardinal.mk_le_of_injective ((Gb.P Y).copy t).injective
  let R : W.Object μ hμ → GeometricSystem K 0 (restrictFamily ι0 L) := fun Y =>
    (Gb.G Y).restrictAxes ι0 hA
  let PR : ∀ Y, (R Y).IsPointed D := fun Y => (Gb.P Y).restrictAxes hD hls0 (hcard Y) ι0 hA
  have hUR : ∀ Y, (R Y).UniformAt μ := fun Y =>
    ⟨(Gb.uniform μ hμ Y).1, fun s hs => (Gb.uniform μ hμ Y).2 _ _⟩
  let rg : ∀ {Y Z : W.Object μ hμ}, GeometricArrow K (Gb.G Y) (Gb.G Z) →
      GeometricArrow K (R Y) (R Z) := fun g =>
    { onVertex := fun s => g.onVertex _
      onVertex_strong := fun s => g.onVertex_strong _
      comm := fun h => g.comm _
      extends_piece := fun s hs => g.extends_piece _ hs
      indep_image := fun t S => g.indep_image _ S }
  -- the root complements
  let CV : ∀ s, s ∈ restrictFamily ι0 L → Set ((R V).vertex s).carrier := fun s hs =>
    (R V).piece s hs \ (rg gV).onVertex s '' (R X).piece s hs
  let CU : ∀ s, s ∈ restrictFamily ι0 L → Set ((R U).vertex s).carrier := fun s hs =>
    (R U).piece s hs \ (rg gU).onVertex s '' (R X).piece s hs
  have hext : ∀ {Y : W.Object μ hμ} (g : GeometricArrow K (Gb.G X) (Gb.G Y)),
      IsPieceExtension (rg g) (fun s hs =>
        (R Y).piece s hs \ (rg g).onVertex s '' (R X).piece s hs) := by
    intro Y g s hs
    refine ⟨Set.disjoint_sdiff_right, ?_⟩
    exact Set.union_sdiff_cancel ((rg g).extends_piece s hs)
  -- "Extend that match to a bijection of root complements."
  have mem_cast : ∀ {Y : W.Object μ hμ} (Q : ∀ t, t ∈ L → Set ((Gb.G Y).vertex t).carrier)
      {s t : Finset (Fin n)} (h : s = t) (hs : s ∈ L) (ht : t ∈ L)
        (x : ((Gb.G Y).vertex s).carrier),
      x ∈ Q s hs → castCarrier h x ∈ Q t ht := by
    intro Y Q s t h; subst h; intro hs ht x hx; exact hx
  have sig_cast : ∀ {Y : W.Object μ hμ} {s t : Finset (Fin n)} (h : s = t)
      (x : ((Gb.G Y).vertex s).carrier),
      (⟨t, castCarrier h x⟩ : Σ r, ((Gb.G Y).vertex r).carrier) = ⟨s, x⟩ := by
    intro Y s t h; subst h; intro x; rfl
  have memC : ∀ {Y : W.Object μ hμ} (g : GeometricArrow K (Gb.G X) (Gb.G Y))
      (m : ∀ i, ((Gb.G Y).vertex (lab i)).carrier), JointlyFreshIndexed g lab hlab m →
      ∀ i, m i ∈ (Gb.G Y).piece (lab i) (hlab i) \ g.onVertex (lab i) '' (Gb.G X).piece (lab i)
        (hlab i) := by
    intro Y g m hm i
    obtain ⟨⟨extra, hdis, hun, hin⟩, -⟩ := hm
    refine ⟨?_, fun hx => Set.disjoint_left.mp (hdis _ _) hx (hin i)⟩
    rw [← hun]; exact Or.inr (hin i)
  have hcardC : ∀ {Y : W.Object μ hμ} (g : GeometricArrow K (Gb.G X) (Gb.G Y)), g.RootRich μ →
      ∀ s (hs : s ∈ restrictFamily ι0 L),
        #((R Y).piece s hs \ (rg g).onVertex s '' (R X).piece s hs : Set _) = μ := by
    intro Y g hr s hs
    obtain rfl : s = ∅ := Finset.eq_empty_of_isEmpty s
    exact hr
  have hm : ∀ s (hs : s ∈ restrictFamily ι0 L), ∃ e : CV s hs ≃ CU s hs,
      ∀ j : {j // lab j = s.map ι0.toEmbedding},
        (e ⟨castCarrier (Y := Gb.G V) j.property (mV j.val), mem_cast (Y := V)
          (fun t ht => (Gb.G V).piece t ht \ gV.onVertex t '' (Gb.G X).piece t ht) j.property _ hs _
          (memC gV mV hfV j.val)⟩ : ((R U).vertex s).carrier) = castCarrier (Y :=
            Gb.G U) j.property (mU j.val) := by
    intro s hs
    refine infra_11_10_li_match hinf _ _ (hcardC gV hrV s hs) (hcardC gU hrU s hs)
      ((mk_subtype_le _).trans_lt hι) (fun j => castCarrier (Y := Gb.G V) j.property (mV j.val))
      (fun j => castCarrier (Y := Gb.G U) j.property (mU j.val)) _ (fun j => mem_cast (Y := U)
          (fun t ht => (Gb.G U).piece t ht \ gU.onVertex t '' (Gb.G X).piece t ht) j.property _ hs _
          (memC gU mU hfU j.val)) ?_ ?_
    · intro j k hjk
      apply Subtype.ext
      apply hfV.2
      have := congrArg (fun z => (⟨_, z⟩ : Σ r, ((Gb.G V).vertex r).carrier)) hjk
      simpa only [sig_cast] using this
    · intro j k hjk
      apply Subtype.ext
      apply hfU.2
      have := congrArg (fun z => (⟨_, z⟩ : Σ r, ((Gb.G U).vertex r).carrier)) hjk
      simpa only [sig_cast] using this
  choose e he using hm
  -- "The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅
  -- carrying all root marked coordinates correctly."
  obtain ⟨g, hgp, hbij, hover, hmatch⟩ := hamal0 (R X) (R V) (R U) (PR X) (PR V) (PR U) (hUR X)
    (hUR V) (hUR U) (rg gV) (rg gU) (fun t => hpV _) (fun t => hpU _) CV CU (hext gV) (hext gU) e
  let e0 : ((Gb.G V).vertex ∅).carrier ≃[K.τ] ((Gb.G U).vertex ∅).carrier :=
    { Equiv.ofBijective (g.onVertex ∅) (hbij ∅) with
      map_fun' := fun f x => (g.onVertex ∅).map_fun f x
      map_rel' := fun r x => (g.onVertex ∅).map_rel r x }
  refine ⟨e0, fun a => DFunLike.congr_fun (hgp ∅) a, fun x => hover ∅ x, fun i h => ?_⟩
  have hs : (∅ : Finset (Fin 0)) ∈ restrictFamily ι0 L := hL.empty_mem
  exact (hmatch ∅ hs ⟨castCarrier (Y := Gb.G V) h (mV i), _⟩).trans (he ∅ hs ⟨i, h⟩)

end
end AEC
