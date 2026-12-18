/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolationTransfer
public import LeanPool.AbstractElementaryCategoricity.Section7.DescentIsolation
public import LeanPool.AbstractElementaryCategoricity.Section7.IsolationBound
public import LeanPool.AbstractElementaryCategoricity.Section7.Primness
public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section7.PrescribedMatch
public import LeanPool.AbstractElementaryCategoricity.Section7.ContinuityCondition
public import LeanPool.AbstractElementaryCategoricity.Section7.ProductIndependent
public import LeanPool.AbstractElementaryCategoricity.Section7.WitnessingChain
public import LeanPool.AbstractElementaryCategoricity.Section7.ListChain
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedListChain
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma711Induction
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma711Successor
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma712Existence
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma712Recursion
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma712Products
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma712Uniqueness
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma712Common
public import LeanPool.AbstractElementaryCategoricity.Section7.ProductFreeLevel
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralLevel
public import LeanPool.AbstractElementaryCategoricity.Section7.Theorem79
public import LeanPool.AbstractElementaryCategoricity.Section7.Theorem79Existence
public import LeanPool.AbstractElementaryCategoricity.Section7.RetractionPair
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedDescent
public import LeanPool.AbstractElementaryCategoricity.Section6.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.Theorem713
public import LeanPool.AbstractElementaryCategoricity.Section7.Prop78General
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma72Mixed
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedLocalCharacter

/-! # Coherent constructions of levels and retractions -/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

/-- **Lemma 7.2.** A projection of a relatively isolated type is relatively isolated, and if
`q = tp(u,c/A)` is isolated relative to `u` and `q_B` is an extension of `q` over `B` with free
`u`-marginal, then the joint is the free lift of `q`. Competitors over `B` that match the
pushed isolating fragment have the same restriction Galois type as the lift (English uniqueness
through restrictions / Prop 7.3 “extension of `q`”).

Path A packaging: `SingleModelData`, recursion-closed levels, same-level hosts `ν = μ`.
Full `IsRelativelyIsolated qB` over `B` needs a tied-free `u`-marginal; see `lemma_7_2_tied`. -/
theorem lemma_7_2 {K : AbstractElementaryClass.{u}} (P : SingleModelData K)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A : P.scheme.Object μ (Tail.mem hT hμ))
        (q : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) A)
        {uIdx c0Idx c1Idx : Type u}
        (e : q.idx ≃ uIdx ⊕ (c0Idx ⊕ c1Idx)),
        q.ν = μ → #q.idx ≤ σ → #q.idx < μ →
        IsRelativelyIsolated q e →
        IsRelativelyIsolated (q.projectUC0 e)
            (projectDecomp (uIdx := uIdx) (c0Idx := c0Idx)) ∧
          ∀ (B : P.scheme.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape
              (P.scheme.asSystem (Tail.mem hT hμ) A)
              (P.scheme.asSystem (Tail.mem hT hμ) B))
            (hf : P.scheme.permitted (X := A) (Y := B) f)
            (qB : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
            (eB : q.idx ≃ qB.idx),
            qB.ν = μ →
            SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
            IsFreeLift (q.marginal e) (qB.marginal (eB.symm.trans e)) f hf
              (Equiv.refl uIdx) →
            IsFreeLift q qB f hf eB ∧
              ∃ (ι : Type u)
                (Ziso : ι → Occurrence K oneVertexShape
                  (P.scheme.asSystem (Tail.mem hT hμ) A)),
                IsIsolatingFragment q e Ziso ∧
                  IsRestrictIsolatingFragment f hf qB (eB.symm.trans e)
                    (pushParams f Ziso) :=
  infra_72_lemma P σ hσ

/-- **Lemma 7.2 (English-complete form).** Clause 1 as in `lemma_7_2`. Clause 2 with the
English free-extension hypothesis: if the `u`-marginal of `q_B` is tied free (the actual
answer on every sequence-move is the free evaluation), then `q_B` itself is tied free and is
relatively isolated over `B` (`infra_72_over_B_isolation`, by the pushed fragment). The
untied `IsFreeLift` marginal hypothesis of `lemma_7_2` is too weak for clause 2: it follows
from `hExt` alone. -/
theorem lemma_7_2_tied {K : AbstractElementaryClass.{u}} (P : SingleModelData K)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A : P.scheme.Object μ (Tail.mem hT hμ))
        (q : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) A)
        {uIdx c0Idx c1Idx : Type u}
        (e : q.idx ≃ uIdx ⊕ (c0Idx ⊕ c1Idx)),
        q.ν = μ → #q.idx ≤ σ → #q.idx < μ →
        IsRelativelyIsolated q e →
        IsRelativelyIsolated (q.projectUC0 e)
            (projectDecomp (uIdx := uIdx) (c0Idx := c0Idx)) ∧
          ∀ (B : P.scheme.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape
              (P.scheme.asSystem (Tail.mem hT hμ) A)
              (P.scheme.asSystem (Tail.mem hT hμ) B))
            (hf : P.scheme.permitted (X := A) (Y := B) f)
            (qB : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
            (eB : q.idx ≃ qB.idx),
            qB.ν = μ →
            SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
            IsTiedFree f (q.marginal e) (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
            IsTiedFree f q qB eB ∧ IsRelativelyIsolated qB (eB.symm.trans e) :=
  infra_72_lemma_tied P σ hσ

/-- **Lemma 7.2, last sentence (mixed levels).** English: "The second assertion also holds when
`A` is at a smaller eligible level than `B`, provided `(u, c)` and the required uniform bounds are
below the level of `A`." `A` at level `ν ≤ μ`, `B` at level `μ`, the bounds (recursion closure at
`ν`, `σ⁺ ≤ ν`, `|q| ≤ σ < ν`) at the level of `A`. Conclusion: `qB` is the (mixed tied) free
extension of `q`, isolated relative to `u` by the pushed isolating fragment of `q`. -/
theorem lemma_7_2_mixed {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ)
    {ν μ : Cardinal.{u}} (hν : ν ∈ P.eligible) (hμ : μ ∈ P.eligible) (hνμ : ν ≤ μ)
    (hrec : ν ∈ recursionClosedLevels P σ) (hσSucc : Order.succ σ ≤ ν)
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB : TupleOver K oneVertexShape P.scheme hμ B)
    (eB : q.idx ≃ qB.idx)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hqν : q.ν = ν) (hBν : qB.ν = μ)
    (hidx : #q.idx ≤ σ) (hidxν : #q.idx < ν)
    {wι : Type u} (W : wι → Occurrence K oneVertexShape (P.scheme.asSystem hν A))
    (hW : IsIsolatingFragment q e W)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
    (hMargTied : IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
      (Equiv.refl uIdx)) :
    IsTiedFreeMixed f q qB eB ∧
      IsIsolatingFragment qB (eB.symm.trans e) (pushParams f W) :=
  infra_72_mixed_level P σ hσ hν hμ hνμ hrec hσSucc f hf q qB eB e hqν hBν hidx hidxν W hW hExt
    hMargTied

/-- **Proposition 7.3.** At recursion-closed levels there is a scheme-only bound `h` such that
either `q` is isolated relative to `u` by a fragment of size at most `h(σ)`, or there is a
same-level extension of `q` whose `u`-marginal is an untied free lift and whose joint fails
tied freeness (`¬ IsTiedFree`).

Path A packaging: `SingleModelData`, recursion-closed levels, same-level hosts `ν = μ`.
Every extension is already an untied `IsFreeLift` (`infra_73_ext_isFreeLift`), so English
“≠ free lift” is the tied clause (`infra_73_alt2`). `isolation ⇒ IsTiedFree` is proved for a
tied-free `u`-marginal (`infra_73_tied_of_isolated`); uniform shrink to size `h(σ)`
(`infra_73_uniform_of_isolated`) still needs the alt-2 extension to have tied-free marginal
(`infra_73_alt2_tied_marginal`). That extension is built from the English block restriction
in `AltTwoTied.lean` (`infra_73_alt2_tied`), and the uniform form
`proposition_7_3_uniform_of_block` is proved there from `Infra73BlockRestriction`
(open board tip `infra_73_block_restriction`). -/
theorem proposition_7_3 {K : AbstractElementaryClass.{u}} (P : SingleModelData K)
    (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A : P.scheme.Object μ (Tail.mem hT hμ))
        (q : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx ≤ σ → #q.idx < μ →
        (∃ (ι : Type u)
          (Z : ι → Occurrence K oneVertexShape
            (P.scheme.asSystem (Tail.mem hT hμ) A)),
          #ι ≤ h σ ∧ IsIsolatingFragment q e Z) ∨
        (∃ (B : P.scheme.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape
            (P.scheme.asSystem _ A) (P.scheme.asSystem _ B))
          (hf : P.scheme.permitted (X := A) (Y := B) f)
          (qB : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
          (eB : q.idx ≃ qB.idx),
          SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          IsFreeLift (q.marginal e) (qB.marginal (eB.symm.trans e)) f hf
            (Equiv.refl uIdx) ∧
          ¬ IsTiedFree f q qB eB) :=
  infra_73_lemma P σ hσ

/-- **Proposition 7.5.** English: "Let Y be all-dominated over X + b at a sufficiently closed
eligible level µ. 1. If an extension N of X contains a tuple b' of the same type over X, there is
an arrow Y → N over X sending b to b'. The target may be at a larger eligible level. [...]
2. Two all-dominated objects over the same data X + b are isomorphic over those data. [...]
3. In an actual coupling, if a bounded tuple x has product with b over X, then tp(x/Y) is free
from X."

Clause 1 is stated for targets at any eligible level `ν ≥ µ` (`infra_79_primeness_mixed_bounded`;
same level `ν = µ` included); clause 3 is `proposition_7_5_product_free`'s content (tied products
and freeness, actual coupling `x.ν = µ`, closure at `infra75Wide P σ`). The last two conjuncts
are the "prescribed bounded tuple match" riders of clauses 1 and 2 (`AllDominated.append`). The
`SingleModelData` packaging is `fid_67_general_package`. -/
theorem proposition_7_5 {K : AbstractElementaryClass.{u}} (P : SingleModelData K)
    (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (X Y : P.scheme.Object μ (Tail.mem hT hμ))
        (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
        (hincl : P.scheme.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
        (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
        #bIdx ≤ σ → #bIdx < μ → AllDominated incl hincl bIdx b →
        (∀ ν (hν : ν ∈ P.eligible) (N : P.scheme.Object ν hν)
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem hν N))
          (hf : P.scheme.permitted (X := X) (Y := N) f)
          (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν N)),
          μ ≤ ν →
          SameGaloisType (asTuple incl hincl b) (⟨ν, hν, N, f, hf, bIdx, b'⟩ :
              TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) X)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ g : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem hν N),
            P.scheme.permitted (X := Y) (Y := N) g ∧
            SystemArrow.comp incl g = f ∧
            ∀ i, g.onVertex (b i).1 (b i).2 = (b' i).2) ∧
        (∀ (Y₂ : P.scheme.Object μ (Tail.mem hT hμ))
          (incl₂ : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y₂))
          (hincl₂ : P.scheme.permitted (X := X) (Y := Y₂) incl₂)
          (b₂ : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y₂)),
          AllDominated incl₂ hincl₂ bIdx b₂ →
          SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ φ : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ Y₂),
            P.scheme.IsStructIso (X := Y) (Y := Y₂) φ ∧
            SystemArrow.comp incl φ = incl₂ ∧
            ∀ i, φ.onVertex (b i).1 (b i).2 = (b₂ i).2) ∧
        (∀ x : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) Y, x.ν = μ → #x.idx ≤ σ →
          IsProductTied (x.restrict incl hincl) (infra75MarkOver incl hincl x b)
            (infra75JointOver incl hincl x b) (Equiv.refl _) →
          IsTiedFree incl (x.restrict incl hincl) x (Equiv.refl _)) ∧
        -- clause 1, "A prescribed bounded tuple match can be retained whenever its joint type
        -- with b over X already agrees."
        (∀ {xIdx : Type u} (x : xIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          #xIdx < μ →
          ∀ ν (hν : ν ∈ P.eligible) (N : P.scheme.Object ν hν)
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem hν N))
            (hf : P.scheme.permitted (X := X) (Y := N) f)
            (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν N))
            (x' : xIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν N)),
            μ ≤ ν →
            SameGaloisType (asTuple incl hincl (seqJoint b x))
              (⟨ν, hν, N, f, hf, bIdx ⊕ xIdx, seqJoint b' x'⟩ :
                TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) X)
              (Equiv.refl _) (Equiv.refl _) →
            ∃ g : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem hν N),
              P.scheme.permitted (X := Y) (Y := N) g ∧
              SystemArrow.comp incl g = f ∧
              (∀ i, g.onVertex (b i).1 (b i).2 = (b' i).2) ∧
              ∀ j, g.onVertex (x j).1 (x j).2 = (x' j).2) ∧
        -- clause 2, "The isomorphism may retain a prescribed bounded tuple match of the kind
        -- just described."
        (∀ {xIdx : Type u} (x : xIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          #xIdx < μ →
          ∀ (Y₂ : P.scheme.Object μ (Tail.mem hT hμ))
            (incl₂ : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y₂))
            (hincl₂ : P.scheme.permitted (X := X) (Y := Y₂) incl₂)
            (b₂ : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y₂))
            (x₂ : xIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y₂)),
            AllDominated incl₂ hincl₂ bIdx b₂ →
            SameGaloisType (asTuple incl hincl (seqJoint b x)) (asTuple incl₂ hincl₂ (seqJoint b₂
              x₂))
              (Equiv.refl _) (Equiv.refl _) →
            ∃ φ : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ Y₂),
              P.scheme.IsStructIso (X := Y) (Y := Y₂) φ ∧
              SystemArrow.comp incl φ = incl₂ ∧
              (∀ i, φ.onVertex (b i).1 (b i).2 = (b₂ i).2) ∧
              ∀ j, φ.onVertex (x j).1 (x j).2 = (x₂ j).2) := by
  let w : Cardinal.{u} := infra75Wide P σ
  have hσw : σ ≤ w := le_self_add
  have hw : ℵ₀ ≤ w := hσ.trans hσw
  refine ⟨infra75TailSet P w, infra_75_tail P w hw, ?_⟩
  intro μ hμ X Y incl hincl bIdx b hbσ hbμ hAll
  have hμel : μ ∈ P.eligible := hμ.1.1
  have hμ0 : ℵ₀ ≤ μ := P.aleph0_le hμel
  have hbx : ∀ {xIdx : Type u}, #xIdx < μ → #(bIdx ⊕ xIdx) < μ := fun hx => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0 hbμ hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · intro xIdx x hx ν hν N f hf b' x' _hμν hGal
    have hθ : ℵ₀ ≤ max (#(bIdx ⊕ xIdx)) ℵ₀ := le_max_right _ _
    have hθμ : max (#(bIdx ⊕ xIdx)) ℵ₀ < μ := max_lt (hbx hx) (P.aleph0_lt hμel)
    obtain ⟨g, hg, hc, hv⟩ := infra_79_primeness_mixed_bounded P hμel X
      (asTuple incl hincl (seqJoint b x)) (max (#(bIdx ⊕ xIdx)) ℵ₀) hθ hθμ (le_max_left _ _)
      Y incl hincl (seqJoint b x) (hAll.append hμ0 x hx) (SameGaloisType.refl _) ν hν N f hf
      (seqJoint b' x') hGal
    exact ⟨g, hg, hc, fun i => hv (Sum.inl i), fun j => hv (Sum.inr j)⟩
  · intro xIdx x hx Y₂ incl₂ hincl₂ b₂ x₂ hAll₂ hGal
    obtain ⟨φ, hφ, hc, hv⟩ := infra_75_iso hμel X Y Y₂ incl hincl incl₂ hincl₂ (seqJoint b x)
      (seqJoint b₂ x₂) (hbx hx) (hAll.append hμ0 x hx) (hAll₂.append hμ0 x₂ hx) hGal
    exact ⟨φ, hφ, hc, fun i => hv (Sum.inl i), fun j => hv (Sum.inr j)⟩
  · intro ν hν N f hf b' _hμν hGal
    have hθ : ℵ₀ ≤ max (#bIdx) ℵ₀ := le_max_right _ _
    have hθμ : max (#bIdx) ℵ₀ < μ := max_lt hbμ (P.aleph0_lt hμel)
    exact infra_79_primeness_mixed_bounded P hμel X (asTuple incl hincl b) (max (#bIdx) ℵ₀) hθ
      hθμ (le_max_left _ _) Y incl hincl b hAll
      (SameGaloisType.refl _) ν hν N f hf b' hGal
  · intro Y₂ incl₂ hincl₂ b₂ hAll₂ hGal
    exact infra_75_iso hμel X Y Y₂ incl hincl incl₂ hincl₂ b b₂ hbμ hAll hAll₂ hGal
  · intro x hxν hxσ hprod
    exact infra_75_product_free_level P σ hσ hμel (infra_76_rec_mono hσw hμ.1)
      ((Order.succ_le_succ hσw).trans hμ.2) hμ.1 hμ.2 X Y incl hincl bIdx b hbσ hAll x hxν hxσ hprod

/-- **Lemma 7.6.** If the free lift of `q_A` is isolated relative to `u` by the push of a
list from `A`, then `q_A` is isolated relative to `u` by that list.

Path A packaging: `SingleModelData`, recursion-closed levels, same-level hosts `ν = μ`.
The proved fragment on `B` here is `pushParams f Z` for a list `Z` in `A`; the marginal
identification is the amalgam of the shared `u`-marginal. The English form for an arbitrary
isolating fragment `W ⊆ B` along a tied-free lift is `lemma_7_6_tied`
(`AEC/Section7/TiedDescent.lean`). -/
theorem lemma_7_6 {K : AbstractElementaryClass.{u}} (P : SingleModelData K)
    (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A B : P.scheme.Object μ (Tail.mem hT hμ))
        (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ A) (P.scheme.asSystem _ B))
        (hf : P.scheme.permitted (X := A) (Y := B) f)
        (qA : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) A)
        (qB : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
        (e : qA.idx ≃ qB.idx) {uIdx cIdx : Type u}
        (eA : qA.idx ≃ uIdx ⊕ cIdx),
        qA.ν = μ → qB.ν = μ →
        #qA.idx ≤ σ → #qA.idx < μ →
        IsFreeLift qA qB f hf e →
        IsFreeLift (qA.marginal eA) (qB.marginal (e.symm.trans eA)) f hf
          (Equiv.refl uIdx) →
        (∃ (wIdx : Type u)
          (Z0 : wIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ A)),
          IsIsolatingFragment qB (e.symm.trans eA) (pushParams f Z0)) →
        IsRelativelyIsolated qA eA :=
  infra_76_lemma P σ hσ

/-- **Proposition 7.8.** Let `λ` be a sufficiently closed eligible level, `X` an object there and
`p = tp(b/X)` a finite-tuple type. For every infinite `θ < λ` there is a same-level extension
`X ≤ U` containing a realization of `p` such that `tp(b, c/X)` is isolated relative to `b` for
every `c ∈ U` with `|c| ≤ θ`. The closure requirements are uniform (do not depend on `θ`).

**Statement (restated, grokbot_01 Phase 1.1):** over the single-model scheme `P.scheme` of
`SingleModelData` (the package on which Sections 6-7 are developed: `theorem_6_10`,
`proposition_6_13`, `proposition_7_3_uniform`, `lemma_7_6_tied`), instead of a bare
`WorkingScheme` with no working-package hypotheses. The tail `T` is chosen before `θ` (uniform
closure). Cycle 95: the general bounded-mark form ("More generally the assertion holds for a
bounded mark b satisfying Definition 7.7, with |b| ≤ θ") is the second conjunct, proved by
`infra_78_general`; Definition 7.7 (`SatisfiesContinuityTied`) is the English hypothesis.

**Proved (cycle 67).** The tail is `infra78ClosedTail P`; the conclusion is
`infra_78_marginal_general_level` (`AEC/Section7/GeneralLevel.lean`): a level-`λ` copy of `p`
(`infra_612_exists_level_copy`), the `ρ⁺` matrix argument for it (`infra_78_matrix_assembly_level`),
and cross-level Galois transitivity (`infra_612_galois_trans_cross_level_right_base`).
Finite-mark continuity (Def 7.7) is `infra_78_finite_continuity`. -/
theorem proposition_7_8 {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : P.scheme.Object μ (Tail.mem hT hμ))
        (p : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) X) (θ : Cardinal.{u}),
        (Finite p.idx → aleph0 ≤ θ → θ < μ →
          ∃ (U : P.scheme.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ U))
            (hf : P.scheme.permitted (X := X) (Y := U) f)
            (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ U)) (e : p.idx ≃ p.idx),
            SameGaloisType p (asTuple f hf b) e (Equiv.refl p.idx) ∧
            ∀ {cIdx : Type u} (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ U)),
              #cIdx ≤ θ →
              IsRelativelyIsolated (uIdx := p.idx) (cIdx := cIdx)
                (asTuple f hf (seqJoint b c)) (Equiv.refl (p.idx ⊕ cIdx))) ∧
        -- "More generally the assertion holds for a bounded mark b satisfying Definition 7.7,
        -- with |b| ≤ θ."
        (#p.idx ≤ θ → SatisfiesContinuityTied p → aleph0 ≤ θ → θ < μ →
          ∃ (U : P.scheme.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ U))
            (hf : P.scheme.permitted (X := X) (Y := U) f)
            (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ U)),
            SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) ∧
            ∀ {cIdx : Type u} (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ U)),
              #cIdx ≤ θ →
              IsRelativelyIsolated (uIdx := p.idx) (cIdx := cIdx)
                (asTuple f hf (seqJoint b c)) (Equiv.refl (p.idx ⊕ cIdx))) := by
  refine ⟨infra78ClosedTail P, infra_78_closedTail_tail P, fun μ hμ X p θ => ⟨?_, ?_⟩⟩
  · intro hfin hθ hθμ
    obtain ⟨U, f, hf, b, hgal, hiso⟩ := infra_78_marginal_general_level P μ hμ X p θ hfin hθ hθμ
    exact ⟨U, f, hf, b, Equiv.refl _, hgal, hiso⟩
  · intro hidx hp hθ hθμ
    exact infra_78_general P μ hμ X p θ hidx hp hθ hθμ

/-- **Theorem 7.9.** At sufficiently closed eligible levels, every finite-tuple type
`p = tp(b/X)` has an all-dominated realization: there is `Y ≥ X` all-dominated over `X + b`
realizing `p`. An all-dominated realization embeds over `X, b` into any actual ambient
containing a realization of that type, with the mixed-level conventions of Proposition 7.5
(the ambient `N` may sit at a larger eligible level `ν ≥ μ`).

**Statement (restated, grokbot_01 Phase 3.1; cycle 68 audit):** over `SingleModelData`
(the package on which Sections 6-7 are developed) instead of a bare `WorkingScheme`; `p` may be
hosted at any level. Cycle 68 restored the paper's embedding (primeness) clause, which the Phase
3.1 form had omitted. Cycle 95: the "More generally this holds for a bounded marginal satisfying
Definition 7.7" form is the second conjunct (existence `infra_79_existence_general`, primeness
`infra_79_primeness_same_level_bounded` / `infra_79_primeness_mixed_bounded`); Definition 7.7
(`SatisfiesContinuityTied`) is the English hypothesis, and boundedness is `|p| < μ`.
Split (`AEC/Section7/Theorem79.lean`): `infra_79_existence_statement` (open),
`infra_79_primeness_same_level` (proved), `infra_79_primeness_mixed` (proved, cycle 69),
`infra_79_assemble` (proved). The existence clause is split further
(`AEC/Section7/Theorem79Existence.lean`, cycle 70): `infra_79_lift_isolate`,
`infra_79_descent`, `infra_79_identify` and the assembly `infra_79_existence_of_parts` (proved);
`infra_79_tail` (proved, cycle 71); `infra_79_retraction_pair` (proved, cycle 72,
`AEC/Section7/RetractionPair.lean`). Sorry-free since cycle 72. -/
theorem theorem_7_9 {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : P.scheme.Object μ (Tail.mem hT hμ))
        (p : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) X),
        (Finite p.idx →
        (∃ (Y : P.scheme.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
          (hf : P.scheme.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx)) ∧
        ∀ (Y : P.scheme.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
          (hf : P.scheme.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          AllDominated f hf p.idx b →
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) →
          ∀ ν (hν : ν ∈ P.eligible) (N : P.scheme.Object ν hν)
            (g : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem hν N))
            (hg : P.scheme.permitted (X := X) (Y := N) g)
            (b' : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hν N)),
            μ ≤ ν →
            SameGaloisType p (⟨ν, hν, N, g, hg, p.idx, b'⟩ :
              TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) X)
              (Equiv.refl p.idx) (Equiv.refl p.idx) →
            ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem hν N),
              P.scheme.permitted (X := Y) (Y := N) h ∧
              SystemArrow.comp f h = g ∧
              ∀ i, h.onVertex (b i).1 (b i).2 = (b' i).2) ∧
        -- "More generally this holds for a bounded marginal satisfying Definition 7.7."
        (#p.idx < μ → SatisfiesContinuityTied p →
        (∃ (Y : P.scheme.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
          (hf : P.scheme.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx)) ∧
        ∀ (Y : P.scheme.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
          (hf : P.scheme.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          AllDominated f hf p.idx b →
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) →
          ∀ ν (hν : ν ∈ P.eligible) (N : P.scheme.Object ν hν)
            (g : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem hν N))
            (hg : P.scheme.permitted (X := X) (Y := N) g)
            (b' : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hν N)),
            μ ≤ ν →
            SameGaloisType p (⟨ν, hν, N, g, hg, p.idx, b'⟩ :
              TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) X)
              (Equiv.refl p.idx) (Equiv.refl p.idx) →
            ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem hν N),
              P.scheme.permitted (X := Y) (Y := N) h ∧
              SystemArrow.comp f h = g ∧
              ∀ i, h.onVertex (b i).1 (b i).2 = (b' i).2) := by
  classical
  have htail := infra_79_tail P
  have hT : Tail P.eligible (infra78ClosedTail P ∩ infra615Closed P) :=
    ⟨fun μ hμ => hμ.1.1, fun κ => by
      obtain ⟨μ, hκμ, h1, h2⟩ := htail κ
      exact ⟨μ, hκμ, h1, h2⟩⟩
  refine ⟨_, hT, fun μ hμ X p => ⟨fun hfin => ⟨?_, ?_⟩, fun hidx hp => ⟨?_, ?_⟩⟩⟩
  · exact infra_79_existence_at P ⟨htail, infra_79_retraction_pair P⟩ hμ X p hfin
  · intro Y f hf b hAll hpg ν hν N g hg b' hμν hN
    rcases hμν.lt_or_eq with hlt | heq
    · exact infra_79_primeness_mixed P μ (Tail.mem hT hμ) X p hfin Y f hf b hAll hpg ν hν N g hg
        b' hlt hN
    · subst heq
      exact infra_79_primeness_same_level (Tail.mem hT hμ) X p hfin Y f hf b hAll hpg N g hg b' hN
  · exact infra_79_existence_general P hμ X p hidx hp
  · intro Y f hf b hAll hpg ν hν N g hg b' hμν hN
    have hθ : ℵ₀ ≤ max #p.idx ℵ₀ := le_max_right _ _
    have hθμ : max #p.idx ℵ₀ < μ := max_lt hidx (P.aleph0_lt (Tail.mem hT hμ))
    rcases hμν.lt_or_eq with hlt | heq
    · exact infra_79_primeness_mixed_bounded P (Tail.mem hT hμ) X p _ hθ hθμ (le_max_left _ _)
        Y f hf b hAll hpg ν hν N g hg b' hN
    · subst heq
      exact infra_79_primeness_same_level_bounded (Tail.mem hT hμ) X p _ hθ hθμ (le_max_left _ _)
        Y f hf b hAll hpg N g hg b' hN

/-- **Lemma 7.11** (tied, restated cycle 73). Suppose `(M_i)_{i ≤ δ}` is an all-dominated-increment
chain over `A` for finite tuples `(b_i)_{i < δ}` (`TiedListWitnessingChain`, Definition 7.10 with
`tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}` tied). If a finite tuple `x` in an actual coupling (`x.ν = μ`) has
product over `A` (`IsProductTied`, Proposition 6.12's tied product) with every finite selection
of the accumulated `b_i`, then `tp(x/M_δ)` is free from `A`
(`IsTiedFree (A → M_δ) tp(x/A) tp(x/M_δ)`). The former statement used the vacuous untied
`IsFreeFrom` / `IsProduct` over an arbitrary `WorkingScheme`; nothing used it, so it was removed.
Proof: `infra_711_induction` (cycle 75: induction on the stage; first stage and limit stage
proved; cycle 80: tail closed at `infra75Wide P ℵ₀`) reduces it to
`infra711SuccessorStatement`, and `infra_711_successor_of_product` (cycle 80: level 7.5(3)
`infra_75_product_free_level` + tied transitivity) reduces that to the product of `tp(x/Mᵢ)` and
`tp(bᵢ/Mᵢ)` over `Mᵢ` (`infra_711_succ_product`, proved cycle 83 from `infra_711_succ_pair`
(level-joint symmetry and associativity, with `bBar ⊗ bᵢ` read off the chain's freeness) and
`infra_711_succ_base_change` (level-joint 6.12 base change)). -/
theorem lemma_7_11 {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A : P.scheme.Object μ (Tail.mem hT hμ))
        (L : TupleList P.scheme (Tail.mem hT hμ) A) [LinearOrder L.δ] [L.FiniteEach]
          [WellFoundedLT L.δ]
        (C : TiedListWitnessingChain L),
        C.AllDominatedIncrement →
        ∀ (x : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) (C.stage ⊤)),
          Finite x.idx → x.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            IsProductTied (x.restrict (C.into ⊤) (C.into_arrow ⊤)) (C.selectionOver x n ix)
              (C.jointWith x n ix) (Equiv.refl _)) →
          IsTiedFree (C.into ⊤) (x.restrict (C.into ⊤) (C.into_arrow ⊤)) x (Equiv.refl _) := by
  exact infra_711_induction P (infra_711_successor P)

/-- **Lemma 7.12** (tied, restated cycle 76). At sufficiently closed eligible levels:
(1) every actual product-independent list (`ProductIndependentTied`: tied finite products,
Def 7.10) of finite tuples over `A`, well-ordered with `|δ| ≤ μ`, admits an all-dominated-increment
witnessing chain (`TiedListWitnessingChain`, tied `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr`), retaining its whole
joint configuration in an extension `top` of the given ambient (`listToTop`, `mark_spec`);
(2) two lists of finite tuples (`TupleList.FiniteEach`) of total length at most the level, supplied
with witnessing chains, with the same
successive marginal types over `A` have one amalgam identifying the entire lists
(`SameGaloisType` of the whole lists). The paper's extension of (2) to bounded individual
tuples is `lemma_7_12_bounded` (proved, cycle 90). The former statement over the untied
`ListWitnessingChain` / `ProductIndependent` was unused and has been removed. Clause (1) at a
level is `infra712ExistenceAt`, assembled by `infra_712_existence_at_of_parts`
(`AEC/Section7/Lemma712Existence.lean`, cycle 85) from `infra712PrechainStatement` and
`infra712FreeMarksStatement`; both are proved (`infra_712_prechain_of_recursion`,
`infra_712_free_marks`), and `lemma_7_12_existence` (`AEC/Section7/Lemma712Products.lean`,
cycle 87) proves clause (1) at every level in the 7.9 tail that is also a 7.11 level. Cycle 88:
the whole lemma is assembled by `lemma_7_12_of_marks` (`Lemma712Uniqueness.lean`) on the tail
`infra712Levels P` from `infra_712u_marks` (two witnessing chains' marks have the same type).
Cycle 89: that reduces to the common object `infra_712u_common`, proved by the packed recursion
of common objects in `Lemma712Common.lean` (`infra_712u_common_short` for `|δ| ≤ μ`,
`infra_712u_common_long` for longer lists with at most `μ` nonempty entries). Sorry-free. -/
theorem lemma_7_12 {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A : P.scheme.Object μ (Tail.mem hT hμ)),
        (∀ (L : TupleList P.scheme (Tail.mem hT hμ) A) [LinearOrder L.δ] [L.FiniteEach]
          [WellFoundedLT L.δ],
          #L.δ ≤ μ → ProductIndependentTied L →
          ∃ C : TiedListWitnessingChain L, C.AllDominatedIncrement) ∧
        (∀ (L L' : TupleList P.scheme (Tail.mem hT hμ) A) [LinearOrder L.δ] [L.FiniteEach]
          [WellFoundedLT L.δ]
            [LinearOrder L'.δ] [L'.FiniteEach] [WellFoundedLT L'.δ]
            (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          #(Σ i, L.indexAt i) ≤ μ → #(Σ i, L'.indexAt i) ≤ μ →
          Nonempty (TiedListWitnessingChain L) → Nonempty (TiedListWitnessingChain L') →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole
            (Equiv.sigmaCongr e.toEquiv ei) (Equiv.refl _)) :=
  lemma_7_12_of_marks P (infra_712u_marks P)

/-- **Lemma 7.12 (2), bounded tuples (proved, cycle 90).** The English
of 7.12(2): "This assertion also permits bounded, rather than finite, individual tuples in the
witnessing chains. For a list of total length at most the level, the assertion means that one
amalgam identifies the entire lists; for a bounded total list it is an equality of the
bounded-list types already defined."  Here each entry is only *bounded* (`#(indexAt i) < μ`,
no `TupleList.FiniteEach`), the two lists have total length at most the level, carry tied
witnessing chains (`TiedListWitnessingChain`, the tied free-lift clause, which is arity-free), and
have the same successive marginal types over `A`; the conclusion is that one amalgam identifies
the entire lists (`SameGaloisType` of the whole lists).  A bounded total list (`< μ`) is the
special case, the whole-list `SameGaloisType` being the bounded-list type equality. -/
theorem lemma_7_12_bounded {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A : P.scheme.Object μ (Tail.mem hT hμ))
        (L L' : TupleList P.scheme (Tail.mem hT hμ) A) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, #(L.indexAt i) < μ) → (∀ i, #(L'.indexAt i) < μ) →
        #(Σ i, L.indexAt i) ≤ μ → #(Σ i, L'.indexAt i) ≤ μ →
        Nonempty (TiedListWitnessingChain L) → Nonempty (TiedListWitnessingChain L') →
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e.toEquiv ei) (Equiv.refl _) := by
  refine ⟨infra712Levels P, infra_712_levels_tail P, fun μ hμ A L L' _ _ _ _ e ei hb _ hs hs'
    ⟨C⟩ ⟨C'⟩ hm1 => ?_⟩
  have h0 : μ ∈ recursionClosedLevels P ℵ₀ :=
    infra_712_recursionClosed_of_615 hμ.2.1 le_rfl (le_self_add.trans_lt hμ.2.2)
  have hM := infra_712u_marks P _ hμ A L L' e ei hb hs hs' C C' hm1
  have hA' : SameGaloisType L.whole C.marksWhole (Equiv.sigmaCongr e.toEquiv ei)
      (Equiv.sigmaCongr e.toEquiv ei) :=
    infra_612_sameGalois_trans_equiv C.marksWhole_sameGalois.symm (Equiv.sigmaCongr e.toEquiv ei)
  have h1 := infra_712_trans_level P _ h0 _ _ _ rfl rfl rfl hA' hM
  exact infra_712_trans_level P _ h0 _ _ _ rfl rfl rfl h1 C'.marksWhole_sameGalois

/-- **Theorem 7.13 from its level-wise clauses (proved glue, cycle 91).** Tail: the 7.12
levels; (1a) is `infra_713_unique`. -/
theorem infra_713_of_parts {K : AbstractElementaryClass.{u}} (P : SingleModelData K)
    (h1b : infra713LiftStatement P) (h2 : infra713ContinuityStatement P)
    (h3 : infra713RealizeStatement P) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : P.scheme.Object μ (Tail.mem hT hμ))
        (L : TupleList P.scheme (Tail.mem hT hμ) X) [LinearOrder L.δ] [L.FiniteEach]
        [WellFoundedLT L.δ],
        ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        -- (1a) uniqueness from finite product data
        (∀ (L' : TupleList P.scheme (Tail.mem hT hμ) X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _)) ∧
        -- (1b) the tied free lift is product-independent and determined by its finite data
        (∀ (B : P.scheme.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ B))
            (_hf : P.scheme.permitted (X := X) (Y := B) f)
            (q : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
            (eq : L.whole.idx ≃ q.idx),
          IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))
                joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _)) ∧
        -- (2) continuity (Definition 7.7, tied)
        SatisfiesContinuityTied L.whole ∧
        -- (3) all-dominated realization, embedding into an ambient containing the list
        (∃ (Y : P.scheme.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
          (b : L.whole.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          AllDominated f trivial L.whole.idx b ∧
          SameGaloisType L.whole (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) ∧
          ∃ (N : P.scheme.Object μ (Tail.mem hT hμ))
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem _ L.host)
              (P.scheme.asSystem _ N))
            (g : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ N)),
            (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
            ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a)) := by
  refine ⟨infra712Levels P, infra_712_levels_tail P,
    fun μ hμ X L _ _ _ hPI hS => ⟨fun L' _ e ei hPI' hm => ?_, h1b _ hμ X L hPI hS,
      h2 _ hμ X L hPI hS, h3 _ hμ X L hPI hS⟩⟩
  exact infra_713_unique P _ hμ X L L' e ei hS.le hPI hPI' hm

/-- **Theorem 7.13 (restated cycle 90 to the tied notions, per the cycle-76 7.12 precedent).**
At the levels of a tail, let `L = (bᵢ)_{i<δ}` be a *bounded* (`#(Σ i, idx bᵢ) < μ`)
product-independent (`ProductIndependentTied`) well-ordered list of finite tuples
(`TupleList.FiniteEach`) over `X`.
(1a) Its whole type is determined by the product data on finite sublists: any other such list
with the same marginal types has the same whole type.
(1b) Its tied free lift `q` along `X → B` is product-independent (each finite sublist of `q` has
the tied finite product of the lifted marginals) and is the unique whole type over `B` with the
lifted finite data (any `q'` over `B` whose finite subtuples have the types of those of `q` has
the type of `q`).
The base arrow `f : X → B` in (1b) is assumed `permitted` (a class embedding): the English takes
`B ≥ X` in the class (ruling cycle 93; `IsTiedFree` alone does not imply it).
(2) The marked marginal `tp(b/X)` satisfies Definition 7.7 (`SatisfiesContinuityTied`).
(3) There is an all-dominated object `Y` over `X + b` realizing it, and `Y` embeds over these data
into an actual ambient containing the given list. -/
theorem theorem_7_13 {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : P.scheme.Object μ (Tail.mem hT hμ))
        (L : TupleList P.scheme (Tail.mem hT hμ) X) [LinearOrder L.δ] [L.FiniteEach]
        [WellFoundedLT L.δ],
        ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        -- (1a) uniqueness from finite product data
        (∀ (L' : TupleList P.scheme (Tail.mem hT hμ) X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _)) ∧
        -- (1b) the tied free lift is product-independent and determined by its finite data
        (∀ (B : P.scheme.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ B))
            (_hf : P.scheme.permitted (X := X) (Y := B) f)
            (q : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
            (eq : L.whole.idx ≃ q.idx),
          IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))
                joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _)) ∧
        -- (2) continuity (Definition 7.7, tied)
        SatisfiesContinuityTied L.whole ∧
        -- (3) all-dominated realization, embedding into an ambient containing the list
        (∃ (Y : P.scheme.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
          (b : L.whole.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          AllDominated f trivial L.whole.idx b ∧
          SameGaloisType L.whole (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) ∧
          ∃ (N : P.scheme.Object μ (Tail.mem hT hμ))
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem _ L.host)
              (P.scheme.asSystem _ N))
            (g : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ N)),
            (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
            ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a)) :=
  infra_713_of_parts P (infra_713_lift P) (infra_713_continuity P) (infra_713_realize P)

end
end AEC
