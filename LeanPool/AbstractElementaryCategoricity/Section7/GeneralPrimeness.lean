/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.WorkingScheme
public import LeanPool.AbstractElementaryCategoricity.Section5.PackageClauses
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass
public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary
public import LeanPool.AbstractElementaryCategoricity.Section7.Primness
public import LeanPool.AbstractElementaryCategoricity.Section7.PrescribedMatch
public import LeanPool.AbstractElementaryCategoricity.Section7.ProductFreeLevel

/-!
# Proposition 7.5 for a general ordinary working scheme — English proof leaves

English (aec.tex 2900–2904). The top theorem `general_proposition_7_5` is the sorry-free
assembly of these leaves (shared closed tail, then the three clauses). Each leaf is a board tip.

* `general_75_closed_tail` — one sufficiently closed eligible tail inside `T5`.
* `general_75_place` — one saturation / isolation step of the ω-exhaustion (clause 1 proof).
* `general_75_embed` — clause 1 (incl. prescribed bounded match rider) on a given closed tail.
* `general_75_iso` — clause 2 back-and-forth (incl. prescribed match rider) on that tail.
* `general_75_product_free` — clause 3 via Lemma 7.2 / testing on that tail.

Hypothesis `IsOrdinaryScheme W`: structural isomorphism = vertexwise bijectivity (English unmarked
schemes; excludes adversarial strengthenings of `IsStructIso`).

`general_75_place`, `general_75_embed`, and `general_75_iso` are **same-level** (ν = μ): ports of
`infra_75_place` / `infra_75_embed` / `infra_75_iso` on Path-A packaging `W = C.P.scheme`
(`oneVertexShape`), with objects and arrows read on `C.P.scheme`. The prescribed bounded-tuple
riders
use `AllDominated.append` and the basic embed / iso steps on `seqJoint b x`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

private theorem oneVertex_mapOcc_eq_of_onVertex_snd
    {X Y : SystemObject K oneVertexShape}
    (f : SystemArrow K oneVertexShape X Y) (o : Occurrence K oneVertexShape X)
    (o' : Occurrence K oneVertexShape Y)
    (hsnd : f.onVertex o.1 o.2 = o'.2) : f.mapOcc o = o' := by
  cases o with | mk v a =>
  cases o' with | mk w b =>
  cases Subsingleton.elim v w
  exact Sigma.ext rfl (heq_of_eq hsnd)

/-- **Leaf: closed levels for Prop 7.5.** English “sufficiently closed eligible level”: a tail of
`T5` closed enough for the three clauses (wide bound in `σ`, recursion / amalgamation package). -/
theorem general_75_closed_tail (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (_hord : IsOrdinaryScheme W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_σ : Cardinal.{u}) (_hσ : ℵ₀ ≤ σ) :
    ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ T5 :=
  ⟨T5, ⟨hT5.1, hT5.2.1⟩, Set.Subset.rfl⟩

/-- **Leaf: one place/saturation step** (same level ν = μ). -/
theorem general_75_place {W : WorkingScheme K oneVertexShape} (_hW : IsWorkingPackage W)
    (_hord : IsOrdinaryScheme W)
    {μ : Cardinal.{u}} {T5 : Set Cardinal.{u}} (_hT5 : EligibleSubclass W.eligible T5)
    (C : General.LevelClosure W T5) (_hμC : μ ∈ C.tail) (_hμ0 : ℵ₀ < μ)
    (_hPack : W = C.P.scheme) {hμ : μ ∈ C.P.eligible}
    {X Y N : C.P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
      (C.P.scheme.asSystem hμ Y))
    (hincl : C.P.scheme.permitted (X := X) (Y := Y) incl)
    (f : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
      (C.P.scheme.asSystem hμ N))
    (hf : C.P.scheme.permitted (X := X) (Y := N) f)
    {bIdx γ δ : Type u}
    (b : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (b' : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N))
    (c : γ → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (c' : γ → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N))
    (s : δ → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (hγ : #(bIdx ⊕ γ) < μ) (hδ : #δ < μ)
    (hGal : SameGaloisType
      (asTuple incl hincl (seqJoint b c))
      (⟨μ, hμ, N, f, hf, bIdx ⊕ γ, seqJoint b' c'⟩ :
          TupleOver K oneVertexShape C.P.scheme hμ X)
      (Equiv.refl _) (Equiv.refl _))
    (hIso : IsRelativelyIsolated (uIdx := bIdx) (cIdx := δ)
      (asTuple incl hincl (seqJoint b s)) (Equiv.refl (bIdx ⊕ δ))) :
    ∃ s' : δ → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N),
      SameGaloisType
        (asTuple incl hincl (seqJoint b s))
        (⟨μ, hμ, N, f, hf, bIdx ⊕ δ, seqJoint b' s'⟩ :
            TupleOver K oneVertexShape C.P.scheme hμ X)
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hGalB : SameGaloisType (asTuple incl hincl b) (asTuple f hf b')
      (Equiv.refl bIdx) (Equiv.refl bIdx) := by
    rcases hGal with ⟨ρ, hρ, top, fY, fN, hY, hN, hcomm, hval⟩
    exact ⟨ρ, hρ, top, fY, fN, hY, hN, hcomm, fun i => hval (Sum.inl i)⟩
  have hseq_s : seqJoint b (fun k => Y.occ (s k).2) = seqJoint b s := by
    funext i
    cases i with
    | inl _ => rfl
    | inr k =>
      simp only [seqJoint]
      exact (SMObject.occ_val Y (s k)).symm
  have hIsoC : IsRelativelyIsolated (uIdx := bIdx) (cIdx := δ)
      (asTuple incl hincl (seqJoint b (fun k => Y.occ (s k).2)))
      (Equiv.refl (bIdx ⊕ δ)) := by rw [hseq_s]; exact hIso
  have hseq_c : seqJoint b (fun j => Y.occ (c j).2) = seqJoint b c := by
    funext i
    cases i with
    | inl _ => rfl
    | inr j =>
      simp only [seqJoint]
      exact (SMObject.occ_val Y (c j)).symm
  have hseq_c' : seqJoint b' (fun j => N.occ (c' j).2) = seqJoint b' c' := by
    funext i
    cases i with
    | inl _ => rfl
    | inr j =>
      simp only [seqJoint]
      exact (SMObject.occ_val N (c' j)).symm
  have hGal' : SameGaloisType (asTuple incl hincl (seqJoint b c)) (asTuple f hf (seqJoint b' c'))
      (Equiv.refl _) (Equiv.refl _) := by simpa [asTuple] using hGal
  have hGalC : SameGaloisType
      (asTuple incl hincl (seqJoint b (fun j => Y.occ (c j).2)))
      (asTuple f hf (seqJoint b' (fun j => N.occ (c' j).2)))
      (Equiv.refl _) (Equiv.refl _) := by
    rw [hseq_c, hseq_c']
    exact hGal'
  obtain ⟨s'C, hG, _⟩ :=
    infra_75_place hμ incl hincl f hf b b'
      (fun j => (c j).2) (fun j => (c' j).2) (fun k => (s k).2) hγ hδ hGalB hGalC hIsoC
  have hseq_s' : seqJoint b' (fun k => N.occ (s'C k)) =
      seqJoint b' (fun k => ⟨PUnit.unit, s'C k⟩) := by
    funext i
    cases i with
    | inl _ => rfl
    | inr k => rfl
  refine ⟨fun k => ⟨PUnit.unit, s'C k⟩, ?_⟩
  rw [hseq_s, hseq_s'] at hG
  exact hG

/-- **Leaf: clause 1** (same level ν = μ). English: embed `Y → N` over `X` sending `b` to `b'`,
including a prescribed bounded tuple match). ω-exhaustion via `infra_75_embed`. -/
theorem general_75_embed {W : WorkingScheme K oneVertexShape} (_hW : IsWorkingPackage W)
    (_hord : IsOrdinaryScheme W)
    {μ : Cardinal.{u}} {T5 : Set Cardinal.{u}} (_hT5 : EligibleSubclass W.eligible T5)
    (C : General.LevelClosure W T5) (_hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (_hPack : W = C.P.scheme) {hμ : μ ∈ C.P.eligible}
    {X Y : C.P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
      (C.P.scheme.asSystem hμ Y))
    (hincl : C.P.scheme.permitted (X := X) (Y := Y) incl)
    {bIdx : Type u}
    (b : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (hbμ : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b) :
    (∀ (N : C.P.scheme.Object μ hμ)
      (f : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
        (C.P.scheme.asSystem hμ N))
      (hf : C.P.scheme.permitted (X := X) (Y := N) f)
      (b' : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N)),
      SameGaloisType (asTuple incl hincl b) (⟨μ, hμ, N, f, hf, bIdx, b'⟩ :
          TupleOver K oneVertexShape C.P.scheme hμ X)
        (Equiv.refl bIdx) (Equiv.refl bIdx) →
      ∃ g : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ Y)
        (C.P.scheme.asSystem hμ N),
        C.P.scheme.permitted (X := Y) (Y := N) g ∧
        SystemArrow.comp incl g = f ∧
        ∀ i, g.mapOcc (b i) = b' i) ∧
    (∀ {xIdx : Type u} (x : xIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y)),
      #xIdx < μ →
      ∀ (N : C.P.scheme.Object μ hμ)
        (f : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
          (C.P.scheme.asSystem hμ N))
        (hf : C.P.scheme.permitted (X := X) (Y := N) f)
        (b' : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N))
        (x' : xIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N)),
        SameGaloisType (asTuple incl hincl (seqJoint b x))
          (⟨μ, hμ, N, f, hf, bIdx ⊕ xIdx, seqJoint b' x'⟩ :
            TupleOver K oneVertexShape C.P.scheme hμ X)
          (Equiv.refl _) (Equiv.refl _) →
        ∃ g : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ Y)
          (C.P.scheme.asSystem hμ N),
        C.P.scheme.permitted (X := Y) (Y := N) g ∧
        SystemArrow.comp incl g = f ∧
        (∀ i, g.mapOcc (b i) = b' i) ∧
        ∀ j, g.mapOcc (x j) = x' j) := by
  classical
  have haleph : ℵ₀ ≤ μ := le_of_lt hμ0
  have hbx : ∀ {xIdx : Type u}, #xIdx < μ → #(bIdx ⊕ xIdx) < μ := fun hx => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt haleph hbμ hx
  constructor
  · intro N f hf b' hGal
    obtain ⟨g, hg, hcomp, hmap⟩ :=
      infra_75_embed hμ X Y N incl hincl f hf b b' hbμ hGal hAll
    refine ⟨g, hg, hcomp, fun i => oneVertex_mapOcc_eq_of_onVertex_snd g (b i) (b' i) (hmap i)⟩
  · intro xIdx x hx N f hf b' x' hGal
    obtain ⟨g, hg, hcomp, hmap⟩ :=
      infra_75_embed hμ X Y N incl hincl f hf (seqJoint b x) (seqJoint b' x')
        (hbx hx) hGal (hAll.append haleph x hx)
    refine ⟨g, hg, hcomp, ?_, ?_⟩
    · intro i
      simpa [seqJoint] using
        oneVertex_mapOcc_eq_of_onVertex_snd g (b i) (b' i) (hmap (Sum.inl i))
    · intro j
      simpa [seqJoint] using
        oneVertex_mapOcc_eq_of_onVertex_snd g (x j) (x' j) (hmap (Sum.inr j))

/-- **Leaf: clause 2** (same level ν = μ). English: two all-dominated objects over `X + b` are
structurally isomorphic over those data, including a prescribed bounded tuple match. -/
theorem general_75_iso {W : WorkingScheme K oneVertexShape} (_hW : IsWorkingPackage W)
    (_hord : IsOrdinaryScheme W)
    {μ : Cardinal.{u}} {T5 : Set Cardinal.{u}} (_hT5 : EligibleSubclass W.eligible T5)
    (C : General.LevelClosure W T5) (_hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (_hPack : W = C.P.scheme) {hμ : μ ∈ C.P.eligible}
    {X Y : C.P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
      (C.P.scheme.asSystem hμ Y))
    (hincl : C.P.scheme.permitted (X := X) (Y := Y) incl)
    {bIdx : Type u}
    (b : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (hbμ : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b) :
    (∀ (Y₂ : C.P.scheme.Object μ hμ)
      (incl₂ : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
        (C.P.scheme.asSystem hμ Y₂))
      (hincl₂ : C.P.scheme.permitted (X := X) (Y := Y₂) incl₂)
      (b₂ : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y₂)),
      AllDominated incl₂ hincl₂ bIdx b₂ →
      SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
        (Equiv.refl bIdx) (Equiv.refl bIdx) →
      ∃ φ : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ Y)
        (C.P.scheme.asSystem hμ Y₂),
        C.P.scheme.IsStructIso (X := Y) (Y := Y₂) φ ∧
        SystemArrow.comp incl φ = incl₂ ∧
        ∀ i, φ.mapOcc (b i) = b₂ i) ∧
    (∀ {xIdx : Type u} (x : xIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y)),
      #xIdx < μ →
      ∀ (Y₂ : C.P.scheme.Object μ hμ)
        (incl₂ : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
          (C.P.scheme.asSystem hμ Y₂))
        (hincl₂ : C.P.scheme.permitted (X := X) (Y := Y₂) incl₂)
        (b₂ : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y₂))
        (x₂ : xIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y₂)),
        AllDominated incl₂ hincl₂ bIdx b₂ →
        SameGaloisType (asTuple incl hincl (seqJoint b x))
          (asTuple incl₂ hincl₂ (seqJoint b₂ x₂))
          (Equiv.refl _) (Equiv.refl _) →
        ∃ φ : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ Y)
          (C.P.scheme.asSystem hμ Y₂),
        C.P.scheme.IsStructIso (X := Y) (Y := Y₂) φ ∧
        SystemArrow.comp incl φ = incl₂ ∧
        (∀ i, φ.mapOcc (b i) = b₂ i) ∧
        ∀ j, φ.mapOcc (x j) = x₂ j) := by
  classical
  have haleph : ℵ₀ ≤ μ := le_of_lt hμ0
  have hbx : ∀ {xIdx : Type u}, #xIdx < μ → #(bIdx ⊕ xIdx) < μ := fun hx => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt haleph hbμ hx
  constructor
  · intro Y₂ incl₂ hincl₂ b₂ hAll₂ hGal
    obtain ⟨φ, hφ, hc, hv⟩ :=
      infra_75_iso hμ X Y Y₂ incl hincl incl₂ hincl₂ b b₂ hbμ hAll hAll₂ hGal
    refine ⟨φ, hφ, hc, fun i => oneVertex_mapOcc_eq_of_onVertex_snd φ (b i) (b₂ i) (hv i)⟩
  · intro xIdx x hx Y₂ incl₂ hincl₂ b₂ x₂ hAll₂ hGal
    obtain ⟨φ, hφ, hc, hv⟩ :=
      infra_75_iso hμ X Y Y₂ incl hincl incl₂ hincl₂ (seqJoint b x) (seqJoint b₂ x₂)
        (hbx hx) (hAll.append haleph x hx) (hAll₂.append haleph x₂ hx) hGal
    refine ⟨φ, hφ, hc, ?_, ?_⟩
    · intro i
      simpa [seqJoint] using
        oneVertex_mapOcc_eq_of_onVertex_snd φ (b i) (b₂ i) (hv (Sum.inl i))
    · intro j
      simpa [seqJoint] using
        oneVertex_mapOcc_eq_of_onVertex_snd φ (x j) (x₂ j) (hv (Sum.inr j))

/-- **Leaf: clause 3** (same level ν = μ). English: product with `b` over `X` ⇒ `tp(x/Y)` free
from `X`. Path-A packaging `W = C.P.scheme` at a level closed for `infra75Wide P σ`; proved by
`infra_75_product_free_level` (Path-A `IsProductTied` / `IsTiedFree`). -/
theorem general_75_product_free {W : WorkingScheme K oneVertexShape} (_hW : IsWorkingPackage W)
    (_hord : IsOrdinaryScheme W)
    {μ : Cardinal.{u}} {T5 : Set Cardinal.{u}} (_hT5 : EligibleSubclass W.eligible T5)
    (C : General.LevelClosure W T5) (_hμC : μ ∈ C.tail) (_hμ0 : ℵ₀ < μ)
    (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    (_hPack : W = C.P.scheme) {hμ : μ ∈ C.P.eligible}
    (hw : μ ∈ infra75TailSet C.P (infra75Wide C.P σ))
    {X Y : C.P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
      (C.P.scheme.asSystem hμ Y))
    (hincl : C.P.scheme.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
    (b : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (hbσ : #bIdx ≤ σ) (_hbμ : #bIdx < μ) (hAll : AllDominated incl hincl bIdx b) :
    ∀ x : TupleOver K oneVertexShape C.P.scheme hμ Y, x.ν = μ → #x.idx ≤ σ →
      IsProductTied (x.restrict incl hincl) (infra75MarkOver incl hincl x b)
        (infra75JointOver incl hincl x b) (Equiv.refl _) →
      IsTiedFree incl (x.restrict incl hincl) x (Equiv.refl _) := by
  intro x hxν hxσ hprod
  have hσw : σ ≤ infra75Wide C.P σ := le_self_add
  exact infra_75_product_free_level C.P σ hσ hμ (infra_76_rec_mono hσw hw.1)
    ((Order.succ_le_succ hσw).trans hw.2) hw.1 hw.2 X Y incl hincl bIdx b hbσ hAll x hxν hxσ hprod

end AEC
