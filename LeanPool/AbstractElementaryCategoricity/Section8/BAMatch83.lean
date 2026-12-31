/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralXY
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82PointedGeneralSupport

/-!
# Lemma 8.3, any scheme: matching a bounded list with an actual sample tuple (shared data)

aec.tex 3377-3381: "Take an actual sample homogeneous at these arities, with a horizontal index set
containing an order copy of H. The specified positions match those representing an actual tuple
u_* ∈ Y and its images under the corresponding actual retractions. Choose the sample with order
saturation above λ. Extend the partial matches to embeddings of the entire orders J_H, W_H into the
respective sample orders. ... The initial partial maps are order embeddings by the recorded
comparisons."
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the data shared by the pieces
`infra_83_bm_*_general` of `infra_83_ba_match_general`:
- `ExpWit83`: the unpacked witnesses of `SampleLangData83G.Expands` (an expanded sample), with
  `ExpWit83.ofExpands` (proved; only destructuring).
- `BMSample83`: an admissible sample homogeneous through arity `N`, of order saturation at least
  `κ`, with an order copy `φ : H ↪ sample index` of `H` (3377 "with a horizontal index set
  containing an order copy of H"), and the transfer of every formula over at most `N` indices of
  `H`.
- `EvalCol83G.tH`, `BMSample83.tv`: a term over the bundle of `s ⊆ H`, read in the evaluation and in
  the sample; `BMChartMatch83`: the chart maps `J_H → J`, `W_H → W` send each position that is such
  a term (over few enough indices) to the same term in the sample (3381 "The initial partial maps
  are order embeddings by the recorded comparisons").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The witnesses of an expanded sample** (the body of `SampleLangData83G.Expands`, 3346-3358),
unpacked: the sample `Sm` at a level `μ ∈ R`, the occurrence map `occ`, the order saturation of the
charts `J`, `W`, the chart maps `cJ`, `cL` with their orders, the `J + W` representation
(3347 "For each element of a chart choose a representing label and its finite list of positions"),
the Corollary 6.16 family with its evaluation (3348), the mark constants and the vertex sorts. -/
structure ExpWit83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLangData83G W P R) (DD : DistinguishedData W) (M : Type u) [SL.L.Structure M] :
    Type (u + 1) where
  /-- The eligible cardinal of the sample represented by the witness structure. -/
  μ : Cardinal.{u}
  hμR : μ ∈ R
  /-- The sample whose occurrences, chart positions, and retractions are named in the expansion. -/
  Sm : Sample83G W P μ
  /-- The map interpreting upper-system occurrences as elements of the witness. -/
  occ : Occurrence K S (W.asSystem Sm.M.hμ Sm.M.Y) → M
  occ_inj : Function.Injective occ
  satJ : OrderSat83.OrderSaturated (SL.sat M) Sm.J.α
  satW : OrderSat83.OrderSaturated (SL.sat M) Sm.Wo.α
  /-- The embedding of positions from the base chart into the witness structure. -/
  cJ : Sm.J.α → M
  /-- The embedding of positions from the extended chart into the witness structure. -/
  cL : (Sm.J.α ⊕ₗ Sm.Wo.α) → M
  cJ_inj : Function.Injective cJ
  cL_inj : Function.Injective cL
  cL_inl : ∀ j, cL (toLex (Sum.inl j)) = cJ j
  chart0 : ∀ x, Language.Structure.RelMap (SL.isChart 0) ![x] ↔ x ∈ Set.range cJ
  chart2 : ∀ x, Language.Structure.RelMap (SL.isChart 2) ![x] ↔ x ∈ Set.range cL
  lt0 : ∀ a b, Language.Structure.RelMap (SL.chartLt 0) ![cJ a, cJ b] ↔ a < b
  lt2 : ∀ a b, Language.Structure.RelMap (SL.chartLt 2) ![cL a, cL b] ↔ a < b
  repL : ∀ v y, ∃ t : SupportTerm (SL.fs.Lab v) (SL.fs.arity v) (Sm.J.α ⊕ₗ Sm.Wo.α),
    Language.Structure.RelMap (SL.repTag 2 v t.label) ![occ ⟨v, y⟩] ∧
    (∀ l, Language.Structure.RelMap (SL.repTag 2 v l) ![occ ⟨v, y⟩] → l = t.label) ∧
    (∀ k : Fin (SL.fs.arity v t.label),
      Language.Structure.funMap (SL.coord 2 k) ![occ ⟨v, y⟩] = cL (t.pos k)) ∧
    SL.fs.realize v t = (Sm.eL v).symm (Sm.toL.onVertex v y)
  /-- The retraction family encoded by the expanded witness. -/
  AR : ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl
  /-- The elements of the witness that name the individual retraction indices. -/
  ix : AR.index → M
  ix_inj : Function.Injective ix
  retEval : ∀ i v y, Language.Structure.funMap (SL.retFn v) ![ix i, occ ⟨v, y⟩] =
    occ ⟨v, Sm.M.incl.onVertex v ((AR.retr i).onVertex v y)⟩
  isRet : ∀ x, Language.Structure.RelMap SL.isRet ![x] ↔ x ∈ Set.range ix
  markC : ∀ j : Fin P.n, Language.Structure.funMap (SL.markC j) ![] =
    occ (Sm.M.b ((Sm.M.realEq.trans (P.arity Sm.M.hμ Sm.M.X)).symm j))
  vtx : ∀ v x, Language.Structure.RelMap (SL.vtx v) ![x] ↔ ∃ y, x = occ ⟨v, y⟩
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): one label function for both sample
  clauses, set to `hSL.choose` by `ExpWit83.ofExpands` (aec.tex 2103). -/
  lab : SL.ft.ι → DD.Label
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the distinguished data of the sample's
  `X = F(J)` and `L = F(J + W)`, read through `eJ` and `eL` and the one field `lab` (aec.tex 2103;
  aec.tex 3341 "choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)"). Not a `DD` parameter of
  `Sample83G`. For `X` the clause is the fixed terms transported along the permitted isomorphism
  whose composite is `eJ` (see `infra_83_sample_dd_host_general`). -/
  ddX : DDHostClause DD SL.ft lab Sm.M.X Sm.eJ
  ddL : DDHostClause DD SL.ft lab Sm.L Sm.eL

/-- An expanded sample has unpacked witnesses. The fixed-data clauses come from
`SampleLang83G.expandsDD` (the construction), with `lab = hSL.choose`. -/
theorem ExpWit83.ofExpands {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {DD : DistinguishedData W}
    (hSL : DDFixedAt DD SL.pres SL.ft) (harr : Section8Arrows W DD)
    {M : Type u} [SL.L.Structure M] (hadm : SL.Adm M) :
    ∃ E : ExpWit83 SL.toSampleLangData83G DD M, E.lab = hSL.choose := by
  obtain ⟨μ, hμ, Sm, hBy, ddX, ddL⟩ := SL.expandsDD DD hSL harr M hadm
  obtain ⟨occ, hocc, -, -, hJ, -, hW, -,
    ⟨cJ, cZ, cL, iJ, -, iL, hinl, c0, -, c2, l0, -, l2, -, -, -, -, -, r2⟩, -,
    ⟨AR, ix, hix, hret, hisR⟩, hmC, hvtx⟩ := hBy
  exact ⟨⟨μ, hμ, Sm, occ, hocc, hJ, hW, cJ, cL, iJ, iL, hinl, c0, c2, l0, l2,
    fun v y => by
      obtain ⟨t, h1, h2, h3, -, h5⟩ := r2 v y
      exact ⟨t, h1, h2, h3, h5⟩,
    AR, ix, hix, hret, hisR, hmC, hvtx, hSL.choose, ddX, ddL⟩, rfl⟩

/-- A term over the bundle of `s ⊆ H`, read in the evaluation `EH`. -/
noncomputable def EvalCol83G.tH {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (s : Finset I)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) : A.EH I hI :=
  @Language.Term.realize SL.L _ (A.lstr I hI) _ (fun p => A.seq I hI p.1.val p.2) t

/-- **An actual sample homogeneous through arity `N` containing an order copy of `H`**
(3377-3379): "Take an actual sample homogeneous at these arities, with a horizontal index set
containing an order copy of H ... Choose the sample with order saturation above λ". The
admissible structure `M` with its distinguished sequence `base`, saturation at least `κ`, and an
order embedding `φ` of `H` into the sample index, such that every formula over the bundle of at
most `N` indices of `H` holds in the evaluation iff it holds in `M` at the `φ`-images. -/
structure BMSample83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (N : ℕ)
    (κ : Cardinal.{u}) : Type (u + 1) where
  /-- The carrier of the chosen expanded sample. -/
  M : Type u
  str : SL.L.Structure M
  /-- The order indexing the homogeneous tuples of the sample. -/
  α : Type u
  lo : LinearOrder α
  /-- The tuple of designated elements at each sample index. -/
  base : α → Fin SL.r → M
  /-- Embed the comparison order into the sample's index order. -/
  φ : I ↪o α
  adm : SL.Adm M
  hsat : κ ≤ SL.sat M
  hinj : ∀ i, Function.Injective fun a => base a i
  transfer : ∀ (s : Finset I), s.Nonempty → s.card ≤ N →
    ∀ ψ : SL.L.Formula ({a // a ∈ s} × Fin SL.r),
      @Language.Formula.Realize SL.L _ (A.lstr I hI) _ ψ (fun p => A.seq I hI p.1.val p.2) ↔
        ψ.Realize (fun p => base (φ p.1.val) p.2)

attribute [instance] BMSample83.str BMSample83.lo

/-- A term over the bundle of `s ⊆ H`, read in the sample at the `φ`-images. -/
noncomputable def BMSample83.tv {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} {A : EvalCol83G SL Hc}
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {hI : #I ∈ A.T} {N : ℕ}
    {κ : Cardinal.{u}} (B : BMSample83 A I hI N κ) (s : Finset I)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) : B.M :=
  t.realize (fun p => B.base (B.φ p.1.val) p.2)

/-- **The recorded comparisons** (3381 "The initial partial maps are order embeddings by the
recorded comparisons"): the chart maps `φJ : J_H → J`, `φW : W_H → W` send every chart position of
`J_H` (of `W_H`) that is a term over the bundle of `s ⊆ H`, `2|s| ≤ N`, to the same term in the
sample (3376 "Comparing two such positions requires at most twice a fixed finite arity"). -/
def BMChartMatch83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {hI : #I ∈ D.T} {N : ℕ}
    {κ : Cardinal.{u}} (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α) : Prop :=
  (∀ (s : Finset I), 2 * s.card ≤ N → ∀ (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) z,
    D.cJH I hI z = D.tH I hI s t → E.cJ (φJ z) = B.tv s t) ∧
  (∀ (s : Finset I), 2 * s.card ≤ N → ∀ (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) z,
    D.cWH I hI z = D.tH I hI s t → E.cL (toLex (Sum.inr (φW z))) = B.tv s t)

end
end AEC
