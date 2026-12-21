/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83SampleLike
public import Aesop.BuiltinRules

/-!
# Lemma 8.3 for the Prop 5.6 scheme: `Y_k ≅ F(Z_k)`

The admitted class is further strengthened by the `Y`-side sample data: a `τ`-embedding
`e₀ : F(Z) → L` with `Y = range e₀` (through `g`) closed under the `Y`-language, chart
generation for `Y`, the `Y`-chart relation naming the transported chart points, and `X ⊆ Y`.
Then every `Y`-piece is `τ`-isomorphic to `F` of its chart.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The `Y`-language funMap of a `pairLangM3`-structure. -/
abbrev yFun (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    {k : ℕ} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N) : N :=
  @Structure.funMap _ _ ((psiM E n).reduct N) k f x

/-- `Y`-chart predicate. -/
def chartYM (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (x : N) : Prop :=
  Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inl ⟨⟨1⟩, rfl⟩)) ![x]

/-- `Y`-chart order in a `pairLangM3`-structure. -/
def chartLtYM (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (x y : N) : Prop :=
  Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inr ⟨⟨1⟩, rfl⟩)) ![x, y]

/-- `L`-chart predicate (sort `2`). -/
def chartLM (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (x : N) : Prop :=
  Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inl ⟨⟨2⟩, rfl⟩)) ![x]

/-- `L`-chart order (sort `2`). -/
def chartLtLM (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (x y : N) : Prop :=
  Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inr ⟨⟨2⟩, rfl⟩)) ![x, y]

/-- The `i`-th `L`-coordinate function `rep_i` of a `pairLangM3`-structure. -/
abbrev lRepFun (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (i : ℕ) (x : N) : N :=
  Structure.funMap (L := LS83.pairLangM3 E n)
    (show (LS83.pairLangM3 E n).Functions 1 from Sum.inr ⟨⟨i⟩, rfl⟩) ![x]

/-- The full-label function of a `pairLangM3`-structure (labels of `E(J⁺)`). -/
abbrev lLabFun (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    {m : ℕ} (a : (Lab83.labLang E).Functions m) (y : Fin m → N) : N :=
  Structure.funMap (L := LS83.pairLangM3 E n)
    (show (LS83.pairLangM3 E n).Functions m from Sum.inl (Sum.inr a)) y

/-- The `L`-link clauses of a `pairLangM3`-structure `N` read through `g : N ≃ E(J⁺)` (see
`LLink83`); independent of the marked pair. -/
def LLink0 (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    {Jp : Type u} [LinearOrder Jp] [Nonempty Jp] (g : N ≃ (E.obj Jp).carrier) : Prop :=
  (∀ x, chartLM E n x ↔ ∃ j, E.skeleton j = g x) ∧
  (∀ x y, chartLtLM E n x y ↔ ∃ j j', j < j' ∧ E.skeleton j = g x ∧ E.skeleton j' = g y) ∧
  (∀ (i : ℕ) (x : N), g (lRepFun E n i x) =
    Lab83.repFun (OrderIso.refl Jp).toOrderEmbedding i (g x)) ∧
  (∀ {m} (a : (Lab83.labLang E).Functions m) (y : Fin m → N),
    g (lLabFun E n a y) = Lab83.labFun a (g ∘ y)) ∧
  (∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
    g (@Structure.funMap _ _ ((tauRed E n).reduct N) k f x) = Structure.funMap f (g ∘ x)) ∧
  ∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
    (@Structure.RelMap _ _ ((tauRed E n).reduct N) k r x ↔ Structure.RelMap r (g ∘ x))

/-- **Sample-like structures, `L`-side data** (sort `2`): some `J⁺` and `g : N ≃ E(J⁺)` with the
`L`-chart clauses. Paper: the chart of `L = F(J + W)` with its representation and coordinate
functions. (A conjunct of `YSampleLike`, which is the `Y`/`L` side of the admitted class.) -/
def LSampleLike (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  ∃ (Jp : Type u) (_ : LinearOrder Jp) (_ : Nonempty Jp) (g : N ≃ (E.obj Jp).carrier),
    LLink0 E n g

/-- **`X ⊆ L` naturality of a sample-like structure** (sort `0` inside sort `2`; paper, proof of
Lemma 8.3: "Proposition 6.15 ... puts `Y` over `X` into `L = F(J + W)`", "`X_H = F(J_H)`,
`L_H = F(J_H + W_H)`"). The `X`-chart points are `L`-chart points, the `X`-chart order is the
restriction of the `L`-chart order, and the `X`-labels on `X`-chart points are the `L`-labels; the
`L`-chart points that are not `X`-chart points (`W`) form a convex region of the `L`-chart order
("Insert into `J` a fresh convex strip"). This is
what makes the `X`-piece `X_H = F(J_H)` the sub-piece `F(J_H) ⊆ F(J_H + W_H)` of `L_H`, naturally in
the supports. (g-free: the chart predicates, the chart orders and the label functions of the
language.) -/
def XLLink0 (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  (∀ x : N, chartXM E n x → chartLM E n x) ∧
  (∀ x y : N, chartLtXM E n x y → chartLtLM E n x y) ∧
  (∀ {m} (a : (Lab83.labLang E).Functions m) (y : Fin m → N),
    (∀ i, chartXM E n (y i)) → xFun E n (Sum.inl (Sum.inr a)) y = lLabFun E n a y) ∧
  ∀ x y z : N, chartLtLM E n x y → chartLtLM E n y z → ¬ chartXM E n x → ¬ chartXM E n z →
    ¬ chartXM E n y

/-- **Sample-like structures, `Y`-side data.** -/
def YSampleLike (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  ∃ (Z Jp : Type u) (_ : LinearOrder Z) (_ : Nonempty Z) (_ : LinearOrder Jp) (_ : Nonempty Jp)
    (e₀ : (E.obj Z).carrier ↪[K.τ] (E.obj Jp).carrier) (g : N ≃ (E.obj Jp).carrier),
    (∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range e₀) → g (yFun E n f x) ∈ Set.range e₀) ∧
    (∀ (T : Set (E.obj Jp).carrier) [Nonempty (Lab83.chartT e₀ T)],
      (∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (yFun E n f x) ∈ T) →
      T ∩ Set.range e₀ =
        Set.range (e₀ ∘ E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)))) ∧
    (∀ x, chartYM E n x ↔ ∃ z, e₀ (E.skeleton z) = g x) ∧
    (∀ x, chartXM E n x → g x ∈ Set.range e₀) ∧
    (∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
      g (@Structure.funMap _ _ ((tauRed E n).reduct N) k f x) = Structure.funMap f (g ∘ x)) ∧
    (∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
      (@Structure.RelMap _ _ ((tauRed E n).reduct N) k r x ↔ Structure.RelMap r (g ∘ x))) ∧
    (∀ x y, chartLtYM E n x y ↔
      ∃ z z', z < z' ∧ e₀ (E.skeleton z) = g x ∧ e₀ (E.skeleton z') = g y) ∧
    (∀ {m} (a : (Lab83.labLang E).Functions m) (y : Fin m → N) (z : Fin m → (E.obj Z).carrier),
      (∀ i, g (y i) = e₀ (z i)) →
        g (yFun E n (Sum.inr (Sum.inl (Sum.inl a))) y) = e₀ (Lab83.labFun a z)) ∧
    LSampleLike E n N ∧ XLLink0 E n N


/-- The pair formulas: increasing `J`-coordinates are in `X`-chart order, increasing
`Z`-coordinates in `Y`-chart order. -/
def rhoM (E : OrderPresentation K) (n : ℕ) : Fin 3 → (LS83.pairLangM3 E n).Formula (Fin 2) :=
  ![Relations.formula₂ (Sum.inr (Sum.inr ⟨⟨0⟩, rfl⟩)) (Term.var 0) (Term.var 1),
    Relations.formula₂ (Sum.inr (Sum.inr ⟨⟨1⟩, rfl⟩)) (Term.var 0) (Term.var 1),
    Relations.formula₂ (Sum.inr (Sum.inr ⟨⟨2⟩, rfl⟩)) (Term.var 0) (Term.var 1)]


/-- The admitted class with both `X`- and `Y`-side sample data. -/
abbrev pairMAdmittedS2 (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  pairMAdmittedS E n N ∧ YSampleLike E n N

/-- The binary `ret` symbol of the marked full language. -/
abbrev retM3 (E : OrderPresentation K) (n : ℕ) : (LS83.pairLangM3 E n).Functions 2 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr PUnit.unit)))))

/-- **The `L`-chart of a ret-sample (Lemma 8.3: `L_H = F(J_H + W_H)`).** Paper (proof of Lemma 8.3,
"The samples and their language"): "For each element of a chart choose a representing label and its
finite list of positions. Representation tags record the label arity; coordinate functions have
default values outside their arity", for the chart of `L = F(J + W)` as for those of `X` and `Y`.
The sort-`2` chart points of `N` are all skeleton points of `E(J⁺)`, ordered as `J⁺`; the `L`-labels
act as the labels of `E(J⁺)` and the `L`-coordinate functions `rep_i` give the `i`-th position of
the
chosen representation (`Lab83.repFun` for the identity embedding). -/
def LLink83 (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {N : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure N] {Jp : Type u} [LinearOrder Jp]
    [Nonempty Jp] (g : N ≃ (P.E.obj Jp).carrier) : Prop :=
  LLink0 P.E Pr.n g

/-- **The `Y`-chart link of a ret-sample (Lemma 8.3: `Y_H ≃ F(Z_H)` inside `L_H = F(J_H + W_H)`).**
The chart points of the `Y`-sort of `N` are the points `F(ι(skeleton z))` of the copy of the `Y`
of the marked pair inside `E(J⁺)`: so the `Y`-chart points lie in `F[M.Y]` (the range of `F`),
their chart order is the order of `Z`, and the `Y`-language labels act on them as the labels of
`E(Z)`. This ties the `Y`-sample data (`YSampleLike`, chart `e₀ = F ∘ ι`) to the *same* `J⁺`, `g`
and `F` as the `X`-side and the retraction family. -/
def YLink83 (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {N : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure N] {Jp : Type u} [LinearOrder Jp]
    [Nonempty Jp] (g : N ≃ (P.E.obj Jp).carrier) (M : MarkedPair K oneVertexShape P.scheme Pr)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier) : Prop :=
  ∃ (Z : Type u) (_ : LinearOrder Z) (_ : Nonempty Z)
    (ι : (P.E.obj Z).carrier ≃[K.τ] ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier),
    (∀ x, chartYM P.E Pr.n x ↔ ∃ z, F (ι (P.E.skeleton z)) = g x) ∧
    (∀ x y, chartLtYM P.E Pr.n x y ↔
      ∃ z z', z < z' ∧ F (ι (P.E.skeleton z)) = g x ∧ F (ι (P.E.skeleton z')) = g y) ∧
    ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N) (z : Fin m → (P.E.obj Z).carrier),
      (∀ i, g (y i) = F (ι (z i))) →
        g (yFun P.E Pr.n (Sum.inr (Sum.inl (Sum.inl a))) y) = F (ι (Lab83.labFun a z))

/-- **Ret-sample-like structures**: `ret` evaluates a Cor 6.16 retraction family of a marked
pair whose `X`-copy is `F(J)` inside `N ≃ E(J⁺)`; this `X`-copy is the `X`-sort of `N` (its
chart points are the `X`-chart, it is closed under the `X`-language, and `X`-closed sets meet it
in `F` of their chart). -/
def RetSampleLike (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (N : Type u) [(LS83.pairLangM3 P.E Pr.n).Structure N] : Prop :=
  ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (J Jp : Type u) (_ : LinearOrder J)
    (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp) (emb : J ↪o Jp)
    (g : N ≃ (P.E.obj Jp).carrier)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (code : R.index → (P.E.obj J).carrier),
    Function.Surjective eX ∧ Function.Injective F ∧ K.Strong eX ∧ K.Strong F ∧
    (∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
    Function.Bijective code ∧ ℵ₀ ≤ M.μ ∧
    (∀ x, chartXM P.E Pr.n x ↔ ∃ j, P.E.skeleton (emb j) = g x) ∧
    (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range (P.E.map emb)) →
        g (xFun P.E Pr.n f x) ∈ Set.range (P.E.map emb)) ∧
    (∀ (T : Set (P.E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)],
      (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (xFun P.E Pr.n f x) ∈ T) →
      T ∩ Set.range (P.E.map emb) = Set.range (P.E.map (Lab83.chartEmb emb T))) ∧
    (∀ (i : R.index) (y : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier),
      g (Structure.funMap (retM3 P.E Pr.n)
        ![g.symm (P.E.map emb (code i)), g.symm (F y)]) =
        F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))) ∧
    (∀ {k} (f : (LS83.pairLangM2 P.E Pr.n).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range F) → g (yFun P.E Pr.n f x) ∈ Set.range F) ∧
    (∀ x y, chartLtXM P.E Pr.n x y ↔
      ∃ j j', j < j' ∧ P.E.skeleton (emb j) = g x ∧ P.E.skeleton (emb j') = g y) ∧
    (∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N),
      (∀ i, g (y i) ∈ Set.range (P.E.map emb)) →
        g (xFun P.E Pr.n (Sum.inl (Sum.inr a)) y) = Lab83.labFun a (g ∘ y)) ∧
    YLink83 P Pr g M F ∧ LLink83 P Pr g ∧
    (∀ i : Fin Pr.n, g (yFun P.E Pr.n (Sum.inr (Sum.inr ⟨⟨i⟩, rfl⟩) :
      (LS83.pairLangM2 P.E Pr.n).Functions 0) Fin.elim0) = F (markY M i))

/-- `RetSampleLike` together with a predicate `Q` on the index embedding `J ↪o J⁺` of its
witnesses (the stage-0 demand is `Q = StripSat83 κ`). -/
def RetSampleLikeQ (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (Q : ∀ {J Jp : Type u} [LinearOrder J] [LinearOrder Jp], (J ↪o Jp) → Prop)
    (N : Type u) [(LS83.pairLangM3 P.E Pr.n).Structure N] : Prop :=
  ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (J Jp : Type u) (_ : LinearOrder J)
    (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp) (emb : J ↪o Jp)
    (g : N ≃ (P.E.obj Jp).carrier)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (code : R.index → (P.E.obj J).carrier),
    Function.Surjective eX ∧ Function.Injective F ∧ K.Strong eX ∧ K.Strong F ∧
    (∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
    Function.Bijective code ∧ ℵ₀ ≤ M.μ ∧
    (∀ x, chartXM P.E Pr.n x ↔ ∃ j, P.E.skeleton (emb j) = g x) ∧
    (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range (P.E.map emb)) →
        g (xFun P.E Pr.n f x) ∈ Set.range (P.E.map emb)) ∧
    (∀ (T : Set (P.E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)],
      (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (xFun P.E Pr.n f x) ∈ T) →
      T ∩ Set.range (P.E.map emb) = Set.range (P.E.map (Lab83.chartEmb emb T))) ∧
    (∀ (i : R.index) (y : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier),
      g (Structure.funMap (retM3 P.E Pr.n)
        ![g.symm (P.E.map emb (code i)), g.symm (F y)]) =
        F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))) ∧
    (∀ {k} (f : (LS83.pairLangM2 P.E Pr.n).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range F) → g (yFun P.E Pr.n f x) ∈ Set.range F) ∧
    (∀ x y, chartLtXM P.E Pr.n x y ↔
      ∃ j j', j < j' ∧ P.E.skeleton (emb j) = g x ∧ P.E.skeleton (emb j') = g y) ∧
    (∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N),
      (∀ i, g (y i) ∈ Set.range (P.E.map emb)) →
        g (xFun P.E Pr.n (Sum.inl (Sum.inr a)) y) = Lab83.labFun a (g ∘ y)) ∧
    YLink83 P Pr g M F ∧ LLink83 P Pr g ∧
    (∀ i : Fin Pr.n, g (yFun P.E Pr.n (Sum.inr (Sum.inr ⟨⟨i⟩, rfl⟩) :
      (LS83.pairLangM2 P.E Pr.n).Functions 0) Fin.elim0) = F (markY M i)) ∧
    M.μ ∈ infra78ClosedTail P ∩ infra615Closed P ∧ Q emb


/-- **The saturation demand cardinal of a ret sample** (Lemma 8.3: "Choose the sample with order
saturation above `λ`"): the supremum of the `κ ≤ #N` for which `N` is ret-sample-like with its
base order `J` and strip `W` both `κ`-order-saturated (`StripSat83`). -/
noncomputable def retSatS3 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) (N : Type u)
    [(LS83.pairLangM3 P.E Pr.n).Structure N] : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | κ ≤ #N ∧ RetSampleLikeQ P Pr (StripSat83 κ) N}


/-- The admitted class with `X`-, `Y`-side sample data and the ret evaluation law. -/
abbrev pairMAdmittedS3 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) (N : Type u)
    [(LS83.pairLangM3 P.E Pr.n).Structure N] : Prop :=
  pairMAdmittedS2 P.E Pr.n N ∧ RetSampleLike P Pr N


/-- The stage-0 joint demand on the colors `c`: for every size, a sample of that size, admitted
by `pairMAdmittedS3`, whose size is at most its saturation demand `retSatS3`, **with a well-ordered
index set** (Lemma 8.3: a long ordinal-indexed sequence, so that the horizontal index set contains
an order copy of every well-order `H` of smaller size), on which `c` is homogeneous at every
arity. -/
def S3JointDemand (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m) : Prop :=
  ∀ (n : ℕ) (κ : Cardinal.{u}),
    ∃ S : Hull83.ColorSample (Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3),
      Hull83.TpSampleD (fun N _ => pairMAdmittedS3 P Pr N) (fun N _ => retSatS3 P Pr N) 3 S ∧
        κ ≤ #S.α ∧ WellFoundedLT S.α ∧ Hull83.Homog S n c


/-- The demand predicate is monotone. -/
theorem RetSampleLikeQ.mono {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {Q Q' : ∀ {J Jp : Type u} [LinearOrder J] [LinearOrder Jp], (J ↪o Jp) → Prop}
    (hQ : ∀ {J Jp : Type u} [LinearOrder J] [LinearOrder Jp] (emb : J ↪o Jp), Q emb → Q' emb)
    {N : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure N] (h : RetSampleLikeQ P Pr Q N) :
    RetSampleLikeQ P Pr Q' N := by
  obtain ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, ay, al, am, acl, a15⟩ := h
  exact ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, ay, al, am, acl, hQ emb a15⟩


/-- A finite-support order chart into which the indicated model embeds. -/
structure PieceChart (E : OrderPresentation K) (A : Model K.τ) (k : ℕ) where
  /-- The ambient order from which the chart support is taken. -/
  J : Type u
  [lo : LinearOrder J]
  [ne : Nonempty J]
  /-- The subset presenting the chart of the model. -/
  H : Set J
  [hne : Nonempty H]
  /-- The embedding of the model into its chart presentation. -/
  ε : A.carrier ↪[K.τ] (E.obj H).carrier
  bij : Function.Bijective ε
  /-- The designated positions of the finite chart inside the support. -/
  j : Fin (k + 1) → H
  inj : Function.Injective j
  mono : StrictMono j

attribute [instance] PieceChart.lo PieceChart.ne PieceChart.hne


end AEC
