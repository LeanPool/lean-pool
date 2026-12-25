/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
- result: Lemma 10.8 (Anchoring a singleton type)
- source: source/openai-tex/build/sections/10-geometry.tex:411-413
- step: The prescription is the value attained by all but the permitted number of entries in
  D^K(c_i, z), for each test z of arity at most τ.
- note: `MajorityPrescribed K λ₀ τ c g b`: the realization `b` of a singleton type over `B` (strong
  in `N` by `g`) answers every test `Z ⊆ B` of arity `≤ τ` (joint diagrams compared below `λ₀`) as
  all but at most `|Z| + ℵ₀` of the named entries `c_i` do — Definition 6.8's exception bound.
  The uniform testing arity is `prescriptionArity K = g(ℵ₀) + LS(K)`, the comparison size of the
  singleton comparison bound (Theorem 4.11(2), `infra_10_7_st_testing_level`). Proved here: the
  bookkeeping of the prescription (restriction along name-preserving maps, transport along strong
  maps, query matching over the named list, Lemma 10.1-style nonalgebraicity from finite fibres)
  and the embedding of a model with a named diagram into a larger one respecting the names
  (bounded-diagram homogeneity, `StableDiagram.to_strong`).
- excerpt: The prescription is the value attained by all but the permitted number of entries in $
  D^{K} (c_{i}, $ z), for each test z of arity at most τ.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The uniform testing arity τ of Lemma 10.8: the singleton comparison size `g(ℵ₀) + LS(K)` of
Theorem 4.11(2) (`infra_10_7_st_testing_level`). -/
noncomputable def prescriptionArity (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    Cardinal.{u} :=
  (singleModelDataOfCategorical K).g aleph0 + ls K

theorem prescriptionArity_aleph0_le (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    aleph0 ≤ prescriptionArity K :=
  (isLSBound_ls K).1.trans le_add_self

theorem LamClosedLevel.prescriptionArity_lt {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {lam0 : Cardinal.{u}} (h : LamClosedLevel K lam0) :
    prescriptionArity K < lam0 :=
  Cardinal.add_lt_of_lt h.1.le (h.closedLevel.g_lt le_rfl h.1) h.closedLevel.ls_lt

/-- Above a sufficiently closed level `λ₀`, every test size below `λ₀` has its diagram threshold
below the model. -/
theorem LamClosedLevel.t_le {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (h : LamClosedLevel K lam0) {M : Model K.τ}
    (hM : lam0 ≤ Model.card M) :
    ∀ ρ, aleph0 ≤ ρ → ρ < lam0 → (singleModelDataOfCategorical K).D.t ρ ≤ Model.card M :=
  fun _ρ h0 hρ => (h.closedLevel.t_lt h0 hρ).le.trans hM

/-- **The majority prescription** (Lemma 10.8, aec.tex: "The prescription is the value attained by
all but the permitted number of entries in `D^K(c_i, z)`, for each test `z` of arity at most τ").
The realization `b` (over `B`, strong in `N` by `g`) answers each test `Z ⊆ B` of arity `≤ τ` as
all named entries `c_i` but at most `|Z| + ℵ₀` of them (Definition 6.8). -/
def MajorityPrescribed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (lam0 τ : Cardinal.{u}) {ι : Type u} {B N : Model K.τ} (cB : ι → B.carrier)
    (g : Language.Embedding K.τ B.carrier N.carrier) (b : N.carrier) : Prop :=
  ∀ (β : Type u), #β ≤ τ → ∀ Z : β → B.carrier,
    #{i : ι // ¬ JointAgree (singleModelDataOfCategorical K).D lam0
      (fun _ : Fin 1 => g (cB i)) (fun _ : Fin 1 => b) (g ∘ Z) (g ∘ Z)} ≤ #β + aleph0

theorem JointAgree.refl {K : AbstractElementaryClass.{u}} {SD : StableDiagram K}
    (μ : Cardinal.{u}) {n : ℕ} {β : Type u} {M : Model K.τ} (u : Fin n → M.carrier)
    (Z : β → M.carrier) : JointAgree SD μ u u Z Z := by
  intro ρ h0 hρ hj hM hN h1 h2
  exact SD.refl hj hM h1 _

/-- Joint agreement is invariant under strong maps of both hosts. -/
theorem JointAgree.map_iff {K : AbstractElementaryClass.{u}} {SD : StableDiagram K}
    {μ : Cardinal.{u}} {n : ℕ} {β : Type u} {M N M' N' : Model K.τ}
    (k : Language.Embedding K.τ M.carrier M'.carrier)
    (k' : Language.Embedding K.τ N.carrier N'.carrier) (hk : K.Strong k) (hk' : K.Strong k')
    (hM : K.Mem M) (hN : K.Mem N) (hM' : K.Mem M') (hN' : K.Mem N')
    (hMt : ∀ ρ, aleph0 ≤ ρ → ρ < μ → SD.t ρ ≤ Model.card M)
    (hNt : ∀ ρ, aleph0 ≤ ρ → ρ < μ → SD.t ρ ≤ Model.card N)
    (hM't : ∀ ρ, aleph0 ≤ ρ → ρ < μ → SD.t ρ ≤ Model.card M')
    (hN't : ∀ ρ, aleph0 ≤ ρ → ρ < μ → SD.t ρ ≤ Model.card N')
    (u : Fin n → M.carrier) (v : Fin n → N.carrier) (Zm : β → M.carrier) (Zn : β → N.carrier) :
    JointAgree SD μ u v Zm Zn ↔ JointAgree SD μ (k ∘ u) (k' ∘ v) (k ∘ Zm) (k' ∘ Zn) := by
  have Jk := JointAgree.of_strong (SD := SD) μ k hk u (k ∘ u) (fun _ => rfl) Zm (k ∘ Zm)
    (fun _ => rfl)
  have Jk' := JointAgree.of_strong (SD := SD) μ k' hk' v (k' ∘ v) (fun _ => rfl) Zn (k' ∘ Zn)
    (fun _ => rfl)
  constructor
  · intro h
    exact (Jk.symm.trans hM hMt h).trans hN hNt Jk'
  · intro h
    exact (Jk.trans hM' hM't h).trans hN' hN't Jk'.symm

/-- **Restriction along a name-preserving map** (Lemma 10.8 (2)): a prescribed realization over
`B'` restricts to a prescribed realization over `B` along any map carrying the names of `B` to
those of `B'`. -/
theorem MajorityPrescribed.comp {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 τ : Cardinal.{u}} {ι : Type u} {B B' N : Model K.τ} {cB : ι → B.carrier}
    {cB' : ι → B'.carrier} {g : Language.Embedding K.τ B'.carrier N.carrier} {b : N.carrier}
    (h : Language.Embedding K.τ B.carrier B'.carrier) (hc : ∀ i, h (cB i) = cB' i)
    (hp : MajorityPrescribed K lam0 τ cB' g b) :
    MajorityPrescribed K lam0 τ cB (g.comp h) b := by
  intro β hβ Z
  refine le_trans (Cardinal.mk_subtype_mono ?_) (hp β hβ (h ∘ Z))
  intro i hi hJ
  apply hi
  have e : (fun _ : Fin 1 => (g.comp h) (cB i)) = fun _ : Fin 1 => g (cB' i) := by
    funext _
    rw [Language.Embedding.comp_apply, hc]
  rw [e]
  exact hJ

/-- A prescribed realization is still prescribed after a strong map of its host, and conversely. -/
theorem MajorityPrescribed.map_iff {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 τ : Cardinal.{u}} (hl : LamClosedLevel K lam0) {ι : Type u} {B N N' : Model K.τ}
    {cB : ι → B.carrier} {g : Language.Embedding K.τ B.carrier N.carrier} {b : N.carrier}
    (k : Language.Embedding K.τ N.carrier N'.carrier) (hk : K.Strong k)
    (hN : K.Mem N) (hN' : K.Mem N') (hNc : lam0 ≤ Model.card N) (hN'c : lam0 ≤ Model.card N') :
    MajorityPrescribed K lam0 τ cB (k.comp g) (k b) ↔ MajorityPrescribed K lam0 τ cB g b := by
  have hiff : ∀ (β : Type u) (Z : β → B.carrier) (i : ι),
      JointAgree (singleModelDataOfCategorical K).D lam0
        (fun _ : Fin 1 => g (cB i)) (fun _ : Fin 1 => b) (g ∘ Z) (g ∘ Z) ↔
      JointAgree (singleModelDataOfCategorical K).D lam0
        (fun _ : Fin 1 => (k.comp g) (cB i)) (fun _ : Fin 1 => k b) ((k.comp g) ∘ Z)
          ((k.comp g) ∘ Z) := fun β Z i =>
    JointAgree.map_iff k k hk hk hN hN hN' hN' (hl.t_le hNc) (hl.t_le hNc) (hl.t_le hN'c)
      (hl.t_le hN'c) _ _ _ _
  constructor
  · intro hp β hβ Z
    refine le_trans (Cardinal.mk_subtype_mono ?_) (hp β hβ Z)
    intro i hi hJ
    exact hi ((hiff β Z i).mpr hJ)
  · intro hp β hβ Z
    refine le_trans (Cardinal.mk_subtype_mono ?_) (hp β hβ Z)
    intro i hi hJ
    exact hi ((hiff β Z i).mp hJ)

/-- **Query matching over the named list** (Lemma 10.8, aec.tex: "the approximation evaluation is
transported by matching each query over the named list inside the old base"): if two tests `Z ⊆ B`
and `Z' ⊆ B'` of arity `≤ τ` have the same joint diagram with every named entry, two prescribed
realizations answer them alike. More entries than `τ` leave a common entry outside both exception
sets. -/
theorem MajorityPrescribed.jointAgree {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 τ : Cardinal.{u}} (hl : LamClosedLevel K lam0) (hτ : aleph0 ≤ τ) {ι : Type u}
    (hι : τ < #ι) {B B' N N' : Model K.τ} {cB : ι → B.carrier} {cB' : ι → B'.carrier}
    {g : Language.Embedding K.τ B.carrier N.carrier}
    {g' : Language.Embedding K.τ B'.carrier N'.carrier} {b : N.carrier} {b' : N'.carrier}
    (hB : K.Mem B) (hB' : K.Mem B') (hN : K.Mem N) (hN' : K.Mem N')
    (hBc : lam0 ≤ Model.card B) (hB'c : lam0 ≤ Model.card B')
    (hg : K.Strong g) (hg' : K.Strong g')
    (hp : MajorityPrescribed K lam0 τ cB g b) (hp' : MajorityPrescribed K lam0 τ cB' g' b')
    {γ : Type u} (hγ : #γ ≤ τ) (Z : γ → B.carrier) (Z' : γ → B'.carrier)
    (hJ : ∀ i, JointAgree (singleModelDataOfCategorical K).D lam0
      (fun _ : Fin 1 => cB i) (fun _ : Fin 1 => cB' i) Z Z') :
    JointAgree (singleModelDataOfCategorical K).D lam0
      (fun _ : Fin 1 => b) (fun _ : Fin 1 => b') (g ∘ Z) (g' ∘ Z') := by
  classical
  have hNc : lam0 ≤ Model.card N :=
    hBc.trans (Cardinal.mk_le_of_injective g.injective)
  have hN'c : lam0 ≤ Model.card N' :=
    hB'c.trans (Cardinal.mk_le_of_injective g'.injective)
  have hτγ : #γ + aleph0 ≤ τ := Cardinal.add_le_of_le hτ hγ hτ
  obtain ⟨i, h1, h2⟩ : ∃ i, JointAgree (singleModelDataOfCategorical K).D lam0
        (fun _ : Fin 1 => g (cB i)) (fun _ : Fin 1 => b) (g ∘ Z) (g ∘ Z) ∧
      JointAgree (singleModelDataOfCategorical K).D lam0
        (fun _ : Fin 1 => g' (cB' i)) (fun _ : Fin 1 => b') (g' ∘ Z') (g' ∘ Z') := by
    by_contra hno
    push Not at hno
    have hsub : (Set.univ : Set ι) ⊆
        {i | ¬ JointAgree (singleModelDataOfCategorical K).D lam0
          (fun _ : Fin 1 => g (cB i)) (fun _ : Fin 1 => b) (g ∘ Z) (g ∘ Z)} ∪
        {i | ¬ JointAgree (singleModelDataOfCategorical K).D lam0
          (fun _ : Fin 1 => g' (cB' i)) (fun _ : Fin 1 => b') (g' ∘ Z') (g' ∘ Z')} := by
      intro i _
      by_cases h : JointAgree (singleModelDataOfCategorical K).D lam0
          (fun _ : Fin 1 => g (cB i)) (fun _ : Fin 1 => b) (g ∘ Z) (g ∘ Z)
      · exact Or.inr (hno i h)
      · exact Or.inl h
    have hle := (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)
    rw [Cardinal.mk_univ] at hle
    exact absurd (hle.trans (Cardinal.add_le_of_le hτ ((hp γ hγ Z).trans hτγ)
      ((hp' γ hγ Z').trans hτγ))) (not_le.mpr hι)
  have Jg := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) lam0 g hg
    (fun _ : Fin 1 => cB i) (fun _ : Fin 1 => g (cB i)) (fun _ => rfl) Z (g ∘ Z) (fun _ => rfl)
  have Jg' := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) lam0 g' hg'
    (fun _ : Fin 1 => cB' i) (fun _ : Fin 1 => g' (cB' i)) (fun _ => rfl) Z' (g' ∘ Z')
    (fun _ => rfl)
  exact (((h1.symm.trans hN (hl.t_le hNc) Jg.symm).trans hB (hl.t_le hBc) (hJ i)).trans hB'
    (hl.t_le hB'c) Jg').trans hN' (hl.t_le hN'c) h2

/-- At `ℵ₀`, joint agreement of `(x, z)` with `(y, w)` transfers the equality `x = z`. -/
theorem JointAgree.eq_iff {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hl : LamClosedLevel K lam0) {M N : Model K.τ} (hM : K.Mem M)
    (hN : K.Mem N) (hMc : lam0 ≤ Model.card M) (hNc : lam0 ≤ Model.card N)
    {x z : M.carrier} {y w : N.carrier}
    (h : JointAgree (singleModelDataOfCategorical K).D lam0 (fun _ : Fin 1 => x)
      (fun _ : Fin 1 => y) (fun _ : PUnit.{u + 1} => z) (fun _ : PUnit.{u + 1} => w)) :
    x = z ↔ y = w := by
  have hs := h aleph0 le_rfl hl.1 Cardinal.mk_le_aleph0 hM hN (hl.t_le hMc _ le_rfl hl.1)
    (hl.t_le hNc _ le_rfl hl.1)
  exact (singleModelDataOfCategorical K).D.preserves_atomic _ _ _ _ _ _ _ hs
    (Sum.inl 0) (Sum.inr PUnit.unit)

/-- **Finite fibres of the names** (Lemma 10.1 read backwards): if the prescription is realized
outside its base, each value of the names is taken at most `ℵ₀` times. -/
theorem MajorityPrescribed.fiber_le {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 τ : Cardinal.{u}} (hl : LamClosedLevel K lam0) (hτ : aleph0 ≤ τ) {ι : Type u}
    {B N : Model K.τ} {cB : ι → B.carrier} {g : Language.Embedding K.τ B.carrier N.carrier}
    {b : N.carrier} (hN : K.Mem N) (hNc : lam0 ≤ Model.card N)
    (hp : MajorityPrescribed K lam0 τ cB g b) (hb : ∀ x, g x ≠ b) (y : B.carrier) :
    #{i : ι // cB i = y} ≤ aleph0 := by
  have h1 : #PUnit.{u + 1} ≤ τ := by
    rw [Cardinal.mk_punit]; exact Cardinal.one_le_aleph0.trans hτ
  refine le_trans (Cardinal.mk_subtype_mono ?_) ((hp PUnit.{u + 1} h1 fun _ => y).trans ?_)
  · intro i hi hJ
    exact hb y ((JointAgree.eq_iff hl hN hN hNc hNc hJ).mp (by rw [hi]; rfl)).symm
  · rw [Cardinal.mk_punit]
    exact Cardinal.add_le_of_le le_rfl Cardinal.one_le_aleph0 le_rfl

/-- **Nonalgebraicity** (Lemma 10.1): when the names have countable fibres and more than `ℵ₀`
entries, a prescribed realization lies outside its base. -/
theorem MajorityPrescribed.nonalg {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 τ : Cardinal.{u}} (hl : LamClosedLevel K lam0) (hτ : aleph0 ≤ τ) {ι : Type u}
    (hι : aleph0 < #ι) {B N : Model K.τ} {cB : ι → B.carrier}
    {g : Language.Embedding K.τ B.carrier N.carrier} {b : N.carrier} (hN : K.Mem N)
    (hNc : lam0 ≤ Model.card N) (hfib : ∀ y, #{i : ι // cB i = y} ≤ aleph0)
    (hp : MajorityPrescribed K lam0 τ cB g b) : ∀ x, g x ≠ b := by
  classical
  intro x hx
  have h1 : #PUnit.{u + 1} ≤ τ := by
    rw [Cardinal.mk_punit]; exact Cardinal.one_le_aleph0.trans hτ
  have hE := hp PUnit.{u + 1} h1 fun _ => x
  have hsub : (Set.univ : Set ι) ⊆
      {i | ¬ JointAgree (singleModelDataOfCategorical K).D lam0
        (fun _ : Fin 1 => g (cB i)) (fun _ : Fin 1 => b) (g ∘ fun _ : PUnit.{u + 1} => x)
          (g ∘ fun _ : PUnit.{u + 1} => x)} ∪ {i | cB i = x} := by
    intro i _
    by_cases h : JointAgree (singleModelDataOfCategorical K).D lam0
        (fun _ : Fin 1 => g (cB i)) (fun _ : Fin 1 => b) (g ∘ fun _ : PUnit.{u + 1} => x)
          (g ∘ fun _ : PUnit.{u + 1} => x)
    · exact Or.inr (g.injective ((JointAgree.eq_iff hl hN hN hNc hNc h).mpr hx.symm))
    · exact Or.inl h
  have hle := (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)
  rw [Cardinal.mk_univ] at hle
  refine absurd (hle.trans (Cardinal.add_le_of_le le_rfl (hE.trans ?_) (hfib x))) (not_le.mpr hι)
  rw [Cardinal.mk_punit]
  exact Cardinal.add_le_of_le le_rfl Cardinal.one_le_aleph0 le_rfl

/-- Countable fibres of the names pass along equality of the named diagrams. -/
theorem StableDiagram.fiber_le_of_same {K : AbstractElementaryClass.{u}} (SD : StableDiagram K)
    {σ : Cardinal.{u}} {ι γ : Type u} {M N : Model K.τ} (hα : #(ι ⊕ γ) ≤ σ) (hM : K.Mem M)
    (hN : K.Mem N) (hMc : SD.t σ ≤ Model.card M) (hNc : SD.t σ ≤ Model.card N)
    (c : ι → M.carrier) (cB : ι → N.carrier) (X : γ → M.carrier) (Y : γ → N.carrier)
    (hs : SD.same hα hM hN hMc hNc (Sum.elim c X) (Sum.elim cB Y))
    (hfib : ∀ y, #{i : ι // c i = y} ≤ aleph0) (y : N.carrier) :
    #{i : ι // cB i = y} ≤ aleph0 := by
  by_cases hy : ∃ i0, cB i0 = y
  · obtain ⟨i0, rfl⟩ := hy
    refine le_trans (Cardinal.mk_subtype_mono ?_) (hfib (c i0))
    intro i hi
    exact (SD.preserves_atomic hα hM hN hMc hNc _ _ hs (Sum.inl i) (Sum.inl i0)).mpr hi
  · push Not at hy
    have : IsEmpty {i : ι // cB i = y} := ⟨fun i => hy i.val i.property⟩
    rw [Cardinal.mk_eq_zero]
    exact zero_le

/-- **Embedding respecting the names** (Lemma 10.8, aec.tex: "embed B into such a larger instance,
respecting the names. This is possible by bounded-diagram homogeneity"): equal named diagrams of
size `≤ β` give a strong map from the smaller categoricity-size model to the larger one carrying
the names to the names. -/
theorem StableDiagram.exists_named_embedding {K : AbstractElementaryClass.{u}}
    (SD : StableDiagram K) {β : Cardinal.{u}} (hβ : aleph0 ≤ β) {α : Type u} (hα : #α ≤ β)
    {X Y : Model K.τ} (hX : K.Mem X) (hY : K.Mem Y) (hXc : SD.t β ≤ Model.card X)
    (hYc : SD.t β ≤ Model.card Y) (hls : ls K ≤ Model.card X)
    (hcat : Categorical K (Model.card X)) (hle : Model.card X ≤ Model.card Y)
    (xs : α → X.carrier) (ys : α → Y.carrier) (hs : SD.same hα hX hY hXc hYc xs ys) :
    ∃ f : Language.Embedding K.τ X.carrier Y.carrier, K.Strong f ∧ ∀ i, f (xs i) = ys i := by
  classical
  have hβX : β ≤ Model.card X :=
    (le_add_self.trans (SD.above β hβ).le).trans hXc
  obtain ⟨S, s, hS, hs', hSc, hrange⟩ := exists_strong_hull_exact_card K (Model.card X) hls
    (hβ.trans hβX) Y hY hle (Set.range ys) (Cardinal.mk_range_le.trans (hα.trans hβX))
  choose d hd using fun i => hrange (ys i) ⟨i, rfl⟩
  have hSt : SD.t β ≤ Model.card S := hSc ▸ hXc
  have h1 : SD.same hα hS hY hSt hYc d ys := SD.of_strong hα hS hY hSt hYc d ys s hβ hs' hd
  have h2 : SD.same hα hX hS hXc hSt xs d :=
    SD.trans hα hX hY hS hXc hYc hSt xs ys d hs (SD.symm hα hS hY hSt hYc d ys h1)
  obtain ⟨f0, hf0, hf0d⟩ := SD.to_strong hα hX hS xs d hβ hcat hSc.symm hXc hSt h2
  exact ⟨s.comp f0, K.strong_trans _ _ hf0 hs', fun i => by
    rw [Language.Embedding.comp_apply, hf0d, hd]⟩

end
end AEC
