/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Faithfulness
public import LeanPool.Erdos1127.Constructible.Condensation

/-!
# Gödel's Constructible Universe Satisfies the Continuum Hypothesis (`LModel M ⊨ chSentence`)

Working inside Gödel's constructible universe `LModel M` (which satisfies `ZFC` by
`LModel_models_ZFC`), we combine Lévy reflection (`levy_reflection_L`), Tarski–Vaught Skolem
hulls (`tarski_vaught_hull`), Mostowski collapse (`mostowski_collapse`), and Gödel's Condensation
Lemma (`condensation_L`) to prove:

1. `models_CH_iff`: for any model `N ⊨ ZFC`,
   `(N ⊨ chSentence) ↔ CardEqM (powersetM (omegaM N)) (succCardM (omegaM N))`.
2. `cantor_cardLtM`: inside any `N ⊨ ZFC`, `CardLtM X (powersetM X)`, hence
   `CardLeM (succCardM (omegaM N)) (powersetM (omegaM N))`.
3. `cardLeM_defPowM` and `cardLeM_L_M_omega1`: inside any `N ⊨ ZFC`, `|levelM ω₁| ≤ ω₁`.
4. `powersetM_omega_sub_L_omega1`: inside `LModel M`, `powersetM ω ⊆ₘ levelM ω₁`.
5. `LModel_models_CH : LModel M ⊨ chSentence` and
   `CH_consistent : Consistent ZFC → Consistent (insert chSentence ZFC)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Constructible

open ZFCLanguage Model

/-! ### 1. Exact Realization of `chSentence` and Cantor's Theorem Inside Any `N ⊨ ZFC` -/

section CHRealize

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

lemma realize_isPowerSetF_iff {n : ℕ} (P X : Fin n) (v : Empty → N) (xs : Fin n → N) :
    (isPowerSetF P X).Realize v xs ↔ xs P = powersetM (xs X) := by
  simp only [isPowerSetF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_subF, z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h; exact extM fun z => (h z).trans (mem_powersetM (M := N) (x := xs X) (y := z)).symm
  · intro h z; rw [h, mem_powersetM]; rfl

/-- Exact realization of `chSentence` inside any model `N ⊨ ZFC`. -/
theorem models_CH_iff :
    (N ⊨ chSentence) ↔ CardEqM (powersetM (omegaM N)) (succCardM (omegaM N)) := by
  simp only [chSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_isOmegaF_iff,
    realize_isPowerSetF_iff, realize_isSuccCardF_iff, realize_cardEqF_iff,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    exact h (omegaM N) (powersetM (omegaM N)) (succCardM (omegaM N))
      ⟨⟨rfl, rfl⟩, succCardM_spec omegaM_isCardinal⟩
  · intro hCH w P ω₁ ⟨⟨hw, hP⟩, hsc⟩
    subst hw; subst hP
    have hω₁ : ω₁ = succCardM (omegaM N) := succCardM_unique hsc (succCardM_spec omegaM_isCardinal)
    rwa [hω₁]

/-- Cantor's theorem inside `N ⊨ ZFC`: `|X| < |𝒫(X)|`. -/
theorem cantor_cardLtM (X : N) : CardLtM X (powersetM X) := by
  refine ⟨?_, ?_⟩
  · let f : N := mkFuncM X defFn1_singM
    have hmaps : ∀ x : N, x ∈ₘ X → singM x ∈ₘ powersetM X := fun x hx =>
      mem_powersetM.mpr fun z hz => (mem_singM.mp hz) ▸ hx
    have hf : IsFuncM f X (powersetM X) := isFuncM_mkFuncM defFn1_singM hmaps
    refine ⟨f, hf, fun a ha b hb hEq => ?_⟩
    rw [appM_mkFuncM defFn1_singM hmaps ha, appM_mkFuncM defFn1_singM hmaps hb] at hEq
    exact mem_singM.mp (hEq ▸ mem_singM.mpr rfl)
  · rintro ⟨f, hf, hsurj⟩
    -- Diagonal set `D = {x ∈ X | x ∉ f(x)}`:
    have hP : Def1 N (fun x => ¬ (x ∈ₘ (f ⬝ₘ x))) :=
      (Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM f).and Def2.mem)).not.iff_of_equiv fun x => by
        constructor
        · intro h hmem; exact h ⟨f ⬝ₘ x, rfl, hmem⟩
        · intro h ⟨y, hy, hmem⟩
          change f ⬝ₘ x = y at hy
          rw [← hy] at hmem
          exact h hmem
    let D : N := sepM X hP
    have hD_sub : D ∈ₘ powersetM X := mem_powersetM.mpr fun z hz => (mem_sepM hP).mp hz |>.1
    obtain ⟨x₀, hx₀X, hfx₀⟩ := hsurj D hD_sub
    have hmem : x₀ ∈ₘ D ↔ ¬ (x₀ ∈ₘ (f ⬝ₘ x₀)) := by
      rw [mem_sepM hP]; exact ⟨fun h => h.2, fun h => ⟨hx₀X, h⟩⟩
    rw [hfx₀] at hmem
    exact (hmem.mp (by by_contra h; exact h (hmem.mpr h))) (by by_contra h; exact h (hmem.mpr h))

/-- `ω₁ ≤ |𝒫(ω)|` inside any `N ⊨ ZFC`. -/
lemma succCardM_omega_le_powersetM :
    CardLeM (succCardM (omegaM N)) (powersetM (omegaM N)) := by
  have hlt : omegaM N ∈ₘ cardM (powersetM (omegaM N)) := by
    have h1 : cardM (omegaM N) ∈ₘ cardM (powersetM (omegaM N)) :=
      cardM_lt_iff.mpr (cantor_cardLtM (omegaM N))
    rwa [cardM_eq_self omegaM_isCardinal] at h1
  have hle : succCardM (omegaM N) ⊆ₘ cardM (powersetM (omegaM N)) := by
    have hcardP : IsCardinalM (cardM (powersetM (omegaM N))) := cardM_isCardinal (powersetM
      (omegaM N))
    rcases ord_trichotomy (succCardM_spec (M := N) (omegaM_isCardinal (M := N))).1.1 hcardP.1 with
      h | h | h
    · exact hcardP.1.1 _ h
    · rw [h]; exact subM_refl _
    · exfalso
      have hsub : cardM (powersetM (omegaM N)) ⊆ₘ omegaM N :=
        (succCardM_spec (M := N) (omegaM_isCardinal (M := N))).2.2.2 _ h hcardP
      exact mem_irreflM (M := N) (omegaM N) (hsub _ hlt)
  exact cardLeM_trans (cardLeM_of_subM hle) (cardLeM_of_cardEqM (cardM_cardEq _))

/-- Helper: image of a definable function has cardinality at most its domain. -/
lemma cardLeM_imageM (A : N) {f : N → N} (hf : DefFn1 N f) :
    CardLeM (imageM A hf) A := by
  have hmaps : ∀ a : N, a ∈ₘ A → f a ∈ₘ imageM A hf := fun a ha => (mem_imageM hf).mpr ⟨a, ha, rfl⟩
  exact cardLeM_of_surj (isFuncM_mkFuncM hf hmaps) fun y hy => by
    rcases (mem_imageM hf).mp hy with ⟨a, ha, rfl⟩
    exact ⟨a, ha, appM_mkFuncM hf hmaps ha⟩

private lemma cardLeM_sing_of_mem {x y A : N} (hy : y ∈ₘ A) : CardLeM (singM x) A := by
  have hf : IsFuncM (singM (opairM x y)) (singM x) A := by
    constructor
    · intro p hp
      rw [mem_singM.mp hp]
      exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hy⟩
    · intro a ha
      obtain rfl := mem_singM.mp ha
      exact ⟨y, hy, mem_singM.mpr rfl, fun z hz => (opairM_inj (mem_singM.mp hz)).2⟩
  exact ⟨_, hf, fun a ha b hb _ => (mem_singM.mp ha).trans (mem_singM.mp hb).symm⟩

/-- Cardinality of `defPowM X` is at most `κ` whenever `κ` is an infinite cardinal and `|X| ≤ κ`. -/
lemma cardLeM_defPowM {κ X : N} (hκ : IsInfCardinalM κ) (hX : CardLeM X κ) :
    CardLeM (defPowM X) κ := by
  have hω_le : CardLeM (omegaM N) κ := cardLeM_of_subM hκ.2
  have hnat3 : CardLeM (natToM N 3) κ :=
    cardLeM_trans (cardLeM_of_subM (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 3))) hω_le
  have hnat4 : CardLeM (natToM N 4) κ :=
    cardLeM_trans (cardLeM_of_subM (omegaM_isOrdinal.1 _ (natToM_mem_omegaM 4))) hω_le
  have hsing : CardLeM (singM (emptyM N)) κ := cardLeM_sing_of_mem (hκ.2 _ mem_omegaM_zero)
  have hins : CardLeM (insertM (emptyM N) X) κ := by
    have heq : insertM (emptyM N) X = singM (emptyM N) ∪ₘ X :=
      extM fun z => by rw [mem_insertM, mem_unionM, mem_singM]
    rw [heq]; exact cardLeM_union hκ hsing hX
  have hstage0 : CardLeM (stage0M X) κ := by
    have hdom : CardLeM (atomCodeSpace X) κ := by
      unfold atomCodeSpace
      exact cardLeM_prod hκ hnat3 (cardLeM_prod hκ hω_le (cardLeM_prod hκ hω_le (cardLeM_prod hκ
        hω_le hins)))
    exact cardLeM_trans (cardLeM_imageM (atomCodeSpace X) (DefFn2.fix_left defFn2_evalAtomCode X))
      hdom
  have hstep : ∀ S : N, CardLeM S κ → CardLeM (stageStepM X S) κ := fun S hS => by
    have hdom : CardLeM (natToM N 4 ×ₘ (S ×ₘ S)) κ :=
      cardLeM_prod hκ hnat4 (cardLeM_prod hκ hS hS)
    exact cardLeM_trans (cardLeM_imageM _ (DefFn2.fix_left defFn2_evalStepCode X)) hdom
  have hstage_le : ∀ k : N, k ∈ₘ omegaM N → CardLeM (stageSeqM X ⬝ₘ k) κ := by
    have hP : Def1 N (fun k => CardLeM (stageSeqM X ⬝ₘ k) κ) :=
      (Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM (stageSeqM X)).and
        (Def2.of_def1_right (Def1.of_def2_right κ (Def2.of_formula (cardLeF 0 1)))))).iff_of_equiv
          fun k => by
        simp only [realize_cardLeF_iff]
        exact ⟨fun ⟨y, hy, hle⟩ => hy ▸ hle, fun hle => ⟨stageSeqM X ⬝ₘ k, rfl, hle⟩⟩
    exact omegaM_ind hP (by rw [stageSeqM_zero]; exact hstage0)
      (fun k hk ih => by rw [stageSeqM_succ X hk]; exact hstep _ ih)
  have hran_le : CardLeM (ranM (stageSeqM X)) κ :=
    cardLeM_trans (cardLeM_of_surj (stageSeqM_isFunc X) fun y hy => by
      rcases mem_ranM.mp hy with ⟨k, hk⟩
      exact ⟨k, (opairM_mem_prodM.mp ((stageSeqM_isFunc X).1 _ hk)).1, appM_eq_of_mem
        (stageSeqM_isFunc X) hk⟩)
      hω_le
  have hrel_le : CardLeM (relDefM X) κ := by
    unfold relDefM
    refine cardLeM_sUnion hκ hran_le fun S hS => ?_
    rcases mem_ranM.mp hS with ⟨k, hk⟩
    have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp ((stageSeqM_isFunc X).1 _ hk)).1
    have hSeq : (stageSeqM X ⬝ₘ k) = S := appM_eq_of_mem (stageSeqM_isFunc X) hk
    exact hSeq ▸ hstage_le k hkω
  unfold defPowM
  refine cardLeM_trans (cardLeM_imageM _ _) (cardLeM_trans (cardLeM_of_subM fun z hz =>
    (mem_sepM _).mp hz |>.1) hrel_le)

/-- For every `α ∈ₘ succCardM (omegaM N)`, `|levelM α| ≤ ω`. -/
lemma cardLeM_L_M_countable :
    ∀ α : N, IsOrdinalM α → α ∈ₘ succCardM (omegaM N) → CardLeM (levelM α) (omegaM N) := by
  set ωN := omegaM N
  set ω₁N := succCardM ωN
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  have hP : Def1 N (fun α => α ∈ₘ ω₁N → CardLeM (levelM α) ωN) :=
    (Def1.mem_const ω₁N).imp
      ((Def1.ex_of_def2 (defFn1_L_M.and
        (Def2.of_def1_right (Def1.of_def2_right ωN (Def2.of_formula
          (cardLeF 0 1)))))).iff_of_equiv fun α => by
        simp only [realize_cardLeF_iff]
        exact ⟨fun ⟨y, hy, hle⟩ => hy ▸ hle, fun hle => ⟨levelM α, rfl, hle⟩⟩)
  refine fun α hα => ord_ind hP (fun γ hγ ih hγω₁ => ?_) α hα
  by_cases hγ0 : γ = emptyM N
  · rw [hγ0, L_M_zero]; exact cardLeM_of_subM (fun _ h => (notMem_emptyM _ h).elim)
  · by_cases hlim : IsLimitOrdM γ
    · rw [L_M_limit hlim]
      have hγ_cnt : CardLeM γ ωN := by
        have hc_lt : cardM γ ∈ₘ ω₁N := by
          rcases ord_trichotomy (cardM_isCardinal γ).1 (succCardM_spec omegaM_isCardinal).1.1 with
            h | h | h
          · exact h
          · exfalso
            have hle := cardM_sub_ord hγ
            rw [h] at hle
            exact mem_irreflM γ (hle _ hγω₁)
          · exfalso
            have hle := cardM_sub_ord hγ
            have h1 := (cardM_isCardinal γ).1.1 _ h
            exact mem_irreflM γ (hle _ (h1 _ hγω₁))
        have hle_ω : cardM γ ⊆ₘ ωN := (succCardM_spec omegaM_isCardinal).2.2.2 _ hc_lt
          (cardM_isCardinal γ)
        exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq γ))) (cardLeM_of_subM
          hle_ω)
      have himg_le : CardLeM (imageM γ defFn1_L_M) ωN :=
        cardLeM_trans (cardLeM_imageM γ defFn1_L_M) hγ_cnt
      refine cardLeM_sUnion hω_inf himg_le fun S hS => ?_
      rcases (mem_imageM defFn1_L_M).mp hS with ⟨β, hβγ, rfl⟩
      exact ih β hβγ ((succCardM_spec omegaM_isCardinal).1.1.1 γ hγω₁ β hβγ)
    · -- Successor ordinal `γ = succOrdM β`:
      have hex_pred : ∃ β : N, IsOrdinalM β ∧ γ = succOrdM β := by
        by_contra hno
        apply hlim
        refine ⟨hγ, ⟨emptyM N, ?_⟩, fun β hβγ => ?_⟩
        · rcases ord_trichotomy isOrdinalM_empty hγ with h | h | h
          · exact h
          · exact (hγ0 h.symm).elim
          · exact (notMem_emptyM _ h).elim
        · have hβ_ord : IsOrdinalM β := isOrdinalM_mem hγ hβγ
          have hs_le : succOrdM β ⊆ₘ γ := fun z hz => by
            rcases mem_succOrdM.mp hz with rfl | hzβ
            · exact hβγ
            · exact hγ.1 β hβγ z hzβ
          rcases (ord_sub_iff (isOrdinalM_succ hβ_ord) hγ).mp hs_le with hlt | heq
          · exact ⟨succOrdM β, hlt, mem_succOrdM.mpr (Or.inl rfl)⟩
          · exact (hno ⟨β, hβ_ord, heq.symm⟩).elim
      rcases hex_pred with ⟨β, hβ, rfl⟩
      rw [L_M_succ hβ]
      have hβ_lt : β ∈ₘ succOrdM β := mem_succOrdM.mpr (Or.inl rfl)
      exact cardLeM_defPowM hω_inf (ih β hβ_lt ((succCardM_spec omegaM_isCardinal).1.1.1 _ hγω₁ β
        hβ_lt))

/-- `|levelM ω₁| ≤ ω₁` inside any `N ⊨ ZFC`. -/
lemma cardLeM_L_M_omega1 :
    CardLeM (levelM (succCardM (omegaM N))) (succCardM (omegaM N)) := by
  set ωN := omegaM N
  set ω₁N := succCardM ωN
  have hω₁_card : IsCardinalM ω₁N := (succCardM_spec omegaM_isCardinal).1
  have hω₁_inf : IsInfCardinalM ω₁N := ⟨hω₁_card, hω₁_card.1.1 ωN (succCardM_spec
    omegaM_isCardinal).2.2.1⟩
  have hω₁_lim : IsLimitOrdM ω₁N := by
    refine ⟨hω₁_card.1, ⟨emptyM N, hω₁_inf.2 _ mem_omegaM_zero⟩, fun α hα => ?_⟩
    have hα_ord : IsOrdinalM α := isOrdinalM_mem hω₁_card.1 hα
    have hs_le : succOrdM α ⊆ₘ ω₁N := fun z hz => by
      rcases mem_succOrdM.mp hz with rfl | hzα
      · exact hα
      · exact hω₁_card.1.1 α hα z hzα
    rcases (ord_sub_iff (isOrdinalM_succ hα_ord) hω₁_card.1).mp hs_le with hlt | heq
    · exact ⟨succOrdM α, hlt, mem_succOrdM.mpr (Or.inl rfl)⟩
    · exfalso
      -- `ω₁N = succOrdM α` is impossible since `α` is infinite or finite:
      by_cases hα_fin : α ∈ₘ ωN
      · have hω_in : ωN ∈ₘ succOrdM α := heq ▸ (succCardM_spec omegaM_isCardinal).2.2.1
        rcases mem_succOrdM.mp hω_in with h1 | h1
        · exact mem_irreflM _ (h1 ▸ hα_fin)
        · exact mem_irreflM _ (omegaM_isOrdinal.1 α hα_fin ωN h1)
      · have hω_le_α : ωN ⊆ₘ α := by
          rcases ord_trichotomy omegaM_isOrdinal hα_ord with h | h | h
          · exact hα_ord.1 _ h
          · change omegaM N ⊆ₘ α; rw [h]; exact subM_refl _
          · exact (hα_fin h).elim
        have hEq : CardEqM (succOrdM α) α := by
          classical
          -- Map `α ↦ 0`, `k ∈ ω ↦ succ k`, `x ∈ α \ ω ↦ x`:
          let g : N → N := fun x => if x = α then emptyM N else if x ∈ₘ ωN then succOrdM x else x
          have hP : DefFn1 N g := by
            have h1 : Def2 N (fun x y =>
                (x = α ∧ y = emptyM N) ∨
                ((x ≠ α ∧ x ∈ₘ ωN) ∧ succOrdM x = y) ∨
                ((x ≠ α ∧ ¬ (x ∈ₘ ωN)) ∧ x = y)) :=
              ((Def2.of_def1_left (Def1.eq_const α)).and (Def2.of_def1_right (Def1.eq_const
                (emptyM N)))).or
              (((Def2.of_def1_left ((Def1.eq_const α).not.and (Def1.mem_const ωN))).and
                defFn1_succOrdM).or
               ((Def2.of_def1_left ((Def1.eq_const α).not.and (Def1.mem_const ωN).not)).and
                 Def2.eq))
            exact h1.iff_of_equiv fun x y => by
              dsimp only [g]
              by_cases hxa : x = α
              · simp [hxa, eq_comm]
              · by_cases hxω : x ∈ₘ ωN
                · simp [hxa, hxω]
                · simp [hxa, hxω]
          have hmaps : ∀ x : N, x ∈ₘ succOrdM α → g x ∈ₘ α := fun x hx => by
            dsimp only [g]
            split_ifs with h1 h2
            · exact hω_le_α _ mem_omegaM_zero
            · exact hω_le_α _ (mem_omegaM_succ h2)
            · rcases mem_succOrdM.mp hx with rfl | hxα
              · exact (h1 rfl).elim
              · exact hxα
          let f := mkFuncM (succOrdM α) hP
          have hf : IsFuncM f (succOrdM α) α := isFuncM_mkFuncM hP hmaps
          refine ⟨f, ⟨hf, fun a ha b hb hab => ?_⟩, fun y hy => ?_⟩
          · rw [appM_mkFuncM hP hmaps ha, appM_mkFuncM hP hmaps hb] at hab
            dsimp only [g] at hab
            by_cases haa : a = α <;> by_cases hba : b = α
            · exact haa.trans hba.symm
            · simp only [haa, hba, ↓reduceIte] at hab
              by_cases hbω : b ∈ₘ ωN
              · simp only [hbω, ↓reduceIte] at hab
                exact (notMem_emptyM b (hab ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
              · simp only [hbω, ↓reduceIte] at hab
                exact (hbω (hab ▸ mem_omegaM_zero)).elim
            · simp only [haa, hba, ↓reduceIte] at hab
              by_cases haω : a ∈ₘ ωN
              · simp only [haω, ↓reduceIte] at hab
                exact (notMem_emptyM a (hab.symm ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
              · simp only [haω, ↓reduceIte] at hab
                exact (haω (hab.symm ▸ mem_omegaM_zero)).elim
            · simp only [haa, hba, ↓reduceIte] at hab
              by_cases haω : a ∈ₘ ωN <;> by_cases hbω : b ∈ₘ ωN
              · simp only [haω, hbω, ↓reduceIte] at hab
                exact succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal haω) (isOrdinalM_mem
                  omegaM_isOrdinal hbω) hab
              · simp only [haω, hbω, ↓reduceIte] at hab
                exact (hbω (hab ▸ mem_omegaM_succ haω)).elim
              · simp only [haω, hbω, ↓reduceIte] at hab
                exact (haω (hab.symm ▸ mem_omegaM_succ hbω)).elim
              · simp only [haω, hbω, ↓reduceIte] at hab; exact hab
          · by_cases hy0 : y = emptyM N
            · exact ⟨α, mem_succOrdM.mpr (Or.inl rfl), by
                rw [appM_mkFuncM hP hmaps (mem_succOrdM.mpr (Or.inl rfl))]; simp [g, hy0]⟩
            · by_cases hyω : y ∈ₘ ωN
              · have hex : ∃ k : N, k ∈ₘ ωN ∧ y = succOrdM k := by
                  have hQ : Def1 N (fun z => z ≠ emptyM N → ∃ k : N, k ∈ₘ ωN ∧ z = succOrdM k) :=
                    (Def1.eq_const (emptyM N)).not.imp
                      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const ωN)).and
                        (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
                  exact omegaM_ind hQ (fun h => (h rfl).elim) (fun k hk _ _ => ⟨k, hk,
                    rfl⟩) y hyω hy0
                rcases hex with ⟨k, hkω, rfl⟩
                have hkα : k ∈ₘ α := hω_le_α k hkω
                have hkne : k ≠ α := fun h => mem_irreflM α (h ▸ hkα)
                exact ⟨k, mem_succOrdM.mpr (Or.inr hkα), by
                  rw [appM_mkFuncM hP hmaps (mem_succOrdM.mpr (Or.inr hkα))]; simp [g, hkne, hkω]⟩
              · have hyne : y ≠ α := fun h => mem_irreflM α (h ▸ hy)
                exact ⟨y, mem_succOrdM.mpr (Or.inr hy), by
                  rw [appM_mkFuncM hP hmaps (mem_succOrdM.mpr (Or.inr hy))]; simp [g, hyne, hyω]⟩
        exact hω₁_card.2 α hα (cardEqM_symm (heq ▸ hEq))
  rw [L_M_limit hω₁_lim]
  have himg_le : CardLeM (imageM ω₁N defFn1_L_M) ω₁N := cardLeM_imageM ω₁N defFn1_L_M
  refine cardLeM_sUnion hω₁_inf himg_le fun S hS => ?_
  rcases (mem_imageM defFn1_L_M).mp hS with ⟨α, hα, rfl⟩
  exact cardLeM_trans (cardLeM_L_M_countable α (isOrdinalM_mem hω₁_card.1 hα) hα)
    (cardLeM_of_subM hω₁_inf.2)

end CHRealize

/-! ### 2. Condensation Argument in `LModel M`: `powersetM ω ⊆ₘ levelM ω₁` -/

section CHInL

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

local instance : LModel M ⊨ ZFC := LModel_models_ZFC

/-- Absoluteness of `realizeInM` between `LModel M` and `M`. -/
private lemma realizeInM_LModel_iff (A : LModel M) :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) (xs : Fin n → LModel M),
      realizeInM A φ xs ↔ realizeInM A.val φ (fun i => (xs i).val)
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
      simp only [realizeInM, realizeInP]
      cases t₁ with
      | func f _ => exact f.elim
      | var v₁ => cases v₁ with
        | inl e => exact e.elim
        | inr i₁ => cases t₂ with
          | func f _ => exact f.elim
          | var v₂ => cases v₂ with
            | inl e => exact e.elim
            | inr i₂ => exact Subtype.ext_iff
  | _, .rel (l := 0) r _, _ => PEmpty.elim r
  | _, .rel (l := 1) r _, _ => PEmpty.elim r
  | _, .rel (l := 2) _ ts, xs => by
      simp only [realizeInM, realizeInP]
      cases h0 : ts 0 with
      | func f _ => exact f.elim
      | var v₀ => cases v₀ with
        | inl e => exact e.elim
        | inr i₀ => cases h1 : ts 1 with
          | func f _ => exact f.elim
          | var v₁ => cases v₁ with
            | inl e => exact e.elim
            | inr i₁ => simp only [termVarIdx, LModel_mem_iff]
  | _, .rel (l := _ + 3) r _, _ => PEmpty.elim r
  | _, .imp φ ψ, xs =>
      imp_congr (realizeInM_LModel_iff A φ xs) (realizeInM_LModel_iff A ψ xs)
  | _, .all φ, xs => by
      simp only [realizeInM, realizeInP, LModel_mem_iff]
      constructor
      · intro h a ha
        have haL : InL a := InL_trans A.property ha
        have h1 := (realizeInM_LModel_iff A φ (Fin.snoc (α := fun _ => LModel M) xs ⟨a, haL⟩)).mp
          (h ⟨a, haL⟩ ha)
        have hv : (fun i : Fin (_ + 1) => (Fin.snoc (α := fun _ => LModel M) xs ⟨a, haL⟩ i).val) =
            Fin.snoc (α := fun _ => M) (fun i => (xs i).val) a := by
          funext i; cases i using Fin.lastCases <;> simp
        rwa [hv] at h1
      · intro h a ha
        have h1 := h a.val ha
        refine (realizeInM_LModel_iff A φ (Fin.snoc (α := fun _ => LModel M) xs a)).mpr ?_
        have hv : (fun i : Fin (_ + 1) => (Fin.snoc (α := fun _ => LModel M) xs a i).val) =
            Fin.snoc (α := fun _ => M) (fun i => (xs i).val) a.val := by
          funext i; cases i using Fin.lastCases <;> simp
        rwa [hv]

private lemma LModel_isTransitiveM_iff (T : LModel M) : IsTransitiveM T ↔ IsTransitiveM T.val := by
  constructor
  · intro h x hx y hy
    exact h ⟨x, InL_trans T.property hx⟩ hx ⟨y, InL_trans (InL_trans T.property hx) hy⟩ hy
  · intro h x hx y hy; exact h x.val hx y.val hy

private lemma LModel_isOrdinalM_iff (α : LModel M) : IsOrdinalM α ↔ IsOrdinalM α.val := by
  constructor
  · intro h
    refine ⟨(LModel_isTransitiveM_iff α).mp h.1, fun x hx => h.2.1 ⟨x, InL_trans α.property hx⟩ hx,
      fun x hx y hy z hz h1 h2 =>
        h.2.2.1 ⟨x, InL_trans α.property hx⟩ hx ⟨y, InL_trans α.property hy⟩ hy
          ⟨z, InL_trans α.property hz⟩ hz h1 h2,
      fun x hx y hy => ?_⟩
    rcases h.2.2.2 ⟨x, InL_trans α.property hx⟩ hx ⟨y, InL_trans α.property hy⟩ hy with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (congrArg Subtype.val h2))
    · exact Or.inr (Or.inr h3)
  · intro h
    refine ⟨(LModel_isTransitiveM_iff α).mpr h.1, fun x hx => h.2.1 x.val hx,
      fun x hx y hy z hz h1 h2 => h.2.2.1 x.val hx y.val hy z.val hz h1 h2,
      fun x hx y hy => ?_⟩
    rcases h.2.2.2 x.val hx y.val hy with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · exact Or.inr (Or.inr h3)

private lemma LModel_isWellOrderM {U R : LModel M} (h : IsWellOrderM U.val R.val) : IsWellOrderM U R
  := by
  have hsing : ∀ x : LModel M, (singM x).val = singM x.val := fun x =>
    extM fun z => by
      rw [mem_singM]
      exact ⟨fun hz => by
        have h1 : (⟨z, InL_trans (singM x).property hz⟩ : LModel M) ∈ₘ singM x := hz
        exact congrArg Subtype.val (mem_singM.mp h1),
       fun hz => by
        subst hz
        exact (mem_singM (M := LModel M)).mpr rfl⟩
  have hpr : ∀ x y : LModel M, (pairM x y).val = pairM x.val y.val := fun x y =>
    extM fun z => by
      rw [mem_pairM]
      exact ⟨fun hz => by
        have h1 : (⟨z, InL_trans (pairM x y).property hz⟩ : LModel M) ∈ₘ pairM x y := hz
        rcases mem_pairM.mp h1 with h2 | h2
        · exact Or.inl (congrArg Subtype.val h2)
        · exact Or.inr (congrArg Subtype.val h2),
       fun hz => by
        rcases hz with rfl | rfl
        · exact (mem_pairM (M := LModel M)).mpr (Or.inl rfl)
        · exact (mem_pairM (M := LModel M)).mpr (Or.inr rfl)⟩
  have hpair : ∀ a b : LModel M, (opairM a b).val = opairM a.val b.val := fun a b => by
    simp only [opairM, hpr, hsing]
  refine ⟨fun p hp => ?_, fun a ha => ?_, fun a b c ha hb hc h1 h2 => ?_, fun a b ha hb => ?_,
    fun S hSU ⟨a, haS⟩ => ?_⟩
  · rcases mem_prodM.mp (h.1 p.val hp) with ⟨x, hxU, y, hyU, hpeq⟩
    let xl : LModel M := ⟨x, InL_trans U.property hxU⟩
    let yl : LModel M := ⟨y, InL_trans U.property hyU⟩
    exact mem_prodM.mpr ⟨xl, hxU, yl, hyU, Subtype.ext (hpeq.trans (hpair xl yl).symm)⟩
  · intro hlt; exact h.2.1 a.val ha ((hpair a a) ▸ hlt)
  · rw [LModel_mem_iff, hpair] at h1 h2 ⊢; exact h.2.2.1 a.val b.val c.val ha hb hc h1 h2
  · rcases h.2.2.2.1 a.val b.val ha hb with h1 | h2 | h3
    · exact Or.inl (by rwa [LModel_mem_iff, hpair])
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · exact Or.inr (Or.inr (by rwa [LModel_mem_iff, hpair]))
  · obtain ⟨m, hmS, hmMin⟩ :=
      h.2.2.2.2 S.val (fun x hx => hSU ⟨x, InL_trans S.property hx⟩ hx) ⟨a.val, haS⟩
    let ml : LModel M := ⟨m, InL_trans S.property hmS⟩
    refine ⟨ml, hmS, fun b hb => ?_⟩
    rcases hmMin b.val hb with hEq | hlt
    · exact Or.inl (Subtype.ext hEq)
    · exact Or.inr (by rwa [LModel_mem_iff, hpair])

/-- Every subset of `ω` in `LModel M` belongs to `levelM (succCardM (omegaM (LModel M)))`. -/
theorem powersetM_omega_sub_L_omega1 :
    powersetM (omegaM (LModel M)) ⊆ₘ levelM (succCardM (omegaM (LModel M))) := by
  set ωN : LModel M := omegaM (LModel M)
  set ω₁N : LModel M := succCardM ωN
  have hω_inf : IsInfCardinalM ωN := ⟨omegaM_isCardinal, subM_refl ωN⟩
  have hω₁_card : IsCardinalM ω₁N := (succCardM_spec omegaM_isCardinal).1
  intro x hxP
  have hx_sub : x ⊆ₘ ωN := mem_powersetM.mp hxP
  -- 1. Reflect `{axExt, levelExistsSentence, veqLSentence, successorExistsSentence}` to a
  -- transitive `U = levelM θ` containing `ωN` and
  -- `x`:
  let flist : List (Σ k, ZFCLanguage.BoundedFormula Empty (k + 1)) :=
    allSubformulas axExt ++ allSubformulas levelExistsSentence ++ allSubformulas veqLSentence ++
      allSubformulas successorExistsSentence
  have hord_max : ∀ a b : M, IsOrdinalM a → IsOrdinalM b →
      ∃ c : M, IsOrdinalM c ∧ a ⊆ₘ c ∧ b ⊆ₘ c := fun a b ha hb => by
    rcases ord_trichotomy ha hb with hlt | rfl | hgt
    · exact ⟨b, hb, hb.1 a hlt, subM_refl b⟩
    · exact ⟨a, ha, subM_refl a, subM_refl a⟩
    · exact ⟨a, ha, subM_refl a, ha.1 b hgt⟩
  obtain ⟨α₀, hα₀, hx_le, hω_le⟩ := hord_max (birthL x.val) (birthL ωN.val)
    (birthL_spec x.property).1 (birthL_spec ωN.property).1
  obtain ⟨θ, hθ_lim, hα₀_lt, hrefl⟩ := levy_reflection_L flist hα₀
  have hθ_ord : IsOrdinalM θ := hθ_lim.1
  have hx_in_Lθ : x.val ∈ₘ levelM θ :=
    L_M_mono (birthL_spec x.property).1 hθ_ord (subM_trans hx_le (hθ_ord.1 α₀ hα₀_lt)) _
      (birthL_spec x.property).2
  have hω_in_Lθ : ωN.val ∈ₘ levelM θ :=
    L_M_mono (birthL_spec ωN.property).1 hθ_ord (subM_trans hω_le (hθ_ord.1 α₀ hα₀_lt)) _
      (birthL_spec ωN.property).2
  let U : LModel M := ⟨levelM θ, ⟨succOrdM θ, isOrdinalM_succ hθ_ord, L_M_mem_succ hθ_ord⟩⟩
  let RU : LModel M := ⟨levelOrderM θ, InL_woL_M hθ_ord⟩
  have hWO_U : IsWellOrderM U RU := LModel_isWellOrderM (woL_M_isWellOrder hθ_ord)
  have hU_tr : IsTransitiveM U := (LModel_isTransitiveM_iff U).mpr (L_M_isTransitive hθ_ord)
  have hωU : ωN ⊆ₘ U := hU_tr ωN hω_in_Lθ
  have hxU : x ∈ₘ U := hx_in_Lθ
  have hU_abs : ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n),
      (∀ p ∈ allSubformulas φ, p ∈ flist) →
      ∀ xs : Fin n → LModel M, (∀ i, xs i ∈ₘ U) →
      (realizeInM U φ xs ↔ φ.Realize Empty.elim xs) := fun φ hsub xs hxs => by
    rw [realizeInM_LModel_iff U φ xs, hrefl φ hsub (fun i => (xs i).val) hxs,
        ← realize_subStructure InL φ xs]
  have hU_abs_sent : ∀ (φ : ZFCLanguage.Sentence),
      (∀ p ∈ allSubformulas φ, p ∈ flist) →
      (LModel M ⊨ φ) → realizeInM U φ Fin.elim0 := fun φ hsub hφ => by
    have hφ' : BoundedFormula.Realize (M := LModel M) φ Empty.elim Fin.elim0 := by
      rw [Sentence.Realize, Formula.Realize] at hφ
      rwa [Subsingleton.elim default Empty.elim] at hφ
    exact (hU_abs φ hsub Fin.elim0 (fun i => i.elim0)).mpr hφ'
  have hU_axExt : realizeInM U axExt Fin.elim0 :=
    hU_abs_sent axExt (fun p hp => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hp)))
      (@LModel_models_axExt M _ hM)
  have hU_ex : realizeInM U levelExistsSentence Fin.elim0 :=
    hU_abs_sent levelExistsSentence (fun p hp => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hp)))
      (@LModel_models_σ_L_ex M _ hM)
  have hU_veq : realizeInM U veqLSentence Fin.elim0 :=
    hU_abs_sent veqLSentence (fun p hp => List.mem_append_left _ (List.mem_append_right _ hp))
      (@LModel_models_σ_VeqL M _ hM)
  have hU_succ : realizeInM U successorExistsSentence Fin.elim0 :=
    hU_abs_sent successorExistsSentence (fun p hp => List.mem_append_right _ hp)
      (@LModel_models_σ_succ M _ hM)
  -- 2. Build a countable Skolem hull `H ⊆ U` containing `insertM x ωN` and reflecting `{axExt,
  -- levelExistsSentence, veqLSentence, successorExistsSentence}`:
  have hd₀_in : emptyM (LModel M) ∈ₘ U := hωU _ mem_omegaM_zero
  let opsList : List (LModel M) :=
    skolemOpsList (emptyM (LModel M)) hWO_U axExt ++
    skolemOpsList (emptyM (LModel M)) hWO_U levelExistsSentence ++
    skolemOpsList (emptyM (LModel M)) hWO_U veqLSentence ++
    skolemOpsList (emptyM (LModel M)) hWO_U successorExistsSentence
  let Ops : LModel M := listToSetM opsList
  have hOps_alg : IsAlgOpsM U Ops := fun f hf => by
    have hmem := mem_listToSetM.mp hf
    rcases List.mem_append.mp hmem with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact isAlgOpsM_skolemOpsList (emptyM (LModel M)) hWO_U hd₀_in axExt f h1
        · exact isAlgOpsM_skolemOpsList (emptyM (LModel M)) hWO_U hd₀_in levelExistsSentence f h2
      · exact isAlgOpsM_skolemOpsList (emptyM (LModel M)) hWO_U hd₀_in veqLSentence f h3
    · exact isAlgOpsM_skolemOpsList (emptyM (LModel M)) hWO_U hd₀_in successorExistsSentence f h4
  have hOps_cnt : CardLeM Ops ωN := by
    have hlt : cardM Ops ∈ₘ ωN := isFiniteM_iff_cardM_mem_omegaM.mp (isFiniteM_listToSetM opsList)
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Ops)))
      (cardLeM_of_subM (omegaM_isOrdinal.1 _ hlt))
  let A : LModel M := insertM x ωN
  have hAU : A ⊆ₘ U := fun z hz => by
    rcases mem_insertM.mp hz with rfl | hzω
    · exact hxU
    · exact hωU z hzω
  have hA_cnt : CardLeM A ωN := by
    have heq : A = singM x ∪ₘ ωN := extM fun z => by rw [mem_insertM, mem_unionM, mem_singM]
    have hsing : CardLeM (singM x) ωN := cardLeM_sing_of_mem mem_omegaM_zero
    rw [heq]; exact cardLeM_union hω_inf hsing (cardLeM_refl ωN)
  let H : LModel M := hullM U Ops A
  have hH_cnt : CardLeM H ωN := cardLeM_hullM hω_inf hOps_alg hOps_cnt hA_cnt
  have hA_H : A ⊆ₘ H := fun z hz => subM_hullM z (mem_interM.mpr ⟨hz, hAU z hz⟩)
  have hω_H : ωN ⊆ₘ H := fun z hz => hA_H z (mem_insertM.mpr (Or.inr hz))
  have hx_H : x ∈ₘ H := hA_H x (mem_insertM.mpr (Or.inl rfl))
  have hH_axExt : realizeInM H axExt Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg axExt
      (hasSkolemOpsFor_of_sub (emptyM (LModel M)) hWO_U axExt fun f hf =>
        mem_listToSetM.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          hf))))
      Fin.elim0 (fun k => k.elim0)).mpr hU_axExt
  have hH_ex : realizeInM H levelExistsSentence Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg levelExistsSentence
      (hasSkolemOpsFor_of_sub (emptyM (LModel M)) hWO_U levelExistsSentence fun f hf =>
        mem_listToSetM.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right
          _ hf))))
      Fin.elim0 (fun k => k.elim0)).mpr hU_ex
  have hH_veq : realizeInM H veqLSentence Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg veqLSentence
      (hasSkolemOpsFor_of_sub (emptyM (LModel M)) hWO_U veqLSentence fun f hf =>
        mem_listToSetM.mpr (List.mem_append_left _ (List.mem_append_right _ hf)))
      Fin.elim0 (fun k => k.elim0)).mpr hU_veq
  have hH_succ : realizeInM H successorExistsSentence Fin.elim0 :=
    (tarski_vaught_hull (emptyM (LModel M)) hWO_U hd₀_in hOps_alg successorExistsSentence
      (hasSkolemOpsFor_of_sub (emptyM (LModel M)) hWO_U successorExistsSentence fun f hf =>
        mem_listToSetM.mpr (List.mem_append_right _ hf))
      Fin.elim0 (fun k => k.elim0)).mpr hU_succ
  -- 3. Mostowski collapse `π : H ≃ T` inside `LModel M`:
  have hH_ext : IsExtensionalM H := by
    intro a ha b hb hab
    have h1 := hH_axExt
    simp only [axExt, realizeInM, realizeInP, subF, ballF, memF, eqF, z0, z1] at h1
    exact h1 a ha b hb fun hnot => hnot
      (fun z hz hza => (hab z hz).mp hza)
      (fun z hz hzb => (hab z hz).mpr hzb)
  obtain ⟨T, π, hT_tr, hπ_bij, hπ_iso, hπ_mem⟩ := mostowski_collapse hH_ext
  have hT_cnt : CardLeM T ωN := cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm ⟨π, hπ_bij⟩)) hH_cnt
  -- Show `π` fixes every element of `ωN` (by strong `ord_ind`), hence fixes `x`!
  have hπ_fix_ω : ∀ k : LModel M, IsOrdinalM k → k ∈ₘ ωN → (π ⬝ₘ k) = k := by
    have hP : Def1 (LModel M) (fun k => k ∈ₘ ωN → (π ⬝ₘ k) = k) :=
      (Def1.mem_const ωN).imp (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM π) Def2.eq)
    refine fun k hk => ord_ind hP (fun α hα ih hαω => ?_) k hk
    apply extM; intro y
    rw [hπ_mem α (hω_H α hαω)]
    constructor
    · rintro ⟨z, _, hzα, rfl⟩
      have hzω : z ∈ₘ ωN := omegaM_isOrdinal.1 α hαω z hzα
      rwa [ih z hzα hzω]
    · intro hyα
      have hyω : y ∈ₘ ωN := omegaM_isOrdinal.1 α hαω y hyα
      exact ⟨y, hω_H y hyω, hyα, ih y hyα hyω⟩
  have hπ_fix_x : (π ⬝ₘ x) = x := by
    apply extM; intro y
    rw [hπ_mem x hx_H]
    constructor
    · rintro ⟨z, _, hzx, rfl⟩
      have hzω : z ∈ₘ ωN := hx_sub z hzx
      rwa [hπ_fix_ω z (isOrdinalM_mem omegaM_isOrdinal hzω) hzω]
    · intro hyx
      have hyω : y ∈ₘ ωN := hx_sub y hyx
      exact ⟨y, hω_H y hyω, hyx, hπ_fix_ω y (isOrdinalM_mem omegaM_isOrdinal hyω) hyω⟩
  have hx_in_T : x ∈ₘ T := hπ_fix_x ▸ appM_mem hπ_bij.1.1 hx_H
  -- 4. Transfer `{levelExistsSentence, veqLSentence, successorExistsSentence}` from `H` to `T`
  -- and apply `condensation_L` in `LModel
  -- M`!
  have hπ_iso' : ∀ x y : LModel M, x ∈ₘ H → y ∈ₘ H → (x ∈ₘ y ↔ (π ⬝ₘ x) ∈ₘ (π ⬝ₘ y)) :=
    fun x y hx hy => hπ_iso x hx y hy
  have hT_ex : realizeInM T levelExistsSentence Fin.elim0 := by
    have := realizeInM_iso hπ_bij hπ_iso' levelExistsSentence Fin.elim0 (fun i => i.elim0)
    have heq : (fun i : Fin 0 => π ⬝ₘ Fin.elim0 i) = Fin.elim0 := funext fun i => i.elim0
    rw [heq] at this; exact this.mp hH_ex
  have hT_veq : realizeInM T veqLSentence Fin.elim0 := by
    have := realizeInM_iso hπ_bij hπ_iso' veqLSentence Fin.elim0 (fun i => i.elim0)
    have heq : (fun i : Fin 0 => π ⬝ₘ Fin.elim0 i) = Fin.elim0 := funext fun i => i.elim0
    rw [heq] at this; exact this.mp hH_veq
  have hT_succ : realizeInM T successorExistsSentence Fin.elim0 := by
    have := realizeInM_iso hπ_bij hπ_iso' successorExistsSentence Fin.elim0 (fun i => i.elim0)
    have heq : (fun i : Fin 0 => π ⬝ₘ Fin.elim0 i) = Fin.elim0 := funext fun i => i.elim0
    rw [heq] at this; exact this.mp hH_succ
  obtain ⟨hγ_ord, _, hTeq, _⟩ := condensation_L (M := LModel M) hT_tr hT_ex hT_veq hT_succ
  set γ : LModel M := sepM T def1_isOrdinalM
  have hγ_sub_T : γ ⊆ₘ T := fun z hz => (mem_sepM def1_isOrdinalM).mp hz |>.1
  have hγ_cnt : CardLeM γ ωN := cardLeM_trans (cardLeM_of_subM hγ_sub_T) hT_cnt
  have hγ_lt_ω₁ : γ ∈ₘ ω₁N := by
    rcases ord_trichotomy hγ_ord hω₁_card.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hle : CardLeM ω₁N ωN := heq ▸ hγ_cnt
      exact not_cardLeM_of_ord_lt hω₁_card (succCardM_spec omegaM_isCardinal).2.2.1 hle
    · exfalso
      have hle : CardLeM ω₁N ωN := cardLeM_trans (cardLeM_of_subM (hγ_ord.1 _ hgt)) hγ_cnt
      exact not_cardLeM_of_ord_lt hω₁_card (succCardM_spec omegaM_isCardinal).2.2.1 hle
  have hx_Lγ : x ∈ₘ levelM γ := hTeq ▸ hx_in_T
  exact L_M_mono hγ_ord hω₁_card.1 (hω₁_card.1.1 γ hγ_lt_ω₁) x hx_Lγ

/-- **Gödel's Theorem (`L ⊨ CH`)**: `LModel M` satisfies `chSentence`. -/
theorem LModel_models_CH : LModel M ⊨ chSentence := by
  rw [models_CH_iff]
  have hle : CardLeM (powersetM (omegaM (LModel M))) (succCardM (omegaM (LModel M))) :=
    cardLeM_trans (cardLeM_of_subM (powersetM_omega_sub_L_omega1 (M := M)))
      (cardLeM_L_M_omega1 (N := LModel M))
  exact cardLeM_antisymm hle (succCardM_omega_le_powersetM (N := LModel M))

/-- Relative consistency of `ZFC + CH`: `Con(ZFC) → Con(ZFC + chSentence)`. -/
theorem CH_consistent : Consistent ZFC → Consistent (insert chSentence ZFC) := by
  rintro ⟨M⟩
  have : Nonempty (LModel M) := ⟨⟨emptyM M, InL_empty⟩⟩
  have : LModel M ⊨ ZFC := LModel_models_ZFC
  have : LModel M ⊨ insert chSentence ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact LModel_models_CH (M := M)
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert chSentence ZFC) (LModel M)

end CHInL

end Constructible
end Erdos1127
