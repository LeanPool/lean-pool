/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Forcing.Names

/-!
# Internal Kunen Weak Forcing, Quotient Extension `M^ℙ/G`, Definability & Truth Lemma

For an arbitrary model `M ⊨ ZFC` (with no well-foundedness assumption) and an internal forcing
preorder `ℙ : ForcingPoset M`, this module builds:

1. **Atomic weak forcing** `ForcesEq ℙ p σ τ` and `ForcesMem ℙ p σ τ` via a single-stage
   transfinite recursion `eqStage ℙ α`, together with definability (`def3_forcesEq`,
   `def3_forcesMem`), strengthening, dense-closure, equivalence-relation properties, and
   membership congruence.
2. **Full Kunen weak forcing** `Forces ℙ p φ xs` for every `φ : ZFCLanguage.BoundedFormula Empty n`,
   together with strengthening (`forces_le`), dense-closure (`forces_dense`), congruence
   (`forces_congr`), and the **Definability Lemma** (`definable_forces`).
3. **Quotient generic extension** `ForcingExt ℙ G hG` (`M^ℙ/G`) as an `ZFCLanguage.Structure`
   (automatically `Countable` when `M` is `Countable`), the **Truth Lemma** (`truth_lemma`),
   the **Name-Membership Lemma** (`memG_iff`), and the canonical transitive ground-model
   embedding `embedG ℙ G hG : M → ForcingExt ℙ G hG`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Forcing

open ZFCLanguage Model

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]
variable (ℙ : ForcingPoset M)

/-! ### 1. Atomic Weak Forcing `ForcesEq` and `ForcesMem` -/

/-- One-sided atomic equality clause relative to a previous-stage relation `Prev`:
for every `⟨σ', s⟩ ∈ₘ σ` and every `q ≤ p, s`, there exist `r ≤ q` and `⟨τ', t⟩ ∈ₘ τ`
with `r ≤ t` and `⟨r, ⟨σ', τ'⟩⟩ ∈ₘ Prev`. -/
def EqHalfM (Prev p σ τ : M) : Prop :=
  ∀ σ' s : M, opairM σ' s ∈ₘ σ →
    ∀ q : M, ple ℙ q p → ple ℙ q s →
      ∃ r τ' t : M, ple ℙ r q ∧ opairM τ' t ∈ₘ τ ∧ ple ℙ r t ∧ opairM r (opairM σ' τ') ∈ₘ Prev

lemma def4_eqHalfM :
    Definable M (fun xs : Fin 4 → M => EqHalfM ℙ (xs 0) (xs 1) (xs 2) (xs 3)) := by
  -- Variables: `0=Prev, 1=p, 2=σ, 3=τ, 4=σ', 5=s, 6=q, 7=r, 8=τ', 9=t`.
  have h10_inPrev : Definable M (fun as : Fin 10 → M => opairM (as 7) (opairM (as 4) (as 8)) ∈ₘ as
    0) := by
    have h11 : Definable M (fun bs : Fin 11 → M =>
        opairM (bs 4) (bs 8) = bs 10 ∧ opairM (bs 7) (bs 10) ∈ₘ bs 0) :=
      (Definable.iff_of_equiv (fun bs => by simp)
        (Definable.reindex (g := (![4, 8, 10] : Fin 3 → Fin 11)) defFn2_opairM)).and
      (Definable.iff_of_equiv (fun bs => by simp)
        (Definable.reindex (g := (![0, 7, 10] : Fin 3 → Fin 11)) def3_mem_opairM))
    exact (Definable.ex h11).iff_of_equiv fun as => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨pr, hpr, hm⟩ => hpr ▸ hm, fun h => ⟨opairM (as 4) (as 8), rfl, h⟩⟩
  have h10 : Definable M (fun as : Fin 10 → M =>
      ple ℙ (as 7) (as 6) ∧ opairM (as 8) (as 9) ∈ₘ as 3 ∧ ple ℙ (as 7) (as 9) ∧
      opairM (as 7) (opairM (as 4) (as 8)) ∈ₘ as 0) :=
    (Definable.iff_of_equiv (fun as => by simp)
      (Definable.reindex (g := (![7, 6] : Fin 2 → Fin 10)) (def2_ple ℙ))).and
    ((Definable.iff_of_equiv (fun as => by simp)
      (Definable.reindex (g := (![3, 8, 9] : Fin 3 → Fin 10)) def3_mem_opairM)).and
    ((Definable.iff_of_equiv (fun as => by simp)
      (Definable.reindex (g := (![7, 9] : Fin 2 → Fin 10)) (def2_ple ℙ))).and h10_inPrev))
  have h9 : Definable M (fun as : Fin 9 → M =>
      ∃ t : M, ple ℙ (as 7) (as 6) ∧ opairM (as 8) t ∈ₘ as 3 ∧ ple ℙ (as 7) t ∧
      opairM (as 7) (opairM (as 4) (as 8)) ∈ₘ as 0) :=
    (Definable.ex h10).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
  have h8 : Definable M (fun as : Fin 8 → M =>
      ∃ τ' t : M, ple ℙ (as 7) (as 6) ∧ opairM τ' t ∈ₘ as 3 ∧ ple ℙ (as 7) t ∧
      opairM (as 7) (opairM (as 4) τ') ∈ₘ as 0) :=
    (Definable.ex h9).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
  have h7_ex : Definable M (fun as : Fin 7 → M =>
      ∃ r τ' t : M, ple ℙ r (as 6) ∧ opairM τ' t ∈ₘ as 3 ∧ ple ℙ r t ∧
      opairM r (opairM (as 4) τ') ∈ₘ as 0) :=
    (Definable.ex h8).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
  have h7 : Definable M (fun as : Fin 7 → M =>
      (opairM (as 4) (as 5) ∈ₘ as 2 ∧ ple ℙ (as 6) (as 1) ∧ ple ℙ (as 6) (as 5)) →
      ∃ r τ' t : M, ple ℙ r (as 6) ∧ opairM τ' t ∈ₘ as 3 ∧ ple ℙ r t ∧
      opairM r (opairM (as 4) τ') ∈ₘ as 0) :=
    ((Definable.iff_of_equiv (fun as => by simp)
        (Definable.reindex (g := (![2, 4, 5] : Fin 3 → Fin 7)) def3_mem_opairM)).and
      ((Definable.iff_of_equiv (fun as => by simp)
        (Definable.reindex (g := (![6, 1] : Fin 2 → Fin 7)) (def2_ple ℙ))).and
      (Definable.iff_of_equiv (fun as => by simp)
        (Definable.reindex (g := (![6, 5] : Fin 2 → Fin 7)) (def2_ple ℙ))))).imp h7_ex
  have h6 : Definable M (fun as : Fin 6 → M =>
      opairM (as 4) (as 5) ∈ₘ as 2 → ∀ q : M, ple ℙ q (as 1) → ple ℙ q (as 5) →
      ∃ r τ' t : M, ple ℙ r q ∧ opairM τ' t ∈ₘ as 3 ∧ ple ℙ r t ∧
      opairM r (opairM (as 4) τ') ∈ₘ as 0) :=
    (Definable.all h7).iff_of_equiv fun as => by
      simp only [Fin.snoc]
      exact ⟨fun h h1 q h2 h3 => h q ⟨h1, h2, h3⟩, fun h q ⟨h1, h2, h3⟩ => h h1 q h2 h3⟩
  have h5 : Definable M (fun as : Fin 5 → M =>
      ∀ s : M, opairM (as 4) s ∈ₘ as 2 → ∀ q : M, ple ℙ q (as 1) → ple ℙ q s →
      ∃ r τ' t : M, ple ℙ r q ∧ opairM τ' t ∈ₘ as 3 ∧ ple ℙ r t ∧
      opairM r (opairM (as 4) τ') ∈ₘ as 0) :=
    (Definable.all h6).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
  exact (Definable.all h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl

/-- Symmetric two-sided atomic equality clause for a triple `x = opairM p (opairM σ τ)`. -/
def EqPairPred (Prev x : M) : Prop :=
  EqHalfM ℙ Prev (fstM x) (fstM (sndM x)) (sndM (sndM x)) ∧
  EqHalfM ℙ Prev (fstM x) (sndM (sndM x)) (fstM (sndM x))

lemma def2_eqPairPred : Def2 M (EqPairPred ℙ) := by
  have h4_both : Definable M (fun xs : Fin 4 → M =>
      EqHalfM ℙ (xs 0) (xs 1) (xs 2) (xs 3) ∧ EqHalfM ℙ (xs 0) (xs 1) (xs 3) (xs 2)) :=
    (def4_eqHalfM ℙ).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 1, 3, 2] : Fin 4 → Fin 4)) (def4_eqHalfM ℙ)))
  have h5 : Definable M (fun ys : Fin 5 → M =>
      fstM (ys 1) = ys 2 ∧ fstM (sndM (ys 1)) = ys 3 ∧ sndM (sndM (ys 1)) = ys 4 ∧
      (EqHalfM ℙ (ys 0) (ys 2) (ys 3) (ys 4) ∧ EqHalfM ℙ (ys 0) (ys 2) (ys 4) (ys 3))) :=
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 5)) defFn1_fstM)).and
    ((Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 5)) (DefFn1.comp defFn1_sndM
        defFn1_fstM))).and
    ((Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5)) (DefFn1.comp defFn1_sndM
        defFn1_sndM))).and
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![0, 2, 3, 4] : Fin 4 → Fin 5)) h4_both))))
  have h4 : Definable M (fun xs : Fin 4 → M =>
      ∃ τ, fstM (xs 1) = xs 2 ∧ fstM (sndM (xs 1)) = xs 3 ∧ sndM (sndM (xs 1)) = τ ∧
      (EqHalfM ℙ (xs 0) (xs 2) (xs 3) τ ∧ EqHalfM ℙ (xs 0) (xs 2) τ (xs 3))) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3 : Def3 M (fun Prev x p =>
      ∃ σ τ, fstM x = p ∧ fstM (sndM x) = σ ∧ sndM (sndM x) = τ ∧
      (EqHalfM ℙ Prev p σ τ ∧ EqHalfM ℙ Prev p τ σ)) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact (Def2.ex_of_def3 h3).iff_of_equiv fun Prev x =>
    ⟨fun ⟨p, σ, τ, hp, hσ, hτ, h⟩ => by rw [← hp, ← hσ, ← hτ] at h; exact h,
     fun h => ⟨fstM x, fstM (sndM x), sndM (sndM x), rfl, rfl, rfl, h⟩⟩

/-- Transfinite recursion step for `eqStage ℙ α ⊆ₘ ℙ.P ×ₘ (V_α^ℙ ×ₘ V_α^ℙ)`. -/
noncomputable def eqStep (f : M) : M :=
  sepM (ℙ.P ×ₘ (pNameStage ℙ (domM f) ×ₘ pNameStage ℙ (domM f)))
    (Def1.of_def2_left (sUnionM (ranM f)) (def2_eqPairPred ℙ))

lemma defFn1_eqStep : DefFn1 M (eqStep ℙ) := by
  have hDomBox : DefFn1 M (fun f => ℙ.P ×ₘ (pNameStage ℙ (domM f) ×ₘ pNameStage ℙ (domM f))) := by
    have hV : DefFn1 M (fun f => pNameStage ℙ (domM f)) :=
      DefFn1.comp defFn1_domM (defFn1_pNameStage ℙ)
    exact DefFn1.comp (DefFn1.comp2 hV hV defFn2_prodM) (DefFn2.fix_left defFn2_prodM ℙ.P)
  have hPrev : DefFn1 M (fun f => sUnionM (ranM f)) := DefFn1.comp defFn1_ranM defFn1_sUnionM
  have h3_rhs : Def3 M (fun f _ x =>
      x ∈ₘ (ℙ.P ×ₘ (pNameStage ℙ (domM f) ×ₘ pNameStage ℙ (domM f))) ∧
      EqPairPred ℙ (sUnionM (ranM f)) x) := by
    have hbox : Def2 M (fun f x => x ∈ₘ (ℙ.P ×ₘ (pNameStage ℙ (domM f) ×ₘ pNameStage ℙ
      (domM f)))) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 hDomBox).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
        fun f x => ⟨fun ⟨B, hB, hm⟩ => by dsimp only at hB; rwa [hB], fun h => ⟨_, rfl, h⟩⟩
    have hpred : Def2 M (fun f x => EqPairPred ℙ (sUnionM (ranM f)) x) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 hPrev).and (Def3.of_def2_12 (def2_eqPairPred
        ℙ).swap))).iff_of_equiv
        fun f x => ⟨fun ⟨P, hP, hp⟩ => by dsimp only at hP; rwa [hP], fun h => ⟨sUnionM (ranM f),
          rfl, h⟩⟩
    exact (Def3.of_def2_02 hbox).and (Def3.of_def2_02 hpred)
  have h3_ext : Def3 M (fun f S x => x ∈ₘ S ↔
      x ∈ₘ (ℙ.P ×ₘ (pNameStage ℙ (domM f) ×ₘ pNameStage ℙ (domM f))) ∧
      EqPairPred ℙ (sUnionM (ranM f)) x) :=
    (Def3.of_def2_12 Def2.mem.swap).iff h3_rhs
  exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun f S =>
    ⟨fun h => extM fun x => (mem_sepM _).trans (h x).symm,
     fun h x => by rw [← h]; exact mem_sepM _⟩

/-- Transfinite stage `eqStage ℙ α`: atomic equality forcing pairs on `pNameStage ℙ α`. -/
noncomputable def eqStage (α : M) : M :=
  open Classical in
  if h : IsOrdinalM α then
    Classical.choose (transfinite_rec (defFn1_eqStep ℙ) (succOrdM α) (isOrdinalM_succ h)) ⬝ₘ α
  else emptyM M

lemma eqStage_eq {α F : M} (hα : IsOrdinalM α)
    (hF : IsApproxM (eqStep ℙ) (succOrdM α) F) : eqStage ℙ α = (F ⬝ₘ α) := by
  dsimp only [eqStage]
  simp only [hα, ↓reduceDIte]
  have hF' := Classical.choose_spec (transfinite_rec (defFn1_eqStep ℙ) (succOrdM α)
    (isOrdinalM_succ hα))
  rw [isApproxM_unique hF' hF]

lemma defFn1_eqStage : DefFn1 M (eqStage ℙ) := by
  have hpos : Def2 M (fun α y => ∃ F, IsApproxM (eqStep ℙ) (succOrdM α) F ∧ (F ⬝ₘ α) = y) := by
    have h1 : Def3 M (fun α _ F => IsApproxM (eqStep ℙ) (succOrdM α) F) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          succOrdM (xs 0) = xs 3 ∧ IsApproxM (eqStep ℙ) (xs 3) (xs 2)) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_succOrdM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (isApproxM_def2 (defFn1_eqStep ℙ))))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨s, hs, ha⟩ => hs ▸ ha, fun h => ⟨succOrdM (xs 0), rfl, h⟩⟩
    have h2 : Def3 M (fun α y F => (F ⬝ₘ α) = y) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) defFn2_appM)
    exact Def2.ex_of_def3 (h1.and h2)
  refine (((Def2.of_def1_left def1_isOrdinalM).and hpos).or
    ((Def2.of_def1_left def1_isOrdinalM.not).and
      (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun α y => ?_
  classical
  dsimp only [eqStage]
  by_cases hα : IsOrdinalM α
  · simp only [hα, ↓reduceDIte]
    constructor
    · rintro (⟨_, F, hF, hFy⟩ | ⟨hnot, _⟩)
      · have hF' := Classical.choose_spec (transfinite_rec (defFn1_eqStep ℙ) (succOrdM α)
        (isOrdinalM_succ hα))
        rw [isApproxM_unique hF' hF, hFy]
      · exact (hnot trivial).elim
    · rintro rfl
      exact Or.inl ⟨trivial, _, Classical.choose_spec
        (transfinite_rec (defFn1_eqStep ℙ) (succOrdM α) (isOrdinalM_succ hα)), rfl⟩
  · simp only [hα, ↓reduceDIte]
    constructor
    · rintro (⟨hα', _⟩ | ⟨_, hy0⟩)
      · exact hα'.elim
      · exact hy0.symm
    · rintro rfl; exact Or.inr ⟨not_false, rfl⟩

lemma mem_eqStage {α p σ τ : M} (hα : IsOrdinalM α) :
    opairM p (opairM σ τ) ∈ₘ eqStage ℙ α ↔
      p ∈ₘ ℙ.P ∧ σ ∈ₘ pNameStage ℙ α ∧ τ ∈ₘ pNameStage ℙ α ∧
      (∀ σ' s : M, opairM σ' s ∈ₘ σ → ∀ q : M, ple ℙ q p → ple ℙ q s →
        ∃ r τ' t : M, ple ℙ r q ∧ opairM τ' t ∈ₘ τ ∧ ple ℙ r t ∧
          ∃ β : M, β ∈ₘ α ∧ opairM r (opairM σ' τ') ∈ₘ eqStage ℙ β) ∧
      (∀ τ' t : M, opairM τ' t ∈ₘ τ → ∀ q : M, ple ℙ q p → ple ℙ q t →
        ∃ r σ' s : M, ple ℙ r q ∧ opairM σ' s ∈ₘ σ ∧ ple ℙ r s ∧
          ∃ β : M, β ∈ₘ α ∧ opairM r (opairM τ' σ') ∈ₘ eqStage ℙ β) := by
  obtain ⟨F, hF⟩ := transfinite_rec (defFn1_eqStep ℙ) (succOrdM α) (isOrdinalM_succ hα)
  have hstage : ∀ β : M, β ∈ₘ succOrdM α → eqStage ℙ β = (F ⬝ₘ β) := by
    intro β hβ
    have hβ_ord : IsOrdinalM β := isOrdinalM_mem (isOrdinalM_succ hα) hβ
    obtain ⟨Fβ, hFβ⟩ := transfinite_rec (defFn1_eqStep ℙ) (succOrdM β) (isOrdinalM_succ hβ_ord)
    rw [eqStage_eq ℙ hβ_ord hFβ]
    exact isApproxM_agree hFβ hF β (mem_succOrdM.mpr (Or.inl rfl)) hβ
  have hrest_fn := isFuncM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz))
  have hdom_rest : domM (restrictM F α) = α := domM_eq_of_isFuncM hrest_fn
  have hPrev_iff : ∀ x : M, x ∈ₘ sUnionM (ranM (restrictM F α)) ↔
      ∃ β : M, β ∈ₘ α ∧ x ∈ₘ eqStage ℙ β := by
    intro x
    rw [mem_sUnionM]
    constructor
    · rintro ⟨S, hSran, hxS⟩
      rcases mem_ranM.mp hSran with ⟨β, hβS⟩
      have hβα : β ∈ₘ α := (opairM_mem_prodM.mp (hrest_fn.1 _ hβS)).1
      have hFS : (F ⬝ₘ β) = S := by
        have h1 := appM_eq_of_mem hrest_fn hβS
        rwa [appM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hβα] at h1
      exact ⟨β, hβα, by rw [hstage β (mem_succOrdM.mpr (Or.inr hβα)), hFS]; exact hxS⟩
    · rintro ⟨β, hβα, hxβ⟩
      refine ⟨F ⬝ₘ β, mem_ranM.mpr ⟨β, ?_⟩, ?_⟩
      · rw [← appM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hβα]
        exact opairM_appM_mem hrest_fn hβα
      · rwa [← hstage β (mem_succOrdM.mpr (Or.inr hβα))]
  rw [hstage α (mem_succOrdM.mpr (Or.inl rfl)), hF.2.2 α (mem_succOrdM.mpr (Or.inl rfl)),
      eqStep, hdom_rest, mem_sepM, opairM_mem_prodM, opairM_mem_prodM]
  simp only [EqPairPred, EqHalfM, fstM_opairM, sndM_opairM, hPrev_iff, and_assoc]

lemma eqStage_symm {α p σ τ : M} (hα : IsOrdinalM α)
    (h : opairM p (opairM σ τ) ∈ₘ eqStage ℙ α) :
    opairM p (opairM τ σ) ∈ₘ eqStage ℙ α := by
  rcases (mem_eqStage ℙ hα).mp h with ⟨hp, hσ, hτ, h1, h2⟩
  exact (mem_eqStage ℙ hα).mpr ⟨hp, hτ, hσ, h2, h1⟩

/-- Stage coherence: `eqStage ℙ β` and `eqStage ℙ α` agree on all names in `pNameStage ℙ β`
whenever `β ⊆ₘ α`. -/
lemma eqStage_cohere : ∀ α : M, IsOrdinalM α →
    ∀ β : M, β ∈ₘ α →
      ∀ p σ τ : M, σ ∈ₘ pNameStage ℙ β → τ ∈ₘ pNameStage ℙ β →
        (opairM p (opairM σ τ) ∈ₘ eqStage ℙ β ↔ opairM p (opairM σ τ) ∈ₘ eqStage ℙ α) := by
  have hP : Def1 M (fun α => ∀ β : M, β ∈ₘ α → ∀ x : M,
      fstM (sndM x) ∈ₘ pNameStage ℙ β → sndM (sndM x) ∈ₘ pNameStage ℙ β →
        (x ∈ₘ eqStage ℙ β ↔ x ∈ₘ eqStage ℙ α)) := by
    have hmemE : Def2 M (fun γ x => x ∈ₘ eqStage ℙ γ) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_eqStage ℙ)).and (Def3.of_def2_12
        Def2.mem))).iff_of_equiv
        fun γ x => ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨eqStage ℙ γ, rfl, h⟩⟩
    have hfs_in : Def2 M (fun x S => fstM (sndM x) ∈ₘ S) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn1.comp defFn1_sndM defFn1_fstM)).and
        (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv fun x _S =>
        ⟨fun ⟨_a, ha, ham⟩ => by dsimp only at ha; rwa [ha], fun h => ⟨fstM (sndM x), rfl, h⟩⟩
    have hss_in : Def2 M (fun x S => sndM (sndM x) ∈ₘ S) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn1.comp defFn1_sndM defFn1_sndM)).and
        (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv fun x _S =>
        ⟨fun ⟨_a, ha, ham⟩ => by dsimp only at ha; rwa [ha], fun h => ⟨sndM (sndM x), rfl, h⟩⟩
    have hmemV1 : Def2 M (fun β x => fstM (sndM x) ∈ₘ pNameStage ℙ β) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12
        hfs_in))).iff_of_equiv
        fun β _x => ⟨fun ⟨_S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ β, rfl, h⟩⟩
    have hmemV2 : Def2 M (fun β x => sndM (sndM x) ∈ₘ pNameStage ℙ β) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12
        hss_in))).iff_of_equiv
        fun β _x => ⟨fun ⟨_S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ β, rfl, h⟩⟩
    have h3 : Def3 M (fun α β x =>
        (fstM (sndM x) ∈ₘ pNameStage ℙ β ∧ sndM (sndM x) ∈ₘ pNameStage ℙ β) →
          (x ∈ₘ eqStage ℙ β ↔ x ∈ₘ eqStage ℙ α)) :=
      ((Def3.of_def2_12 hmemV1).and (Def3.of_def2_12 hmemV2)).imp
        ((Def3.of_def2_12 hmemE).iff (Def3.of_def2_02 hmemE))
    have h2 : Def2 M (fun α β => ∀ x : M,
        fstM (sndM x) ∈ₘ pNameStage ℙ β → sndM (sndM x) ∈ₘ pNameStage ℙ β →
          (x ∈ₘ eqStage ℙ β ↔ x ∈ₘ eqStage ℙ α)) :=
      (Def2.all_of_def3 h3).iff_of_equiv fun α β =>
        ⟨fun h x h1 h2 => h x ⟨h1, h2⟩, fun h x ⟨h1, h2⟩ => h x h1 h2⟩
    exact Def1.all_of_def2 (Def2.mem.swap.imp h2)
  have hall : ∀ α : M, IsOrdinalM α → ∀ β : M, β ∈ₘ α → ∀ x : M,
      fstM (sndM x) ∈ₘ pNameStage ℙ β → sndM (sndM x) ∈ₘ pNameStage ℙ β →
        (x ∈ₘ eqStage ℙ β ↔ x ∈ₘ eqStage ℙ α) := by
    refine ord_ind hP fun α hα ih β hβα x hσβ hτβ => ?_
    have hβ : IsOrdinalM β := isOrdinalM_mem hα hβα
    -- Only triples `opairM p (opairM σ τ)` can belong to `eqStage`!
    by_cases hx : ∃ p σ τ : M, x = opairM p (opairM σ τ)
    · rcases hx with ⟨p, σ, τ, rfl⟩
      rw [sndM_opairM, fstM_opairM] at hσβ
      rw [sndM_opairM, sndM_opairM] at hτβ
      have hσα : σ ∈ₘ pNameStage ℙ α := pNameStage_mono ℙ hβ hα (hα.1 β hβα) σ hσβ
      have hτα : τ ∈ₘ pNameStage ℙ α := pNameStage_mono ℙ hβ hα (hα.1 β hβα) τ hτβ
      rw [mem_eqStage ℙ hβ, mem_eqStage ℙ hα]
      -- Helper: for `σ' ∈ₘ domM σ` and `τ' ∈ₘ domM τ`, both lie in `pNameStage ℙ γ₀` for some `γ₀
      -- ∈ₘ β`,
      -- so `(∃ γ ∈ₘ β, ... ∈ₘ eqStage γ) ↔ (∃ γ ∈ₘ α, ... ∈ₘ eqStage γ)` by IH!
      have hsub_iff : ∀ r σ' τ' : M,
          (∃ γ₁ : M, γ₁ ∈ₘ β ∧ σ' ∈ₘ pNameStage ℙ γ₁) →
          (∃ γ₂ : M, γ₂ ∈ₘ β ∧ τ' ∈ₘ pNameStage ℙ γ₂) →
          ((∃ γ : M, γ ∈ₘ β ∧ opairM r (opairM σ' τ') ∈ₘ eqStage ℙ γ) ↔
           (∃ γ : M, γ ∈ₘ α ∧ opairM r (opairM σ' τ') ∈ₘ eqStage ℙ γ)) := by
        intro r σ' τ' ⟨γ₁, hγ₁β, hσ'⟩ ⟨γ₂, hγ₂β, hτ'⟩
        constructor
        · rintro ⟨γ, hγβ, hm⟩
          exact ⟨γ, ord_mem_trans hα hγβ hβα, hm⟩
        · rintro ⟨γ, hγα, hm⟩
          set γ₀ := γ₁ ∪ₘ γ₂
          have hγ₀_ord : IsOrdinalM γ₀ := ord_union_isOrdinal (isOrdinalM_mem hβ hγ₁β)
            (isOrdinalM_mem hβ hγ₂β)
          have hγ₀β : γ₀ ∈ₘ β := by
            rcases ord_union_eq_max (isOrdinalM_mem hβ hγ₁β) (isOrdinalM_mem hβ hγ₂β) with heq | heq
            · change γ₁ ∪ₘ γ₂ ∈ₘ β; rw [heq]; exact hγ₁β
            · change γ₁ ∪ₘ γ₂ ∈ₘ β; rw [heq]; exact hγ₂β
          have hσ'₀ : σ' ∈ₘ pNameStage ℙ γ₀ :=
            pNameStage_mono ℙ (isOrdinalM_mem hβ hγ₁β) hγ₀_ord (fun z hz => mem_unionM.mpr
              (Or.inl hz)) σ' hσ'
          have hτ'₀ : τ' ∈ₘ pNameStage ℙ γ₀ :=
            pNameStage_mono ℙ (isOrdinalM_mem hβ hγ₂β) hγ₀_ord (fun z hz => mem_unionM.mpr
              (Or.inr hz)) τ' hτ'
          refine ⟨γ₀, hγ₀β, ?_⟩
          rcases ord_trichotomy hγ₀_ord (isOrdinalM_mem hα hγα) with hlt | heq | hgt
          · have hcoh := ih γ hγα γ₀ hlt (opairM r (opairM σ' τ'))
              (by simpa [fstM_opairM, sndM_opairM] using hσ'₀)
              (by simpa [sndM_opairM] using hτ'₀)
            exact hcoh.mpr hm
          · exact heq ▸ hm
          · have hσ'γ : σ' ∈ₘ pNameStage ℙ γ := ((mem_eqStage ℙ (isOrdinalM_mem hα hγα)).mp hm).2.1
            have hτ'γ : τ' ∈ₘ pNameStage ℙ γ := ((mem_eqStage ℙ (isOrdinalM_mem hα hγα)).mp
              hm).2.2.1
            have hcoh := ih γ₀ (ord_mem_trans hα hγ₀β hβα) γ hgt (opairM r (opairM σ' τ'))
              (by simpa [fstM_opairM, sndM_opairM] using hσ'γ)
              (by simpa [sndM_opairM] using hτ'γ)
            exact hcoh.mp hm
      constructor
      · rintro ⟨hp, _, _, h1, h2⟩
        refine ⟨hp, hσα, hτα, fun σ' s hσ's q hqp hqs => ?_, fun τ' t hτ't q hqp hqt => ?_⟩
        · obtain ⟨r, τ', t, hrq, hτ't, hrt, γ, hγβ, hmem⟩ := h1 σ' s hσ's q hqp hqs
          exact ⟨r, τ', t, hrq, hτ't, hrt, γ, ord_mem_trans hα hγβ hβα, hmem⟩
        · obtain ⟨r, σ', s, hrq, hσ's, hrs, γ, hγβ, hmem⟩ := h2 τ' t hτ't q hqp hqt
          exact ⟨r, σ', s, hrq, hσ's, hrs, γ, ord_mem_trans hα hγβ hβα, hmem⟩
      · rintro ⟨hp, _, _, h1, h2⟩
        refine ⟨hp, hσβ, hτβ, fun σ' s hσ's q hqp hqs => ?_, fun τ' t hτ't q hqp hqt => ?_⟩
        · obtain ⟨r, τ', t, hrq, hτ't, hrt, γ, hγα, hmem⟩ := h1 σ' s hσ's q hqp hqs
          rcases (mem_pNameStage ℙ hβ).mp hσβ _ hσ's with ⟨σ₁, s₁, heq₁, hσ'ex, _⟩
          obtain ⟨rfl, rfl⟩ := opairM_inj heq₁
          rcases (mem_pNameStage ℙ hβ).mp hτβ _ hτ't with ⟨τ₁, t₁, heq₂, hτ'ex, _⟩
          obtain ⟨rfl, rfl⟩ := opairM_inj heq₂
          obtain ⟨γ', hγ'β, hmem'⟩ := (hsub_iff r σ' τ' hσ'ex hτ'ex).mpr ⟨γ, hγα, hmem⟩
          exact ⟨r, τ', t, hrq, hτ't, hrt, γ', hγ'β, hmem'⟩
        · obtain ⟨r, σ', s, hrq, hσ's, hrs, γ, hγα, hmem⟩ := h2 τ' t hτ't q hqp hqt
          rcases (mem_pNameStage ℙ hβ).mp hτβ _ hτ't with ⟨τ₁, t₁, heq₁, hτ'ex, _⟩
          obtain ⟨rfl, rfl⟩ := opairM_inj heq₁
          rcases (mem_pNameStage ℙ hβ).mp hσβ _ hσ's with ⟨σ₁, s₁, heq₂, hσ'ex, _⟩
          obtain ⟨rfl, rfl⟩ := opairM_inj heq₂
          obtain ⟨γ', hγ'β, hmem'⟩ := (hsub_iff r τ' σ' hτ'ex hσ'ex).mpr ⟨γ, hγα, hmem⟩
          exact ⟨r, σ', s, hrq, hσ's, hrs, γ', hγ'β, hmem'⟩
    · constructor
      · intro hxβ
        obtain ⟨F, hF⟩ := transfinite_rec (defFn1_eqStep ℙ) (succOrdM β) (isOrdinalM_succ hβ)
        rw [eqStage_eq ℙ hβ hF, hF.2.2 β (mem_succOrdM.mpr (Or.inl rfl)), eqStep, mem_sepM] at hxβ
        rcases mem_prodM.mp hxβ.1 with ⟨p, _, pr, hpr, rfl⟩
        rcases mem_prodM.mp hpr with ⟨σ, _, τ, _, rfl⟩
        exact (hx ⟨p, σ, τ, rfl⟩).elim
      · intro hxα
        obtain ⟨F, hF⟩ := transfinite_rec (defFn1_eqStep ℙ) (succOrdM α) (isOrdinalM_succ hα)
        rw [eqStage_eq ℙ hα hF, hF.2.2 α (mem_succOrdM.mpr (Or.inl rfl)), eqStep, mem_sepM] at hxα
        rcases mem_prodM.mp hxα.1 with ⟨p, _, pr, hpr, rfl⟩
        rcases mem_prodM.mp hpr with ⟨σ, _, τ, _, rfl⟩
        exact (hx ⟨p, σ, τ, rfl⟩).elim
  intro α hα β hβα p σ τ hσβ hτβ
  exact hall α hα β hβα (opairM p (opairM σ τ))
    (by simpa [fstM_opairM, sndM_opairM] using hσβ)
    (by simpa [sndM_opairM] using hτβ)

/-- Internal atomic weak forcing of equality `ForcesEq ℙ p σ τ` (`p ⊩* σ = τ`). -/
def ForcesEq (p σ τ : M) : Prop :=
  ∃ α : M, IsOrdinalM α ∧ opairM p (opairM σ τ) ∈ₘ eqStage ℙ α

lemma def3_forcesEq : Def3 M (ForcesEq ℙ) := by
  have h5 : Definable M (fun ys : Fin 5 → M =>
      IsOrdinalM (ys 3) ∧ eqStage ℙ (ys 3) = ys 4 ∧ opairM (ys 0) (opairM (ys 1) (ys 2)) ∈ₘ ys 4)
        := by
    have hmem : Definable M (fun ys : Fin 5 → M => opairM (ys 0) (opairM (ys 1) (ys 2)) ∈ₘ ys 4)
      := by
      have h6 : Definable M (fun zs : Fin 6 → M =>
          opairM (zs 1) (zs 2) = zs 5 ∧ opairM (zs 0) (zs 5) ∈ₘ zs 4) :=
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![1, 2, 5] : Fin 3 → Fin 6)) defFn2_opairM)).and
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![4, 0, 5] : Fin 3 → Fin 6)) def3_mem_opairM))
      exact (Definable.ex h6).iff_of_equiv fun ys => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨pr, hpr, hm⟩ => hpr ▸ hm, fun h => ⟨opairM (ys 1) (ys 2), rfl, h⟩⟩
    exact (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![3] : Fin 1 → Fin 5)) def1_isOrdinalM)).and
      ((Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (defFn1_eqStage ℙ))).and hmem)
  have h4 : Definable M (fun xs : Fin 4 → M =>
      IsOrdinalM (xs 3) ∧ opairM (xs 0) (opairM (xs 1) (xs 2)) ∈ₘ eqStage ℙ (xs 3)) :=
    (Definable.ex h5).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨S, h1, h2, h3⟩ => ⟨h1, h2 ▸ h3⟩, fun ⟨h1, h2⟩ => ⟨eqStage ℙ (xs 3), h1, rfl, h2⟩⟩
  exact (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl

lemma forcesEq_of_mem_eqStage {α p σ τ : M} (hα : IsOrdinalM α)
    (h : opairM p (opairM σ τ) ∈ₘ eqStage ℙ α) : ForcesEq ℙ p σ τ := ⟨α, hα, h⟩

lemma mem_eqStage_of_forcesEq {α p σ τ : M} (hα : IsOrdinalM α)
    (hσ : σ ∈ₘ pNameStage ℙ α) (hτ : τ ∈ₘ pNameStage ℙ α)
    (h : ForcesEq ℙ p σ τ) : opairM p (opairM σ τ) ∈ₘ eqStage ℙ α := by
  rcases h with ⟨β, hβ, hm⟩
  rcases ord_trichotomy hα hβ with hlt | heq | hgt
  · exact (eqStage_cohere ℙ β hβ α hlt p σ τ hσ hτ).mpr hm
  · exact heq ▸ hm
  · have hσβ : σ ∈ₘ pNameStage ℙ β := ((mem_eqStage ℙ hβ).mp hm).2.1
    have hτβ : τ ∈ₘ pNameStage ℙ β := ((mem_eqStage ℙ hβ).mp hm).2.2.1
    exact (eqStage_cohere ℙ α hα β hgt p σ τ hσβ hτβ).mp hm

/-- Exact Kunen unfolding equation for `ForcesEq ℙ p σ τ`. -/
theorem forcesEq_iff {p σ τ : M} (hp : p ∈ₘ ℙ.P) (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    ForcesEq ℙ p σ τ ↔
      (∀ σ' s : M, opairM σ' s ∈ₘ σ → ∀ q : M, ple ℙ q p → ple ℙ q s →
        ∃ r τ' t : M, ple ℙ r q ∧ opairM τ' t ∈ₘ τ ∧ ple ℙ r t ∧ ForcesEq ℙ r σ' τ') ∧
      (∀ τ' t : M, opairM τ' t ∈ₘ τ → ∀ q : M, ple ℙ q p → ple ℙ q t →
        ∃ r σ' s : M, ple ℙ r q ∧ opairM σ' s ∈ₘ σ ∧ ple ℙ r s ∧ ForcesEq ℙ r τ' σ') := by
  set α := nameRank ℙ σ ∪ₘ nameRank ℙ τ
  have hσsp := nameRank_spec ℙ hσ
  have hτsp := nameRank_spec ℙ hτ
  have hα : IsOrdinalM α := ord_union_isOrdinal hσsp.1 hτsp.1
  have hσα : σ ∈ₘ pNameStage ℙ α :=
    pNameStage_mono ℙ hσsp.1 hα (fun z hz => mem_unionM.mpr (Or.inl hz)) σ hσsp.2.1
  have hτα : τ ∈ₘ pNameStage ℙ α :=
    pNameStage_mono ℙ hτsp.1 hα (fun z hz => mem_unionM.mpr (Or.inr hz)) τ hτsp.2.1
  constructor
  · intro h
    have hm := mem_eqStage_of_forcesEq ℙ hα hσα hτα h
    rcases (mem_eqStage ℙ hα).mp hm with ⟨_, _, _, h1, h2⟩
    refine ⟨fun σ' s hσ's q hqp hqs => ?_, fun τ' t hτ't q hqp hqt => ?_⟩
    · obtain ⟨r, τ', t, hrq, hτ't, hrt, β, hβα, hmem⟩ := h1 σ' s hσ's q hqp hqs
      exact ⟨r, τ', t, hrq, hτ't, hrt, β, isOrdinalM_mem hα hβα, hmem⟩
    · obtain ⟨r, σ', s, hrq, hσ's, hrs, β, hβα, hmem⟩ := h2 τ' t hτ't q hqp hqt
      exact ⟨r, σ', s, hrq, hσ's, hrs, β, isOrdinalM_mem hα hβα, hmem⟩
  · rintro ⟨h1, h2⟩
    refine ⟨α, hα, (mem_eqStage ℙ hα).mpr ⟨hp, hσα, hτα, fun σ' s hσ's q hqp hqs => ?_,
      fun τ' t hτ't q hqp hqt => ?_⟩⟩
    · obtain ⟨r, τ', t, hrq, hτ't, hrt, hfeq⟩ := h1 σ' s hσ's q hqp hqs
      have hσ'lt : nameRank ℙ σ' ∈ₘ α := mem_unionM.mpr (Or.inl (nameRank_lt_of_mem ℙ hσ hσ's))
      have hτ'lt : nameRank ℙ τ' ∈ₘ α := mem_unionM.mpr (Or.inr (nameRank_lt_of_mem ℙ hτ hτ't))
      set γ := nameRank ℙ σ' ∪ₘ nameRank ℙ τ'
      have hγ_ord : IsOrdinalM γ :=
        ord_union_isOrdinal (nameRank_spec ℙ (isPName_of_mem ℙ hσ hσ's).1).1
          (nameRank_spec ℙ (isPName_of_mem ℙ hτ hτ't).1).1
      have hγα : γ ∈ₘ α := by
        dsimp only [γ]
        rcases ord_union_eq_max (nameRank_spec ℙ (isPName_of_mem ℙ hσ hσ's).1).1
            (nameRank_spec ℙ (isPName_of_mem ℙ hτ hτ't).1).1 with heq | heq
        · rw [heq]; exact hσ'lt
        · rw [heq]; exact hτ'lt
      have hσ'γ : σ' ∈ₘ pNameStage ℙ γ :=
        pNameStage_mono ℙ (nameRank_spec ℙ (isPName_of_mem ℙ hσ hσ's).1).1 hγ_ord
          (fun z hz => mem_unionM.mpr (Or.inl hz)) σ' (nameRank_spec ℙ (isPName_of_mem ℙ hσ
            hσ's).1).2.1
      have hτ'γ : τ' ∈ₘ pNameStage ℙ γ :=
        pNameStage_mono ℙ (nameRank_spec ℙ (isPName_of_mem ℙ hτ hτ't).1).1 hγ_ord
          (fun z hz => mem_unionM.mpr (Or.inr hz)) τ' (nameRank_spec ℙ (isPName_of_mem ℙ hτ
            hτ't).1).2.1
      exact ⟨r, τ', t, hrq, hτ't, hrt, γ, hγα, mem_eqStage_of_forcesEq ℙ hγ_ord hσ'γ hτ'γ hfeq⟩
    · obtain ⟨r, σ', s, hrq, hσ's, hrs, hfeq⟩ := h2 τ' t hτ't q hqp hqt
      have hσ'lt : nameRank ℙ σ' ∈ₘ α := mem_unionM.mpr (Or.inl (nameRank_lt_of_mem ℙ hσ hσ's))
      have hτ'lt : nameRank ℙ τ' ∈ₘ α := mem_unionM.mpr (Or.inr (nameRank_lt_of_mem ℙ hτ hτ't))
      set γ := nameRank ℙ τ' ∪ₘ nameRank ℙ σ'
      have hγ_ord : IsOrdinalM γ :=
        ord_union_isOrdinal (nameRank_spec ℙ (isPName_of_mem ℙ hτ hτ't).1).1
          (nameRank_spec ℙ (isPName_of_mem ℙ hσ hσ's).1).1
      have hγα : γ ∈ₘ α := by
        dsimp only [γ]
        rcases ord_union_eq_max (nameRank_spec ℙ (isPName_of_mem ℙ hτ hτ't).1).1
            (nameRank_spec ℙ (isPName_of_mem ℙ hσ hσ's).1).1 with heq | heq
        · rw [heq]; exact hτ'lt
        · rw [heq]; exact hσ'lt
      have hτ'γ : τ' ∈ₘ pNameStage ℙ γ :=
        pNameStage_mono ℙ (nameRank_spec ℙ (isPName_of_mem ℙ hτ hτ't).1).1 hγ_ord
          (fun z hz => mem_unionM.mpr (Or.inl hz)) τ' (nameRank_spec ℙ (isPName_of_mem ℙ hτ
            hτ't).1).2.1
      have hσ'γ : σ' ∈ₘ pNameStage ℙ γ :=
        pNameStage_mono ℙ (nameRank_spec ℙ (isPName_of_mem ℙ hσ hσ's).1).1 hγ_ord
          (fun z hz => mem_unionM.mpr (Or.inr hz)) σ' (nameRank_spec ℙ (isPName_of_mem ℙ hσ
            hσ's).1).2.1
      exact ⟨r, σ', s, hrq, hσ's, hrs, γ, hγα, mem_eqStage_of_forcesEq ℙ hγ_ord hτ'γ hσ'γ hfeq⟩

lemma forcesEq_mem_P {p σ τ : M} (h : ForcesEq ℙ p σ τ) :
    p ∈ₘ ℙ.P ∧ IsPName ℙ σ ∧ IsPName ℙ τ := by
  rcases h with ⟨α, hα, hm⟩
  rcases (mem_eqStage ℙ hα).mp hm with ⟨hp, hσ, hτ, _, _⟩
  exact ⟨hp, ⟨α, hα, hσ⟩, ⟨α, hα, hτ⟩⟩

lemma forcesEq_symm {p σ τ : M} (h : ForcesEq ℙ p σ τ) : ForcesEq ℙ p τ σ := by
  rcases h with ⟨α, hα, hm⟩
  exact ⟨α, hα, eqStage_symm ℙ hα hm⟩

lemma forcesEq_le {p q σ τ : M} (hqp : ple ℙ q p) (h : ForcesEq ℙ p σ τ) : ForcesEq ℙ q σ τ := by
  have ⟨hp, hσ, hτ⟩ := forcesEq_mem_P ℙ h
  rcases (forcesEq_iff ℙ hp hσ hτ).mp h with ⟨h1, h2⟩
  exact (forcesEq_iff ℙ (ple_mem_left ℙ hqp) hσ hτ).mpr
    ⟨fun σ' s hσ' u huq hus => h1 σ' s hσ' u (ple_trans ℙ huq hqp) hus,
     fun τ' t hτ' u huq hut => h2 τ' t hτ' u (ple_trans ℙ huq hqp) hut⟩

lemma forcesEq_dense {p σ τ : M} (hp : p ∈ₘ ℙ.P) (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ)
    (hd : ∀ q : M, ple ℙ q p → ∃ r : M, ple ℙ r q ∧ ForcesEq ℙ r σ τ) : ForcesEq ℙ p σ τ := by
  refine (forcesEq_iff ℙ hp hσ hτ).mpr ⟨fun σ' s hσ' q hqp hqs => ?_, fun τ' t hτ' q hqp hqt => ?_⟩
  · obtain ⟨r₁, hr₁q, hfeq⟩ := hd q hqp
    have ⟨hr₁P, _, _⟩ := forcesEq_mem_P ℙ hfeq
    obtain ⟨r₂, τ', t, hr₂r₁, hτ't, hr₂t, hfeq'⟩ :=
      ((forcesEq_iff ℙ hr₁P hσ hτ).mp hfeq).1 σ' s hσ' r₁ (ple_refl ℙ hr₁P) (ple_trans ℙ hr₁q hqs)
    exact ⟨r₂, τ', t, ple_trans ℙ hr₂r₁ hr₁q, hτ't, hr₂t, hfeq'⟩
  · obtain ⟨r₁, hr₁q, hfeq⟩ := hd q hqp
    have ⟨hr₁P, _, _⟩ := forcesEq_mem_P ℙ hfeq
    obtain ⟨r₂, σ', s, hr₂r₁, hσ's, hr₂s, hfeq'⟩ :=
      ((forcesEq_iff ℙ hr₁P hσ hτ).mp hfeq).2 τ' t hτ' r₁ (ple_refl ℙ hr₁P) (ple_trans ℙ hr₁q hqt)
    exact ⟨r₂, σ', s, ple_trans ℙ hr₂r₁ hr₁q, hσ's, hr₂s, hfeq'⟩

lemma forcesEq_refl {p σ : M} (hp : p ∈ₘ ℙ.P) (hσ : IsPName ℙ σ) : ForcesEq ℙ p σ σ := by
  have hP : Def1 M (fun α => ∀ τ : M, τ ∈ₘ pNameStage ℙ α → ∀ q : M, q ∈ₘ ℙ.P → ForcesEq ℙ q τ τ)
    := by
    have h3 : Def3 M (fun α τ q => (τ ∈ₘ pNameStage ℙ α ∧ q ∈ₘ ℙ.P) → ForcesEq ℙ q τ τ) := by
      have hτV : Def2 M (fun α τ => τ ∈ₘ pNameStage ℙ α) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12
          Def2.mem))).iff_of_equiv
          fun α τ => ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
      have hfeq : Def2 M (fun τ q => ForcesEq ℙ q τ τ) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 0, 0] : Fin 3 → Fin 2)) (def3_forcesEq ℙ))
      exact ((Def3.of_def2_01 hτV).and (Def3.of_def1_2 (Def1.mem_const ℙ.P))).imp (Def3.of_def2_12
        hfeq)
    have h2 : Def2 M (fun α τ => τ ∈ₘ pNameStage ℙ α → ∀ q : M, q ∈ₘ ℙ.P → ForcesEq ℙ q τ τ) :=
      (Def2.all_of_def3 h3).iff_of_equiv fun α τ =>
        ⟨fun h h1 q h2 => h q ⟨h1, h2⟩, fun h q ⟨h1, h2⟩ => h h1 q h2⟩
    exact Def1.all_of_def2 h2
  obtain ⟨α, hα, hσα⟩ := hσ
  refine ord_ind hP (fun γ hγ ih τ hτγ q hq => ?_) α hα σ hσα p hp
  have hτ : IsPName ℙ τ := ⟨γ, hγ, hτγ⟩
  refine (forcesEq_iff ℙ hq hτ hτ).mpr ⟨fun τ' s hτ' u huq hus => ?_, fun τ' s hτ' u huq hus => ?_⟩
  · rcases (mem_pNameStage ℙ hγ).mp hτγ _ hτ' with ⟨τ₁, s₁, heq, ⟨δ, hδγ, hτ'δ⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    exact ⟨u, τ', s, ple_refl ℙ (ple_mem_left ℙ huq), hτ', hus, ih δ hδγ τ' hτ'δ u (ple_mem_left ℙ
      huq)⟩
  · rcases (mem_pNameStage ℙ hγ).mp hτγ _ hτ' with ⟨τ₁, s₁, heq, ⟨δ, hδγ, hτ'δ⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    exact ⟨u, τ', s, ple_refl ℙ (ple_mem_left ℙ huq), hτ', hus, ih δ hδγ τ' hτ'δ u (ple_mem_left ℙ
      huq)⟩

lemma forcesEq_trans {p σ τ ρ : M} (h1 : ForcesEq ℙ p σ τ) (h2 : ForcesEq ℙ p τ ρ) :
    ForcesEq ℙ p σ ρ := by
  -- Transfinite induction on `α` bounding `σ, τ, ρ ∈ₘ pNameStage ℙ α`!
  have hP : Def1 M (fun α => ∀ σ τ ρ p : M,
      σ ∈ₘ pNameStage ℙ α → τ ∈ₘ pNameStage ℙ α → ρ ∈ₘ pNameStage ℙ α →
      ForcesEq ℙ p σ τ → ForcesEq ℙ p τ ρ → ForcesEq ℙ p σ ρ) := by
    have hmemV : Def2 M (fun α x => x ∈ₘ pNameStage ℙ α) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12
        Def2.mem))).iff_of_equiv
        fun α x => ⟨fun ⟨S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
    -- Variables: `0=α, 1=σ, 2=τ, 3=ρ, 4=p`.
    have h5 : Definable M (fun ys : Fin 5 → M =>
        (ys 1 ∈ₘ pNameStage ℙ (ys 0) ∧ ys 2 ∈ₘ pNameStage ℙ (ys 0) ∧ ys 3 ∈ₘ pNameStage ℙ (ys 0) ∧
          ForcesEq ℙ (ys 4) (ys 1) (ys 2) ∧ ForcesEq ℙ (ys 4) (ys 2) (ys 3)) →
        ForcesEq ℙ (ys 4) (ys 1) (ys 3)) :=
      ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 5)) hmemV)).and
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 5)) hmemV)).and
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 5)) hmemV)).and
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![4, 1, 2] : Fin 3 → Fin 5)) (def3_forcesEq ℙ))).and
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![4, 2, 3] : Fin 3 → Fin 5)) (def3_forcesEq ℙ))))))).imp
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![4, 1, 3] : Fin 3 → Fin 5)) (def3_forcesEq ℙ)))
    have h4 : Definable M (fun xs : Fin 4 → M =>
        ∀ p : M, xs 1 ∈ₘ pNameStage ℙ (xs 0) → xs 2 ∈ₘ pNameStage ℙ (xs 0) →
          xs 3 ∈ₘ pNameStage ℙ (xs 0) → ForcesEq ℙ p (xs 1) (xs 2) →
          ForcesEq ℙ p (xs 2) (xs 3) → ForcesEq ℙ p (xs 1) (xs 3)) :=
      (Definable.all h5).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h p a1 a2 a3 a4 a5 => h p ⟨a1, a2, a3, a4, a5⟩,
               fun h p ⟨a1, a2, a3, a4, a5⟩ => h p a1 a2 a3 a4 a5⟩
    have h3 : Def3 M (fun α σ τ => ∀ ρ p : M,
        σ ∈ₘ pNameStage ℙ α → τ ∈ₘ pNameStage ℙ α → ρ ∈ₘ pNameStage ℙ α →
        ForcesEq ℙ p σ τ → ForcesEq ℙ p τ ρ → ForcesEq ℙ p σ ρ) :=
      (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact Def1.all_of_def2 (Def2.all_of_def3 h3)
  have ⟨hp, hσ, hτ⟩ := forcesEq_mem_P ℙ h1
  have ⟨_, _, hρ⟩ := forcesEq_mem_P ℙ h2
  set α := (nameRank ℙ σ ∪ₘ nameRank ℙ τ) ∪ₘ nameRank ℙ ρ
  have hα : IsOrdinalM α :=
    ord_union_isOrdinal (ord_union_isOrdinal (nameRank_spec ℙ hσ).1 (nameRank_spec ℙ hτ).1)
      (nameRank_spec ℙ hρ).1
  have hσα : σ ∈ₘ pNameStage ℙ α :=
    pNameStage_mono ℙ (nameRank_spec ℙ hσ).1 hα (fun z hz => mem_unionM.mpr (Or.inl
      (mem_unionM.mpr (Or.inl hz)))) σ (nameRank_spec ℙ hσ).2.1
  have hτα : τ ∈ₘ pNameStage ℙ α :=
    pNameStage_mono ℙ (nameRank_spec ℙ hτ).1 hα (fun z hz => mem_unionM.mpr (Or.inl
      (mem_unionM.mpr (Or.inr hz)))) τ (nameRank_spec ℙ hτ).2.1
  have hρα : ρ ∈ₘ pNameStage ℙ α :=
    pNameStage_mono ℙ (nameRank_spec ℙ hρ).1 hα (fun z hz => mem_unionM.mpr (Or.inr hz)) ρ
      (nameRank_spec ℙ hρ).2.1
  refine ord_ind hP (fun γ hγ ih σ τ ρ p hσγ hτγ hργ h12 h23 => ?_) α hα σ τ ρ p hσα hτα hρα h1 h2
  have ⟨hp', hσ', hτ'⟩ := forcesEq_mem_P ℙ h12
  have ⟨_, _, hρ'⟩ := forcesEq_mem_P ℙ h23
  refine (forcesEq_iff ℙ hp' hσ' hρ').mpr ⟨fun σ' s hσ's q hqp hqs => ?_, fun ρ' u hρ'u q hqp hqu
    => ?_⟩
  · obtain ⟨r₁, τ', t, hr₁q, hτ't, hr₁t, hfeq1⟩ := ((forcesEq_iff ℙ hp' hσ' hτ').mp h12).1
      σ' s hσ's q hqp hqs
    obtain ⟨r₂, ρ', u, hr₂r₁, hρ'u, hr₂u, hfeq2⟩ :=
      ((forcesEq_iff ℙ hp' hτ' hρ').mp h23).1 τ' t hτ't r₁ (ple_trans ℙ hr₁q hqp) hr₁t
    rcases (mem_pNameStage ℙ hγ).mp hσγ _ hσ's with ⟨_, _, heq1, ⟨δ₁, hδ₁γ, hσ'δ₁⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq1
    rcases (mem_pNameStage ℙ hγ).mp hτγ _ hτ't with ⟨_, _, heq2, ⟨δ₂, hδ₂γ, hτ'δ₂⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq2
    rcases (mem_pNameStage ℙ hγ).mp hργ _ hρ'u with ⟨_, _, heq3, ⟨δ₃, hδ₃γ, hρ'δ₃⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq3
    set δ := (δ₁ ∪ₘ δ₂) ∪ₘ δ₃
    have hδ_ord : IsOrdinalM δ :=
      ord_union_isOrdinal (ord_union_isOrdinal (isOrdinalM_mem hγ hδ₁γ) (isOrdinalM_mem hγ hδ₂γ))
        (isOrdinalM_mem hγ hδ₃γ)
    have hδγ : δ ∈ₘ γ := by
      dsimp only [δ]
      rcases ord_union_eq_max (ord_union_isOrdinal (isOrdinalM_mem hγ hδ₁γ) (isOrdinalM_mem hγ
        hδ₂γ))
          (isOrdinalM_mem hγ hδ₃γ) with heq | heq
      · rw [heq]
        rcases ord_union_eq_max (isOrdinalM_mem hγ hδ₁γ) (isOrdinalM_mem hγ hδ₂γ) with heq' | heq'
        · rw [heq']; exact hδ₁γ
        · rw [heq']; exact hδ₂γ
      · rw [heq]; exact hδ₃γ
    refine ⟨r₂, ρ', u, ple_trans ℙ hr₂r₁ hr₁q, hρ'u, hr₂u,
      ih δ hδγ σ' τ' ρ' r₂
        (pNameStage_mono ℙ (isOrdinalM_mem hγ hδ₁γ) hδ_ord (fun z hz => mem_unionM.mpr (Or.inl
          (mem_unionM.mpr (Or.inl hz)))) _ hσ'δ₁)
        (pNameStage_mono ℙ (isOrdinalM_mem hγ hδ₂γ) hδ_ord (fun z hz => mem_unionM.mpr (Or.inl
          (mem_unionM.mpr (Or.inr hz)))) _ hτ'δ₂)
        (pNameStage_mono ℙ (isOrdinalM_mem hγ hδ₃γ) hδ_ord (fun z hz => mem_unionM.mpr
          (Or.inr hz)) _ hρ'δ₃)
        (forcesEq_le ℙ hr₂r₁ hfeq1) hfeq2⟩
  · obtain ⟨r₁, τ', t, hr₁q, hτ't, hr₁t, hfeq2⟩ := ((forcesEq_iff ℙ hp' hτ' hρ').mp h23).2
      ρ' u hρ'u q hqp hqu
    obtain ⟨r₂, σ', s, hr₂r₁, hσ's, hr₂s, hfeq1⟩ :=
      ((forcesEq_iff ℙ hp' hσ' hτ').mp h12).2 τ' t hτ't r₁ (ple_trans ℙ hr₁q hqp) hr₁t
    rcases (mem_pNameStage ℙ hγ).mp hργ _ hρ'u with ⟨_, _, heq1, ⟨δ₁, hδ₁γ, hρ'δ₁⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq1
    rcases (mem_pNameStage ℙ hγ).mp hτγ _ hτ't with ⟨_, _, heq2, ⟨δ₂, hδ₂γ, hτ'δ₂⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq2
    rcases (mem_pNameStage ℙ hγ).mp hσγ _ hσ's with ⟨_, _, heq3, ⟨δ₃, hδ₃γ, hσ'δ₃⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq3
    set δ := (δ₁ ∪ₘ δ₂) ∪ₘ δ₃
    have hδ_ord : IsOrdinalM δ :=
      ord_union_isOrdinal (ord_union_isOrdinal (isOrdinalM_mem hγ hδ₁γ) (isOrdinalM_mem hγ hδ₂γ))
        (isOrdinalM_mem hγ hδ₃γ)
    have hδγ : δ ∈ₘ γ := by
      dsimp only [δ]
      rcases ord_union_eq_max (ord_union_isOrdinal (isOrdinalM_mem hγ hδ₁γ) (isOrdinalM_mem hγ
        hδ₂γ))
          (isOrdinalM_mem hγ hδ₃γ) with heq | heq
      · rw [heq]
        rcases ord_union_eq_max (isOrdinalM_mem hγ hδ₁γ) (isOrdinalM_mem hγ hδ₂γ) with heq' | heq'
        · rw [heq']; exact hδ₁γ
        · rw [heq']; exact hδ₂γ
      · rw [heq]; exact hδ₃γ
    refine ⟨r₂, σ', s, ple_trans ℙ hr₂r₁ hr₁q, hσ's, hr₂s,
      ih δ hδγ ρ' τ' σ' r₂
        (pNameStage_mono ℙ (isOrdinalM_mem hγ hδ₁γ) hδ_ord (fun z hz => mem_unionM.mpr (Or.inl
          (mem_unionM.mpr (Or.inl hz)))) _ hρ'δ₁)
        (pNameStage_mono ℙ (isOrdinalM_mem hγ hδ₂γ) hδ_ord (fun z hz => mem_unionM.mpr (Or.inl
          (mem_unionM.mpr (Or.inr hz)))) _ hτ'δ₂)
        (pNameStage_mono ℙ (isOrdinalM_mem hγ hδ₃γ) hδ_ord (fun z hz => mem_unionM.mpr
          (Or.inr hz)) _ hσ'δ₃)
        (forcesEq_le ℙ hr₂r₁ hfeq2) hfeq1⟩

/-- Internal atomic weak forcing of membership `ForcesMem ℙ p σ τ` (`p ⊩* σ ∈ τ`). -/
def ForcesMem (p σ τ : M) : Prop :=
  p ∈ₘ ℙ.P ∧ IsPName ℙ σ ∧ IsPName ℙ τ ∧
  ∀ q : M, ple ℙ q p → ∃ r π s : M, ple ℙ r q ∧ opairM π s ∈ₘ τ ∧ ple ℙ r s ∧ ForcesEq ℙ r σ π

lemma def3_forcesMem : Def3 M (ForcesMem ℙ) := by
  -- Variables: `0=p, 1=σ, 2=τ, 3=q, 4=r, 5=π, 6=s`.
  have h7 : Definable M (fun as : Fin 7 → M =>
      ple ℙ (as 4) (as 3) ∧ opairM (as 5) (as 6) ∈ₘ as 2 ∧ ple ℙ (as 4) (as 6) ∧
      ForcesEq ℙ (as 4) (as 1) (as 5)) :=
    (Definable.iff_of_equiv (fun as => by simp)
      (Definable.reindex (g := (![4, 3] : Fin 2 → Fin 7)) (def2_ple ℙ))).and
    ((Definable.iff_of_equiv (fun as => by simp)
      (Definable.reindex (g := (![2, 5, 6] : Fin 3 → Fin 7)) def3_mem_opairM)).and
    ((Definable.iff_of_equiv (fun as => by simp)
      (Definable.reindex (g := (![4, 6] : Fin 2 → Fin 7)) (def2_ple ℙ))).and
    (Definable.iff_of_equiv (fun as => by simp)
      (Definable.reindex (g := (![4, 1, 5] : Fin 3 → Fin 7)) (def3_forcesEq ℙ)))))
  have h6 : Definable M (fun as : Fin 6 → M =>
      ∃ s : M, ple ℙ (as 4) (as 3) ∧ opairM (as 5) s ∈ₘ as 2 ∧ ple ℙ (as 4) s ∧
      ForcesEq ℙ (as 4) (as 1) (as 5)) :=
    (Definable.ex h7).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
  have h5 : Definable M (fun as : Fin 5 → M =>
      ∃ π s : M, ple ℙ (as 4) (as 3) ∧ opairM π s ∈ₘ as 2 ∧ ple ℙ (as 4) s ∧
      ForcesEq ℙ (as 4) (as 1) π) :=
    (Definable.ex h6).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
  have h4_ex : Definable M (fun as : Fin 4 → M =>
      ∃ r π s : M, ple ℙ r (as 3) ∧ opairM π s ∈ₘ as 2 ∧ ple ℙ r s ∧
      ForcesEq ℙ r (as 1) π) :=
    (Definable.ex h5).iff_of_equiv fun as => by simp only [Fin.snoc]; rfl
  have h4 : Definable M (fun as : Fin 4 → M =>
      ple ℙ (as 3) (as 0) → ∃ r π s : M, ple ℙ r (as 3) ∧ opairM π s ∈ₘ as 2 ∧ ple ℙ r s ∧
      ForcesEq ℙ r (as 1) π) :=
    (Definable.iff_of_equiv (fun as => by simp)
      (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) (def2_ple ℙ))).imp h4_ex
  have h3_all : Def3 M (fun p σ τ =>
      ∀ q : M, ple ℙ q p → ∃ r π s : M, ple ℙ r q ∧ opairM π s ∈ₘ τ ∧ ple ℙ r s ∧
      ForcesEq ℙ r σ π) :=
    (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact (Def3.of_def1_0 (Def1.mem_const ℙ.P)).and
    ((Def3.of_def1_1 (def1_isPName ℙ)).and ((Def3.of_def1_2 (def1_isPName ℙ)).and h3_all))

lemma forcesMem_le {p q σ τ : M} (hqp : ple ℙ q p) (h : ForcesMem ℙ p σ τ) : ForcesMem ℙ q σ τ :=
  ⟨ple_mem_left ℙ hqp, h.2.1, h.2.2.1, fun u huq => h.2.2.2 u (ple_trans ℙ huq hqp)⟩

lemma forcesMem_dense {p σ τ : M} (hp : p ∈ₘ ℙ.P) (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ)
    (hd : ∀ q : M, ple ℙ q p → ∃ r : M, ple ℙ r q ∧ ForcesMem ℙ r σ τ) : ForcesMem ℙ p σ τ := by
  refine ⟨hp, hσ, hτ, fun q hqp => ?_⟩
  obtain ⟨r₁, hr₁q, hfm⟩ := hd q hqp
  obtain ⟨r₂, π, s, hr₂r₁, hπs, hr₂s, hfeq⟩ := hfm.2.2.2 r₁ (ple_refl ℙ hfm.1)
  exact ⟨r₂, π, s, ple_trans ℙ hr₂r₁ hr₁q, hπs, hr₂s, hfeq⟩

lemma forcesMem_of_mem_name {p σ τ s : M} (hτ : IsPName ℙ τ)
    (hmem : opairM σ s ∈ₘ τ) (hps : ple ℙ p s) : ForcesMem ℙ p σ τ := by
  have hp : p ∈ₘ ℙ.P := ple_mem_left ℙ hps
  have hσ : IsPName ℙ σ := (isPName_of_mem ℙ hτ hmem).1
  exact ⟨hp, hσ, hτ, fun q hqp =>
    ⟨q, σ, s, ple_refl ℙ (ple_mem_left ℙ hqp), hmem, ple_trans ℙ hqp hps,
      forcesEq_refl ℙ (ple_mem_left ℙ hqp) hσ⟩⟩

lemma forcesMem_congr {p σ₁ σ₂ τ₁ τ₂ : M}
    (hσ : ForcesEq ℙ p σ₁ σ₂) (hτ : ForcesEq ℙ p τ₁ τ₂) (hm : ForcesMem ℙ p σ₁ τ₁) :
    ForcesMem ℙ p σ₂ τ₂ := by
  have ⟨hp, _, hσ₂⟩ := forcesEq_mem_P ℙ hσ
  have ⟨_, hτ₁, hτ₂⟩ := forcesEq_mem_P ℙ hτ
  refine ⟨hp, hσ₂, hτ₂, fun q hqp => ?_⟩
  obtain ⟨r₁, π₁, s₁, hr₁q, hπ₁, hr₁s₁, hfeq1⟩ := hm.2.2.2 q hqp
  obtain ⟨r₂, π₂, s₂, hr₂r₁, hπ₂, hr₂s₂, hfeq2⟩ :=
    ((forcesEq_iff ℙ hp hτ₁ hτ₂).mp hτ).1 π₁ s₁ hπ₁ r₁ (ple_trans ℙ hr₁q hqp) hr₁s₁
  have hσ_r₂ : ForcesEq ℙ r₂ σ₂ σ₁ := forcesEq_symm ℙ (forcesEq_le ℙ (ple_trans ℙ hr₂r₁
    (ple_trans ℙ hr₁q hqp)) hσ)
  exact ⟨r₂, π₂, s₂, ple_trans ℙ hr₂r₁ hr₁q, hπ₂, hr₂s₂,
    forcesEq_trans ℙ (forcesEq_trans ℙ hσ_r₂ (forcesEq_le ℙ hr₂r₁ hfeq1)) hfeq2⟩

/-! ### 2. Full Kunen Weak Forcing `Forces ℙ p φ xs` & Definability Lemma -/

/-- Extract the `Fin n` index of any `ZFCLanguage`-term in `Empty ⊕ Fin n` (since `ZFCLanguage`
has no
function symbols and `Empty` has no elements). -/
def termIdx {n : ℕ} : ZFCLanguage.Term (Empty ⊕ Fin n) → Fin n
  | Term.var (Sum.inl e) => e.elim
  | Term.var (Sum.inr i) => i
  | Term.func f _ => f.elim

lemma term_realize_eq_var {A : Type*} [ZFCLanguage.Structure A] {n : ℕ}
    (t : ZFCLanguage.Term (Empty ⊕ Fin n)) (xs : Fin n → A) :
    t.realize (Sum.elim Empty.elim xs) = xs (termIdx t) := by
  cases t with
  | var s => cases s with
    | inl e => exact e.elim
    | inr i => rfl
  | func f _ => exact f.elim

/-- Internal Kunen weak forcing relation `Forces ℙ p φ xs` (`p ⊩* φ(xs)`) by structural
recursion on `φ : ZFCLanguage.BoundedFormula Empty n`. -/
def Forces : ∀ {n : ℕ}, M → ZFCLanguage.BoundedFormula Empty n → (Fin n → M) → Prop
  | _, _, .falsum, _ => False
  | _, p, .equal t₁ t₂, xs => ForcesEq ℙ p (xs (termIdx t₁)) (xs (termIdx t₂))
  | _, p, .rel (l := l) R ts, xs =>
    match l, R, ts with
    | 2, PUnit.unit, ts => ForcesMem ℙ p (xs (termIdx (ts 0))) (xs (termIdx (ts 1)))
    | 0, R, _ => R.elim
    | 1, R, _ => R.elim
    | _ + 3, R, _ => R.elim
  | _, p, .imp φ ψ, xs =>
    p ∈ₘ ℙ.P ∧ ∀ q : M, ple ℙ q p → Forces q φ xs → Forces q ψ xs
  | _, p, .all φ, xs =>
    p ∈ₘ ℙ.P ∧ ∀ σ : M, IsPName ℙ σ → Forces p φ (Fin.snoc xs σ)

lemma forces_mem_P {n : ℕ} {p : M} {φ : ZFCLanguage.BoundedFormula Empty n} {xs : Fin n → M}
    (h : Forces ℙ p φ xs) : p ∈ₘ ℙ.P := by
  induction φ with
  | falsum => exact h.elim
  | equal t₁ t₂ => exact (forcesEq_mem_P ℙ h).1
  | rel R ts =>
    rename_i l
    match l, R, ts, h with
    | 2, PUnit.unit, _, h => exact h.1
    | 0, R, _, _ => exact R.elim
    | 1, R, _, _ => exact R.elim
    | _ + 3, R, _, _ => exact R.elim
  | imp _ _ _ _ => exact h.1
  | all _ _ => exact h.1

/-- Strengthening (downward monotonicity) of Kunen weak forcing. -/
theorem forces_le {n : ℕ} {p q : M} {φ : ZFCLanguage.BoundedFormula Empty n} {xs : Fin n → M}
    (hqp : ple ℙ q p) (h : Forces ℙ p φ xs) : Forces ℙ q φ xs := by
  induction φ generalizing p q with
  | falsum => exact h.elim
  | equal t₁ t₂ => exact forcesEq_le ℙ hqp h
  | rel R ts =>
    rename_i l
    match l, R, ts, h with
    | 2, PUnit.unit, _, h => exact forcesMem_le ℙ hqp h
    | 0, R, _, _ => exact R.elim
    | 1, R, _, _ => exact R.elim
    | _ + 3, R, _, _ => exact R.elim
  | imp φ ψ _ _ =>
    exact ⟨ple_mem_left ℙ hqp, fun r hrq hφ => h.2 r (ple_trans ℙ hrq hqp) hφ⟩
  | all φ ih =>
    exact ⟨ple_mem_left ℙ hqp, fun σ hσ => ih hqp (h.2 σ hσ)⟩

/-- Dense-closure of Kunen weak forcing for every `ZFCLanguage`-formula. -/
theorem forces_dense {n : ℕ} {p : M} {φ : ZFCLanguage.BoundedFormula Empty n} {xs : Fin n → M}
    (hp : p ∈ₘ ℙ.P) (hxs : ∀ i : Fin n, IsPName ℙ (xs i))
    (hd : ∀ q : M, ple ℙ q p → ∃ r : M, ple ℙ r q ∧ Forces ℙ r φ xs) :
    Forces ℙ p φ xs := by
  induction φ generalizing p with
  | falsum =>
    obtain ⟨_, _, hbot⟩ := hd p (ple_refl ℙ hp)
    exact hbot
  | equal t₁ t₂ =>
    exact forcesEq_dense ℙ hp (hxs (termIdx t₁)) (hxs (termIdx t₂)) hd
  | rel R ts =>
    rename_i l
    match l, R, ts, hd with
    | 2, PUnit.unit, ts, hd =>
      exact forcesMem_dense ℙ hp (hxs (termIdx (ts 0))) (hxs (termIdx (ts 1))) hd
    | 0, R, _, _ => exact R.elim
    | 1, R, _, _ => exact R.elim
    | _ + 3, R, _, _ => exact R.elim
  | imp φ ψ _ ihψ =>
    refine ⟨hp, fun q hqp hφ => ?_⟩
    refine ihψ (ple_mem_left ℙ hqp) hxs fun u huq => ?_
    obtain ⟨r, hru, hrimp⟩ := hd u (ple_trans ℙ huq hqp)
    exact ⟨r, hru, hrimp.2 r (ple_refl ℙ hrimp.1) (forces_le ℙ (ple_trans ℙ hru huq) hφ)⟩
  | all φ ih =>
    rename_i m
    refine ⟨hp, fun σ hσ => ?_⟩
    have hxs' : ∀ i : Fin (m + 1), IsPName ℙ ((Fin.snoc xs σ : Fin (m + 1) → M) i) := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hσ
      · simpa only [Fin.snoc_castSucc] using hxs j
    refine ih hp hxs' fun q hqp => ?_
    obtain ⟨r, hrq, hrall⟩ := hd q hqp
    exact ⟨r, hrq, hrall.2 σ hσ⟩

/-- **Definability Lemma**: for every `φ : ZFCLanguage.BoundedFormula Empty n`, the relation
`(p, xs) ↦ Forces ℙ p φ xs` is first-order definable inside `M`. -/
theorem definable_forces {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) :
    Definable M (fun as : Fin (n + 1) → M => Forces ℙ (as 0) φ (fun i => as i.succ)) := by
  induction φ with
  | falsum => exact Definable.false
  | equal t₁ t₂ =>
    refine Definable.iff_of_equiv (fun as => by simp [Forces])
      (Definable.reindex (g := ![0, (termIdx t₁).succ, (termIdx t₂).succ]) (def3_forcesEq ℙ))
  | rel R ts =>
    rename_i l
    match l, R, ts with
    | 2, PUnit.unit, ts =>
      refine Definable.iff_of_equiv (fun as => by simp [Forces])
        (Definable.reindex (g := ![0, (termIdx (ts 0)).succ, (termIdx (ts 1)).succ])
          (def3_forcesMem ℙ))
    | 0, R, _ => exact R.elim
    | 1, R, _ => exact R.elim
    | _ + 3, R, _ => exact R.elim
  | imp φ ψ ihφ ihψ =>
    rename_i m
    -- Context `Fin (m + 2)`: `0=p, 1..m=xs, m+1=q`.
    have hq_le : Definable M (fun bs : Fin (m + 2) → M => ple ℙ (bs (Fin.last (m + 1))) (bs 0)) :=
      Definable.iff_of_equiv (fun bs => by simp)
        (Definable.reindex (g := ![Fin.last (m + 1), 0]) (def2_ple ℙ))
    let g_shift : Fin (m + 1) → Fin (m + 2) := fun i =>
      if i.val = 0 then Fin.last (m + 1) else i.castSucc
    have hg0 : g_shift 0 = Fin.last (m + 1) := by simp [g_shift]
    have hgs : ∀ i : Fin m, g_shift i.succ = i.succ.castSucc := fun i => by simp [g_shift]
    have hq_φ : Definable M (fun bs : Fin (m + 2) → M =>
        Forces ℙ (bs (Fin.last (m + 1))) φ (fun i => bs i.succ.castSucc)) :=
      Definable.iff_of_equiv (fun bs => by simp only [Function.comp_apply, hg0, hgs])
        (Definable.reindex g_shift ihφ)
    have hq_ψ : Definable M (fun bs : Fin (m + 2) → M =>
        Forces ℙ (bs (Fin.last (m + 1))) ψ (fun i => bs i.succ.castSucc)) :=
      Definable.iff_of_equiv (fun bs => by simp only [Function.comp_apply, hg0, hgs])
        (Definable.reindex g_shift ihψ)
    have hall_q : Definable M (fun as : Fin (m + 1) → M =>
        ∀ q : M, ple ℙ q (as 0) → Forces ℙ q φ (fun i => as i.succ) → Forces ℙ q ψ (fun i => as
          i.succ)) :=
      (Definable.all ((hq_le.and hq_φ).imp hq_ψ)).iff_of_equiv fun as => by
        have hsnoc_succ : ∀ q : M, (fun i : Fin m => (Fin.snoc as q : Fin (m + 2) → M)
          (Fin.castSucc (Fin.succ i))) =
            (fun i => as i.succ) := by
          intro q; funext i; simp only [Fin.snoc_castSucc]
        have hsnoc_0 : ∀ q : M, (Fin.snoc as q : Fin (m + 2) → M) 0 = as 0 := fun q => by
          change (Fin.snoc as q : Fin (m + 2) → M) (Fin.castSucc (0 : Fin (m + 1))) = as 0
          simp only [Fin.snoc_castSucc]
        simp only [Fin.snoc_last, hsnoc_succ, hsnoc_0]
        exact ⟨fun h q h1 h2 => h q ⟨h1, h2⟩, fun h q ⟨h1, h2⟩ => h q h1 h2⟩
    have hpP : Definable M (fun as : Fin (m + 1) → M => as 0 ∈ₘ ℙ.P) :=
      Definable.iff_of_equiv (fun as => by simp)
        (Definable.reindex (g := ![0]) (Def1.mem_const ℙ.P))
    exact (hpP.and hall_q).iff_of_equiv fun _ => Iff.rfl
  | all φ ih =>
    rename_i m
    have hname : Definable M (fun bs : Fin (m + 2) → M => IsPName ℙ (bs (Fin.last (m + 1)))) :=
      Definable.iff_of_equiv (fun bs => by simp)
        (Definable.reindex (g := ![Fin.last (m + 1)]) (def1_isPName ℙ))
    have hbody : Definable M (fun bs : Fin (m + 2) → M =>
        Forces ℙ (bs 0) φ (Fin.snoc (fun i : Fin m => bs (Fin.castSucc (Fin.succ i))) (bs
          (Fin.last (m + 1))))) :=
      ih.iff_of_equiv fun bs => by
        have heq : (fun i : Fin (m + 1) => bs i.succ) =
            (Fin.snoc (fun i : Fin m => bs (Fin.castSucc (Fin.succ i))) (bs (Fin.last (m + 1))) :
              Fin (m + 1) → M) := by
          funext i
          cases i using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast j => simp [Fin.snoc_castSucc]
        rw [heq]
    have hall_σ : Definable M (fun as : Fin (m + 1) → M =>
        ∀ σ : M, IsPName ℙ σ → Forces ℙ (as 0) φ (Fin.snoc (fun i => as i.succ) σ)) :=
      (Definable.all (hname.imp hbody)).iff_of_equiv fun as => by
        have hsnoc_0 : ∀ σ : M, (Fin.snoc as σ : Fin (m + 2) → M) 0 = as 0 := fun σ => by
          change (Fin.snoc as σ : Fin (m + 2) → M) (Fin.castSucc (0 : Fin (m + 1))) = as 0
          simp only [Fin.snoc_castSucc]
        have hsnoc_s : ∀ σ : M, (fun i : Fin m => (Fin.snoc as σ : Fin (m + 2) → M) (Fin.castSucc
          (Fin.succ i))) =
            (fun i => as i.succ) := by
          intro σ; funext i; simp only [Fin.snoc_castSucc]
        simp only [Fin.snoc_last, hsnoc_0, hsnoc_s]
    have hpP : Definable M (fun as : Fin (m + 1) → M => as 0 ∈ₘ ℙ.P) :=
      Definable.iff_of_equiv (fun as => by simp)
        (Definable.reindex (g := ![0]) (Def1.mem_const ℙ.P))
    exact (hpP.and hall_σ).iff_of_equiv fun _ => Iff.rfl

omit hM in
/-- Fix the trailing `k` arguments of a definable predicate on `Fin (r + k) → M`. -/
lemma definable_fix_tail {r : ℕ} : ∀ {k : ℕ} {P : (Fin (r + k) → M) → Prop},
    Definable M P → ∀ ys : Fin k → M, Definable M (fun xs : Fin r → M => P (Fin.append xs ys))
  | 0, P, hP, ys =>
    hP.iff_of_equiv fun xs => by
      have heq : Fin.append xs ys = xs := by
        funext i
        have hlt : i.val < r := i.isLt
        simp only [Fin.append, Fin.addCases, hlt, ↓reduceDIte]
        exact congrArg xs (Fin.ext rfl)
      rw [heq]
  | k + 1, P, hP, ys => by
    have hfix : Definable M (fun zs : Fin (r + k) → M => P (Fin.snoc zs (ys (Fin.last k)))) :=
      Definable.fix_last (ys (Fin.last k)) hP
    have hrec := definable_fix_tail hfix (Fin.init ys)
    refine hrec.iff_of_equiv fun xs => ?_
    have heq : (Fin.snoc (Fin.append xs (Fin.init ys)) (ys (Fin.last k)) : Fin (r + (k + 1)) → M) =
        Fin.append xs ys := by
      funext i
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.append, Fin.addCases]
        split_ifs with h
        · exfalso; simp only [Fin.val_last] at h; change r + k < r at h; omega
        · simp only [eq_rec_constant]
          exact congrArg ys (Fin.ext (by simp))
      | cast j =>
        simp only [Fin.snoc_castSucc, Fin.append, Fin.addCases, Fin.init]
        by_cases hlt : j.val < r
        · simp only [hlt, Fin.val_castSucc, ↓reduceDIte]; exact congrArg xs (Fin.ext rfl)
        · simp only [hlt, Fin.val_castSucc, ↓reduceDIte, eq_rec_constant]
          exact congrArg ys (Fin.ext rfl)
    rw [heq]

/-- Parameterized specialization of `definable_forces` with fixed names `xs : Fin n → M`:
`p ↦ Forces ℙ p φ xs` is `Def1 M`. -/
lemma def1_forces {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) (xs : Fin n → M) :
    Def1 M (fun p => Forces ℙ p φ xs) := by
  have h1 := definable_fix_tail (r := 1) (k := n) (P := fun as : Fin (1 + n) → M =>
      Forces ℙ (as 0) φ (fun i => as ⟨i.val + 1, by omega⟩))
    (Definable.iff_of_equiv (fun as => by
      have hsucc : (fun i : Fin n => as (⟨i.val + 1, by omega⟩ : Fin (1 + n))) =
          (fun i : Fin n => as (Fin.cast (Nat.add_comm n 1) i.succ)) := by
        funext i; exact congrArg as (Fin.ext (by simp))
      have h0 : as 0 = as (Fin.cast (Nat.add_comm n 1) 0) := congrArg as (Fin.ext rfl)
      simp only [Function.comp_apply, ← h0, hsucc])
      (Definable.reindex (g := Fin.cast (Nat.add_comm n 1)) (definable_forces ℙ φ))) xs
  refine h1.iff_of_equiv fun bs => ?_
  have h0 : Fin.append bs xs (0 : Fin (1 + n)) = bs 0 := by
    simp only [Fin.append, Fin.addCases, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte]
    exact congrArg bs (Fin.ext rfl)
  have hs : (fun i : Fin n => Fin.append bs xs ⟨i.val + 1, by omega⟩) = xs := by
    funext i
    simp only [Fin.append, Fin.addCases]
    have hge : ¬ (i.val + 1 < 1) := by omega
    simp only [hge, ↓reduceDIte, eq_rec_constant]
    exact congrArg xs (Fin.ext (by change i.val + 1 - 1 = i.val; omega))
  rw [h0, hs]

/-- Parameterized specialization of `definable_forces` with fixed `xs : Fin n → M` and
one free name `σ`: `(s, σ) ↦ Forces ℙ s φ (Fin.snoc xs σ)` is `Def2 M`. -/
lemma def2_forces_snoc {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) (xs : Fin n → M) :
    Def2 M (fun s σ => Forces ℙ s φ (Fin.snoc xs σ)) := by
  let g : Fin (n + 2) → Fin (2 + n) := fun i =>
    if h0 : i.val = 0 then 0
    else if hlast : i.val = n + 1 then 1
    else ⟨i.val + 1, by omega⟩
  have hP : Definable M (fun as : Fin (2 + n) → M =>
      Forces ℙ (as 0) φ (Fin.snoc (fun i : Fin n => as ⟨i.val + 2, by omega⟩) (as 1))) :=
    Definable.iff_of_equiv (fun as => by
      have hg0 : g 0 = 0 := by simp [g]
      have hgs : (fun i : Fin (n + 1) => as (g i.succ)) =
          (Fin.snoc (fun i : Fin n => as ⟨i.val + 2, by omega⟩) (as 1) : Fin (n + 1) → M) := by
        funext i
        cases i using Fin.lastCases with
        | last => simp [g, Fin.snoc_last]
        | cast j =>
          have hne : j.val ≠ n := by omega
          simp [g, hne, Fin.snoc_castSucc]
      simp only [Function.comp_apply, hg0, hgs]) (Definable.reindex g (definable_forces ℙ φ))
  have h2 := definable_fix_tail (r := 2) (k := n) hP xs
  refine h2.iff_of_equiv fun bs => ?_
  have h0 : Fin.append bs xs (0 : Fin (2 + n)) = bs 0 := by
    simp only [Fin.append, Fin.addCases, Fin.val_zero, Nat.zero_lt_two, ↓reduceDIte]
    exact congrArg bs (Fin.ext rfl)
  have h1 : Fin.append bs xs (1 : Fin (2 + n)) = bs 1 := by
    simp only [Fin.append, Fin.addCases]
    have hv1 : (1 : Fin (2 + n)).val = 1 := Nat.mod_eq_of_lt (by omega : (1 : ℕ) < 2 + n)
    have hlt1 : (1 : Fin (2 + n)).val < 2 := by rw [hv1]; omega
    simp only [hlt1, ↓reduceDIte]
    exact congrArg bs (Fin.ext (by change (1 : Fin (2 + n)).val = 1; exact hv1))
  have hs : (fun i : Fin n => Fin.append bs xs ⟨i.val + 2, by omega⟩) = xs := by
    funext i
    simp only [Fin.append, Fin.addCases]
    have hge : ¬ (i.val + 2 < 2) := by omega
    simp only [hge, ↓reduceDIte, eq_rec_constant]
    exact congrArg xs (Fin.ext (by change i.val + 2 - 2 = i.val; omega))
  rw [h0, h1, hs]

/-! ### 3. Quotient Generic Extension `ForcingExt ℙ G hG` (`M^ℙ/G`) & Truth Lemma -/

/-- Subtype of internal `ℙ`-names in `M`. -/
abbrev PName (ℙ : ForcingPoset M) : Type _ :=
  {τ : M // IsPName ℙ τ}

/-- Generic equivalence relation on `PName ℙ` induced by a generic filter `G`. -/
def setoidG {G : Set M} (hG : IsGenericFilter ℙ G) : Setoid (PName ℙ) where
  r σ τ := ∃ p : M, p ∈ G ∧ ForcesEq ℙ p σ.val τ.val
  iseqv :=
    ⟨fun σ => ⟨ℙ.one, hG.one_mem, forcesEq_refl ℙ ℙ.one_mem σ.property⟩,
     fun ⟨p, hp, hfeq⟩ => ⟨p, hp, forcesEq_symm ℙ hfeq⟩,
     fun ⟨_p, hp, h1⟩ ⟨_q, hq, h2⟩ =>
       let ⟨r, hr, hrp, hrq⟩ := hG.compat hp hq
       ⟨r, hr, forcesEq_trans ℙ (forcesEq_le ℙ hrp h1) (forcesEq_le ℙ hrq h2)⟩⟩

/-- The generic extension `M^ℙ/G` as a quotient of `PName ℙ` (no well-foundedness of `M`
  required). -/
def ForcingExt {G : Set M} (hG : IsGenericFilter ℙ G) : Type _ :=
  Quotient (setoidG ℙ hG)

/-- The canonical projection `PName ℙ → ForcingExt ℙ hG`. -/
def mkExt {G : Set M} (hG : IsGenericFilter ℙ G) (σ : PName ℙ) : ForcingExt ℙ hG :=
  Quotient.mk (setoidG ℙ hG) σ

/-- Countability is preserved: if `M` is countable, then `ForcingExt ℙ hG` is countable. -/
instance instCountableForcingExt [Countable M] {G : Set M} (hG : IsGenericFilter ℙ G) :
    Countable (ForcingExt ℙ hG) := by
  have : Countable (PName ℙ) := Subtype.countable
  exact Function.Surjective.countable (f := mkExt ℙ hG) Quot.exists_rep

instance instNonemptyForcingExt {G : Set M} (hG : IsGenericFilter ℙ G) :
    Nonempty (ForcingExt ℙ hG) :=
  ⟨mkExt ℙ hG ⟨emptyM M, isPName_empty ℙ⟩⟩

/-- Well-defined membership relation on `ForcingExt ℙ hG`. -/
def memExt {G : Set M} (hG : IsGenericFilter ℙ G) :
    ForcingExt ℙ hG → ForcingExt ℙ hG → Prop :=
  Quotient.lift₂ (fun σ τ : PName ℙ => ∃ p : M, p ∈ G ∧ ForcesMem ℙ p σ.val τ.val)
    (fun σ₁ τ₁ σ₂ τ₂ ⟨p₁, hp₁, hσ⟩ ⟨p₂, hp₂, hτ⟩ => propext
      ⟨fun ⟨q, hq, hm⟩ => by
        obtain ⟨r₁, hr₁, hr₁p₁, hr₁p₂⟩ := hG.compat hp₁ hp₂
        obtain ⟨r, hr, hrr₁, hrq⟩ := hG.compat hr₁ hq
        exact ⟨r, hr, forcesMem_congr ℙ (forcesEq_le ℙ (ple_trans ℙ hrr₁ hr₁p₁) hσ)
          (forcesEq_le ℙ (ple_trans ℙ hrr₁ hr₁p₂) hτ) (forcesMem_le ℙ hrq hm)⟩,
       fun ⟨q, hq, hm⟩ => by
        obtain ⟨r₁, hr₁, hr₁p₁, hr₁p₂⟩ := hG.compat hp₁ hp₂
        obtain ⟨r, hr, hrr₁, hrq⟩ := hG.compat hr₁ hq
        exact ⟨r, hr, forcesMem_congr ℙ
          (forcesEq_symm ℙ (forcesEq_le ℙ (ple_trans ℙ hrr₁ hr₁p₁) hσ))
          (forcesEq_symm ℙ (forcesEq_le ℙ (ple_trans ℙ hrr₁ hr₁p₂) hτ))
          (forcesMem_le ℙ hrq hm)⟩⟩)

/-- `ZFCLanguage`-structure on the generic extension `ForcingExt ℙ hG`. -/
instance instStructureForcingExt {G : Set M} (hG : IsGenericFilter ℙ G) :
    ZFCLanguage.Structure (ForcingExt ℙ hG) where
  funMap := fun f => f.elim
  RelMap := fun {l} R =>
    match l, R with
    | 2, PUnit.unit => fun xs => memExt ℙ hG (xs 0) (xs 1)
    | 0, R => R.elim
    | 1, R => R.elim
    | _ + 3, R => R.elim

lemma mkExt_eq_iff {G : Set M} (hG : IsGenericFilter ℙ G) (σ τ : PName ℙ) :
    mkExt ℙ hG σ = mkExt ℙ hG τ ↔ ∃ p : M, p ∈ G ∧ ForcesEq ℙ p σ.val τ.val :=
  Quotient.eq (r := setoidG ℙ hG)

lemma mkExt_mem_iff {G : Set M} (hG : IsGenericFilter ℙ G) (σ τ : PName ℙ) :
    mkExt ℙ hG σ ∈ₘ mkExt ℙ hG τ ↔ ∃ p : M, p ∈ G ∧ ForcesMem ℙ p σ.val τ.val :=
  Iff.rfl

/-- **Fundamental Truth Lemma**: for every formula `φ : ZFCLanguage.BoundedFormula Empty n` and
tuple of `ℙ`-names `xs : Fin n → PName ℙ`, `φ` holds at `mkExt ∘ xs` in `ForcingExt ℙ hG`
if and only if some condition `p ∈ G` weakly forces `φ` at `xs`. -/
theorem truth_lemma {G : Set M} (hG : IsGenericFilter ℙ G) :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) (xs : Fin n → PName ℙ),
      φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i)) ↔
        ∃ p : M, p ∈ G ∧ Forces ℙ p φ (fun i => (xs i).val) := by
  intro n φ
  induction φ with
  | falsum =>
    intro xs
    simp [BoundedFormula.Realize, Forces]
  | equal t₁ t₂ =>
    intro xs
    simp only [BoundedFormula.Realize, term_realize_eq_var, Forces]
    exact mkExt_eq_iff ℙ hG (xs (termIdx t₁)) (xs (termIdx t₂))
  | rel R ts =>
    rename_i l
    intro xs
    match l, R, ts with
    | 2, PUnit.unit, ts =>
      simp only [BoundedFormula.Realize, term_realize_eq_var, Forces]
      exact mkExt_mem_iff ℙ hG (xs (termIdx (ts 0))) (xs (termIdx (ts 1)))
    | 0, R, _ => exact R.elim
    | 1, R, _ => exact R.elim
    | _ + 3, R, _ => exact R.elim
  | imp φ ψ ihφ ihψ =>
    rename_i m
    intro xs
    simp only [BoundedFormula.realize_imp, ihφ xs, ihψ xs, Forces]
    constructor
    · intro himp
      have hφ_def : Def1 M (fun r => Forces ℙ r φ (fun i => (xs i).val)) :=
        def1_forces ℙ φ (fun i => (xs i).val)
      have hψ_def : Def1 M (fun r => Forces ℙ r ψ (fun i => (xs i).val)) :=
        def1_forces ℙ ψ (fun i => (xs i).val)
      have himp_def : Def1 M (fun r => Forces ℙ r (φ ⟹ ψ) (fun i => (xs i).val)) :=
        def1_forces ℙ (φ ⟹ ψ) (fun i => (xs i).val)
      have hnoψ_def : Def1 M (fun r => ∀ s : M, ple ℙ s r → ¬ Forces ℙ s ψ (fun i => (xs i).val)) :=
        Def1.all_of_def2 ((def2_ple ℙ).swap.imp (Def2.of_def1_right hψ_def.not))
      have hD_def : Def1 M (fun r => Forces ℙ r (φ ⟹ ψ) (fun i => (xs i).val) ∨
          (Forces ℙ r φ (fun i => (xs i).val) ∧ ∀ s : M, ple ℙ s r → ¬ Forces ℙ s ψ (fun i =>
            (xs i).val))) :=
        himp_def.or (hφ_def.and hnoψ_def)
      set D := sepM ℙ.P hD_def
      have hD_dense : IsDenseM ℙ D := by
        refine ⟨sepM_sub hD_def, fun p hp => ?_⟩
        by_cases hfp : Forces ℙ p (φ ⟹ ψ) (fun i => (xs i).val)
        · exact ⟨p, (mem_sepM hD_def).mpr ⟨hp, Or.inl hfp⟩, ple_refl ℙ hp⟩
        · dsimp only [Forces] at hfp
          push Not at hfp
          obtain ⟨q, hqp, hqφ, hq_notψ⟩ := hfp hp
          have hex_r : ∃ r : M, ple ℙ r q ∧ ∀ s : M, ple ℙ s r → ¬ Forces ℙ s ψ (fun i =>
            (xs i).val) := by
            by_contra hnone
            push Not at hnone
            exact hq_notψ (forces_dense ℙ (ple_mem_left ℙ hqp) (fun i => (xs i).property) hnone)
          obtain ⟨r, hrq, hr_noψ⟩ := hex_r
          exact ⟨r, (mem_sepM hD_def).mpr ⟨ple_mem_left ℙ hrq, Or.inr ⟨forces_le ℙ hrq hqφ,
            hr_noψ⟩⟩,
            ple_trans ℙ hrq hqp⟩
      obtain ⟨r, hrG, hrD⟩ := hG.generic D hD_dense
      rcases ((mem_sepM hD_def).mp hrD).2 with hrimp | ⟨hrφ, hr_noψ⟩
      · exact ⟨r, hrG, hrimp⟩
      · obtain ⟨q, hqG, hqψ⟩ := himp ⟨r, hrG, hrφ⟩
        obtain ⟨s, hsG, hsr, hsq⟩ := hG.compat hrG hqG
        exact (hr_noψ s hsr (forces_le ℙ hsq hqψ)).elim
    · rintro ⟨p, hpG, _, hpimp⟩ ⟨q, hqG, hqφ⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.compat hpG hqG
      exact ⟨r, hrG, hpimp r hrp (forces_le ℙ hrq hqφ)⟩
  | all φ ih =>
    rename_i m
    intro xs
    simp only [BoundedFormula.realize_all, Forces]
    constructor
    · intro hall
      have hall_def : Def1 M (fun r => Forces ℙ r (∀' φ) (fun i => (xs i).val)) :=
        def1_forces ℙ (∀' φ) (fun i => (xs i).val)
      -- Define `r ↦ ∃ σ, IsPName ℙ σ ∧ ∀ s ≤ r, ¬ Forces ℙ s φ (Fin.snoc xs σ)`!
      have h2_f : Def2 M (fun s σ => Forces ℙ s φ (Fin.snoc (fun i => (xs i).val) σ)) :=
        def2_forces_snoc ℙ φ (fun i => (xs i).val)
      have hnoφ : Def2 M (fun r σ => ∀ s : M, ple ℙ s r → ¬ Forces ℙ s φ (Fin.snoc (fun i =>
        (xs i).val) σ)) :=
        Def2.all_of_def3 ((Def3.of_def2_02 (def2_ple ℙ).swap).imp (Def3.of_def2_12 h2_f.swap).not)
      have hcex : Def1 M (fun r => ∃ σ : M, IsPName ℙ σ ∧
          ∀ s : M, ple ℙ s r → ¬ Forces ℙ s φ (Fin.snoc (fun i => (xs i).val) σ)) :=
        Def1.ex_of_def2 ((Def2.of_def1_right (def1_isPName ℙ)).and hnoφ)
      have hD_def : Def1 M (fun r => Forces ℙ r (∀' φ) (fun i => (xs i).val) ∨
          ∃ σ : M, IsPName ℙ σ ∧ ∀ s : M, ple ℙ s r → ¬ Forces ℙ s φ (Fin.snoc (fun i =>
            (xs i).val) σ)) :=
        hall_def.or hcex
      set D := sepM ℙ.P hD_def
      have hD_dense : IsDenseM ℙ D := by
        refine ⟨sepM_sub hD_def, fun p hp => ?_⟩
        by_cases hfp : Forces ℙ p (∀' φ) (fun i => (xs i).val)
        · exact ⟨p, (mem_sepM hD_def).mpr ⟨hp, Or.inl hfp⟩, ple_refl ℙ hp⟩
        · dsimp only [Forces] at hfp
          push Not at hfp
          obtain ⟨σ, hσ, hp_not⟩ := hfp hp
          have hxs' : ∀ i : Fin (m + 1), IsPName ℙ ((Fin.snoc (fun i => (xs i).val) σ : Fin (m + 1)
            → M) i) := fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa only [Fin.snoc_last] using hσ
            · simpa only [Fin.snoc_castSucc] using (xs j).property
          have hex_r : ∃ r : M, ple ℙ r p ∧
              ∀ s : M, ple ℙ s r → ¬ Forces ℙ s φ (Fin.snoc (fun i => (xs i).val) σ) := by
            by_contra hnone
            push Not at hnone
            exact hp_not (forces_dense ℙ hp hxs' hnone)
          obtain ⟨r, hrp, hr_no⟩ := hex_r
          exact ⟨r, (mem_sepM hD_def).mpr ⟨ple_mem_left ℙ hrp, Or.inr ⟨σ, hσ, hr_no⟩⟩, hrp⟩
      obtain ⟨r, hrG, hrD⟩ := hG.generic D hD_dense
      rcases ((mem_sepM hD_def).mp hrD).2 with hrall | ⟨σ, hσ, hr_no⟩
      · exact ⟨r, hrG, hrall⟩
      · have hrel := hall (mkExt ℙ hG ⟨σ, hσ⟩)
        have hsnoc_mk : (Fin.snoc (fun i => mkExt ℙ hG (xs i)) (mkExt ℙ hG ⟨σ, hσ⟩) : Fin (m + 1)
          → ForcingExt ℙ hG) =
            (fun i => mkExt ℙ hG ((Fin.snoc xs ⟨σ, hσ⟩ : Fin (m + 1) → PName ℙ) i)) := by
          funext i
          cases i using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast j => simp [Fin.snoc_castSucc]
        rw [hsnoc_mk, ih (Fin.snoc xs ⟨σ, hσ⟩)] at hrel
        obtain ⟨q, hqG, hqφ⟩ := hrel
        obtain ⟨s, hsG, hsr, hsq⟩ := hG.compat hrG hqG
        have hsnoc_v : (fun i => ((Fin.snoc xs ⟨σ, hσ⟩ : Fin (m + 1) → PName ℙ) i).val) =
            (Fin.snoc (fun i => (xs i).val) σ : Fin (m + 1) → M) := by
          funext i
          cases i using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast j => simp [Fin.snoc_castSucc]
        rw [hsnoc_v] at hqφ
        exact (hr_no s hsr (forces_le ℙ hsq hqφ)).elim
    · rintro ⟨p, hpG, _, hpall⟩ a
      refine Quotient.inductionOn a fun σ => ?_
      change φ.Realize Empty.elim (Fin.snoc (fun i => mkExt ℙ hG (xs i)) (mkExt ℙ hG σ))
      have hsnoc_mk : (Fin.snoc (fun i => mkExt ℙ hG (xs i)) (mkExt ℙ hG σ) : Fin (m + 1) →
        ForcingExt ℙ hG) =
          (fun i => mkExt ℙ hG ((Fin.snoc xs σ : Fin (m + 1) → PName ℙ) i)) := by
        funext i
        cases i using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j => simp [Fin.snoc_castSucc]
      rw [hsnoc_mk, ih (Fin.snoc xs σ)]
      refine ⟨p, hpG, ?_⟩
      have hsnoc_v : (fun i => ((Fin.snoc xs σ : Fin (m + 1) → PName ℙ) i).val) =
          (Fin.snoc (fun i => (xs i).val) σ.val : Fin (m + 1) → M) := by
        funext i
        cases i using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j => simp [Fin.snoc_castSucc]
      rw [hsnoc_v]
      exact hpall σ.val σ.property

/-- Sentence-level Truth Lemma: `ForcingExt ℙ hG ⊨ φ ↔ ∃ p ∈ G, Forces ℙ p φ Fin.elim0`. -/
theorem truth_lemma_sentence {G : Set M} (hG : IsGenericFilter ℙ G) (φ : ZFCLanguage.Sentence) :
    (ForcingExt ℙ hG ⊨ φ) ↔ ∃ p : M, p ∈ G ∧ Forces ℙ p φ Fin.elim0 := by
  have h1 := truth_lemma ℙ hG φ Fin.elim0
  have heq : (fun i : Fin 0 => mkExt ℙ hG (Fin.elim0 i)) = default := by funext i; exact i.elim0
  have heq2 : (fun i : Fin 0 => (Fin.elim0 i : PName ℙ).val) = Fin.elim0 := by
    funext i; exact i.elim0
  simpa only [Sentence.Realize, Formula.Realize, heq, heq2, Subsingleton.elim Empty.elim default]
    using h1

/-- **Fundamental Name-Membership Lemma**: an element `a : ForcingExt ℙ hG` belongs to `mkExt ℙ hG
  τ`
iff there exists a pair `⟨π, s⟩ ∈ₘ τ` with `s ∈ G` and `a = mkExt ℙ hG ⟨π, ...⟩`. -/
theorem memG_iff {G : Set M} (hG : IsGenericFilter ℙ G) (a : ForcingExt ℙ hG) (τ : PName ℙ) :
    a ∈ₘ mkExt ℙ hG τ ↔
      ∃ π s : M, ∃ hmem : opairM π s ∈ₘ τ.val, s ∈ G ∧
        a = mkExt ℙ hG ⟨π, (isPName_of_mem ℙ τ.property hmem).1⟩ := by
  refine Quotient.inductionOn a fun σ => ?_
  change (mkExt ℙ hG σ ∈ₘ mkExt ℙ hG τ) ↔ _
  rw [mkExt_mem_iff ℙ hG σ τ]
  constructor
  · rintro ⟨p, hpG, hfm⟩
    have hD_def : Def1 M (fun r => ∃ π s : M,
        opairM π s ∈ₘ τ.val ∧ ple ℙ r s ∧ ForcesEq ℙ r σ.val π) := by
      have h3 : Def3 M (fun r π s => opairM π s ∈ₘ τ.val ∧ ple ℙ r s ∧ ForcesEq ℙ r σ.val π) := by
        have hτm : Def3 M (fun _ π s => opairM π s ∈ₘ τ.val) := by
          have h3' : Def3 M (fun π s t => opairM π s ∈ₘ t) :=
            Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)
          exact Def3.of_def2_12 (Def2.of_def3_third τ.val h3')
        have hfeq : Def3 M (fun r π _ => ForcesEq ℙ r σ.val π) :=
          Def3.of_def2_01 (Def2.of_def3_second σ.val (def3_forcesEq ℙ))
        exact hτm.and ((Def3.of_def2_02 (def2_ple ℙ)).and hfeq)
      exact Def1.ex_of_def2 (Def2.ex_of_def3 h3)
    set D := sepM ℙ.P hD_def
    have hD_below : IsDenseBelowM ℙ D p := by
      refine ⟨sepM_sub hD_def, fun q _ hqp => ?_⟩
      obtain ⟨r, π, s, hrq, hπs, hrs, hfeq⟩ := hfm.2.2.2 q hqp
      exact ⟨r, (mem_sepM hD_def).mpr ⟨ple_mem_left ℙ hrq, π, s, hπs, hrs, hfeq⟩, hrq⟩
    obtain ⟨r, hrG, hrD, _⟩ := hG.meets_denseBelow ℙ hpG hD_below
    obtain ⟨π, s, hπs, hrs, hfeq⟩ := ((mem_sepM hD_def).mp hrD).2
    exact ⟨π, s, hπs, hG.upward hrG (isPName_of_mem ℙ τ.property hπs).2 hrs,
      (mkExt_eq_iff ℙ hG σ ⟨π, (isPName_of_mem ℙ τ.property hπs).1⟩).mpr ⟨r, hrG, hfeq⟩⟩
  · rintro ⟨π, s, hπs, hsG, heq⟩
    obtain ⟨q, hqG, hfeq⟩ := (mkExt_eq_iff ℙ hG σ ⟨π, (isPName_of_mem ℙ τ.property hπs).1⟩).mp heq
    obtain ⟨r, hrG, hrs, hrq⟩ := hG.compat hsG hqG
    exact ⟨r, hrG, forcesMem_congr ℙ (forcesEq_symm ℙ (forcesEq_le ℙ hrq hfeq))
      (forcesEq_refl ℙ (hG.sub_P r hrG) τ.property) (forcesMem_of_mem_name ℙ τ.property hπs hrs)⟩

/-! ### 4. Canonical Ground-Model Embedding `embedG` & Generic Filter `Gdot` -/

/-- Canonical embedding `M → ForcingExt ℙ hG` sending `x ↦ mkExt ℙ hG (checkM ℙ x)`. -/
noncomputable def embedG {G : Set M} (hG : IsGenericFilter ℙ G) (x : M) : ForcingExt ℙ hG :=
  mkExt ℙ hG ⟨checkM ℙ x, isPName_checkM ℙ x⟩

lemma mem_embedG_iff {G : Set M} (hG : IsGenericFilter ℙ G) (a : ForcingExt ℙ hG) (x : M) :
    a ∈ₘ embedG ℙ hG x ↔ ∃ y : M, y ∈ₘ x ∧ a = embedG ℙ hG y := by
  rw [embedG, memG_iff ℙ hG]
  constructor
  · rintro ⟨π, s, hmem, _, rfl⟩
    rcases (mem_checkM ℙ).mp hmem with ⟨y, hyx, heq⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    exact ⟨y, hyx, rfl⟩
  · rintro ⟨y, hyx, rfl⟩
    exact ⟨checkM ℙ y, ℙ.one, (mem_checkM ℙ).mpr ⟨y, hyx, rfl⟩, hG.one_mem, rfl⟩

/-- `embedG` preserves and reflects membership and equality (transitive embedding of `M`). -/
theorem embedG_inj_and_mem {G : Set M} (hG : IsGenericFilter ℙ G) :
    (∀ x y : M, embedG ℙ hG x = embedG ℙ hG y ↔ x = y) ∧
    (∀ x y : M, embedG ℙ hG x ∈ₘ embedG ℙ hG y ↔ x ∈ₘ y) := by
  -- Prove `ForcesEq ℙ p (checkM ℙ x) (checkM ℙ y) ↔ x = y` for every `p ∈ₘ ℙ.P` by `ord_ind` on
  -- `rankM x ∪ₘ rankM y`!
  have hcheck_eq : ∀ p x y : M, p ∈ₘ ℙ.P → (ForcesEq ℙ p (checkM ℙ x) (checkM ℙ y) ↔ x = y) := by
    have hP : Def1 M (fun α => ∀ x y p : M,
        x ∈ₘ vonNeumannM α → y ∈ₘ vonNeumannM α → p ∈ₘ ℙ.P →
          (ForcesEq ℙ p (checkM ℙ x) (checkM ℙ y) ↔ x = y)) := by
      have hmemV : Def2 M (fun α x => x ∈ₘ vonNeumannM α) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_vonNeumannM).and (Def3.of_def2_12
          Def2.mem))).iff_of_equiv
          fun α x => ⟨fun ⟨V, hV, hm⟩ => hV ▸ hm, fun h => ⟨vonNeumannM α, rfl, h⟩⟩
      have hfeqC : Def3 M (fun p x y => ForcesEq ℙ p (checkM ℙ x) (checkM ℙ y)) := by
        have h5 : Definable M (fun ys : Fin 5 → M =>
            checkM ℙ (ys 1) = ys 3 ∧ checkM ℙ (ys 2) = ys 4 ∧ ForcesEq ℙ (ys 0) (ys 3) (ys 4)) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 5)) (defFn1_checkM ℙ))).and
          ((Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5)) (defFn1_checkM ℙ))).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![0, 3, 4] : Fin 3 → Fin 5)) (def3_forcesEq ℙ))))
        have h4 : Definable M (fun xs : Fin 4 → M =>
            ∃ cy, checkM ℙ (xs 1) = xs 3 ∧ checkM ℙ (xs 2) = cy ∧ ForcesEq ℙ (xs 0) (xs 3) cy) :=
          (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Definable.ex h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨cx, cy, h1, h2, h3⟩ => by rw [← h1, ← h2] at h3; exact h3,
                 fun h => ⟨checkM ℙ (xs 1), checkM ℙ (xs 2), rfl, rfl, h⟩⟩
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (xs 1 ∈ₘ vonNeumannM (xs 0) ∧ xs 2 ∈ₘ vonNeumannM (xs 0) ∧ xs 3 ∈ₘ ℙ.P) →
            (ForcesEq ℙ (xs 3) (checkM ℙ (xs 1)) (checkM ℙ (xs 2)) ↔ xs 1 = xs 2)) :=
        ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 4)) hmemV)).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hmemV)).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const ℙ.P))))).imp
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3, 1, 2] : Fin 3 → Fin 4)) hfeqC)).iff
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 4)) Def2.eq)))
      have h3 : Def3 M (fun α x y => ∀ p : M,
          x ∈ₘ vonNeumannM α → y ∈ₘ vonNeumannM α → p ∈ₘ ℙ.P →
            (ForcesEq ℙ p (checkM ℙ x) (checkM ℙ y) ↔ x = y)) :=
        (Definable.all h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h p h1 h2 h3 => h p ⟨h1, h2, h3⟩, fun h p ⟨h1, h2, h3⟩ => h p h1 h2 h3⟩
      exact Def1.all_of_def2 (Def2.all_of_def3 h3)
    intro p x y hp
    set α := succOrdM (rankM x ∪ₘ rankM y)
    have hα : IsOrdinalM α := isOrdinalM_succ (ord_union_isOrdinal (rankM_isOrdinal x)
      (rankM_isOrdinal y))
    have hxV : x ∈ₘ vonNeumannM α :=
      (mem_vonNeumannM_succ (ord_union_isOrdinal (rankM_isOrdinal x) (rankM_isOrdinal y))).mpr
        (subM_trans (subM_vonNeumannM_rankM x)
          (vonNeumannM_mono (rankM_isOrdinal x) (ord_union_isOrdinal (rankM_isOrdinal x)
            (rankM_isOrdinal y))
            (fun z hz => mem_unionM.mpr (Or.inl hz))))
    have hyV : y ∈ₘ vonNeumannM α :=
      (mem_vonNeumannM_succ (ord_union_isOrdinal (rankM_isOrdinal x) (rankM_isOrdinal y))).mpr
        (subM_trans (subM_vonNeumannM_rankM y)
          (vonNeumannM_mono (rankM_isOrdinal y) (ord_union_isOrdinal (rankM_isOrdinal x)
            (rankM_isOrdinal y))
            (fun z hz => mem_unionM.mpr (Or.inr hz))))
    refine ord_ind hP (fun γ hγ ih x y p hxγ hyγ hpP => ?_) α hα x y p hxV hyV hp
    constructor
    · intro hfeq
      rcases (forcesEq_iff ℙ hpP (isPName_checkM ℙ x) (isPName_checkM ℙ y)).mp hfeq with ⟨h1, h2⟩
      rcases (mem_vonNeumannM hγ).mp hxγ with ⟨β₁, hβ₁γ, hxβ₁⟩
      rcases (mem_vonNeumannM hγ).mp hyγ with ⟨β₂, hβ₂γ, hyβ₂⟩
      set β := β₁ ∪ₘ β₂
      have hβ_ord : IsOrdinalM β := ord_union_isOrdinal (isOrdinalM_mem hγ hβ₁γ) (isOrdinalM_mem
        hγ hβ₂γ)
      have hβγ : β ∈ₘ γ := by
        dsimp only [β]
        rcases ord_union_eq_max (isOrdinalM_mem hγ hβ₁γ) (isOrdinalM_mem hγ hβ₂γ) with heq | heq
        · rw [heq]; exact hβ₁γ
        · rw [heq]; exact hβ₂γ
      apply extM; intro z
      constructor
      · intro hzx
        obtain ⟨r, τ', t, hrp, hτ't, _, hfeq'⟩ :=
          h1 (checkM ℙ z) ℙ.one ((mem_checkM ℙ).mpr ⟨z, hzx, rfl⟩) p (ple_refl ℙ hpP)
            (ple_one ℙ hpP)
        rcases (mem_checkM ℙ).mp hτ't with ⟨w, hwy, heq⟩
        obtain ⟨rfl, rfl⟩ := opairM_inj heq
        have hzβ : z ∈ₘ vonNeumannM β :=
          vonNeumannM_mono (isOrdinalM_mem hγ hβ₁γ) hβ_ord (fun u hu => mem_unionM.mpr
            (Or.inl hu)) z (hxβ₁ z hzx)
        have hwβ : w ∈ₘ vonNeumannM β :=
          vonNeumannM_mono (isOrdinalM_mem hγ hβ₂γ) hβ_ord (fun u hu => mem_unionM.mpr
            (Or.inr hu)) w (hyβ₂ w hwy)
        have hzw : z = w := (ih β hβγ z w r hzβ hwβ (ple_mem_left ℙ hrp)).mp hfeq'
        exact hzw ▸ hwy
      · intro hzy
        obtain ⟨r, σ', s, hrp, hσ's, _, hfeq'⟩ :=
          h2 (checkM ℙ z) ℙ.one ((mem_checkM ℙ).mpr ⟨z, hzy, rfl⟩) p (ple_refl ℙ hpP)
            (ple_one ℙ hpP)
        rcases (mem_checkM ℙ).mp hσ's with ⟨w, hwx, heq⟩
        obtain ⟨rfl, rfl⟩ := opairM_inj heq
        have hzβ : z ∈ₘ vonNeumannM β :=
          vonNeumannM_mono (isOrdinalM_mem hγ hβ₂γ) hβ_ord (fun u hu => mem_unionM.mpr
            (Or.inr hu)) z (hyβ₂ z hzy)
        have hwβ : w ∈ₘ vonNeumannM β :=
          vonNeumannM_mono (isOrdinalM_mem hγ hβ₁γ) hβ_ord (fun u hu => mem_unionM.mpr
            (Or.inl hu)) w (hxβ₁ w hwx)
        have hzw : z = w := (ih β hβγ z w r hzβ hwβ (ple_mem_left ℙ hrp)).mp hfeq'
        exact hzw ▸ hwx
    · rintro rfl; exact forcesEq_refl ℙ hpP (isPName_checkM ℙ x)
  have hinj : ∀ x y : M, embedG ℙ hG x = embedG ℙ hG y ↔ x = y := fun x y => by
    rw [embedG, embedG, mkExt_eq_iff ℙ hG]
    exact ⟨fun ⟨p, hpG, hfeq⟩ => (hcheck_eq p x y (hG.sub_P p hpG)).mp hfeq,
           fun h => ⟨ℙ.one, hG.one_mem, (hcheck_eq ℙ.one x y ℙ.one_mem).mpr h⟩⟩
  refine ⟨hinj, fun x y => ?_⟩
  rw [mem_embedG_iff ℙ hG]
  exact ⟨fun ⟨z, hzy, heq⟩ => ((hinj x z).mp heq) ▸ hzy, fun hxy => ⟨x, hxy, rfl⟩⟩

lemma embedG_inj {G : Set M} (hG : IsGenericFilter ℙ G) {x y : M} :
    embedG ℙ hG x = embedG ℙ hG y ↔ x = y :=
  (embedG_inj_and_mem ℙ hG).1 x y

lemma embedG_mem_iff {G : Set M} (hG : IsGenericFilter ℙ G) {x y : M} :
    embedG ℙ hG x ∈ₘ embedG ℙ hG y ↔ x ∈ₘ y :=
  (embedG_inj_and_mem ℙ hG).2 x y

/-- The generic filter `G` is represented inside `ForcingExt ℙ hG` by `mkExt ℙ hG ⟨Gdot ℙ, ...⟩`. -/
lemma mem_Gdot_iff {G : Set M} (hG : IsGenericFilter ℙ G) (a : ForcingExt ℙ hG) :
    a ∈ₘ mkExt ℙ hG ⟨Gdot ℙ, isPName_Gdot ℙ⟩ ↔ ∃ p : M, p ∈ G ∧ a = embedG ℙ hG p := by
  rw [memG_iff ℙ hG]
  constructor
  · rintro ⟨π, s, hmem, hsG, rfl⟩
    rcases (mem_Gdot ℙ).mp hmem with ⟨p, _, heq⟩
    obtain ⟨h1, h2⟩ := opairM_inj heq
    subst h1; subst h2
    exact ⟨s, hsG, rfl⟩
  · rintro ⟨p, hpG, rfl⟩
    exact ⟨checkM ℙ p, p, (mem_Gdot ℙ).mpr ⟨p, hG.sub_P p hpG, rfl⟩, hpG, rfl⟩

end Forcing
end Erdos1127
