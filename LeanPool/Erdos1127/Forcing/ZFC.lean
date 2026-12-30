/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Forcing.Engine

/-!
# Fundamental Theorem of Forcing: `ForcingExt ℙ hG ⊨ ZFC`

For any model `M ⊨ ZFC`, any internal forcing poset `ℙ : ForcingPoset M`, and any `M`-generic
filter `G` (`hG : IsGenericFilter ℙ G`), this module proves that the quotient generic extension
`ForcingExt ℙ hG` satisfies all principles of `ZFC`:

- Extensionality (`forcingExt_models_axExt`)
- Empty Set (`forcingExt_models_axEmpty`)
- Pairing (`forcingExt_models_axPair`)
- Union (`forcingExt_models_axUnion`)
- Infinity (`forcingExt_models_axInf`)
- Separation Schema (`forcingExt_models_axSep`, via `sepExt`)
- Power Set (`forcingExt_models_axPower`)
- Foundation / Regularity (`forcingExt_models_axReg`)
- Replacement Schema (`forcingExt_models_axRep`)
- Axiom of Choice (`forcingExt_models_axChoice`)
- Combined theorem `forcingExt_models_ZFC : ForcingExt ℙ hG ⊨ ZFC` (registered as an `instance`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Forcing

open ZFCLanguage Model

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]
variable (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

/-! ### 1. Extensionality, Empty Set, Pairing, Union, Infinity -/

/-- Extensionality in `ForcingExt ℙ hG`. -/
lemma extExt {a b : ForcingExt ℙ hG} (h : ∀ z : ForcingExt ℙ hG, z ∈ₘ a ↔ z ∈ₘ b) : a = b := by
  refine Quotient.inductionOn₂ a b (fun σ τ h => ?_) h
  -- Express `∀ z, (z ∈ σ → z ∈ τ) ∧ (z ∈ τ → z ∈ σ)` as a first-order formula!
  let φ : ZFCLanguage.BoundedFormula Empty 2 :=
    ∀' ((memF z0 z2 ⟹ memF z0 z1) ⊓ (memF z0 z1 ⟹ memF z0 z2))
  have hreal : φ.Realize Empty.elim (fun i : Fin 2 => mkExt ℙ hG (![σ, τ] i)) := by
    simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_inf,
      BoundedFormula.realize_imp,
      realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
    intro z
    exact ⟨(h z).mp, (h z).mpr⟩
  obtain ⟨p, hpG, hpφ⟩ := (truth_lemma ℙ hG φ ![σ, τ]).mp hreal
  have hpP : p ∈ₘ ℙ.P := hG.sub_P p hpG
  have hfeq : ForcesEq ℙ p σ.val τ.val := by
    refine (forcesEq_iff ℙ hpP σ.property τ.property).mpr
      ⟨fun σ' s hσ's q hqp hqs => ?_, fun τ' t hτ't q hqp hqt => ?_⟩
    · have hσ'_name : IsPName ℙ σ' := (isPName_of_mem ℙ σ.property hσ's).1
      have hfm_σ : ForcesMem ℙ q σ' σ.val := forcesMem_of_mem_name ℙ σ.property hσ's hqs
      have hall := hpφ.2 σ' hσ'_name
      have hfm_τ : ForcesMem ℙ q σ' τ.val := by
        refine forcesMem_dense ℙ (ple_mem_left ℙ hqp) hσ'_name τ.property fun u huq => ?_
        by_contra hnone
        push Not at hnone
        have hnot_A : Forces ℙ u ((memF z0 z2 ⟹ memF z0 z1) ⟹ ((memF z0 z1 ⟹ memF z0 z2) ⟹ ⊥))
            (Fin.snoc (fun i : Fin 2 => (![σ, τ] i).val) σ') := by
          let tup : Fin 3 → M := Fin.snoc (fun i : Fin 2 => (![σ, τ] i).val) σ'
          change Forces ℙ u ((memF z0 z2 ⟹ memF z0 z1) ⟹ ((memF z0 z1 ⟹ memF z0 z2) ⟹ ⊥)) tup
          refine ⟨ple_mem_left ℙ huq, fun r hru hA => ⟨ple_mem_left ℙ hru, fun w hwr _ => ?_⟩⟩
          have hw_le_u : ple ℙ w u := ple_trans ℙ hwr hru
          have hw_fm_σ : ForcesMem ℙ w σ' σ.val := forcesMem_le ℙ (ple_trans ℙ hw_le_u huq) hfm_σ
          have hw_fm_τ : ForcesMem ℙ w σ' τ.val := by
            have h1 : Forces ℙ w (memF z0 z2) tup := by
              change ForcesMem ℙ w (tup z0) (tup z2)
              have h0 : tup z0 = σ' := rfl
              have h2 : tup z2 = σ.val := rfl
              rwa [h0, h2]
            have h2 := hA.2 w hwr h1
            change ForcesMem ℙ w (tup z0) (tup z1) at h2
            have hz0 : tup z0 = σ' := rfl
            have hz1 : tup z1 = τ.val := rfl
            rwa [hz0, hz1] at h2
          exact hnone w hw_le_u hw_fm_τ
        exact hall.2 u (ple_trans ℙ huq hqp) hnot_A
      exact hfm_τ.2.2.2 q (ple_refl ℙ (ple_mem_left ℙ hqp))
    · have hτ'_name : IsPName ℙ τ' := (isPName_of_mem ℙ τ.property hτ't).1
      have hfm_τ : ForcesMem ℙ q τ' τ.val := forcesMem_of_mem_name ℙ τ.property hτ't hqt
      have hall := hpφ.2 τ' hτ'_name
      have hfm_σ : ForcesMem ℙ q τ' σ.val := by
        refine forcesMem_dense ℙ (ple_mem_left ℙ hqp) hτ'_name σ.property fun u huq => ?_
        by_contra hnone
        push Not at hnone
        have hnot_B : Forces ℙ u ((memF z0 z2 ⟹ memF z0 z1) ⟹ ((memF z0 z1 ⟹ memF z0 z2) ⟹ ⊥))
            (Fin.snoc (fun i : Fin 2 => (![σ, τ] i).val) τ') := by
          let tup : Fin 3 → M := Fin.snoc (fun i : Fin 2 => (![σ, τ] i).val) τ'
          change Forces ℙ u ((memF z0 z2 ⟹ memF z0 z1) ⟹ ((memF z0 z1 ⟹ memF z0 z2) ⟹ ⊥)) tup
          refine ⟨ple_mem_left ℙ huq, fun r hru _ => ⟨ple_mem_left ℙ hru, fun w hwr hB => ?_⟩⟩
          have hw_le_u : ple ℙ w u := ple_trans ℙ hwr hru
          have hw_fm_τ : ForcesMem ℙ w τ' τ.val := forcesMem_le ℙ (ple_trans ℙ hw_le_u huq) hfm_τ
          have hw_fm_σ : ForcesMem ℙ w τ' σ.val := by
            have h1 : Forces ℙ w (memF z0 z1) tup := by
              change ForcesMem ℙ w (tup z0) (tup z1)
              have h0 : tup z0 = τ' := rfl
              have h1' : tup z1 = τ.val := rfl
              rwa [h0, h1']
            have h2 := hB.2 w (ple_refl ℙ (ple_mem_left ℙ hwr)) h1
            change ForcesMem ℙ w (tup z0) (tup z2) at h2
            have hz0 : tup z0 = τ' := rfl
            have hz2 : tup z2 = σ.val := rfl
            rwa [hz0, hz2] at h2
          exact hnone w hw_le_u hw_fm_σ
        exact hall.2 u (ple_trans ℙ huq hqp) hnot_B
      exact hfm_σ.2.2.2 q (ple_refl ℙ (ple_mem_left ℙ hqp))
  exact (mkExt_eq_iff ℙ hG σ τ).mpr ⟨p, hpG, hfeq⟩

lemma forcingExt_models_axExt : ForcingExt ℙ hG ⊨ axExt := by
  simp only [axExt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_subF, realize_eqF,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  intro a b ⟨hab, hba⟩
  exact extExt ℙ hG fun z => ⟨hab z, hba z⟩

lemma forcingExt_models_axEmpty : ForcingExt ℙ hG ⊨ axEmpty := by
  simp only [axEmpty, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_emptyF, z0, Fin.snoc_last]
  refine ⟨mkExt ℙ hG ⟨emptyM M, isPName_empty ℙ⟩, fun a ha => ?_⟩
  rcases (memG_iff ℙ hG a ⟨emptyM M, isPName_empty ℙ⟩).mp ha with ⟨_, _, hmem, _, _⟩
  exact notMem_emptyM _ hmem

lemma mem_upairName_ext (σ τ : PName ℙ) (a : ForcingExt ℙ hG) :
    a ∈ₘ mkExt ℙ hG ⟨upairName ℙ σ.val τ.val, isPName_upairName ℙ σ.property τ.property⟩ ↔
      a = mkExt ℙ hG σ ∨ a = mkExt ℙ hG τ := by
  rw [memG_iff ℙ hG]
  constructor
  · rintro ⟨π, s, hmem, _, rfl⟩
    rcases mem_pairM.mp hmem with heq | heq
    · obtain ⟨h1, _⟩ := opairM_inj heq
      left; exact congrArg (mkExt ℙ hG) (Subtype.ext h1)
    · obtain ⟨h1, _⟩ := opairM_inj heq
      right; exact congrArg (mkExt ℙ hG) (Subtype.ext h1)
  · rintro (rfl | rfl)
    · exact ⟨σ.val, ℙ.one, mem_pairM.mpr (Or.inl rfl), hG.one_mem, rfl⟩
    · exact ⟨τ.val, ℙ.one, mem_pairM.mpr (Or.inr rfl), hG.one_mem, rfl⟩

lemma forcingExt_models_axPair : ForcingExt ℙ hG ⊨ axPair := by
  simp only [axPair, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_pairF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro a b
  refine Quotient.inductionOn₂ a b fun σ τ => ?_
  exact ⟨mkExt ℙ hG ⟨upairName ℙ σ.val τ.val, isPName_upairName ℙ σ.property τ.property⟩,
    mem_upairName_ext ℙ hG σ τ⟩

lemma forcingExt_models_axUnion : ForcingExt ℙ hG ⊨ axUnion := by
  simp only [axUnion, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_bexF, realize_memF,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro a
  refine Quotient.inductionOn a fun τ => ?_
  refine ⟨mkExt ℙ hG ⟨unionName ℙ τ.val, isPName_unionName ℙ τ.property⟩, fun z => ?_⟩
  rw [memG_iff ℙ hG]
  constructor
  · rintro ⟨ρ, r, hmem, hrG, rfl⟩
    rcases (mem_unionName ℙ).mp hmem with ⟨ρ', r', heq, _, σ, p, s, hστ, hρs, hrp, hrs⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    have hσ_name : IsPName ℙ σ := (isPName_of_mem ℙ τ.property hστ).1
    have hpG : p ∈ G := hG.upward hrG (isPName_of_mem ℙ τ.property hστ).2 hrp
    have hsG : s ∈ G := hG.upward hrG (isPName_of_mem ℙ hσ_name hρs).2 hrs
    refine ⟨mkExt ℙ hG ⟨σ, hσ_name⟩, ?_, ?_⟩
    · exact (memG_iff ℙ hG _ τ).mpr ⟨σ, p, hστ, hpG, rfl⟩
    · exact (memG_iff ℙ hG _ ⟨σ, hσ_name⟩).mpr ⟨ρ, s, hρs, hsG, rfl⟩
  · rintro ⟨b, hbτ, hzb⟩
    rcases (memG_iff ℙ hG b τ).mp hbτ with ⟨σ, p, hστ, hpG, rfl⟩
    have hσ_name : IsPName ℙ σ := (isPName_of_mem ℙ τ.property hστ).1
    rcases (memG_iff ℙ hG z ⟨σ, hσ_name⟩).mp hzb with ⟨ρ, s, hρs, hsG, rfl⟩
    obtain ⟨r, hrG, hrp, hrs⟩ := hG.compat hpG hsG
    refine ⟨ρ, r, (mem_unionName ℙ).mpr ⟨ρ, r, rfl, hG.sub_P r hrG, σ, p, s, hστ, hρs, hrp, hrs⟩,
      hrG, rfl⟩

lemma forcingExt_models_axInf : ForcingExt ℙ hG ⊨ axInf := by
  simp only [axInf, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_ballF, realize_emptyF, realize_isSuccOrdF,
    realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨embedG ℙ hG (omegaM M), ⟨embedG ℙ hG (emptyM M), fun z hz => ?_,
    (embedG_mem_iff ℙ hG).mpr mem_omegaM_zero⟩, fun a ha => ?_⟩
  · rcases (mem_embedG_iff ℙ hG z (emptyM M)).mp hz with ⟨y, hy, _⟩
    exact notMem_emptyM y hy
  · rcases (mem_embedG_iff ℙ hG a (omegaM M)).mp ha with ⟨n, hn, rfl⟩
    refine ⟨embedG ℙ hG (succOrdM n), fun z => ?_, (embedG_mem_iff ℙ hG).mpr (mem_omegaM_succ hn)⟩
    rw [mem_embedG_iff ℙ hG]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases mem_succOrdM.mp hy with rfl | hyn
      · exact Or.inr rfl
      · exact Or.inl ((embedG_mem_iff ℙ hG).mpr hyn)
    · rintro (hzn | rfl)
      · rcases (mem_embedG_iff ℙ hG z n).mp hzn with ⟨y, hyn, rfl⟩
        exact ⟨y, mem_succOrdM.mpr (Or.inr hyn), rfl⟩
      · exact ⟨n, mem_succOrdM.mpr (Or.inl rfl), rfl⟩

/-! ### 2. Separation Schema (`sepExt` & `forcingExt_models_axSep`) -/

/-- General Separation inside `ForcingExt ℙ hG` for any first-order formula `ψ` with `k` parameters
and 1 free element variable. -/
theorem sepExt {k : ℕ} (ψ : ZFCLanguage.BoundedFormula Empty (k + 1)) (ps : Fin k → PName ℙ)
    (τ : PName ℙ) :
    ∃ S : PName ℙ, ∀ a : ForcingExt ℙ hG,
      a ∈ₘ mkExt ℙ hG S ↔
        a ∈ₘ mkExt ℙ hG τ ∧ ψ.Realize Empty.elim (Fin.snoc (fun i => mkExt ℙ hG (ps i)) a) := by
  have hdef_pred : Def1 M (fun x =>
      ForcesMem ℙ (sndM x) (fstM x) τ.val ∧
      Forces ℙ (sndM x) ψ (Fin.snoc (fun i => (ps i).val) (fstM x))) := by
    have hfm : Def1 M (fun x => ForcesMem ℙ (sndM x) (fstM x) τ.val) := by
      have h3 : Def3 M (fun x p π => sndM x = p ∧ fstM x = π ∧ ForcesMem ℙ p π τ.val) :=
        (Def3.of_def2_01 defFn1_sndM).and
          ((Def3.of_def2_02 defFn1_fstM).and
            (Def3.of_def2_12 (Def2.of_def3_third τ.val (def3_forcesMem ℙ))))
      exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun x =>
        ⟨fun ⟨p, π, hp, hπ, hm⟩ => by rw [← hp, ← hπ] at hm; exact hm,
         fun h => ⟨sndM x, fstM x, rfl, rfl, h⟩⟩
    have hfψ : Def1 M (fun x => Forces ℙ (sndM x) ψ (Fin.snoc (fun i => (ps i).val) (fstM x))) := by
      have h3 : Def3 M (fun x p π => sndM x = p ∧ fstM x = π ∧
          Forces ℙ p ψ (Fin.snoc (fun i => (ps i).val) π)) :=
        (Def3.of_def2_01 defFn1_sndM).and
          ((Def3.of_def2_02 defFn1_fstM).and
            (Def3.of_def2_12 (def2_forces_snoc ℙ ψ (fun i => (ps i).val))))
      exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun x =>
        ⟨fun ⟨p, π, hp, hπ, hm⟩ => by rw [← hp, ← hπ] at hm; exact hm,
         fun h => ⟨sndM x, fstM x, rfl, rfl, h⟩⟩
    exact hfm.and hfψ
  set S_raw := sepM (domM τ.val ×ₘ ℙ.P) hdef_pred
  have hS_name : IsPName ℙ S_raw := by
    refine (isPName_iff ℙ).mpr fun x hx => ?_
    rcases mem_prodM.mp ((mem_sepM hdef_pred).mp hx).1 with ⟨π, hπ, p, hp, rfl⟩
    rcases mem_domM.mp hπ with ⟨s, hπs⟩
    exact ⟨π, p, rfl, (isPName_of_mem ℙ τ.property hπs).1, hp⟩
  refine ⟨⟨S_raw, hS_name⟩, fun a => ?_⟩
  rw [memG_iff ℙ hG]
  constructor
  · rintro ⟨π, p, hmem, hpG, rfl⟩
    have hsp := ((mem_sepM hdef_pred).mp hmem).2
    rw [fstM_opairM, sndM_opairM] at hsp
    have hπ_name : IsPName ℙ π := (isPName_of_mem ℙ hS_name hmem).1
    refine ⟨(mkExt_mem_iff ℙ hG ⟨π, hπ_name⟩ τ).mpr ⟨p, hpG, hsp.1⟩, ?_⟩
    have hsnoc_mk : (Fin.snoc (fun i => mkExt ℙ hG (ps i)) (mkExt ℙ hG ⟨π, hπ_name⟩) :
        Fin (k + 1) → ForcingExt ℙ hG) =
        (fun i => mkExt ℙ hG ((Fin.snoc ps ⟨π, hπ_name⟩ : Fin (k + 1) → PName ℙ) i)) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
    rw [hsnoc_mk, truth_lemma ℙ hG ψ (Fin.snoc ps ⟨π, hπ_name⟩)]
    refine ⟨p, hpG, ?_⟩
    have hsnoc_v : (fun i => ((Fin.snoc ps ⟨π, hπ_name⟩ : Fin (k + 1) → PName ℙ) i).val) =
        (Fin.snoc (fun i => (ps i).val) π : Fin (k + 1) → M) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
    rw [hsnoc_v]
    exact hsp.2
  · rintro ⟨haτ, hψa⟩
    rcases (memG_iff ℙ hG a τ).mp haτ with ⟨π, s, hπs, hsG, rfl⟩
    have hπ_name : IsPName ℙ π := (isPName_of_mem ℙ τ.property hπs).1
    have hsnoc_mk : (Fin.snoc (fun i => mkExt ℙ hG (ps i)) (mkExt ℙ hG ⟨π, hπ_name⟩) :
        Fin (k + 1) → ForcingExt ℙ hG) =
        (fun i => mkExt ℙ hG ((Fin.snoc ps ⟨π, hπ_name⟩ : Fin (k + 1) → PName ℙ) i)) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
    rw [hsnoc_mk, truth_lemma ℙ hG ψ (Fin.snoc ps ⟨π, hπ_name⟩)] at hψa
    obtain ⟨q, hqG, hqψ⟩ := hψa
    have hsnoc_v : (fun i => ((Fin.snoc ps ⟨π, hπ_name⟩ : Fin (k + 1) → PName ℙ) i).val) =
        (Fin.snoc (fun i => (ps i).val) π : Fin (k + 1) → M) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
    rw [hsnoc_v] at hqψ
    obtain ⟨r, hrG, hrs, hrq⟩ := hG.compat hsG hqG
    have hmemS : opairM π r ∈ₘ S_raw := by
      refine (mem_sepM hdef_pred).mpr ⟨opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨s, hπs⟩,
        hG.sub_P r hrG⟩, ?_⟩
      rw [fstM_opairM, sndM_opairM]
      exact ⟨forcesMem_of_mem_name ℙ τ.property hπs hrs, forces_le ℙ hrq hqψ⟩
    exact ⟨π, r, hmemS, hrG, rfl⟩

lemma forcingExt_models_axSep (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 1))) :
    ForcingExt ℙ hG ⊨ axSep n φ := by
  rw [axSep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memF, realize_substVars, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro psExt a
  let ps : Fin n → PName ℙ := fun i => Quotient.out (psExt i)
  have hps_eq : (fun i => mkExt ℙ hG (ps i)) = psExt := by
    funext i; exact Quotient.out_eq (psExt i)
  refine Quotient.inductionOn a fun τ => ?_
  let ψ : ZFCLanguage.BoundedFormula Empty (n + 1) := substVars (fun i : Fin (n + 1) => i) φ
  obtain ⟨S, hS⟩ := sepExt ℙ hG ψ ps τ
  refine ⟨mkExt ℙ hG S, fun z => ?_⟩
  rw [hS z, hps_eq]
  have hsub : φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc psExt (mkExt ℙ hG τ)) (mkExt ℙ hG S)) z ∘
        fun i : Fin (n + 1) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 3)) else ⟨n + 2, by omega⟩) ↔
      ψ.Realize Empty.elim (Fin.snoc psExt z) := by
    rw [realize_substVars]
    apply Iff.of_eq; congr 1
    funext i
    dsimp only [Function.comp]
    split_ifs with h
    · simp only [Fin.snoc]
      have h1 : i.val < n + 2 := by omega
      have h2 : i.val < n + 1 := by omega
      simp [h1, h2, h]
    · simp only [Fin.snoc]
      have hn : ¬ (i.val < n) := h
      simp [hn]
  exact and_congr_right fun _ => hsub.symm

/-! ### 3. Power Set (`forcingExt_models_axPower`) -/

lemma forcingExt_models_axPower : ForcingExt ℙ hG ⊨ axPower := by
  simp only [axPower, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_subF, realize_memF,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro a
  refine Quotient.inductionOn a fun τ => ?_
  -- Apply `sepExt` to `powerName ℙ τ.1` with formula `subF z0 z1` (`x ⊆ τ`)!
  let B : PName ℙ := ⟨powerName ℙ τ.val, isPName_powerName ℙ τ.property⟩
  obtain ⟨P, hP⟩ := sepExt ℙ hG (subF (n := 2) z0 z1) ![τ] B
  refine ⟨mkExt ℙ hG P, fun X => ?_⟩
  rw [hP X]
  have hreal_sub : (subF (n := 2) z0 z1).Realize Empty.elim
      (Fin.snoc (fun i : Fin 1 => mkExt ℙ hG (![τ] i)) X) ↔
      ∀ z : ForcingExt ℙ hG, z ∈ₘ X → z ∈ₘ mkExt ℙ hG τ := by
    simp only [realize_subF, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  rw [hreal_sub]
  refine ⟨fun h => h.2, fun hXsub => ⟨?_, hXsub⟩⟩
  -- Show `X ∈ₘ mkExt ℙ hG B` via a nice name `σ* ⊆ₘ domM τ.1 ×ₘ ℙ.P`!
  refine Quotient.inductionOn X (fun σ hσsub => ?_) hXsub
  have hnice_def : Def1 M (fun x => ForcesMem ℙ (sndM x) (fstM x) σ.val) := by
    have h3 : Def3 M (fun x p π => sndM x = p ∧ fstM x = π ∧ ForcesMem ℙ p π σ.val) :=
      (Def3.of_def2_01 defFn1_sndM).and
        ((Def3.of_def2_02 defFn1_fstM).and
          (Def3.of_def2_12 (Def2.of_def3_third σ.val (def3_forcesMem ℙ))))
    exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun x =>
      ⟨fun ⟨p, π, hp, hπ, hm⟩ => by rw [← hp, ← hπ] at hm; exact hm,
       fun h => ⟨sndM x, fstM x, rfl, rfl, h⟩⟩
  set σstar := sepM (domM τ.val ×ₘ ℙ.P) hnice_def
  have hmemB : opairM σstar ℙ.one ∈ₘ powerName ℙ τ.val :=
    opairM_mem_prodM.mpr ⟨mem_powersetM.mpr (sepM_sub hnice_def), mem_singM.mpr rfl⟩
  have hσstar_name : IsPName ℙ σstar := (isPName_of_mem ℙ B.property hmemB).1
  have heq : mkExt ℙ hG σ = mkExt ℙ hG ⟨σstar, hσstar_name⟩ := by
    apply extExt ℙ hG; intro z
    rw [memG_iff ℙ hG z ⟨σstar, hσstar_name⟩]
    constructor
    · intro hzσ
      have hzτ : z ∈ₘ mkExt ℙ hG τ := hσsub z hzσ
      rcases (memG_iff ℙ hG z τ).mp hzτ with ⟨π, s, hπs, _, rfl⟩
      have hπ_name : IsPName ℙ π := (isPName_of_mem ℙ τ.property hπs).1
      obtain ⟨p, hpG, hfm⟩ := (mkExt_mem_iff ℙ hG ⟨π, hπ_name⟩ σ).mp hzσ
      have hmem_star : opairM π p ∈ₘ σstar := by
        refine (mem_sepM hnice_def).mpr ⟨opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨s, hπs⟩,
          hG.sub_P p hpG⟩, ?_⟩
        rw [fstM_opairM, sndM_opairM]; exact hfm
      exact ⟨π, p, hmem_star, hpG, rfl⟩
    · rintro ⟨π, p, hmem_star, hpG, rfl⟩
      have hfm := ((mem_sepM hnice_def).mp hmem_star).2
      rw [fstM_opairM, sndM_opairM] at hfm
      exact (mkExt_mem_iff ℙ hG ⟨π, (isPName_of_mem ℙ hσstar_name hmem_star).1⟩ σ).mpr ⟨p, hpG, hfm⟩
  exact (memG_iff ℙ hG _ B).mpr ⟨σstar, ℙ.one, hmemB, hG.one_mem, heq⟩

/-! ### 4. Foundation / Regularity (`forcingExt_models_axReg`) -/

lemma forcingExt_models_axReg : ForcingExt ℙ hG ⊨ axReg := by
  simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_bexF, realize_memF,
    BoundedFormula.realize_not, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro a ⟨b, hba⟩
  refine Quotient.inductionOn₂ a b (fun τ σ₀ hσ₀τ => ?_) hba
  obtain ⟨p₀, hp₀G, hfm₀⟩ := (mkExt_mem_iff ℙ hG σ₀ τ).mp hσ₀τ
  -- Internal dense-below-`p₀` set `D`: conditions forcing some `σ ∈ τ` to be `∈`-minimal in `τ`!
  have hD_def : Def1 M (fun r => ∃ σ : M, IsPName ℙ σ ∧ ForcesMem ℙ r σ τ.val ∧
      ∀ ρ s : M, IsPName ℙ ρ → ple ℙ s r → ForcesMem ℙ s ρ σ → ¬ ForcesMem ℙ s ρ τ.val) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (IsPName ℙ (xs 2) ∧ ple ℙ (xs 3) (xs 0) ∧ ForcesMem ℙ (xs 3) (xs 2) (xs 1)) →
        ¬ ForcesMem ℙ (xs 3) (xs 2) τ.val) :=
      ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![2]) (def1_isPName ℙ))).and
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![3, 0]) (def2_ple ℙ))).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![3, 2, 1]) (def3_forcesMem ℙ))))).imp
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![3, 2]) (Def2.of_def3_third τ.val (def3_forcesMem ℙ)))).not
    have h3 : Def3 M (fun r σ ρ => ∀ s : M, IsPName ℙ ρ → ple ℙ s r → ForcesMem ℙ s ρ σ →
        ¬ ForcesMem ℙ s ρ τ.val) :=
      (Definable.all h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h s h1 h2 h3 => h s ⟨h1, h2, h3⟩, fun h s ⟨h1, h2, h3⟩ => h s h1 h2 h3⟩
    have h2 : Def2 M (fun r σ => IsPName ℙ σ ∧ ForcesMem ℙ r σ τ.val ∧
        ∀ ρ s : M, IsPName ℙ ρ → ple ℙ s r → ForcesMem ℙ s ρ σ → ¬ ForcesMem ℙ s ρ τ.val) :=
      (Def2.of_def1_right (def1_isPName ℙ)).and
        ((Def2.of_def3_third τ.val (def3_forcesMem ℙ)).and (Def2.all_of_def3 h3))
    exact Def1.ex_of_def2 h2
  set D := sepM ℙ.P hD_def
  have hD_below : IsDenseBelowM ℙ D p₀ := by
    refine ⟨sepM_sub hD_def, fun q hq hqp₀ => ?_⟩
    -- Pick the least ordinal `α` such that `∃ r ≤ q, ∃ σ ∈ₘ pNameStage ℙ α, ForcesMem ℙ r σ τ.1`!
    have hRankPred : Def1 M (fun α => ∃ r σ : M, ple ℙ r q ∧ σ ∈ₘ pNameStage ℙ α ∧ ForcesMem ℙ r σ
      τ.val) := by
      have h3 : Def3 M (fun α r σ => ple ℙ r q ∧ σ ∈ₘ pNameStage ℙ α ∧ ForcesMem ℙ r σ τ.val) := by
        have hσV : Def2 M (fun α σ => σ ∈ₘ pNameStage ℙ α) :=
          (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12
            Def2.mem))).iff_of_equiv
            fun α _σ => ⟨fun ⟨_S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
        exact (Def3.of_def1_1 (Def1.of_def2_right q (def2_ple ℙ))).and
          ((Def3.of_def2_02 hσV).and
            (Def3.of_def2_12 (Def2.of_def3_third τ.val (def3_forcesMem ℙ))))
      exact Def1.ex_of_def2 (Def2.ex_of_def3 h3)
    have hex_α : ∃ α : M, IsOrdinalM α ∧ ∃ r σ : M, ple ℙ r q ∧ σ ∈ₘ pNameStage ℙ α ∧
      ForcesMem ℙ r σ τ.val := by
      obtain ⟨α₀, hα₀, hσ₀α⟩ := σ₀.property
      exact ⟨α₀, hα₀, q, σ₀.val, ple_refl ℙ hq, hσ₀α, forcesMem_le ℙ hqp₀ hfm₀⟩
    obtain ⟨α, hα, ⟨r, σ, hrq, hσα, hrσ⟩, hα_min⟩ := ord_least hRankPred hex_α
    refine ⟨r, (mem_sepM hD_def).mpr ⟨ple_mem_left ℙ hrq, σ, ⟨α, hα, hσα⟩, hrσ, ?_⟩, hrq⟩
    intro ρ s _ hsr hfm_ρσ hfm_ρτ
    obtain ⟨u, σ', t, hus, hσ't, _, hfeq⟩ := hfm_ρσ.2.2.2 s (ple_refl ℙ hfm_ρσ.1)
    have hu_fm : ForcesMem ℙ u σ' τ.val :=
      forcesMem_congr ℙ hfeq (forcesEq_refl ℙ (ple_mem_left ℙ hus) τ.property)
        (forcesMem_le ℙ hus hfm_ρτ)
    rcases (mem_pNameStage ℙ hα).mp hσα _ hσ't with ⟨σ₁, t₁, heq, ⟨β, hβα, hσ'β⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    exact hα_min β hβα ⟨u, σ', ple_trans ℙ (ple_trans ℙ hus hsr) hrq, hσ'β, hu_fm⟩
  obtain ⟨r, hrG, hrD, _⟩ := hG.meets_denseBelow ℙ hp₀G hD_below
  obtain ⟨σ, hσ_name, hrσ, hmin⟩ := ((mem_sepM hD_def).mp hrD).2
  refine ⟨mkExt ℙ hG ⟨σ, hσ_name⟩, (mkExt_mem_iff ℙ hG ⟨σ, hσ_name⟩ τ).mpr ⟨r, hrG, hrσ⟩,
    fun c hcσ hcτ => ?_⟩
  refine Quotient.inductionOn c (fun ρ hρσ hρτ => ?_) hcσ hcτ
  obtain ⟨p₁, hp₁G, hfm₁⟩ := (mkExt_mem_iff ℙ hG ρ ⟨σ, hσ_name⟩).mp hρσ
  obtain ⟨p₂, hp₂G, hfm₂⟩ := (mkExt_mem_iff ℙ hG ρ τ).mp hρτ
  obtain ⟨s₁, hs₁G, hs₁r, hs₁p₁⟩ := hG.compat hrG hp₁G
  obtain ⟨s, hsG, hss₁, hsp₂⟩ := hG.compat hs₁G hp₂G
  exact hmin ρ.val s ρ.property (ple_trans ℙ hss₁ hs₁r)
    (forcesMem_le ℙ (ple_trans ℙ hss₁ hs₁p₁) hfm₁) (forcesMem_le ℙ hsp₂ hfm₂)

lemma regExt {X : ForcingExt ℙ hG} (hne : ∃ a : ForcingExt ℙ hG, a ∈ₘ X) :
    ∃ y : ForcingExt ℙ hG, y ∈ₘ X ∧ ∀ z : ForcingExt ℙ hG, z ∈ₘ y → ¬ (z ∈ₘ X) := by
  have hReg := forcingExt_models_axReg ℙ hG
  simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_bexF, realize_memF,
    BoundedFormula.realize_not, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hReg
  exact hReg X hne

/-! ### 5. Replacement Schema (`forcingExt_models_axRep`) -/

private theorem definable_replacement_rank (n : ℕ)
    (ψ : ZFCLanguage.BoundedFormula Empty (n + 2)) (ps : Fin n → PName ℙ) :
    Def2 M (fun u α => ∃ ρ : M, ρ ∈ₘ pNameStage ℙ α ∧
      Forces ℙ (sndM u) ψ (Fin.snoc (Fin.snoc (fun i => (ps i).val) (fstM u)) ρ)) := by
  have h3_f : Def3 M (fun p π ρ =>
      Forces ℙ p ψ (Fin.snoc (Fin.snoc (fun i => (ps i).val) π) ρ)) := by
    let g : Fin (n + 3) → Fin (3 + n) := fun i =>
      if h0 : i.val = 0 then 0
      else if h1 : i.val = n + 1 then 1
      else if h2 : i.val = n + 2 then 2
      else ⟨i.val + 2, by omega⟩
    have hP : Definable M (fun as : Fin (3 + n) → M =>
        Forces ℙ (as 0) ψ (Fin.snoc (Fin.snoc (fun i : Fin n => as ⟨i.val + 3, by omega⟩) (as 1))
          (as 2))) :=
      Definable.iff_of_equiv (fun as => by
        have hg0 : g 0 = 0 := by simp [g]
        have hgs : (fun i : Fin (n + 2) => as (g i.succ)) =
            (Fin.snoc (Fin.snoc (fun i : Fin n => as ⟨i.val + 3, by omega⟩) (as 1)) (as 2) : Fin (n
              + 2) → M) := by
          funext i
          cases i using Fin.lastCases with
          | last => simp [g, Fin.snoc_last]
          | cast j =>
            cases j using Fin.lastCases with
            | last => simp [g, Fin.snoc_castSucc, Fin.snoc_last]
            | cast l =>
              have hne1 : l.val ≠ n := by omega
              have hne2 : l.val ≠ n + 1 := by omega
              simp [g, hne1, hne2, Fin.snoc_castSucc]
        simp only [Function.comp_apply, hg0, hgs]) (Definable.reindex g (definable_forces ℙ ψ))
    have h3 := definable_fix_tail (r := 3) (k := n) hP (fun i => (ps i).val)
    refine h3.iff_of_equiv fun bs => ?_
    have h0 : Fin.append bs (fun i => (ps i).val) (0 : Fin (3 + n)) = bs 0 := by
      simp only [Fin.append, Fin.addCases, Fin.val_zero, show (0 : ℕ) < 3 by omega, ↓reduceDIte]
      exact congrArg bs (Fin.ext rfl)
    have h1 : Fin.append bs (fun i => (ps i).val) (1 : Fin (3 + n)) = bs 1 := by
      simp only [Fin.append, Fin.addCases]
      have hv : (1 : Fin (3 + n)).val = 1 := Nat.mod_eq_of_lt (by omega : (1 : ℕ) < 3 + n)
      have hlt : (1 : Fin (3 + n)).val < 3 := by rw [hv]; omega
      simp only [hlt, ↓reduceDIte]
      exact congrArg bs (Fin.ext (by change (1 : Fin (3 + n)).val = 1; exact hv))
    have h2 : Fin.append bs (fun i => (ps i).val) (2 : Fin (3 + n)) = bs 2 := by
      simp only [Fin.append, Fin.addCases]
      have hv : (2 : Fin (3 + n)).val = 2 := Nat.mod_eq_of_lt (by omega : (2 : ℕ) < 3 + n)
      have hlt : (2 : Fin (3 + n)).val < 3 := by rw [hv]; omega
      simp only [hlt, ↓reduceDIte]
      exact congrArg bs (Fin.ext (by change (2 : Fin (3 + n)).val = 2; exact hv))
    have hs : (fun i : Fin n => Fin.append bs (fun i => (ps i).val) ⟨i.val + 3, by omega⟩) =
        (fun i => (ps i).val) := by
      funext i
      simp only [Fin.append, Fin.addCases]
      have hge : ¬ (i.val + 3 < 3) := by omega
      simp only [hge, ↓reduceDIte, eq_rec_constant]
      exact congrArg (fun i => (ps i).val) (Fin.ext (by change i.val + 3 - 3 = i.val; omega))
    rw [h0, h1, h2, hs]
  have hρV : Def2 M (fun α ρ => ρ ∈ₘ pNameStage ℙ α) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_pNameStage ℙ)).and (Def3.of_def2_12
      Def2.mem))).iff_of_equiv
      fun α _ρ => ⟨fun ⟨_S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
  have hf_u : Def2 M (fun u ρ => Forces ℙ (sndM u) ψ (Fin.snoc (Fin.snoc (fun i => (ps i).val)
    (fstM u)) ρ)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        sndM (xs 0) = xs 2 ∧ fstM (xs 0) = xs 3 ∧
        Forces ℙ (xs 2) ψ (Fin.snoc (Fin.snoc (fun i => (ps i).val) (xs 3)) (xs 1))) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![0, 2]) defFn1_sndM)).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![0, 3]) defFn1_fstM)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := ![2, 3, 1]) h3_f)))
    have h3 : Def3 M (fun u ρ p => ∃ π, sndM u = p ∧ fstM u = π ∧
        Forces ℙ p ψ (Fin.snoc (Fin.snoc (fun i => (ps i).val) π) ρ)) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Def2.ex_of_def3 h3).iff_of_equiv fun u ρ =>
      ⟨fun ⟨p, π, hp, hπ, hf⟩ => by rw [← hp, ← hπ] at hf; exact hf,
       fun h => ⟨sndM u, fstM u, rfl, rfl, h⟩⟩
  exact Def2.ex_of_def3 ((Def3.of_def2_12 hρV).and (Def3.of_def2_02 hf_u))

private theorem realize_replacement_image (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 2)))
    (psExt : Fin n → ForcingExt ℙ hG) (τ : PName ℙ) :
    let ψ : ZFCLanguage.BoundedFormula Empty (n + 2) := substVars (fun i : Fin (n + 2) => i) φ
    ∀ B y x : ForcingExt ℙ hG,
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc psExt (mkExt ℙ hG τ)) B) y) x ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if i.val = n then ⟨n + 3, by omega⟩
          else ⟨n + 2, by omega⟩) ↔
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc psExt x) y) := by
  dsimp only
  intro B y x
  rw [realize_substVars]
  apply Iff.of_eq; congr 1; funext i; dsimp only [Function.comp]
  split_ifs with h1 h2
  · simp only [Fin.snoc]
    have ha : i.val < n + 3 := by omega
    have hb : i.val < n + 2 := by omega
    have hc : i.val < n + 1 := by omega
    simp [ha, hb, hc, h1]
  · simp only [Fin.snoc]
    simp [h2]
  · simp only [Fin.snoc]
    have ha : n + 2 < n + 3 := by omega
    have hb : ¬ (i.val < n + 1) := by omega
    simp [ha, hb]

lemma forcingExt_models_axRep (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 2))) :
    ForcingExt ℙ hG ⊨ axRep n φ := by
  rw [axRep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_ballF,
    BoundedFormula.realize_inf, realize_eqF, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, realize_bexF, realize_memF, realize_substVars,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro psExt a hfunc
  let ps : Fin n → PName ℙ := fun i => Quotient.out (psExt i)
  have hps_eq : (fun i => mkExt ℙ hG (ps i)) = psExt := by
    funext i; exact Quotient.out_eq (psExt i)
  refine Quotient.inductionOn a (fun τ hfunc => ?_) hfunc
  let ψ : ZFCLanguage.BoundedFormula Empty (n + 2) := substVars (fun i : Fin (n + 2) => i) φ
  have hreal_xy : ∀ x y z : ForcingExt ℙ hG,
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc psExt (mkExt ℙ hG τ)) x) y) z ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 1, by omega⟩
          else ⟨n + 2, by omega⟩) ↔
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc psExt x) y) := by
    intro x y z
    rw [realize_substVars]
    apply Iff.of_eq; congr 1; funext i; dsimp only [Function.comp]
    split_ifs with h1 h2
    · simp only [Fin.snoc]
      have ha : i.val < n + 3 := by omega
      have hb : i.val < n + 2 := by omega
      have hc : i.val < n + 1 := by omega
      simp [ha, hb, hc, h1]
    · simp only [Fin.snoc]
      have ha : n + 1 < n + 3 := by omega
      have hb : n + 1 < n + 2 := by omega
      simp [ha, hb, h2]
    · simp only [Fin.snoc]
      have ha : n + 2 < n + 3 := by omega
      have hb : ¬ (i.val < n + 1) := by omega
      simp [ha, hb]
  have hreal_xz : ∀ x y z : ForcingExt ℙ hG,
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc psExt (mkExt ℙ hG τ)) x) y) z ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 1, by omega⟩
          else ⟨n + 3, by omega⟩) ↔
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc psExt x) z) := by
    intro x y z
    rw [realize_substVars]
    apply Iff.of_eq; congr 1; funext i; dsimp only [Function.comp]
    split_ifs with h1 h2
    · simp only [Fin.snoc]
      have ha : i.val < n + 3 := by omega
      have hb : i.val < n + 2 := by omega
      have hc : i.val < n + 1 := by omega
      simp [ha, hb, hc, h1]
    · simp only [Fin.snoc]
      have ha : n + 1 < n + 3 := by omega
      have hb : n + 1 < n + 2 := by omega
      simp [ha, hb, h2]
    · simp only [Fin.snoc]
      have hb : ¬ (i.val < n + 1) := by omega
      simp [hb]
  have hreal_inB := realize_replacement_image ℙ hG n φ psExt τ
  have hfunc' : ∀ x : ForcingExt ℙ hG, x ∈ₘ mkExt ℙ hG τ →
      ∀ y z : ForcingExt ℙ hG,
        ψ.Realize Empty.elim (Fin.snoc (Fin.snoc psExt x) y) →
        ψ.Realize Empty.elim (Fin.snoc (Fin.snoc psExt x) z) → y = z := fun x hx y z h1 h2 =>
    hfunc x hx y z ⟨(hreal_xy x y z).mpr h1, (hreal_xz x y z).mpr h2⟩
  -- For each pair `u = opairM π p ∈ₘ domM τ.1 ×ₘ ℙ.P`, pick the least ordinal `α` such that
  -- `∃ ρ ∈ₘ pNameStage ℙ α, Forces ℙ p ψ (Fin.snoc (Fin.snoc ps π) ρ)`!
  have hR_rk := definable_replacement_rank ℙ n ψ ps
  let rkFn : M → M := ordMinM _ hR_rk
  have hrk_def : DefFn1 M rkFn := defFn1_ordMinM hR_rk
  set Rset := imageM (domM τ.val ×ₘ ℙ.P) hrk_def
  have hβ_ord : IsOrdinalM (sUnionM Rset) := by
    refine isOrdinalM_sUnion fun α hα => ?_
    rcases (mem_imageM hrk_def).mp hα with ⟨u, _, rfl⟩
    by_cases h : ∃ β : M, IsOrdinalM β ∧ ∃ ρ : M, ρ ∈ₘ pNameStage ℙ β ∧
        Forces ℙ (sndM u) ψ (Fin.snoc (Fin.snoc (fun i => (ps i).val) (fstM u)) ρ)
    · exact (ordMinM_spec hR_rk h).1
    · dsimp only [rkFn, ordMinM]
      simp only [h, ↓reduceDIte]
      exact isOrdinalM_empty
  set β := succOrdM (sUnionM Rset)
  have hβ : IsOrdinalM β := isOrdinalM_succ hβ_ord
  -- Build the bounding `ℙ`-name `B := pNameStage ℙ β ×ₘ singM ℙ.one` and separate the exact image!
  have hB_name : IsPName ℙ (pNameStage ℙ β ×ₘ singM ℙ.one) := by
    refine (isPName_iff ℙ).mpr fun x hx => ?_
    rcases mem_prodM.mp hx with ⟨ρ, hρ, p, hp, rfl⟩
    rw [mem_singM.mp hp]
    exact ⟨ρ, ℙ.one, rfl, ⟨β, hβ, hρ⟩, ℙ.one_mem⟩
  let B : PName ℙ := ⟨pNameStage ℙ β ×ₘ singM ℙ.one, hB_name⟩
  -- Build the `BoundedFormula Empty (n + 2)` for `∃ x ∈ τ, φ(ps, x, y)` in context `(ps, τ, y)`!
  let ψ_img : ZFCLanguage.BoundedFormula Empty (n + 2) :=
    bexF (Fin.last n).castSucc (substVars (fun i : Fin (n + 2) =>
      if h1 : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 3))
      else if h2 : i.val = n then Fin.last (n + 2)
      else ⟨n + 1, by omega⟩) φ)
  obtain ⟨Img, hImg⟩ := sepExt ℙ hG ψ_img (Fin.snoc ps τ) B
  have hreal_img : ∀ y : ForcingExt ℙ hG,
      ψ_img.Realize Empty.elim (Fin.snoc (fun i => mkExt ℙ hG ((Fin.snoc ps τ : Fin (n + 1) →
        PName ℙ) i)) y) ↔
      ∃ x : ForcingExt ℙ hG, x ∈ₘ mkExt ℙ hG τ ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc psExt x)
        y) := by
    intro y
    have hsnoc_ps : (fun i => mkExt ℙ hG ((Fin.snoc ps τ : Fin (n + 1) → PName ℙ) i)) =
        (Fin.snoc psExt (mkExt ℙ hG τ) : Fin (n + 1) → ForcingExt ℙ hG) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc, ← hps_eq]
    rw [hsnoc_ps]
    simp only [ψ_img, realize_bexF, Fin.snoc_castSucc, Fin.snoc_last]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [realize_substVars, realize_substVars]
    apply Iff.of_eq; congr 1; funext i; dsimp only [Function.comp]
    split_ifs with h1 h2
    · simp only [Fin.snoc]
      have ha : i.val < n + 2 := by omega
      have hb : i.val < n + 1 := by omega
      simp [ha, hb, h1]
    · simp only [Fin.snoc]
      simp [h2]
    · simp only [Fin.snoc]
      have ha : n + 1 < n + 2 := by omega
      have hb : ¬ (i.val < n + 1) := by omega
      simp [ha, hb]
  refine ⟨mkExt ℙ hG Img, fun y => ?_⟩
  rw [hImg y, hreal_img y]
  refine ⟨fun ⟨_, x, hxτ, hψxy⟩ => ⟨x, hxτ, (hreal_inB _ y x).mpr hψxy⟩, fun ⟨x, hxτ, hφxy⟩ => ?_⟩
  have hψxy : ψ.Realize Empty.elim (Fin.snoc (Fin.snoc psExt x) y) := (hreal_inB _ y x).mp hφxy
  refine ⟨?_, x, hxτ, hψxy⟩
  -- Prove `y ∈ₘ mkExt ℙ hG B`!
  rcases (memG_iff ℙ hG x τ).mp hxτ with ⟨π, s, hπs, _, rfl⟩
  have hπ_name : IsPName ℙ π := (isPName_of_mem ℙ τ.property hπs).1
  refine Quotient.inductionOn y (fun ρ₀ hψ' => ?_) hψxy
  let tup : Fin (n + 2) → PName ℙ := Fin.snoc (Fin.snoc ps ⟨π, hπ_name⟩) ρ₀
  have htup_mk : (fun i => mkExt ℙ hG (tup i)) =
      (Fin.snoc (Fin.snoc psExt (mkExt ℙ hG ⟨π, hπ_name⟩)) (mkExt ℙ hG ρ₀) : Fin (n + 2) →
        ForcingExt ℙ hG) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [tup, Fin.snoc_last]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [tup, Fin.snoc_castSucc, Fin.snoc_last]
      | cast l => simp [tup, Fin.snoc_castSucc, ← hps_eq]
  have htup_v : (fun i => (tup i).val) =
      (Fin.snoc (Fin.snoc (fun i => (ps i).val) π) ρ₀.val : Fin (n + 2) → M) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [tup, Fin.snoc_last]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [tup, Fin.snoc_castSucc, Fin.snoc_last]
      | cast l => simp [tup, Fin.snoc_castSucc]
  change ψ.Realize Empty.elim
    (Fin.snoc (Fin.snoc psExt (mkExt ℙ hG ⟨π, hπ_name⟩)) (mkExt ℙ hG ρ₀)) at hψ'
  have hψ'orig := hψ'
  rw [← htup_mk, truth_lemma ℙ hG ψ tup, htup_v] at hψ'
  obtain ⟨p, hpG, hpψ⟩ := hψ'
  obtain ⟨α₀, hα₀, hρ₀α⟩ := ρ₀.property
  have hex_rk : ∃ α : M, IsOrdinalM α ∧ ∃ ρ : M, ρ ∈ₘ pNameStage ℙ α ∧
      Forces ℙ (sndM (opairM π p)) ψ (Fin.snoc (Fin.snoc (fun i => (ps i).val) (fstM (opairM π p)))
        ρ) := by
    rw [fstM_opairM, sndM_opairM]; exact ⟨α₀, hα₀, ρ₀.val, hρ₀α, hpψ⟩
  have hsp := ordMinM_spec hR_rk hex_rk
  obtain ⟨ρ', hρ'α, hpψ'⟩ := hsp.2.1
  rw [fstM_opairM, sndM_opairM] at hpψ'
  have hrk_in_R : rkFn (opairM π p) ∈ₘ Rset :=
    (mem_imageM hrk_def).mpr ⟨opairM π p, opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨s, hπs⟩,
      hG.sub_P p hpG⟩, rfl⟩
  have hrk_sub_β : rkFn (opairM π p) ⊆ₘ β := fun z hz =>
    mem_succOrdM.mpr (Or.inr (mem_sUnionM.mpr ⟨_, hrk_in_R, hz⟩))
  have hρ'β : ρ' ∈ₘ pNameStage ℙ β := pNameStage_mono ℙ hsp.1 hβ hrk_sub_β ρ' hρ'α
  have hρ'_name : IsPName ℙ ρ' := ⟨β, hβ, hρ'β⟩
  -- By Truth Lemma, `ψ` holds at `(psExt, mkExt π, mkExt ρ')`, so by functionality `mkExt ρ₀ =
  -- mkExt ρ'`!
  let tup' : Fin (n + 2) → PName ℙ := Fin.snoc (Fin.snoc ps ⟨π, hπ_name⟩) ⟨ρ', hρ'_name⟩
  have htup'_mk : (fun i => mkExt ℙ hG (tup' i)) =
      (Fin.snoc (Fin.snoc psExt (mkExt ℙ hG ⟨π, hπ_name⟩)) (mkExt ℙ hG ⟨ρ', hρ'_name⟩) :
        Fin (n + 2) → ForcingExt ℙ hG) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [tup', Fin.snoc_last]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [tup', Fin.snoc_castSucc, Fin.snoc_last]
      | cast l => simp [tup', Fin.snoc_castSucc, ← hps_eq]
  have htup'_v : (fun i => (tup' i).val) =
      (Fin.snoc (Fin.snoc (fun i => (ps i).val) π) ρ' : Fin (n + 2) → M) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [tup', Fin.snoc_last]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [tup', Fin.snoc_castSucc, Fin.snoc_last]
      | cast l => simp [tup', Fin.snoc_castSucc]
  have hψ_new : ψ.Realize Empty.elim
      (Fin.snoc (Fin.snoc psExt (mkExt ℙ hG ⟨π, hπ_name⟩)) (mkExt ℙ hG ⟨ρ', hρ'_name⟩)) := by
    rw [← htup'_mk, truth_lemma ℙ hG ψ tup', htup'_v]
    exact ⟨p, hpG, hpψ'⟩
  have heq : mkExt ℙ hG ρ₀ = mkExt ℙ hG ⟨ρ', hρ'_name⟩ :=
    hfunc' (mkExt ℙ hG ⟨π, hπ_name⟩) hxτ (mkExt ℙ hG ρ₀) (mkExt ℙ hG ⟨ρ', hρ'_name⟩) hψ'orig hψ_new
  exact (memG_iff ℙ hG _ B).mpr ⟨ρ', ℙ.one, opairM_mem_prodM.mpr ⟨hρ'β, mem_singM.mpr rfl⟩,
    hG.one_mem, heq⟩

/-! ### 6. Axiom of Choice (`forcingExt_models_axChoice`) & `ForcingExt ℙ hG ⊨ ZFC` -/

/-- Exact Kuratowski ordered-pair characterization for `opairName ℙ σ τ` in `ForcingExt ℙ hG`. -/
lemma opairName_ext_spec (σ τ : PName ℙ) :
    ∃ s₁ s₂ : ForcingExt ℙ hG,
      (∀ z : ForcingExt ℙ hG, z ∈ₘ s₁ ↔ z = mkExt ℙ hG σ) ∧
      (∀ z : ForcingExt ℙ hG, z ∈ₘ s₂ ↔ z = mkExt ℙ hG σ ∨ z = mkExt ℙ hG τ) ∧
      (∀ z : ForcingExt ℙ hG, z ∈ₘ mkExt ℙ hG
          ⟨opairName ℙ σ.val τ.val, isPName_opairName ℙ σ.property τ.property⟩ ↔
        z = s₁ ∨ z = s₂) := by
  refine ⟨mkExt ℙ hG ⟨upairName ℙ σ.val σ.val, isPName_upairName ℙ σ.property σ.property⟩,
    mkExt ℙ hG ⟨upairName ℙ σ.val τ.val, isPName_upairName ℙ σ.property τ.property⟩, ?_, ?_, ?_⟩
  · intro z; rw [mem_upairName_ext ℙ hG σ σ]; exact or_self_iff
  · exact mem_upairName_ext ℙ hG σ τ
  · exact mem_upairName_ext ℙ hG
      ⟨upairName ℙ σ.val σ.val, isPName_upairName ℙ σ.property σ.property⟩
      ⟨upairName ℙ σ.val τ.val, isPName_upairName ℙ σ.property τ.property⟩

lemma opairExt_inj {a₁ b₁ a₂ b₂ p : ForcingExt ℙ hG}
    (h1 : ∃ s₁ s₂ : ForcingExt ℙ hG, (∀ z, z ∈ₘ s₁ ↔ z = a₁) ∧ (∀ z, z ∈ₘ s₂ ↔ z = a₁ ∨ z = b₁) ∧
      (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂))
    (h2 : ∃ s₁ s₂ : ForcingExt ℙ hG, (∀ z, z ∈ₘ s₁ ↔ z = a₂) ∧ (∀ z, z ∈ₘ s₂ ↔ z = a₂ ∨ z = b₂) ∧
      (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h1 with ⟨s₁, s₂, hs₁, hs₂, hp₁⟩
  rcases h2 with ⟨t₁, t₂, ht₁, ht₂, hp₂⟩
  have ha₁ : a₁ = a₂ := by
    have h1_in : s₁ = t₁ ∨ s₁ = t₂ := (hp₂ s₁).mp ((hp₁ s₁).mpr (Or.inl rfl))
    rcases h1_in with rfl | rfl
    · exact (ht₁ a₁).mp ((hs₁ a₁).mpr rfl)
    · have ha₂_in : a₂ ∈ₘ s₁ := (ht₂ a₂).mpr (Or.inl rfl)
      exact ((hs₁ a₂).mp ha₂_in).symm
  subst ha₁
  refine ⟨rfl, ?_⟩
  have hst₁ : s₁ = t₁ := extExt ℙ hG fun z => (hs₁ z).trans (ht₁ z).symm
  subst hst₁
  by_cases hba : b₁ = a₁
  · subst hba
    have hs₂₁ : s₂ = s₁ := extExt ℙ hG fun z => (hs₂ z).trans (or_self_iff.trans (hs₁ z).symm)
    have ht₂₁ : t₂ = s₁ := by
      rcases (hp₁ t₂).mp ((hp₂ t₂).mpr (Or.inr rfl)) with h | h
      · exact h
      · exact h.trans hs₂₁
    have hb₂ : b₂ ∈ₘ s₁ := ht₂₁ ▸ (ht₂ b₂).mpr (Or.inr rfl)
    exact ((hs₁ b₂).mp hb₂).symm
  · have hs₂_ne : s₂ ≠ s₁ := fun heq => hba ((hs₁ b₁).mp (heq ▸ (hs₂ b₁).mpr (Or.inr rfl)))
    have hs₂t₂ : s₂ = t₂ := ((hp₂ s₂).mp ((hp₁ s₂).mpr (Or.inr rfl))).resolve_left hs₂_ne
    have hb₁_in : b₁ ∈ₘ t₂ := hs₂t₂ ▸ (hs₂ b₁).mpr (Or.inr rfl)
    exact ((ht₂ b₁).mp hb₁_in).resolve_left hba

lemma defFn2_opairName : DefFn2 M (opairName ℙ) := by
  have hup : DefFn2 M (upairName ℙ) := by
    have h5 : Definable M (fun ys : Fin 5 → M =>
        opairM (ys 0) ℙ.one = ys 3 ∧ opairM (ys 1) ℙ.one = ys 4 ∧ pairM (ys 3) (ys 4) = ys 2) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := ![0, 3]) (DefFn2.fix_right defFn2_opairM ℙ.one))).and
      ((Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := ![1, 4]) (DefFn2.fix_right defFn2_opairM ℙ.one))).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := ![3, 4, 2]) defFn2_pairM)))
    have h4 : Definable M (fun xs : Fin 4 → M =>
        ∃ b, opairM (xs 0) ℙ.one = xs 3 ∧ opairM (xs 1) ℙ.one = b ∧ pairM (xs 3) b = xs 2) :=
      (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Definable.ex h4).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨a, b, ha, hb, hp⟩ => by rw [← ha, ← hb] at hp; exact hp,
             fun h => ⟨opairM (xs 0) ℙ.one, opairM (xs 1) ℙ.one, rfl, rfl, h⟩⟩
  have h5 : Definable M (fun ys : Fin 5 → M =>
      upairName ℙ (ys 0) (ys 0) = ys 3 ∧ upairName ℙ (ys 0) (ys 1) = ys 4 ∧
      upairName ℙ (ys 3) (ys 4) = ys 2) :=
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := ![0, 0, 3]) hup)).and
    ((Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := ![0, 1, 4]) hup)).and
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := ![3, 4, 2]) hup)))
  have h4 : Definable M (fun xs : Fin 4 → M =>
      ∃ b, upairName ℙ (xs 0) (xs 0) = xs 3 ∧ upairName ℙ (xs 0) (xs 1) = b ∧
      upairName ℙ (xs 3) b = xs 2) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨a, b, ha, hb, hu⟩ => by rw [← ha, ← hb] at hu; exact hu,
           fun h => ⟨upairName ℙ (xs 0) (xs 0), upairName ℙ (xs 0) (xs 1), rfl, rfl, h⟩⟩

/-- First-order formula selecting the minimal-index choice pairs in `forcingExt_models_axChoice`. -/
def choiceSepFormula : ZFCLanguage.BoundedFormula Empty 4 :=
  bexF (0 : Fin 4) (bexF z0 (
    opairF (3 : Fin 6) z1 z0 ⊓
    bexF (1 : Fin 6) (
      memOpairF (2 : Fin 7) z0 z1 ⊓
      ballF z0 (∀' (memOpairF (2 : Fin 9) z1 z0 ⟹ ∼ (memF z0 z4))))))

/-- First-order formula selecting indices whose `W`-values belong to a given set `σ`. -/
def choiceIdxFormula : ZFCLanguage.BoundedFormula Empty 3 :=
  ∃' (memOpairF (0 : Fin 4) z1 z0 ⊓ memF z0 (1 : Fin 4))

/-- Realization helper for the choice-function separation formula (isolated for fast elaboration).
-/
lemma realize_choice_sep_formula {A : Type*} [ZFCLanguage.Structure A] (τA γA WA pA : A) :
    choiceSepFormula.Realize Empty.elim (Fin.snoc ![τA, γA, WA] pA) ↔
    ∃ x : A, x ∈ₘ τA ∧ ∃ y : A, y ∈ₘ x ∧
      (∃ s₁ s₂ : A, (∀ z, z ∈ₘ s₁ ↔ z = x) ∧ (∀ z, z ∈ₘ s₂ ↔ z = x ∨ z = y) ∧
        (∀ z, z ∈ₘ pA ↔ z = s₁ ∨ z = s₂)) ∧
      ∃ a : A, a ∈ₘ γA ∧
        (∃ q, q ∈ₘ WA ∧ ∃ s₁ s₂ : A, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧ (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y) ∧
          (∀ z, z ∈ₘ q ↔ z = s₁ ∨ z = s₂)) ∧
        ∀ b : A, b ∈ₘ a → ∀ z : A,
          (∃ q, q ∈ₘ WA ∧ ∃ s₁ s₂ : A, (∀ w, w ∈ₘ s₁ ↔ w = b) ∧ (∀ w, w ∈ₘ s₂ ↔ w = b ∨ w = z) ∧
            (∀ w, w ∈ₘ q ↔ w = s₁ ∨ w = s₂)) → ¬ (z ∈ₘ x) := by
  unfold choiceSepFormula
  simp only [realize_bexF, BoundedFormula.realize_inf, realize_opairF, realize_memOpairF,
    realize_ballF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, realize_memF, z0, z1, z4, Fin.snoc_last, Fin.snoc_castSucc]
  simp only [Fin.snoc, Fin.val_zero, Fin.val_one, Fin.val_two, cast_eq]
  rfl

lemma realize_choice_idx_formula {A : Type*} [ZFCLanguage.Structure A] (WA σA aA : A) :
    choiceIdxFormula.Realize Empty.elim (Fin.snoc ![WA, σA] aA) ↔
    ∃ z : A,
      (∃ q, q ∈ₘ WA ∧ ∃ s₁ s₂ : A, (∀ w, w ∈ₘ s₁ ↔ w = aA) ∧ (∀ w, w ∈ₘ s₂ ↔ w = aA ∨ w = z) ∧
        (∀ w, w ∈ₘ q ↔ w = s₁ ∨ w = s₂)) ∧ z ∈ₘ σA := by
  unfold choiceIdxFormula
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memOpairF,
    realize_memF, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

lemma models_axChoice_of {A : Type*} [ZFCLanguage.Structure A]
    (h : ∀ X : A, (∀ a : A, a ∈ₘ X → ∃ y : A, y ∈ₘ a) →
      ∃ F : A,
        (∀ a : A, a ∈ₘ X → ∃ y : A, y ∈ₘ a ∧
          ∃ p : A, p ∈ₘ F ∧ ∃ s₁ s₂ : A, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
            (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) ∧
        (∀ p : A, p ∈ₘ F → ∃ a : A, a ∈ₘ X ∧ ∃ y : A, y ∈ₘ a ∧
          ∃ s₁ s₂ : A, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
            (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) ∧
        (∀ a : A, a ∈ₘ X → ∀ y₁ y₂ : A,
          (∃ p : A, p ∈ₘ F ∧ ∃ s₁ s₂ : A, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
            (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y₁) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) →
          (∃ p : A, p ∈ₘ F ∧ ∃ s₁ s₂ : A, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
            (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y₂) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) →
          y₁ = y₂)) :
    A ⊨ axChoice := by
  simp only [axChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_ballF, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_memF, realize_memOpairF, realize_bexF,
    realize_opairF, realize_eqF, z0, z1, z2, z3, Fin.snoc_last, Fin.snoc_castSucc]
  intro X hX
  obtain ⟨F, h1, h2, h3⟩ := h X hX
  exact ⟨F, ⟨h1, h2⟩, fun a ha y₁ y₂ ⟨p₁, p₂⟩ => h3 a ha y₁ y₂ p₁ p₂⟩

lemma boxName_exists (A B : M) :
    ∃ Box_raw : M, ∀ x : M, x ∈ₘ Box_raw ↔
      ∃ a b : M, a ∈ₘ A ∧ b ∈ₘ B ∧ x = opairM (opairName ℙ a b) ℙ.one := by
  have hdef_box : DefFn1 M (fun q => opairM (opairName ℙ (fstM q) (sndM q)) ℙ.one) :=
    DefFn1.comp (f := fun q => opairName ℙ (fstM q) (sndM q))
      (DefFn1.comp2 defFn1_fstM defFn1_sndM (defFn2_opairName ℙ))
      (DefFn2.fix_right defFn2_opairM ℙ.one)
  obtain ⟨Box_raw, hBox_mem⟩ := image_exists hdef_box (A ×ₘ B)
  refine ⟨Box_raw, fun x => (hBox_mem x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    rcases mem_prodM.mp hq with ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, b, ha, hb, ?_⟩
    rw [fstM_opairM, sndM_opairM]
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨opairM a b, opairM_mem_prodM.mpr ⟨ha, hb⟩, ?_⟩
    rw [fstM_opairM, sndM_opairM]

private theorem isPName_of_member_name (τ : PName ℙ) :
    ∀ ρ : M, ρ ∈ₘ domM (sUnionM (domM τ.val)) → IsPName ℙ ρ := by
  intro ρ hρ
  rcases mem_domM.mp hρ with ⟨s, hρs⟩
  rcases mem_sUnionM.mp hρs with ⟨σ, hσ, hρs'⟩
  rcases mem_domM.mp hσ with ⟨p, hσp⟩
  exact (isPName_of_mem ℙ (isPName_of_mem ℙ τ.property hσp).1 hρs').1

lemma forcingExt_models_axChoice : ForcingExt ℙ hG ⊨ axChoice := by
  apply models_axChoice_of
  intro A hAne
  obtain ⟨τ, rfl⟩ := Quotient.exists_rep A
  change ∀ a : ForcingExt ℙ hG, a ∈ₘ mkExt ℙ hG τ → ∃ y : ForcingExt ℙ hG, y ∈ₘ a at hAne
  change ∃ F : ForcingExt ℙ hG,
    (∀ a : ForcingExt ℙ hG, a ∈ₘ mkExt ℙ hG τ → ∃ y : ForcingExt ℙ hG, y ∈ₘ a ∧
      ∃ p : ForcingExt ℙ hG, p ∈ₘ F ∧ ∃ s₁ s₂ : ForcingExt ℙ hG, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
        (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) ∧
    (∀ p : ForcingExt ℙ hG, p ∈ₘ F → ∃ a : ForcingExt ℙ hG, a ∈ₘ mkExt ℙ hG τ ∧ ∃ y : ForcingExt ℙ
      hG, y ∈ₘ a ∧
      ∃ s₁ s₂ : ForcingExt ℙ hG, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
        (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) ∧
    (∀ a : ForcingExt ℙ hG, a ∈ₘ mkExt ℙ hG τ → ∀ y₁ y₂ : ForcingExt ℙ hG,
      (∃ p : ForcingExt ℙ hG, p ∈ₘ F ∧ ∃ s₁ s₂ : ForcingExt ℙ hG, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
        (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y₁) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) →
      (∃ p : ForcingExt ℙ hG, p ∈ₘ F ∧ ∃ s₁ s₂ : ForcingExt ℙ hG, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
        (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = y₂) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) →
      y₁ = y₂)
  set U := domM (sUnionM (domM τ.val))
  have hU_names := isPName_of_member_name ℙ τ
  obtain ⟨γ, hγ_ord, e, he_bij⟩ := well_order_exists U
  have hdef_op : DefFn1 M (fun α => opairM (opairName ℙ (checkM ℙ α) (e ⬝ₘ α)) ℙ.one) :=
    DefFn1.comp (DefFn1.comp2 (defFn1_checkM ℙ) (DefFn2.fix_left defFn2_appM e) (defFn2_opairName
      ℙ))
      (DefFn2.fix_right defFn2_opairM ℙ.one)
  obtain ⟨W_raw, hW_mem⟩ := image_exists hdef_op γ
  have hW_name : IsPName ℙ W_raw := by
    refine (isPName_iff ℙ).mpr fun x hx => ?_
    rcases (hW_mem x).mp hx with ⟨α, hα, rfl⟩
    exact ⟨opairName ℙ (checkM ℙ α) (e ⬝ₘ α), ℙ.one, rfl,
      isPName_opairName ℙ (isPName_checkM ℙ α) (hU_names _ (appM_mem he_bij.1.1 hα)), ℙ.one_mem⟩
  let W : PName ℙ := ⟨W_raw, hW_name⟩
  obtain ⟨Box_raw, hBox_mem⟩ := boxName_exists ℙ (domM τ.val) U
  have hBox_name : IsPName ℙ Box_raw := by
    refine (isPName_iff ℙ).mpr fun x hx => ?_
    rcases (hBox_mem x).mp hx with ⟨σ, ρ, hσ, hρ, rfl⟩
    rcases mem_domM.mp hσ with ⟨p, hσp⟩
    exact ⟨opairName ℙ σ ρ, ℙ.one, rfl,
      isPName_opairName ℙ (isPName_of_mem ℙ τ.property hσp).1 (hU_names ρ hρ), ℙ.one_mem⟩
  let Box : PName ℙ := ⟨Box_raw, hBox_name⟩
  let γName : PName ℙ := ⟨checkM ℙ γ, isPName_checkM ℙ γ⟩
  obtain ⟨F, hF⟩ := sepExt ℙ hG choiceSepFormula ![τ, γName, W] Box
  have hW_rel : ∀ a b : ForcingExt ℙ hG,
      (∃ p, p ∈ₘ mkExt ℙ hG W ∧ ∃ s₁ s₂, (∀ z, z ∈ₘ s₁ ↔ z = a) ∧
        (∀ z, z ∈ₘ s₂ ↔ z = a ∨ z = b) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) ↔
      ∃ α : M, ∃ hα : α ∈ₘ γ, a = embedG ℙ hG α ∧
        b = mkExt ℙ hG ⟨e ⬝ₘ α, hU_names _ (appM_mem he_bij.1.1 hα)⟩ := by
    intro a b
    constructor
    · rintro ⟨p, hpW, hp_op⟩
      rcases (memG_iff ℙ hG p W).mp hpW with ⟨π, s, hmem, _, rfl⟩
      rcases (hW_mem _).mp hmem with ⟨α, hα, heq⟩
      obtain ⟨h1, _⟩ := opairM_inj heq
      have hπ_eq : mkExt ℙ hG ⟨π, (isPName_of_mem ℙ W.property hmem).1⟩ =
          mkExt ℙ hG ⟨opairName ℙ (checkM ℙ α) (e ⬝ₘ α),
            isPName_opairName ℙ (isPName_checkM ℙ α) (hU_names _ (appM_mem he_bij.1.1 hα))⟩ :=
        congrArg (mkExt ℙ hG) (Subtype.ext h1.symm)
      rw [hπ_eq] at hp_op
      obtain ⟨ha, hb⟩ := opairExt_inj ℙ hG hp_op
        (opairName_ext_spec ℙ hG ⟨checkM ℙ α, isPName_checkM ℙ α⟩
          ⟨e ⬝ₘ α, hU_names _ (appM_mem he_bij.1.1 hα)⟩)
      exact ⟨α, hα, ha, hb⟩
    · rintro ⟨α, hα, rfl, rfl⟩
      have hmem : opairM (opairName ℙ (checkM ℙ α) (e ⬝ₘ α)) ℙ.one ∈ₘ W_raw :=
        (hW_mem _).mpr ⟨α, hα, rfl⟩
      exact ⟨mkExt ℙ hG ⟨opairName ℙ (checkM ℙ α) (e ⬝ₘ α),
          isPName_opairName ℙ (isPName_checkM ℙ α) (hU_names _ (appM_mem he_bij.1.1 hα))⟩,
        (memG_iff ℙ hG _ W).mpr ⟨opairName ℙ (checkM ℙ α) (e ⬝ₘ α), ℙ.one, hmem, hG.one_mem, rfl⟩,
        opairName_ext_spec ℙ hG ⟨checkM ℙ α, isPName_checkM ℙ α⟩
          ⟨e ⬝ₘ α, hU_names _ (appM_mem he_bij.1.1 hα)⟩⟩
  -- Unfold `p ∈ₘ mkExt F`:
  have hF_iff : ∀ p : ForcingExt ℙ hG, p ∈ₘ mkExt ℙ hG F ↔
      p ∈ₘ mkExt ℙ hG Box ∧
      ∃ x : ForcingExt ℙ hG, x ∈ₘ mkExt ℙ hG τ ∧
      ∃ y : ForcingExt ℙ hG, y ∈ₘ x ∧
        (∃ s₁ s₂, (∀ z, z ∈ₘ s₁ ↔ z = x) ∧ (∀ z, z ∈ₘ s₂ ↔ z = x ∨ z = y) ∧
          (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)) ∧
        ∃ α : M, ∃ hα : α ∈ₘ γ,
          y = mkExt ℙ hG ⟨e ⬝ₘ α, hU_names _ (appM_mem he_bij.1.1 hα)⟩ ∧
          ∀ β : M, ∀ hβ : β ∈ₘ α,
            ¬ (mkExt ℙ hG ⟨e ⬝ₘ β, hU_names _ (appM_mem he_bij.1.1 (hγ_ord.1 α hα β hβ))⟩ ∈ₘ x) :=
              by
    intro p
    rw [hF p]
    refine and_congr_right fun _ => ?_
    have hvec : (fun i : Fin 3 => mkExt ℙ hG (![τ, γName, W] i)) =
        ![mkExt ℙ hG τ, embedG ℙ hG γ, mkExt ℙ hG W] := by
      funext i
      refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [hvec, realize_choice_sep_formula]
    constructor
    · rintro ⟨x, hxτ, y, hyx, hop, a, haγ, hWa, hmin⟩
      rcases (mem_embedG_iff ℙ hG a γ).mp haγ with ⟨α, hα, rfl⟩
      rcases (hW_rel (embedG ℙ hG α) y).mp hWa with ⟨α', hα', hαeq, rfl⟩
      have hαeq' : α = α' := (embedG_inj ℙ hG).mp hαeq
      subst hαeq'
      refine ⟨x, hxτ, _, hyx, hop, α, hα, rfl, fun β hβα hin => ?_⟩
      have hβγ : β ∈ₘ γ := hγ_ord.1 α hα β hβα
      exact hmin (embedG ℙ hG β) ((embedG_mem_iff ℙ hG).mpr hβα)
        (mkExt ℙ hG ⟨e ⬝ₘ β, hU_names _ (appM_mem he_bij.1.1 hβγ)⟩)
        ((hW_rel _ _).mpr ⟨β, hβγ, rfl, rfl⟩) hin
    · rintro ⟨x, hxτ, y, hyx, hop, α, hα, rfl, hmin⟩
      refine ⟨x, hxτ, _, hyx, hop, embedG ℙ hG α, (embedG_mem_iff ℙ hG).mpr hα,
        (hW_rel _ _).mpr ⟨α, hα, rfl, rfl⟩, fun b hb z hWz hzx => ?_⟩
      rcases (mem_embedG_iff ℙ hG b α).mp hb with ⟨β, hβα, rfl⟩
      rcases (hW_rel (embedG ℙ hG β) z).mp hWz with ⟨β', hβ'γ, hβeq, rfl⟩
      have hβeq' : β = β' := (embedG_inj ℙ hG).mp hβeq
      subst hβeq'
      exact hmin β hβα hzx
  -- Now verify all 3 conjuncts of `axChoice` for `mkExt ℙ hG F`!
  refine ⟨mkExt ℙ hG F, ?_, ?_, ?_⟩
  · -- 1. For every `x ∈ₘ mkExt τ`, there exists `y ∈ₘ x` with `⟨x, y⟩ ∈ₘ mkExt F`!
    intro x hxτ
    obtain ⟨σ, rfl⟩ := Quotient.exists_rep x
    change mkExt ℙ hG σ ∈ₘ mkExt ℙ hG τ at hxτ
    have hστ := hxτ
    change ∃ y : ForcingExt ℙ hG, y ∈ₘ mkExt ℙ hG σ ∧
      ∃ p : ForcingExt ℙ hG, p ∈ₘ mkExt ℙ hG F ∧ ∃ s₁ s₂ : ForcingExt ℙ hG, (∀ z, z ∈ₘ s₁ ↔ z =
        mkExt ℙ hG σ) ∧
        (∀ z, z ∈ₘ s₂ ↔ z = mkExt ℙ hG σ ∨ z = y) ∧ (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂)
    obtain ⟨Idx, hIdx⟩ := sepExt ℙ hG choiceIdxFormula ![W, σ] γName
    have hIdx_iff : ∀ a : ForcingExt ℙ hG, a ∈ₘ mkExt ℙ hG Idx ↔
        ∃ α : M, ∃ hα : α ∈ₘ γ, a = embedG ℙ hG α ∧
          mkExt ℙ hG ⟨e ⬝ₘ α, hU_names _ (appM_mem he_bij.1.1 hα)⟩ ∈ₘ mkExt ℙ hG σ := by
      intro a
      rw [hIdx a]
      have hvec2 : (fun i : Fin 2 => mkExt ℙ hG (![W, σ] i)) = ![mkExt ℙ hG W, mkExt ℙ hG σ] := by
        funext i; refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
      rw [hvec2, realize_choice_idx_formula]
      constructor
      · rintro ⟨haγ, z, hWa, hzσ⟩
        rcases (mem_embedG_iff ℙ hG a γ).mp haγ with ⟨α, hα, rfl⟩
        rcases (hW_rel (embedG ℙ hG α) z).mp hWa with ⟨α', hα', hαeq, rfl⟩
        have hαeq' : α = α' := (embedG_inj ℙ hG).mp hαeq
        subst hαeq'
        exact ⟨α, hα, rfl, hzσ⟩
      · rintro ⟨α, hα, rfl, hin⟩
        exact ⟨(embedG_mem_iff ℙ hG).mpr hα, _, (hW_rel _ _).mpr ⟨α, hα, rfl, rfl⟩, hin⟩
    -- `mkExt Idx` is nonempty because `mkExt σ` is nonempty and covered by `U`!
    have hIdx_ne : ∃ a : ForcingExt ℙ hG, a ∈ₘ mkExt ℙ hG Idx := by
      obtain ⟨y, hyσ⟩ := hAne (mkExt ℙ hG σ) hστ
      rcases (memG_iff ℙ hG (mkExt ℙ hG σ) τ).mp hστ with ⟨σ', p, hσ'p, _, hσσ'⟩
      have hσ'_name : IsPName ℙ σ' := (isPName_of_mem ℙ τ.property hσ'p).1
      rw [hσσ'] at hyσ
      rcases (memG_iff ℙ hG y ⟨σ', hσ'_name⟩).mp hyσ with ⟨ρ, s, hρs, _, rfl⟩
      have hρU : ρ ∈ₘ U := mem_domM.mpr ⟨s, mem_sUnionM.mpr ⟨σ', mem_domM.mpr ⟨p, hσ'p⟩, hρs⟩⟩
      obtain ⟨α, hα, heα⟩ := he_bij.2 ρ hρU
      refine ⟨embedG ℙ hG α, (hIdx_iff _).mpr ⟨α, hα, rfl, ?_⟩⟩
      rw [hσσ']
      have heq_ρ : mkExt ℙ hG ⟨e ⬝ₘ α, hU_names _ (appM_mem he_bij.1.1 hα)⟩ =
          mkExt ℙ hG ⟨ρ, (isPName_of_mem ℙ hσ'_name hρs).1⟩ :=
        congrArg (mkExt ℙ hG) (Subtype.ext heα)
      exact heq_ρ.symm ▸ hyσ
    -- Apply `regExt` to `mkExt Idx`!
    obtain ⟨a₀, ha₀_Idx, ha₀_min⟩ := regExt ℙ hG hIdx_ne
    rcases (hIdx_iff a₀).mp ha₀_Idx with ⟨α₀, hα₀, rfl, hy₀_in⟩
    rcases (memG_iff ℙ hG (mkExt ℙ hG σ) τ).mp hστ with ⟨σ', p', hσ'p', _, hσσ'⟩
    have hσ'_name : IsPName ℙ σ' := (isPName_of_mem ℙ τ.property hσ'p').1
    set ρ₀ := e ⬝ₘ α₀
    have hρ₀U : ρ₀ ∈ₘ U := appM_mem he_bij.1.1 hα₀
    have hρ₀_name : IsPName ℙ ρ₀ := hU_names ρ₀ hρ₀U
    have hbox_mem : opairM (opairName ℙ σ' ρ₀) ℙ.one ∈ₘ Box_raw :=
      (hBox_mem _).mpr ⟨σ', ρ₀, mem_domM.mpr ⟨p', hσ'p'⟩, hρ₀U, rfl⟩
    set p_ext := mkExt ℙ hG ⟨opairName ℙ σ' ρ₀, isPName_opairName ℙ hσ'_name hρ₀_name⟩
    have hp_op : ∃ s₁ s₂, (∀ z, z ∈ₘ s₁ ↔ z = mkExt ℙ hG σ) ∧
        (∀ z, z ∈ₘ s₂ ↔ z = mkExt ℙ hG σ ∨ z = mkExt ℙ hG ⟨ρ₀, hρ₀_name⟩) ∧
        (∀ z, z ∈ₘ p_ext ↔ z = s₁ ∨ z = s₂) := by
      rw [hσσ']; exact opairName_ext_spec ℙ hG ⟨σ', hσ'_name⟩ ⟨ρ₀, hρ₀_name⟩
    have hp_box : p_ext ∈ₘ mkExt ℙ hG Box :=
      (memG_iff ℙ hG p_ext Box).mpr ⟨opairName ℙ σ' ρ₀, ℙ.one, hbox_mem, hG.one_mem, rfl⟩
    have hp_min : ∀ β : M, ∀ hβ : β ∈ₘ α₀,
        ¬ (mkExt ℙ hG ⟨e ⬝ₘ β, hU_names _ (appM_mem he_bij.1.1 (hγ_ord.1 α₀ hα₀ β hβ))⟩ ∈ₘ mkExt ℙ
          hG σ) := by
      intro β hβα₀ hin
      exact ha₀_min (embedG ℙ hG β) ((embedG_mem_iff ℙ hG).mpr hβα₀)
        ((hIdx_iff _).mpr ⟨β, hγ_ord.1 α₀ hα₀ β hβα₀, rfl, hin⟩)
    have hp_in_F : p_ext ∈ₘ mkExt ℙ hG F :=
      (hF_iff p_ext).mpr ⟨hp_box, mkExt ℙ hG σ, hστ, mkExt ℙ hG ⟨ρ₀, hρ₀_name⟩, hy₀_in, hp_op, α₀,
        hα₀, rfl, hp_min⟩
    exact ⟨mkExt ℙ hG ⟨ρ₀, hρ₀_name⟩, hy₀_in, p_ext, hp_in_F, hp_op⟩
  · -- 2. Every `p ∈ₘ mkExt F` is an ordered pair `⟨x, y⟩` with `x ∈ₘ mkExt τ` and `y ∈ₘ x`!
    intro p hpF
    obtain ⟨_, x, hxτ, y, hyx, hop, _⟩ := (hF_iff p).mp hpF
    exact ⟨x, hxτ, y, hyx, hop⟩
  · -- 3. Uniqueness: if `⟨x, y₁⟩ ∈ₘ mkExt F` and `⟨x, y₂⟩ ∈ₘ mkExt F`, then `y₁ = y₂`!
    intro x _ y₁ y₂ ⟨p₁, hp₁F, hp₁op⟩ ⟨p₂, hp₂F, hp₂op⟩
    obtain ⟨_, x₁, _, y₁', hy₁_x, hop₁, α₁, hα₁, hy₁_eq, hmin₁⟩ := (hF_iff p₁).mp hp₁F
    obtain ⟨_, x₂, _, y₂', hy₂_x, hop₂, α₂, hα₂, hy₂_eq, hmin₂⟩ := (hF_iff p₂).mp hp₂F
    obtain ⟨hx₁, hy₁⟩ := opairExt_inj ℙ hG hp₁op hop₁
    obtain ⟨hx₂, hy₂⟩ := opairExt_inj ℙ hG hp₂op hop₂
    rw [← hx₁] at hy₁_x hmin₁
    rw [← hy₁] at hy₁_x hy₁_eq
    rw [← hx₂] at hy₂_x hmin₂
    rw [← hy₂] at hy₂_x hy₂_eq
    rcases ord_trichotomy (isOrdinalM_mem hγ_ord hα₁) (isOrdinalM_mem hγ_ord hα₂) with hlt | heq
      | hgt
    · exact (hmin₂ α₁ hlt (hy₁_eq ▸ hy₁_x)).elim
    · rw [hy₁_eq, hy₂_eq]
      exact congrArg (mkExt ℙ hG) (Subtype.ext (congrArg (appM e) heq))
    · exact (hmin₁ α₂ hgt (hy₂_eq ▸ hy₂_x)).elim

/-- **Fundamental Theorem of Forcing**: for any `M ⊨ ZFC`, internal forcing poset `ℙ`, and
`M`-generic filter `G`, the generic extension `ForcingExt ℙ hG` is a model of `ZFC`. -/
theorem forcingExt_models_ZFC : ForcingExt ℙ hG ⊨ ZFC := by
  refine ⟨fun φ hφ => ?_⟩
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hφ
  rcases hφ with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, ψ, rfl⟩) | ⟨n, ψ, rfl⟩
  · exact forcingExt_models_axExt ℙ hG
  · exact forcingExt_models_axEmpty ℙ hG
  · exact forcingExt_models_axPair ℙ hG
  · exact forcingExt_models_axUnion ℙ hG
  · exact forcingExt_models_axPower ℙ hG
  · exact forcingExt_models_axInf ℙ hG
  · exact forcingExt_models_axReg ℙ hG
  · exact forcingExt_models_axChoice ℙ hG
  · exact forcingExt_models_axSep ℙ hG n ψ
  · exact forcingExt_models_axRep ℙ hG n ψ

instance instModelsZFCForcingExt : ForcingExt ℙ hG ⊨ ZFC :=
  forcingExt_models_ZFC ℙ hG

end Forcing
end Erdos1127
