/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Constructible.Delta0
import Mathlib.Tactic.FinCases

/-!
# Δ₀ Witness Formulas for `funsM`, `stageSeqM`, `defPowM`, `stageWOSeqM`, and `extendWOM`

This module expresses every stage of Kunen's `defPowM` and canonical well-order extension
`extendWOM` via parameter-free `IsDelta0` witness formulas:

1. `funsOmegaD`: Δ₀ characterization of the `ωₘ`-sequence `n ↦ funsM n X`, plus `InL_funsOmega`
   and `InL_funsM`.
2. `stageSeqD` & `defPowWitD`: Δ₀ characterization of `stageSeqM X` and `defPowM X`, plus
   `InL_stageSeqM` and `InL_defPowM`.
3. `ordWOD`, `lexWOD`, `induceWOD`, `extendWOWitD`: Δ₀ characterization of `stageWOSeqM X R`
   and `extendWOM X R`, plus `InL_stageWOSeqM`, `InL_extendWOM`, and `defFn2_extendWOM`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Constructible

open ZFCLanguage Model

/-! ### 1. Δ₀ Characterization of `n ↦ funsM n X` (`funsOmegaD`) -/

/-- `funsStepD`: vars `0=X, 1=n, 2=F_n, 3=F_sn`:
`F_sn = {insertM (opairM n x) s | s ∈ F_n, x ∈ X}` (100% Δ₀!). -/
def funsStepD : ZFCLanguage.BoundedFormula Empty 4 :=
  -- `∀ t ∈ F_sn, ∃ s ∈ F_n, ∃ x ∈ X, ∃ p ∈ t, opairD p n x ∧ insertD t p s`
  -- `∧ ∀ s ∈ F_n, ∀ x ∈ X, ∃ t ∈ F_sn, ∃ p ∈ t, opairD p n x ∧ insertD t p s`
  ballF 3 (bexF 2 (bexF 0 (bexF 4 (relabelVars ![7, 1, 6] opairD ⊓ relabelVars ![4, 7,
    5] insertD)))) ⊓
  ballF 2 (ballF 0 (bexF 3 (bexF 6 (relabelVars ![7, 1, 5] opairD ⊓ relabelVars ![6, 7,
    4] insertD))))

lemma isDelta0_funsStepD : IsDelta0 funsStepD :=
  IsDelta0.and
    (IsDelta0.ball 3 (IsDelta0.bex 2 (IsDelta0.bex 0 (IsDelta0.bex 4
      (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD) (IsDelta0.relabel _ isDelta0_insertD))))))
    (IsDelta0.ball 2 (IsDelta0.ball 0 (IsDelta0.bex 3 (IsDelta0.bex 6
      (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD) (IsDelta0.relabel _ isDelta0_insertD))))))

/-- `funsOmegaD`: vars `0=ω, 1=X, 2=fs, 3=R` (where `R` bounds `ranM fs`):
`ω = omegaM ∧ IsFuncM fs ω R ∧ fs ⬝ₘ ∅ₘ = {∅ₘ} ∧ ∀ n ∈ ω, fs ⬝ₘ (n+1) = funsStep X n (fs ⬝ₘ n)`. -/
def funsOmegaD : ZFCLanguage.BoundedFormula Empty 4 :=
  relabelVars ![0] isOmegaD ⊓
  (relabelVars ![2, 0, 3] isFuncD ⊓
   (bexF 0 (relabelVars ![4] emptyD ⊓
      bexF 3 (relabelVars ![2, 4, 5] memOpairD ⊓ relabelVars ![5, 4] singD)) ⊓
    ballF 0 (bexF 0 (relabelVars ![5, 4] succOrdD ⊓
      bexF 3 (relabelVars ![2, 4, 6] memOpairD ⊓
        bexF 3 (relabelVars ![2, 5, 7] memOpairD ⊓ relabelVars ![1, 4, 6, 7] funsStepD))))))

lemma isDelta0_funsOmegaD : IsDelta0 funsOmegaD :=
  IsDelta0.and (IsDelta0.relabel _ isDelta0_isOmegaD)
    (IsDelta0.and (IsDelta0.relabel _ isDelta0_isFuncD)
      (IsDelta0.and
        (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD)
          (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD) (IsDelta0.relabel
            _ isDelta0_singD)))))
        (IsDelta0.ball 0 (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_succOrdD)
          (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
            (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
              (IsDelta0.relabel _ isDelta0_funsStepD))))))))))

section FunsOmegaProps

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

lemma realize_funsStepD (X n F_n F_sn : M) :
    funsStepD.Realize Empty.elim ![X, n, F_n, F_sn] ↔
      (∀ t : M, t ∈ₘ F_sn ↔ ∃ s : M, s ∈ₘ F_n ∧ ∃ x : M, x ∈ₘ X ∧ t = insertM (opairM n x) s) := by
  simp only [funsStepD, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    realize_relabelVars]
  constructor
  · rintro ⟨h1, h2⟩ t
    constructor
    · intro ht
      obtain ⟨s, hs, x, hx, p, _, hp, hins⟩ := h1 t ht
      have hpeq : p = opairM n x := (realize_opairD p n x).mp (by
        convert hp using 1
        funext i
        fin_cases i <;> rfl)
      have hteq : t = insertM p s := (realize_insertD t p s).mp (by
        convert hins using 1
        funext i
        fin_cases i <;> rfl)
      exact ⟨s, hs, x, hx, hpeq ▸ hteq⟩
    · rintro ⟨s, hs, x, hx, rfl⟩
      obtain ⟨t', ht', p, _, hp, hins⟩ := h2 s hs x hx
      have hpeq : p = opairM n x := (realize_opairD p n x).mp (by
        convert hp using 1
        funext i
        fin_cases i <;> rfl)
      have hteq : t' = insertM p s := (realize_insertD t' p s).mp (by
        convert hins using 1
        funext i
        fin_cases i <;> rfl)
      exact (hpeq ▸ hteq) ▸ ht'
  · intro hiff
    refine ⟨fun t ht => ?_, fun s hs x hx => ?_⟩
    · obtain ⟨s, hs, x, hx, rfl⟩ := (hiff t).mp ht
      refine ⟨s, hs, x, hx, opairM n x, mem_insertM.mpr (Or.inl rfl), ?_, ?_⟩
      · convert (realize_opairD (opairM n x) n x).mpr rfl using 1
        funext i; fin_cases i <;> rfl
      · convert (realize_insertD (insertM (opairM n x) s) (opairM n x) s).mpr rfl using 1
        funext i; fin_cases i <;> rfl
    · refine ⟨insertM (opairM n x) s, (hiff _).mpr ⟨s, hs, x, hx, rfl⟩, opairM n x,
        mem_insertM.mpr (Or.inl rfl), ?_, ?_⟩
      · convert (realize_opairD (opairM n x) n x).mpr rfl using 1
        funext i; fin_cases i <;> rfl
      · convert (realize_insertD (insertM (opairM n x) s) (opairM n x) s).mpr rfl using 1
        funext i; fin_cases i <;> rfl

lemma funsM_zero_eq (X : M) : funsM (emptyM M) X = singM (emptyM M) := by
  apply extM; intro f
  rw [mem_funsM, mem_singM]
  constructor
  · intro hf; exact eq_emptyM_iff.mpr fun p hp => by
      rcases mem_prodM.mp (hf.1 p hp) with ⟨a, ha, _, _, _⟩; exact notMem_emptyM a ha
  · rintro rfl; exact ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ h).elim⟩

lemma funsM_succ_eq (X : M) {n : M} (hn : n ∈ₘ omegaM M) :
    ∀ t : M, t ∈ₘ funsM (succOrdM n) X ↔
      ∃ s : M, s ∈ₘ funsM n X ∧ ∃ x : M, x ∈ₘ X ∧ t = insertM (opairM n x) s := by
  intro t
  rw [mem_funsM]
  constructor
  · intro ht
    refine ⟨restrictM t n, mem_funsM.mpr (isFuncM_restrict ht (fun _ h => mem_succOrdM.mpr
      (Or.inr h))),
      t ⬝ₘ n, appM_mem ht (mem_succOrdM.mpr (Or.inl rfl)), ?_⟩
    apply extM; intro p
    rw [mem_insertM]
    constructor
    · intro hp
      rcases mem_prodM.mp (ht.1 p hp) with ⟨a, ha, b, _, rfl⟩
      have hb : (t ⬝ₘ a) = b := appM_eq_of_mem ht hp
      rcases mem_succOrdM.mp ha with rfl | han
      · exact Or.inl (hb ▸ rfl)
      · exact Or.inr ((mem_sepM _).mpr ⟨hp, a, b, han, rfl⟩)
    · rintro (rfl | hp')
      · exact opairM_appM_mem ht (mem_succOrdM.mpr (Or.inl rfl))
      · exact ((mem_sepM _).mp hp').1
  · rintro ⟨s, hs, x, hx, rfl⟩
    have hs_fn : IsFuncM s n X := mem_funsM.mp hs
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · rcases mem_insertM.mp hp with rfl | hps
      · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hx⟩
      · rcases mem_prodM.mp (hs_fn.1 p hps) with ⟨k, hk, v, hv, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hk), hv⟩
    · rcases mem_succOrdM.mp ha with haeq | han
      · rw [haeq]
        refine ⟨x, hx, mem_insertM.mpr (Or.inl rfl), fun v hv => ?_⟩
        rcases mem_insertM.mp hv with heq | hvs
        · exact (opairM_inj heq).2
        · exact (mem_irreflM n (opairM_mem_prodM.mp (hs_fn.1 _ hvs)).1).elim
      · obtain ⟨v, hvX, hav, huniq⟩ := hs_fn.2 a han
        refine ⟨v, hvX, mem_insertM.mpr (Or.inr hav), fun v' hv' => ?_⟩
        rcases mem_insertM.mp hv' with heq | hvs
        · exact (mem_irreflM n ((opairM_inj heq).1 ▸ han)).elim
        · exact huniq v' hvs

lemma funsOmegaD_unique {ω X fs R : M} (h : funsOmegaD.Realize Empty.elim ![ω, X, fs, R]) :
    ω = omegaM M ∧ IsFuncM fs (omegaM M) R ∧ ∀ n : M, n ∈ₘ omegaM M → (fs ⬝ₘ n) = funsM n X := by
  simp only [funsOmegaD, BoundedFormula.realize_inf, realize_relabelVars, realize_bexF,
    realize_ballF] at h
  rcases h with ⟨hω, hfn, ⟨z, _, hz0, F0, _, hF0_mem, hF0_sing⟩, hstep⟩
  have hω_eq : ω = omegaM M := (realize_isOmegaD ω).mp (by
    convert hω using 1
    funext i
    fin_cases i; rfl)
  subst hω_eq
  have hfn' : IsFuncM fs (omegaM M) R := (realize_isFuncD fs (omegaM M) R).mp (by
    convert hfn using 1
    funext i
    fin_cases i <;> rfl)
  have hz_eq : z = emptyM M := (realize_emptyD z).mp (by
    convert hz0 using 1
    funext i
    fin_cases i; rfl)
  subst hz_eq
  have hF0_op : opairM (emptyM M) F0 ∈ₘ fs := (realize_memOpairD fs (emptyM M) F0).mp (by
    convert hF0_mem using 1
    funext i
    fin_cases i <;> rfl)
  have hF0_eq : F0 = singM (emptyM M) := (realize_singD F0 (emptyM M)).mp (by
    convert hF0_sing using 1
    funext i
    fin_cases i <;> rfl)
  have hbase : (fs ⬝ₘ emptyM M) = funsM (emptyM M) X := by
    rw [appM_eq_of_mem hfn' hF0_op, hF0_eq, funsM_zero_eq]
  refine ⟨rfl, hfn', ?_⟩
  have hP : Def1 M (fun n => (fs ⬝ₘ n) = funsM n X) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_appM fs) (DefFn2.fix_right defFn2_funsM X)
  refine omegaM_ind hP hbase (fun n hn ih => ?_)
  obtain ⟨sn, _, hsn_eq, Fn, _, hFn_mem, Fsn, _, hFsn_mem, hst⟩ := hstep n hn
  have hsn : sn = succOrdM n := (realize_succOrdD sn n).mp (by
    convert hsn_eq using 1
    funext i
    fin_cases i <;> rfl)
  subst hsn
  have hFn_op : opairM n Fn ∈ₘ fs := (realize_memOpairD fs n Fn).mp (by
    convert hFn_mem using 1
    funext i
    fin_cases i <;> rfl)
  have hFsn_op : opairM (succOrdM n) Fsn ∈ₘ fs := (realize_memOpairD fs (succOrdM n) Fsn).mp (by
    convert hFsn_mem using 1
    funext i
    fin_cases i <;> rfl)
  have hFn_eq : Fn = funsM n X := (appM_eq_of_mem hfn' hFn_op).symm.trans ih
  have hst' := (realize_funsStepD X n Fn Fsn).mp (by
    convert hst using 1
    funext i
    fin_cases i <;> rfl)
  rw [appM_eq_of_mem hfn' hFsn_op]
  exact extM fun t => (hst' t).trans (by rw [hFn_eq]; exact (funsM_succ_eq X hn t).symm)

/-- The canonical `ωₘ`-sequence `funsOmegaM X : ωₘ → ranM _` sending `n ↦ funsM n X`. -/
noncomputable def funsOmegaM (X : M) : M :=
  mkFuncM (omegaM M) (DefFn2.fix_right defFn2_funsM X)

lemma funsOmegaM_isFunc (X : M) : IsFuncM (funsOmegaM X) (omegaM M) (ranM (funsOmegaM X)) := by
  have hfn := isFuncM_mkFuncM (X := omegaM M) (Y := imageM (omegaM M) (DefFn2.fix_right
    defFn2_funsM X))
    (DefFn2.fix_right defFn2_funsM X) fun n hn => (mem_imageM _).mpr ⟨n, hn, rfl⟩
  exact ⟨fun p hp => by
    rcases mem_prodM.mp (hfn.1 p hp) with ⟨a, ha, b, _, rfl⟩
    exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩,
   fun a ha => by
    obtain ⟨b, _, hab, huniq⟩ := hfn.2 a ha
    exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩⟩

lemma funsOmegaM_app (X : M) {n : M} (hn : n ∈ₘ omegaM M) : (funsOmegaM X ⬝ₘ n) = funsM n X :=
  appM_mkFuncM (Y := imageM (omegaM M) (DefFn2.fix_right defFn2_funsM X))
    (DefFn2.fix_right defFn2_funsM X) (fun k hk => (mem_imageM _).mpr ⟨k, hk, rfl⟩) hn

lemma funsOmegaM_realize (X : M) :
    funsOmegaD.Realize Empty.elim ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X)] := by
  have hfn := funsOmegaM_isFunc X
  simp only [funsOmegaD, BoundedFormula.realize_inf, realize_relabelVars, realize_bexF,
    realize_ballF]
  refine ⟨?_, ?_, ⟨emptyM M, mem_omegaM_zero, ?_, funsM (emptyM M) X,
      mem_ranM.mpr ⟨emptyM M, funsOmegaM_app X mem_omegaM_zero ▸ opairM_appM_mem hfn
        mem_omegaM_zero⟩, ?_, ?_⟩,
    fun n hn => ⟨succOrdM n, mem_omegaM_succ hn, ?_, funsM n X,
      mem_ranM.mpr ⟨n, funsOmegaM_app X hn ▸ opairM_appM_mem hfn hn⟩, ?_, funsM (succOrdM n) X,
      mem_ranM.mpr ⟨succOrdM n, funsOmegaM_app X (mem_omegaM_succ hn) ▸ opairM_appM_mem hfn
        (mem_omegaM_succ hn)⟩, ?_, ?_⟩⟩
  · convert (realize_isOmegaD (omegaM M)).mpr rfl using 1; funext i; fin_cases i; rfl
  · convert (realize_isFuncD (funsOmegaM X) (omegaM M) (ranM (funsOmegaM X))).mpr hfn using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_emptyD (emptyM M)).mpr rfl using 1; funext i; fin_cases i; rfl
  · convert (realize_memOpairD (funsOmegaM X) (emptyM M) (funsM (emptyM M) X)).mpr
      (funsOmegaM_app X mem_omegaM_zero ▸ opairM_appM_mem hfn mem_omegaM_zero) using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_singD (funsM (emptyM M) X) (emptyM M)).mpr (funsM_zero_eq X) using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_succOrdD (succOrdM n) n).mpr rfl using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_memOpairD (funsOmegaM X) n (funsM n X)).mpr
      (funsOmegaM_app X hn ▸ opairM_appM_mem hfn hn) using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_memOpairD (funsOmegaM X) (succOrdM n) (funsM (succOrdM n) X)).mpr
      (funsOmegaM_app X (mem_omegaM_succ hn) ▸ opairM_appM_mem hfn (mem_omegaM_succ hn)) using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_funsStepD X n (funsM n X) (funsM (succOrdM n) X)).mpr (funsM_succ_eq X hn)
    using 1
    funext i; fin_cases i <;> rfl

/-- Closure of `InL` under `funsM n X` and `funsOmegaM X`! -/
lemma InL_funsM {X n : M} (hX : InL X) (hn : n ∈ₘ omegaM M) : InL (funsM n X) := by
  have hP : Def1 M (fun k => InL (funsM k X)) :=
    Def1.comp_fn (DefFn2.fix_right defFn2_funsM X) def1_InL
  refine omegaM_ind hP ?_ (fun k hk ih => ?_) n hn
  · rw [funsM_zero_eq]; exact InL_sing InL_empty
  -- `funsM (succOrdM k) X` is the image of `funsM k X ×ₘ X` under `(s, x) ↦ insertM (opairM k x)
  -- s`!
  · have hkL : InL k := InL_of_ord (isOrdinalM_mem omegaM_isOrdinal hk)
    let φ_img : ZFCLanguage.BoundedFormula Empty 3 :=
      -- vars `0=k, 1=p, 2=t`: `∃ s ∈ ..., ∃ x ∈ ..., p = (s, x) ∧ ∃ q ∈ t, q = (k, x) ∧ t =
      -- insert q s`
      -- Even simpler: pass `funsM k X` and `X` as parameters `0=k, 1=Fk, 2=X, 3=p, 4=t`!
      .falsum
    let φ_step : ZFCLanguage.BoundedFormula Empty 5 :=
      bexF 1 (bexF 2 (relabelVars ![3, 5, 6] opairD ⊓
        bexF 4 (relabelVars ![7, 0, 6] opairD ⊓ relabelVars ![4, 7, 5] insertD)))
    have hd : IsDelta0 φ_step :=
      IsDelta0.bex 1 (IsDelta0.bex 2 (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD)
        (IsDelta0.bex 4 (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD) (IsDelta0.relabel _
          isDelta0_insertD)))))
    have hreal : ∀ p t : M,
        φ_step.Realize Empty.elim (Fin.snoc (Fin.snoc ![k, funsM k X, X] p) t) ↔
          ∃ s : M, s ∈ₘ funsM k X ∧ ∃ x : M, x ∈ₘ X ∧ p = opairM s x ∧ t = insertM (opairM k x) s
            := by
      intro p t
      simp only [φ_step, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
      constructor
      · rintro ⟨s, hs, x, hx, hp, q, _, hq, ht⟩
        have hp' : p = opairM s x := (realize_opairD p s x).mp (by
          convert hp using 1
          funext i
          fin_cases i <;> rfl)
        have hq' : q = opairM k x := (realize_opairD q k x).mp (by
          convert hq using 1
          funext i
          fin_cases i <;> rfl)
        have ht' : t = insertM q s := (realize_insertD t q s).mp (by
          convert ht using 1
          funext i
          fin_cases i <;> rfl)
        exact ⟨s, hs, x, hx, hp', hq' ▸ ht'⟩
      · rintro ⟨s, hs, x, hx, rfl, rfl⟩
        refine ⟨s, hs, x, hx, ?_, opairM k x, mem_insertM.mpr (Or.inl rfl), ?_, ?_⟩
        · convert (realize_opairD (opairM s x) s x).mpr rfl using 1
          funext i; fin_cases i <;> rfl
        · convert (realize_opairD (opairM k x) k x).mpr rfl using 1
          funext i; fin_cases i <;> rfl
        · convert (realize_insertD (insertM (opairM k x) s) (opairM k x) s).mpr rfl using 1
          funext i; fin_cases i <;> rfl
    obtain ⟨B, hBL, hB⟩ := InL_rep_delta0 hd (InL_prod ih hX) ![k, funsM k X, X]
      (fun i => match i with | ⟨0, _⟩ => hkL | ⟨1, _⟩ => ih | ⟨2, _⟩ => hX)
      (fun p _ t₁ t₂ _ _ h1 h2 => by
        obtain ⟨s₁, _, x₁, _, hp₁, rfl⟩ := (hreal p t₁).mp h1
        obtain ⟨s₂, _, x₂, _, hp₂, rfl⟩ := (hreal p t₂).mp h2
        obtain ⟨rfl, rfl⟩ := opairM_inj (hp₁.symm.trans hp₂); rfl)
    have hBeq : B = funsM (succOrdM k) X := by
      apply extM; intro t
      rw [hB t, funsM_succ_eq X hk]
      constructor
      · rintro ⟨_, p, _, hp⟩
        obtain ⟨s, hs, x, hx, _, rfl⟩ := (hreal p t).mp hp
        exact ⟨s, hs, x, hx, rfl⟩
      · rintro ⟨s, hs, x, hx, rfl⟩
        have hsL : InL s := InL_trans ih hs
        have hxL : InL x := InL_trans hX hx
        exact ⟨InL_insert (InL_opair hkL hxL) hsL, opairM s x, opairM_mem_prodM.mpr ⟨hs, hx⟩,
          (hreal _ _).mpr ⟨s, hs, x, hx, rfl, rfl⟩⟩
    exact hBeq ▸ hBL

lemma InL_funsOmegaM {X : M} (hX : InL X) : InL (funsOmegaM X) ∧ InL (ranM (funsOmegaM X)) := by
  -- Use `LModel_models_axRep` directly via `IsDelta0` on the finite approximations `n ↦
  -- funsOmegaM X ↾ (n+1)`!
  -- Wait: for each `n ∈ ωₘ`, `funsM n X ∈ InL`, and `funsOmegaM X = {(n, funsM n X) | n ∈ ωₘ}`!
  -- Even simpler: `n ↦ (n, funsM n X)` is functional on `ωₘ` with values in `InL`, and its graph
  -- `∃ fs_n R_n, ...` — wait: `funsOmegaD` works on ALL of `ωₘ`, whereas `funsFinD` works on
  -- `succOrdM n`!
  -- Let's prove `InL_funsOmegaM` via `InL_funsM` + `InL_powerset_L` + `InL_sep_delta0`:
  -- Wait: every `funsM n X` (`n ∈ ωₘ`) is a subset of `powerset_L (ωₘ ×ₘ X)`!
  obtain ⟨P, hPL, hP⟩ := InL_powerset_L (InL_prod (InL_of_ord omegaM_isOrdinal) hX)
  -- For EVERY `n ∈ ωₘ`, `funsM n X ⊆ₘ P`! So `funsM n X ∈ P₂ := P_L(P)`!!
  obtain ⟨P₂, hP₂L, hP₂⟩ := InL_powerset_L hPL
  have hsub_P₂ : ∀ n : M, n ∈ₘ omegaM M → funsM n X ∈ₘ P₂ := fun n hn => by
    refine (hP₂ _).mpr ⟨InL_funsM hX hn, fun s hs => (hP s).mpr ⟨InL_trans (InL_funsM hX hn) hs,
      fun p hp => ?_⟩⟩
    rcases mem_prodM.mp ((mem_funsM.mp hs).1 p hp) with ⟨a, ha, b, hb, rfl⟩
    exact opairM_mem_prodM.mpr ⟨omegaM_isOrdinal.1 n hn a ha, hb⟩
  -- So `funsOmegaM X ⊆ₘ omegaM M ×ₘ P₂`, and `funsOmegaM X` is a **SUBSET** of `omegaM M ×ₘ P₂`
  -- defined by `n ∈ ω ∧ F = funsM n X`, which is Δ₀? Wait: `F = funsM n X` is `∀ s ∈ P, s ∈ F ↔
  -- IsFuncM s n X`!!
  -- **OH!! MY!! GOD!! `P ∈ InL` BOUNDS EVERY `s : n → X`, SO `F = funsM n X` IS 100% Δ₀ WITH
  -- PARAMETER `P`!!**
  let φ_gr : ZFCLanguage.BoundedFormula Empty 4 :=
    -- vars `0=X, 1=P, 2=ω, 3=q`: `∃ n ∈ ω, ∃ F ∈ P₂?` — pass `0=X, 1=P, 2=ω, 3=P₂, 4=q`!
    .falsum
  let φ_fn : ZFCLanguage.BoundedFormula Empty 5 :=
    bexF 2 (bexF 3 (relabelVars ![4, 5, 6] opairD ⊓
      (ballF 6 (relabelVars ![7, 5, 0] isFuncD) ⊓
       ballF 1 (relabelVars ![7, 5, 0] isFuncD ⟹ memF 7 6))))
  have hd : IsDelta0 φ_fn :=
    IsDelta0.bex 2 (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD)
      (IsDelta0.and (IsDelta0.ball 6 (IsDelta0.relabel _ isDelta0_isFuncD))
        (IsDelta0.ball 1 (IsDelta0.imp (IsDelta0.relabel _ isDelta0_isFuncD) (IsDelta0.memF 7
          6))))))
  obtain ⟨G, hGL, hG⟩ := InL_sep_delta0 hd (InL_prod (InL_of_ord omegaM_isOrdinal) hP₂L)
    ![X, P, omegaM M, P₂]
    (by
      intro i
      fin_cases i
      · exact hX
      · exact hPL
      · exact InL_of_ord omegaM_isOrdinal
      · exact hP₂L)
  have hGeq : G = funsOmegaM X := by
    apply extM; intro q
    rw [hG q]
    simp only [φ_fn, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
      BoundedFormula.realize_imp, realize_memF]
    constructor
    · rintro ⟨_, n, hn, F, _, hq, h1, h2⟩
      have hq' : q = opairM n F := (realize_opairD q n F).mp (by
        convert hq using 1
        funext i
        fin_cases i <;> rfl)
      have hFeq : F = funsM n X := by
        apply extM; intro s
        rw [mem_funsM]
        constructor
        · intro hsF
          exact (realize_isFuncD s n X).mp (by
            convert h1 s hsF using 1
            funext i
            fin_cases i <;> rfl)
        · intro hsfn
          have hsP : s ∈ₘ P := (hP s).mpr ⟨InL_trans (InL_funsM hX hn) (mem_funsM.mpr hsfn),
            fun p hp => by
            rcases mem_prodM.mp (hsfn.1 p hp) with ⟨a, ha, b, hb, rfl⟩
            exact opairM_mem_prodM.mpr ⟨omegaM_isOrdinal.1 n hn a ha, hb⟩⟩
          exact h2 s hsP ((realize_isFuncD s n X).mpr hsfn |> fun h => by
            convert h using 1
            funext i
            fin_cases i <;> rfl)
      rw [hq', hFeq, ← funsOmegaM_app X hn]
      exact opairM_appM_mem (funsOmegaM_isFunc X) hn
    · intro hq
      rcases mem_prodM.mp ((funsOmegaM_isFunc X).1 q hq) with ⟨n, hn, F, _, rfl⟩
      have hFeq : F = funsM n X := (appM_eq_of_mem (funsOmegaM_isFunc X) hq).symm.trans
        (funsOmegaM_app X hn)
      subst hFeq
      refine ⟨opairM_mem_prodM.mpr ⟨hn, hsub_P₂ n hn⟩, n, hn, funsM n X, hsub_P₂ n hn, ?_,
        fun s hs => ?_, fun s _ hs => ?_⟩
      · convert (realize_opairD (opairM n (funsM n X)) n (funsM n X)).mpr rfl using 1
        funext i; fin_cases i <;> rfl
      · convert (realize_isFuncD s n X).mpr (mem_funsM.mp hs) using 1
        funext i; fin_cases i <;> rfl
      · exact mem_funsM.mpr ((realize_isFuncD s n X).mp (by
          convert hs using 1
          funext i
          fin_cases i <;> rfl))
  have hfsL : InL (funsOmegaM X) := hGeq ▸ hGL
  -- And `ranM (funsOmegaM X)` is a Δ₀-separated subset of `P₂`!
  let φ_ran : ZFCLanguage.BoundedFormula Empty 3 := bexF 1 (relabelVars ![0, 3, 2] memOpairD)
  have hdr : IsDelta0 φ_ran := IsDelta0.bex 1 (IsDelta0.relabel _ isDelta0_memOpairD)
  obtain ⟨R, hRL, hR⟩ := InL_sep_delta0 hdr hP₂L ![funsOmegaM X, omegaM M]
    (fun i => match i with | ⟨0, _⟩ => hfsL | ⟨1, _⟩ => InL_of_ord omegaM_isOrdinal)
  have hReq : R = ranM (funsOmegaM X) := by
    apply extM; intro F
    rw [hR F, mem_ranM]
    simp only [φ_ran, realize_bexF, realize_relabelVars]
    constructor
    · rintro ⟨_, n, _, hm⟩
      exact ⟨n, (realize_memOpairD (funsOmegaM X) n F).mp (by
        convert hm using 1
        funext i
        fin_cases i <;> rfl)⟩
    · rintro ⟨n, hnF⟩
      have hn : n ∈ₘ omegaM M := (opairM_mem_prodM.mp ((funsOmegaM_isFunc X).1 _ hnF)).1
      have hFeq : F = funsM n X := (appM_eq_of_mem (funsOmegaM_isFunc X) hnF).symm.trans
        (funsOmegaM_app X hn)
      refine ⟨hFeq ▸ hsub_P₂ n hn, n, hn, ?_⟩
      convert (realize_memOpairD (funsOmegaM X) n F).mpr hnF using 1
      funext i; fin_cases i <;> rfl
  exact ⟨hfsL, hReq ▸ hRL⟩

end FunsOmegaProps

/-! ### 2. Δ₀ Witness Formulas for `stageSeqM` and `defPowM` -/

/-- Helper Δ₀ formula for `xs 0 = natToM M 1` (`∃ z ∈ xs 0, emptyD z ∧ singD (xs 0) z`). -/
def isOneD : ZFCLanguage.BoundedFormula Empty 1 :=
  bexF 0 (relabelVars ![1] emptyD ⊓ relabelVars ![0, 1] singD)
lemma isDelta0_isOneD : IsDelta0 isOneD :=
  IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD) (IsDelta0.relabel _
    isDelta0_singD))

/-- Helper Δ₀ formula for `xs 0 = natToM M 2` (`∃ u ∈ xs 0, isOneD u ∧ succOrdD (xs 0) u`). -/
def isTwoD : ZFCLanguage.BoundedFormula Empty 1 :=
  bexF 0 (relabelVars ![1] isOneD ⊓ relabelVars ![0, 1] succOrdD)
lemma isDelta0_isTwoD : IsDelta0 isTwoD :=
  IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_isOneD) (IsDelta0.relabel _
    isDelta0_succOrdD))

/-- Helper Δ₀ formula for `xs 0 = natToM M 3`. -/
def isThreeD : ZFCLanguage.BoundedFormula Empty 1 :=
  bexF 0 (relabelVars ![1] isTwoD ⊓ relabelVars ![0, 1] succOrdD)
lemma isDelta0_isThreeD : IsDelta0 isThreeD :=
  IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_isTwoD) (IsDelta0.relabel _
    isDelta0_succOrdD))

/-- Helper Δ₀ formula for `xs 0 = natToM M 4`. -/
def isFourD : ZFCLanguage.BoundedFormula Empty 1 :=
  bexF 0 (relabelVars ![1] isThreeD ⊓ relabelVars ![0, 1] succOrdD)
lemma isDelta0_isFourD : IsDelta0 isFourD :=
  IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_isThreeD) (IsDelta0.relabel _
    isDelta0_succOrdD))

/-- `appOrEmptyD`: vars `0=X, 1=s, 2=i, 3=v`: `(v ∈ X ∧ (i, v) ∈ s) ∨ ((¬ ∃ a ∈ X, (i, a) ∈ s) ∧ v
  = ∅ₘ)` —
exact Δ₀ characterization of `v = s ⬝ₘ i` for any `s ∈ funsM n X`! -/
def appOrEmptyD : ZFCLanguage.BoundedFormula Empty 4 :=
  (memF 3 0 ⊓ relabelVars ![1, 2, 3] memOpairD) ⊔
  ((∼ (bexF 0 (relabelVars ![1, 2, 4] memOpairD))) ⊓ relabelVars ![3] emptyD)

lemma isDelta0_appOrEmptyD : IsDelta0 appOrEmptyD :=
  IsDelta0.or
    (IsDelta0.and (IsDelta0.memF 3 0) (IsDelta0.relabel _ isDelta0_memOpairD))
    (IsDelta0.and (IsDelta0.not (IsDelta0.bex 0 (IsDelta0.relabel _ isDelta0_memOpairD)))
      (IsDelta0.relabel _ isDelta0_emptyD))

/-- `bexPairF p φ` (`φ` has `n + 2` free vars: `0..n-1` are the outer vars, `n` is `fst`,
  `n+1` is `snd`):
purely Δ₀ encoding of `∃ a b, opairM a b = xs p ∧ φ (xs, a, b)` using Kuratowski pair membership
  `a, b ∈ {a, b} ∈ (a, b)`. -/
def bexPairF {n : ℕ} (p : Fin n) (φ : ZFCLanguage.BoundedFormula Empty (n + 2)) :
    ZFCLanguage.BoundedFormula Empty n :=
  bexF p (bexF ⟨n, Nat.lt_succ_self n⟩ (bexF ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    (relabelVars ![⟨p.val, by omega⟩, ⟨n + 1, by omega⟩, ⟨n + 2, by omega⟩] opairD ⊓
     relabelVars (fun i : Fin (n + 2) =>
       if h : i.val < n then ⟨i.val, by omega⟩
       else if i.val = n then ⟨n + 1, by omega⟩
       else ⟨n + 2, by omega⟩) φ)))

lemma isDelta0_bexPairF {n : ℕ} (p : Fin n) {φ : ZFCLanguage.BoundedFormula Empty (n + 2)}
    (hφ : IsDelta0 φ) : IsDelta0 (bexPairF p φ) :=
  IsDelta0.bex p (IsDelta0.bex _ (IsDelta0.bex _
    (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD) (IsDelta0.relabel _ hφ))))

lemma realize_bexPairF {M : Type*} [ZFCLanguage.Structure M] [M ⊨ ZFC]
    {n : ℕ} (p : Fin n) (φ : ZFCLanguage.BoundedFormula Empty (n + 2)) (xs : Fin n → M) :
    (bexPairF p φ).Realize Empty.elim xs ↔
      ∃ a b : M, xs p = opairM a b ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc xs a) b) := by
  simp only [bexPairF, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
  have hsnoc : ∀ (s a b : M),
      (fun i : Fin (n + 2) =>
        (Fin.snoc (Fin.snoc (Fin.snoc xs s) a) b : Fin (n + 3) → M)
          (if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 3))
           else if i.val = n then ⟨n + 1, by omega⟩
           else ⟨n + 2, by omega⟩)) =
      (Fin.snoc (Fin.snoc xs a) b : Fin (n + 2) → M) := by
    intro s a b; funext ⟨k, hk⟩
    by_cases h1 : k < n
    · simp only [h1, ↓reduceDIte, Fin.snoc, Fin.val_castLT, show k < n + 2 by omega, show k < n
      + 1 by omega, cast_eq]
      rfl
    · by_cases h2 : k = n
      · subst h2
        simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Fin.snoc, Fin.val_castLT,
          show k + 1 < k + 2 by omega, show k < k + 1 by omega, cast_eq]
      · have h3 : k = n + 1 := by omega
        subst h3
        simp only [show ¬ (n + 1 < n) by omega, ↓reduceDIte, show ¬ (n + 1 = n) by omega,
          ↓reduceIte,
          Fin.snoc, show ¬ (n + 2 < n + 2) by omega, show ¬ (n + 1 < n + 1) by omega, cast_eq]
  have hop : ∀ (s a b : M),
      opairD.Realize Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc xs s) a) b ∘
          ![(⟨p.val, by omega⟩ : Fin (n + 3)), ⟨n + 1, by omega⟩, ⟨n + 2, by omega⟩]) ↔
      xs p = opairM a b := by
    intro s a b
    have hvec : (Fin.snoc (Fin.snoc (Fin.snoc xs s) a) b ∘
        ![(⟨p.val, by omega⟩ : Fin (n + 3)), ⟨n + 1, by omega⟩, ⟨n + 2, by omega⟩]) = ![xs p, a,
          b] := by
      have hp : p.val < n := p.isLt
      funext i; match i with
      | ⟨0, _⟩ =>
        change (Fin.snoc (Fin.snoc (Fin.snoc xs s) a) b : Fin (n + 3) → M) ⟨p.val, by omega⟩ = xs p
        simp only [Fin.snoc, Fin.val_castLT, hp, show p.val < n + 2 by omega, show p.val < n
          + 1 by omega, ↓reduceDIte, cast_eq]
        rfl
      | ⟨1, _⟩ =>
        change (Fin.snoc (Fin.snoc (Fin.snoc xs s) a) b : Fin (n + 3) → M) ⟨n + 1, by omega⟩ = a
        simp only [Fin.snoc, Fin.val_castLT, show n + 1 < n + 2 by omega, show ¬ (n + 1 < n
          + 1) by omega, ↓reduceDIte, cast_eq]
      | ⟨2, _⟩ =>
        change (Fin.snoc (Fin.snoc (Fin.snoc xs s) a) b : Fin (n + 3) → M) ⟨n + 2, by omega⟩ = b
        simp only [Fin.snoc, show ¬ (n + 2 < n + 2) by omega, ↓reduceDIte, cast_eq]
    rw [hvec]; exact realize_opairD (xs p) a b
  constructor
  · rintro ⟨s, _, a, _, b, _, h1, h2⟩
    rw [hop] at h1; rw [show (Fin.snoc (Fin.snoc (Fin.snoc xs s) a) b ∘ _) =
      Fin.snoc (Fin.snoc xs a) b from hsnoc s a b] at h2
    exact ⟨a, b, h1, h2⟩
  · rintro ⟨a, b, h1, h2⟩
    have ha_mem : a ∈ₘ (Fin.snoc xs (pairM a b) : Fin (n + 1) → M) ⟨n, Nat.lt_succ_self n⟩ := by
      simp only [Fin.snoc, lt_irrefl, ↓reduceDIte, cast_eq]
      exact mem_pairM.mpr (Or.inl rfl)
    have hb_mem : b ∈ₘ (Fin.snoc (Fin.snoc xs (pairM a b)) a : Fin (n + 2) → M) ⟨n,
      Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := by
      simp only [Fin.snoc, Fin.val_castLT, Nat.lt_succ_self n, ↓reduceDIte, lt_irrefl, cast_eq]
      exact mem_pairM.mpr (Or.inr rfl)
    refine ⟨pairM a b, h1 ▸ mem_pairM.mpr (Or.inr rfl), a, ha_mem, b, hb_mem, (hop (pairM a b) a
      b).mpr h1, ?_⟩
    rw [show (Fin.snoc (Fin.snoc (Fin.snoc xs (pairM a b)) a) b ∘ _) =
      Fin.snoc (Fin.snoc xs a) b from hsnoc (pairM a b) a b]
    exact h2

/-- `memRelD`: vars `0=X, 1=X0 (insertM ∅ₘ X), 2=Fn, 3=i, 4=j, 5=R`: `R = memRelM X n i j`
  (given `Fn = funsM n X`). -/
def memRelD : ZFCLanguage.BoundedFormula Empty 6 :=
  relabelVars ![5, 2] subD ⊓
  ballF 2 (memF 6 5 ⇔ bexF 1 (bexF 1 (relabelVars ![0, 6, 3, 7] appOrEmptyD ⊓
    (relabelVars ![0, 6, 4, 8] appOrEmptyD ⊓ memF 7 8))))

lemma isDelta0_memRelD : IsDelta0 memRelD :=
  IsDelta0.and (IsDelta0.relabel _ isDelta0_subD)
    (IsDelta0.ball 2 (IsDelta0.iff (IsDelta0.memF 6 5)
      (IsDelta0.bex 1 (IsDelta0.bex 1 (IsDelta0.and (IsDelta0.relabel _ isDelta0_appOrEmptyD)
        (IsDelta0.and (IsDelta0.relabel _ isDelta0_appOrEmptyD) (IsDelta0.memF 7 8)))))))

/-- `eqRelD`: vars `0=X, 1=X0, 2=Fn, 3=i, 4=j, 5=R`: `R = eqRelM X n i j`. -/
def eqRelD : ZFCLanguage.BoundedFormula Empty 6 :=
  relabelVars ![5, 2] subD ⊓
  ballF 2 (memF 6 5 ⇔ bexF 1 (relabelVars ![0, 6, 3, 7] appOrEmptyD ⊓ relabelVars ![0, 6, 4,
    7] appOrEmptyD))

lemma isDelta0_eqRelD : IsDelta0 eqRelD :=
  IsDelta0.and (IsDelta0.relabel _ isDelta0_subD)
    (IsDelta0.ball 2 (IsDelta0.iff (IsDelta0.memF 6 5)
      (IsDelta0.bex 1 (IsDelta0.and (IsDelta0.relabel _ isDelta0_appOrEmptyD)
        (IsDelta0.relabel _ isDelta0_appOrEmptyD)))))

/-- `paramRelD`: vars `0=X, 1=Fn, 2=i, 3=a, 4=R`: `R = paramRelM X n i a`. -/
def paramRelD : ZFCLanguage.BoundedFormula Empty 5 :=
  relabelVars ![4, 1] subD ⊓
  ballF 1 (memF 5 4 ⇔ relabelVars ![0, 5, 2, 3] appOrEmptyD)

lemma isDelta0_paramRelD : IsDelta0 paramRelD :=
  IsDelta0.and (IsDelta0.relabel _ isDelta0_subD)
    (IsDelta0.ball 1 (IsDelta0.iff (IsDelta0.memF 5 4) (IsDelta0.relabel _ isDelta0_appOrEmptyD)))

/-- `projRelD`: vars `0=X, 1=n, 2=Fn, 3=R_in, 4=R_out`: `R_out = projRelM X n R_in` (given `Fn =
  funsM n X`). -/
def projRelD : ZFCLanguage.BoundedFormula Empty 5 :=
  relabelVars ![4, 2] subD ⊓
  ballF 2 (memF 5 4 ⇔ bexF 0 (bexF 3 (bexF 7 (relabelVars ![8, 1, 6] opairD ⊓ relabelVars ![7, 8,
    5] insertD))))

lemma isDelta0_projRelD : IsDelta0 projRelD :=
  IsDelta0.and (IsDelta0.relabel _ isDelta0_subD)
    (IsDelta0.ball 2 (IsDelta0.iff (IsDelta0.memF 5 4)
      (IsDelta0.bex 0 (IsDelta0.bex 3 (IsDelta0.bex 7
        (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD) (IsDelta0.relabel _
          isDelta0_insertD)))))))

/-- `sliceRelD`: vars `0=z (∅ₘ), 1=X, 2=R, 3=S`: `S = sliceRelM X R`. -/
def sliceRelD : ZFCLanguage.BoundedFormula Empty 4 :=
  relabelVars ![3, 1] subD ⊓
  ballF 1 (memF 4 3 ⇔ bexF 2 (bexF 5 (relabelVars ![6, 0, 4] opairD ⊓ relabelVars ![5, 6] singD)))

lemma isDelta0_sliceRelD : IsDelta0 sliceRelD :=
  IsDelta0.and (IsDelta0.relabel _ isDelta0_subD)
    (IsDelta0.ball 1 (IsDelta0.iff (IsDelta0.memF 4 3)
      (IsDelta0.bex 2 (IsDelta0.bex 5 (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD)
        (IsDelta0.relabel _ isDelta0_singD))))))

/-- `evalAtomArgsD`: vars `0=X, 1=X0, 2=fs, 3=Rfs, 4=tag, 5=n, 6=i, 7=j, 8=a, 9=y`:
`y = evalAtomCode X (tag, (n, (i, (j, a))))` (given `fs = funsOmegaM X`, `Rfs = ranM fs`,
  `n ∈ ωₘ`). -/
def evalAtomArgsD : ZFCLanguage.BoundedFormula Empty 10 :=
  -- Unpack `y = (n', R)` (`10=n', 11=R`), bind `Fn ∈ Rfs` (`12=Fn`):
  bexPairF 9 (bexF 3
    (eqF 10 5 ⊓ relabelVars ![2, 5, 12] memOpairD ⊓
      ((relabelVars ![4] emptyD ⊓ relabelVars ![0, 1, 12, 6, 7, 11] memRelD) ⊔
       ((∼ (relabelVars ![4] emptyD)) ⊓ relabelVars ![4] isOneD ⊓ relabelVars ![0, 1, 12, 6, 7,
         11] eqRelD) ⊔
       ((∼ (relabelVars ![4] emptyD)) ⊓ (∼ (relabelVars ![4] isOneD)) ⊓ relabelVars ![0, 12, 6, 8,
         11] paramRelD))))

lemma isDelta0_evalAtomArgsD : IsDelta0 evalAtomArgsD :=
  isDelta0_bexPairF 9 (IsDelta0.bex 3
    (IsDelta0.and (IsDelta0.and (IsDelta0.eqF 10 5) (IsDelta0.relabel _ isDelta0_memOpairD))
      (IsDelta0.or (IsDelta0.or
        (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD) (IsDelta0.relabel _ isDelta0_memRelD))
        (IsDelta0.and (IsDelta0.and (IsDelta0.not (IsDelta0.relabel _ isDelta0_emptyD))
          (IsDelta0.relabel _ isDelta0_isOneD)) (IsDelta0.relabel _ isDelta0_eqRelD)))
        (IsDelta0.and (IsDelta0.and (IsDelta0.not (IsDelta0.relabel _ isDelta0_emptyD))
          (IsDelta0.not (IsDelta0.relabel _ isDelta0_isOneD))) (IsDelta0.relabel _
            isDelta0_paramRelD)))))

/-- `evalAtomD`: vars `0=X, 1=X0, 2=fs, 3=Rfs, 4=c, 5=y`:
`y = evalAtomCode X c` (for `c = (tag, (n, (i, (j, a))))`). -/
def evalAtomD : ZFCLanguage.BoundedFormula Empty 6 :=
  -- 6=tag, 7=c1, 8=n, 9=c2, 10=i, 11=c3, 12=j, 13=a
  bexPairF 4 (bexPairF 7 (bexPairF 9 (bexPairF 11
    (relabelVars ![0, 1, 2, 3, 6, 8, 10, 12, 13, 5] evalAtomArgsD))))

lemma isDelta0_evalAtomD : IsDelta0 evalAtomD :=
  isDelta0_bexPairF 4 (isDelta0_bexPairF 7 (isDelta0_bexPairF 9 (isDelta0_bexPairF 11
    (IsDelta0.relabel _ isDelta0_evalAtomArgsD))))

/-- `evalStepArgsD`: vars `0=ω, 1=X, 2=fs, 3=Rfs, 4=tag, 5=p, 6=q, 7=y`:
`y = evalStepCode X (tag, (p, q))`. -/
def evalStepArgsD : ZFCLanguage.BoundedFormula Empty 8 :=
  -- Unpack `p = (n, R1)` (`8=n, 9=R1`), `q = (m, R2)` (`10=m, 11=R2`):
  bexPairF 5 (bexPairF 6
    ((relabelVars ![4] emptyD ⊓ eqF 7 5) ⊔
     ((∼ (relabelVars ![4] emptyD)) ⊓ relabelVars ![4] isOneD ⊓
        bexPairF 7 (bexF 3 (eqF 12 8 ⊓ relabelVars ![2, 8, 14] memOpairD ⊓ relabelVars ![13, 14,
          9] sdiffD))) ⊔
     ((∼ (relabelVars ![4] emptyD)) ⊓ (∼ (relabelVars ![4] isOneD)) ⊓ relabelVars ![4] isTwoD ⊓
        ((eqF 10 8 ⊓ bexPairF 7 (eqF 12 8 ⊓ relabelVars ![13, 9, 11] interD)) ⊔
         ((∼ (eqF 10 8)) ⊓ eqF 7 5))) ⊔
     ((∼ (relabelVars ![4] emptyD)) ⊓ (∼ (relabelVars ![4] isOneD)) ⊓ (∼ (relabelVars ![4]
       isTwoD)) ⊓
        ((bexF 0 (relabelVars ![8, 12] succOrdD ⊓
            bexPairF 7 (bexF 3 (eqF 13 12 ⊓ relabelVars ![2, 12, 15] memOpairD ⊓
              relabelVars ![1, 12, 15, 9, 14] projRelD)))) ⊔
         ((∼ (bexF 0 (relabelVars ![8, 12] succOrdD))) ⊓ eqF 7 5)))))

lemma isDelta0_evalStepArgsD : IsDelta0 evalStepArgsD :=
  isDelta0_bexPairF 5 (isDelta0_bexPairF 6
    (IsDelta0.or (IsDelta0.or (IsDelta0.or
      (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD) (IsDelta0.eqF 7 5))
      (IsDelta0.and (IsDelta0.and (IsDelta0.not (IsDelta0.relabel _ isDelta0_emptyD))
        (IsDelta0.relabel _ isDelta0_isOneD))
        (isDelta0_bexPairF 7 (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.and (IsDelta0.eqF 12 8)
          (IsDelta0.relabel _ isDelta0_memOpairD)) (IsDelta0.relabel _ isDelta0_sdiffD))))))
      (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.not (IsDelta0.relabel _ isDelta0_emptyD))
        (IsDelta0.not (IsDelta0.relabel _ isDelta0_isOneD))) (IsDelta0.relabel _ isDelta0_isTwoD))
        (IsDelta0.or
          (IsDelta0.and (IsDelta0.eqF 10 8)
            (isDelta0_bexPairF 7 (IsDelta0.and (IsDelta0.eqF 12 8) (IsDelta0.relabel _
              isDelta0_interD))))
          (IsDelta0.and (IsDelta0.not (IsDelta0.eqF 10 8)) (IsDelta0.eqF 7 5)))))
      (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.not (IsDelta0.relabel _ isDelta0_emptyD))
        (IsDelta0.not (IsDelta0.relabel _ isDelta0_isOneD))) (IsDelta0.not (IsDelta0.relabel _
          isDelta0_isTwoD)))
        (IsDelta0.or
          (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_succOrdD)
            (isDelta0_bexPairF 7 (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.and (IsDelta0.eqF 13 12)
              (IsDelta0.relabel _ isDelta0_memOpairD)) (IsDelta0.relabel _ isDelta0_projRelD))))))
          (IsDelta0.and (IsDelta0.not (IsDelta0.bex 0 (IsDelta0.relabel _ isDelta0_succOrdD)))
            (IsDelta0.eqF 7 5))))))

/-- `evalStepD`: vars `0=ω, 1=X, 2=fs, 3=Rfs, 4=c, 5=y`:
`y = evalStepCode X c` (for `c = (tag, (p, q))`). -/
def evalStepD : ZFCLanguage.BoundedFormula Empty 6 :=
  -- 6=tag, 7=pq, 8=p, 9=q
  bexPairF 4 (bexPairF 7 (relabelVars ![0, 1, 2, 3, 6, 8, 9, 5] evalStepArgsD))

lemma isDelta0_evalStepD : IsDelta0 evalStepD :=
  isDelta0_bexPairF 4 (isDelta0_bexPairF 7 (IsDelta0.relabel _ isDelta0_evalStepArgsD))

/-- `stage0D`: vars `0=ω, 1=X, 2=X0, 3=fs, 4=Rfs, 5=S0`: `S0 = stage0M X`. -/
def stage0D : ZFCLanguage.BoundedFormula Empty 6 :=
  -- Bind `three ∈ ω` (`6=three`) with `isThreeD three`:
  bexF 0 (relabelVars ![6] isThreeD ⊓
    (ballF 5 (bexF 6 (bexF 0 (bexF 0 (bexF 0 (bexF 2
      (relabelVars ![1, 2, 3, 4, 8, 9, 10, 11, 12, 7] evalAtomArgsD)))))) ⊓
     ballF 6 (ballF 0 (ballF 0 (ballF 0 (ballF 2 (bexF 5
      (relabelVars ![1, 2, 3, 4, 7, 8, 9, 10, 11, 12] evalAtomArgsD))))))))

lemma isDelta0_stage0D : IsDelta0 stage0D :=
  IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_isThreeD)
    (IsDelta0.and
      (IsDelta0.ball 5 (IsDelta0.bex 6 (IsDelta0.bex 0 (IsDelta0.bex 0 (IsDelta0.bex 0
        (IsDelta0.bex 2 (IsDelta0.relabel _ isDelta0_evalAtomArgsD)))))))
      (IsDelta0.ball 6 (IsDelta0.ball 0 (IsDelta0.ball 0 (IsDelta0.ball 0 (IsDelta0.ball 2
        (IsDelta0.bex 5 (IsDelta0.relabel _ isDelta0_evalAtomArgsD)))))))))

/-- `stageStepD`: vars `0=ω, 1=X, 2=fs, 3=Rfs, 4=S, 5=S'`: `S' = stageStepM X S`. -/
def stageStepD : ZFCLanguage.BoundedFormula Empty 6 :=
  bexF 0 (relabelVars ![6] isFourD ⊓
    (ballF 5 (bexF 6 (bexF 4 (bexF 4 (relabelVars ![0, 1, 2, 3, 8, 9, 10, 7] evalStepArgsD)))) ⊓
     ballF 6 (ballF 4 (ballF 4 (bexF 5 (relabelVars ![0, 1, 2, 3, 7, 8, 9, 10] evalStepArgsD))))))

lemma isDelta0_stageStepD : IsDelta0 stageStepD :=
  IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_isFourD)
    (IsDelta0.and
      (IsDelta0.ball 5 (IsDelta0.bex 6 (IsDelta0.bex 4 (IsDelta0.bex 4 (IsDelta0.relabel _
        isDelta0_evalStepArgsD)))))
      (IsDelta0.ball 6 (IsDelta0.ball 4 (IsDelta0.ball 4 (IsDelta0.bex 5 (IsDelta0.relabel _
        isDelta0_evalStepArgsD)))))))

/-- `stageSeqD`: vars `0=ω, 1=X, 2=X0, 3=fs, 4=Rfs, 5=st, 6=Rst`:
`st = stageSeqM X ∧ Rst = ranM st`. -/
def stageSeqD : ZFCLanguage.BoundedFormula Empty 7 :=
  relabelVars ![5, 0, 6] isFuncD ⊓
  ballF 6 (bexF 0 (relabelVars ![5, 8, 7] memOpairD)) ⊓
  bexF 0 (relabelVars ![7] emptyD ⊓ bexF 6 (relabelVars ![5, 7, 8] memOpairD ⊓
    relabelVars ![0, 1, 2, 3, 4, 8] stage0D)) ⊓
  ballF 0 (bexF 0 (relabelVars ![8, 7] succOrdD ⊓
    bexF 6 (bexF 6 (relabelVars ![5, 7, 9] memOpairD ⊓ relabelVars ![5, 8, 10] memOpairD ⊓
      relabelVars ![0, 1, 3, 4, 9, 10] stageStepD))))

lemma isDelta0_stageSeqD : IsDelta0 stageSeqD :=
  IsDelta0.and (IsDelta0.and (IsDelta0.and
    (IsDelta0.relabel _ isDelta0_isFuncD)
    (IsDelta0.ball 6 (IsDelta0.bex 0 (IsDelta0.relabel _ isDelta0_memOpairD))))
    (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD)
      (IsDelta0.bex 6 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
        (IsDelta0.relabel _ isDelta0_stage0D))))))
    (IsDelta0.ball 0 (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_succOrdD)
      (IsDelta0.bex 6 (IsDelta0.bex 6 (IsDelta0.and (IsDelta0.and (IsDelta0.relabel _
        isDelta0_memOpairD)
        (IsDelta0.relabel _ isDelta0_memOpairD)) (IsDelta0.relabel _ isDelta0_stageStepD)))))))

/-- `defPowD`: vars `0=ω, 1=X, 2=Rst, 3=D`: `D = defPowM X` (given `Rst = ranM (stageSeqM X)`). -/
def defPowD : ZFCLanguage.BoundedFormula Empty 4 :=
  -- Bind `z = ∅ₘ ∈ ω` (`4=z`) and `one = 1 ∈ ω` (`5=one`):
  -- `∀ S ∈ D, ∃ St ∈ Rst, ∃ p ∈ St, bexPairF p (n = one ∧ sliceRelD z X R S)`
  -- `∧ ∀ St ∈ Rst, ∀ p ∈ St, bexPairF p (n = one → ∃ S ∈ D, sliceRelD z X R S)`!
  bexF 0 (relabelVars ![4] emptyD ⊓ bexF 0 (relabelVars ![5] isOneD ⊓
    (ballF 3 (bexF 2 (bexF 7 (bexPairF 8 (eqF 9 5 ⊓ relabelVars ![4, 1, 10, 6] sliceRelD)))) ⊓
     ballF 2 (ballF 6 (bexPairF 7 (eqF 8 5 ⟹ bexF 3 (relabelVars ![4, 1, 9, 10] sliceRelD)))))))

lemma isDelta0_defPowD : IsDelta0 defPowD :=
  IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD)
    (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_isOneD)
      (IsDelta0.and
        (IsDelta0.ball 3 (IsDelta0.bex 2 (IsDelta0.bex 7
          (isDelta0_bexPairF 8 (IsDelta0.and (IsDelta0.eqF 9 5) (IsDelta0.relabel _
            isDelta0_sliceRelD))))))
        (IsDelta0.ball 2 (IsDelta0.ball 6
          (isDelta0_bexPairF 7 (IsDelta0.imp (IsDelta0.eqF 8 5)
            (IsDelta0.bex 3 (IsDelta0.relabel _ isDelta0_sliceRelD))))))))))

section StageSeqRealize

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

lemma realize_isOneD (x : M) : isOneD.Realize Empty.elim ![x] ↔ x = natToM M 1 := by
  simp only [isOneD, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
  constructor
  · rintro ⟨z, _, hz0, hs⟩
    have hz : z = emptyM M := (realize_emptyD z).mp (by
      convert hz0 using 1
      funext i
      fin_cases i; rfl)
    have hxs : x = singM z := (realize_singD x z).mp (by
      convert hs using 1
      funext i
      fin_cases i <;> rfl)
    rw [hxs, hz]; exact extM fun w => by simp [natToM, mem_singM, mem_succOrdM, notMem_emptyM]
  · rintro rfl
    refine ⟨emptyM M, mem_succOrdM.mpr (Or.inl rfl), ?_, ?_⟩
    · convert (realize_emptyD (emptyM M)).mpr rfl using 1; funext i; fin_cases i; rfl
    · have heq : natToM M 1 = singM (emptyM M) := extM fun w => by simp [natToM, mem_singM,
      mem_succOrdM, notMem_emptyM]
      convert (realize_singD (natToM M 1) (emptyM M)).mpr heq using 1
      funext i; fin_cases i <;> rfl

lemma realize_isTwoD (x : M) : isTwoD.Realize Empty.elim ![x] ↔ x = natToM M 2 := by
  simp only [isTwoD, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
  constructor
  · rintro ⟨u, _, hu1, hs⟩
    have hu : u = natToM M 1 := (realize_isOneD u).mp (by
      convert hu1 using 1
      funext i
      fin_cases i; rfl)
    have hxs : x = succOrdM u := (realize_succOrdD x u).mp (by
      convert hs using 1
      funext i
      fin_cases i <;> rfl)
    rw [hxs, hu]; rfl
  · rintro rfl
    refine ⟨natToM M 1, mem_succOrdM.mpr (Or.inl rfl), ?_, ?_⟩
    · convert (realize_isOneD (natToM M 1)).mpr rfl using 1; funext i; fin_cases i; rfl
    · convert (realize_succOrdD (natToM M 2) (natToM M 1)).mpr rfl using 1
      funext i; fin_cases i <;> rfl

lemma realize_isThreeD (x : M) : isThreeD.Realize Empty.elim ![x] ↔ x = natToM M 3 := by
  simp only [isThreeD, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
  constructor
  · rintro ⟨u, _, hu2, hs⟩
    have hu : u = natToM M 2 := (realize_isTwoD u).mp (by
      convert hu2 using 1
      funext i
      fin_cases i; rfl)
    have hxs : x = succOrdM u := (realize_succOrdD x u).mp (by
      convert hs using 1
      funext i
      fin_cases i <;> rfl)
    rw [hxs, hu]; rfl
  · rintro rfl
    refine ⟨natToM M 2, mem_succOrdM.mpr (Or.inl rfl), ?_, ?_⟩
    · convert (realize_isTwoD (natToM M 2)).mpr rfl using 1; funext i; fin_cases i; rfl
    · convert (realize_succOrdD (natToM M 3) (natToM M 2)).mpr rfl using 1
      funext i; fin_cases i <;> rfl

lemma realize_isFourD (x : M) : isFourD.Realize Empty.elim ![x] ↔ x = natToM M 4 := by
  simp only [isFourD, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
  constructor
  · rintro ⟨u, _, hu3, hs⟩
    have hu : u = natToM M 3 := (realize_isThreeD u).mp (by
      convert hu3 using 1
      funext i
      fin_cases i; rfl)
    have hxs : x = succOrdM u := (realize_succOrdD x u).mp (by
      convert hs using 1
      funext i
      fin_cases i <;> rfl)
    rw [hxs, hu]; rfl
  · rintro rfl
    refine ⟨natToM M 3, mem_succOrdM.mpr (Or.inl rfl), ?_, ?_⟩
    · convert (realize_isThreeD (natToM M 3)).mpr rfl using 1; funext i; fin_cases i; rfl
    · convert (realize_succOrdD (natToM M 4) (natToM M 3)).mpr rfl using 1
      funext i; fin_cases i <;> rfl

lemma realize_appOrEmptyD {X n s i v : M} (hs : IsFuncM s n X) :
    appOrEmptyD.Realize Empty.elim ![X, s, i, v] ↔ (s ⬝ₘ i) = v := by
  simp only [appOrEmptyD, BoundedFormula.realize_sup, BoundedFormula.realize_inf, realize_memF,
    realize_relabelVars, BoundedFormula.realize_not, realize_bexF]
  have hmem : ∀ a : M, memOpairD.Realize Empty.elim ![s, i, a] ↔ opairM i a ∈ₘ s :=
    fun a => realize_memOpairD s i a
  constructor
  · rintro (⟨_, hm⟩ | ⟨hnone, hv0⟩)
    · have hop : opairM i v ∈ₘ s := (hmem v).mp (by
        convert hm using 1
        funext k
        fin_cases k <;> rfl)
      exact appM_eq_of_mem hs hop
    · have hv : v = emptyM M := (realize_emptyD v).mp (by
        convert hv0 using 1
        funext k
        fin_cases k; rfl)
      subst hv
      dsimp only [appM]
      have hnot : ¬ ∃ b : M, opairM i b ∈ₘ s := by
        rintro ⟨b, hib⟩
        have hbX : b ∈ₘ X := (opairM_mem_prodM.mp (hs.1 _ hib)).2
        exact hnone ⟨b, hbX, (hmem b).mpr hib |> fun h => by
          convert h using 1
          funext k
          fin_cases k <;> rfl⟩
      exact dite_eq_right (fun ⟨b, hib, _⟩ => (hnot ⟨b, hib⟩).elim)
  · rintro rfl
    by_cases hi : i ∈ₘ n
    · left
      refine ⟨appM_mem hs hi, ?_⟩
      convert (hmem (s ⬝ₘ i)).mpr (opairM_appM_mem hs hi) using 1
      funext k; fin_cases k <;> rfl
    · right
      have hnone : ¬ ∃ b : M, opairM i b ∈ₘ s := fun ⟨b, hib⟩ =>
        hi (opairM_mem_prodM.mp (hs.1 _ hib)).1
      have hval : (s ⬝ₘ i) = emptyM M := by dsimp only [appM]; exact dite_eq_right (fun ⟨b, hib,
        _⟩ => (hnone ⟨b, hib⟩).elim)
      refine ⟨fun ⟨a, _, ha⟩ => hnone ⟨a, (hmem a).mp (by
        convert ha using 1
        funext k
        fin_cases k <;> rfl)⟩, ?_⟩
      convert (realize_emptyD (s ⬝ₘ i)).mpr hval using 1
      funext k; fin_cases k; rfl

lemma realize_memRelD {X n i j R : M} :
    memRelD.Realize Empty.elim ![X, insertM (emptyM M) X, funsM n X, i, j, R] ↔
      R = memRelM X n i j := by
  simp only [memRelD, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
    BoundedFormula.realize_iff, realize_memF, realize_bexF]
  have hsub : subD.Realize Empty.elim ![R, funsM n X] ↔ R ⊆ₘ funsM n X := realize_subD R (funsM n X)
  have hconv : ∀ s : M, s ∈ₘ funsM n X →
      ((∃ a : M, a ∈ₘ insertM (emptyM M) X ∧ ∃ b : M, b ∈ₘ insertM (emptyM M) X ∧
        appOrEmptyD.Realize Empty.elim ![X, s, i, a] ∧
        appOrEmptyD.Realize Empty.elim ![X, s, j, b] ∧ a ∈ₘ b) ↔ (s ⬝ₘ i) ∈ₘ (s ⬝ₘ j)) := by
    intro s hs
    have hsf := mem_funsM.mp hs
    constructor
    · rintro ⟨a, _, b, _, ha, hb, hab⟩
      rw [(realize_appOrEmptyD hsf).mp ha, (realize_appOrEmptyD hsf).mp hb]; exact hab
    · intro h
      have haX : (s ⬝ₘ i) ∈ₘ insertM (emptyM M) X := by
        by_cases hi : i ∈ₘ n
        · exact mem_insertM.mpr (Or.inr (appM_mem hsf hi))
        · have hnone : ¬ ∃ b : M, opairM i b ∈ₘ s := fun ⟨b, hib⟩ =>
            hi (opairM_mem_prodM.mp (hsf.1 _ hib)).1
          have hv : (s ⬝ₘ i) = emptyM M := by dsimp only [appM]; exact dite_eq_right fun ⟨b, hib,
            _⟩ => (hnone ⟨b, hib⟩).elim
          rw [hv]; exact mem_insertM.mpr (Or.inl rfl)
      have hbX : (s ⬝ₘ j) ∈ₘ insertM (emptyM M) X := by
        by_cases hj : j ∈ₘ n
        · exact mem_insertM.mpr (Or.inr (appM_mem hsf hj))
        · have hnone : ¬ ∃ b : M, opairM j b ∈ₘ s := fun ⟨b, hjb⟩ =>
            hj (opairM_mem_prodM.mp (hsf.1 _ hjb)).1
          have hv : (s ⬝ₘ j) = emptyM M := by dsimp only [appM]; exact dite_eq_right fun ⟨b, hjb,
            _⟩ => (hnone ⟨b, hjb⟩).elim
          rw [hv]; exact mem_insertM.mpr (Or.inl rfl)
      exact ⟨s ⬝ₘ i, haX, s ⬝ₘ j, hbX, (realize_appOrEmptyD hsf).mpr rfl, (realize_appOrEmptyD
        hsf).mpr rfl, h⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hRsub : R ⊆ₘ funsM n X := hsub.mp (by
      convert h1 using 1
      funext k
      fin_cases k <;> rfl)
    refine extM fun s => ?_
    rw [mem_memRelM]
    constructor
    · intro hsR
      have hsF : s ∈ₘ funsM n X := hRsub s hsR
      refine ⟨mem_funsM.mp hsF, (hconv s hsF).mp ?_⟩
      rcases (h2 s hsF).mp hsR with ⟨a, ha, b, hb, hae, hbe, hab⟩
      exact ⟨a, ha, b, hb, by
        convert hae using 1
        funext k
        fin_cases k <;> rfl,
        by
          convert hbe using 1
          funext k
          fin_cases k <;> rfl, hab⟩
    · rintro ⟨hsf, hlt⟩
      have hsF : s ∈ₘ funsM n X := mem_funsM.mpr hsf
      rcases (hconv s hsF).mpr hlt with ⟨a, ha, b, hb, hae, hbe, hab⟩
      exact (h2 s hsF).mpr ⟨a, ha, b, hb,
        by
          convert hae using 1
          funext k
          fin_cases k <;> rfl,
        by
          convert hbe using 1
          funext k
          fin_cases k <;> rfl, hab⟩
  · rintro rfl
    refine ⟨?_, fun s hs => ?_⟩
    · convert hsub.mpr (fun s hs => mem_funsM.mpr (mem_memRelM.mp hs).1) using 1
      funext k; fin_cases k <;> rfl
    · change s ∈ₘ memRelM X n i j ↔ _
      rw [mem_memRelM, and_iff_right (mem_funsM.mp hs), ← hconv s hs]
      constructor
      · rintro ⟨a, ha, b, hb, hae, hbe, hab⟩
        exact ⟨a, ha, b, hb,
          by
            convert hae using 1
            funext k
            fin_cases k <;> rfl,
          by
            convert hbe using 1
            funext k
            fin_cases k <;> rfl, hab⟩
      · rintro ⟨a, ha, b, hb, hae, hbe, hab⟩
        exact ⟨a, ha, b, hb,
          by
            convert hae using 1
            funext k
            fin_cases k <;> rfl,
          by
            convert hbe using 1
            funext k
            fin_cases k <;> rfl, hab⟩

lemma realize_eqRelD {X n i j R : M} :
    eqRelD.Realize Empty.elim ![X, insertM (emptyM M) X, funsM n X, i, j, R] ↔
      R = eqRelM X n i j := by
  simp only [eqRelD, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
    BoundedFormula.realize_iff, realize_memF, realize_bexF]
  have hsub : subD.Realize Empty.elim ![R, funsM n X] ↔ R ⊆ₘ funsM n X := realize_subD R (funsM n X)
  have hconv : ∀ s : M, s ∈ₘ funsM n X →
      ((∃ a : M, a ∈ₘ insertM (emptyM M) X ∧
        appOrEmptyD.Realize Empty.elim ![X, s, i, a] ∧
        appOrEmptyD.Realize Empty.elim ![X, s, j, a]) ↔ (s ⬝ₘ i) = (s ⬝ₘ j)) := by
    intro s hs
    have hsf := mem_funsM.mp hs
    constructor
    · rintro ⟨a, _, ha, hb⟩
      rw [(realize_appOrEmptyD hsf).mp ha, (realize_appOrEmptyD hsf).mp hb]
    · intro h
      have haX : (s ⬝ₘ i) ∈ₘ insertM (emptyM M) X := by
        by_cases hi : i ∈ₘ n
        · exact mem_insertM.mpr (Or.inr (appM_mem hsf hi))
        · have hnone : ¬ ∃ b : M, opairM i b ∈ₘ s := fun ⟨b, hib⟩ =>
            hi (opairM_mem_prodM.mp (hsf.1 _ hib)).1
          have hv : (s ⬝ₘ i) = emptyM M := by dsimp only [appM]; exact dite_eq_right fun ⟨b, hib,
            _⟩ => (hnone ⟨b, hib⟩).elim
          rw [hv]; exact mem_insertM.mpr (Or.inl rfl)
      exact ⟨s ⬝ₘ i, haX, (realize_appOrEmptyD hsf).mpr rfl, (realize_appOrEmptyD hsf).mpr h.symm⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hRsub : R ⊆ₘ funsM n X := hsub.mp (by
      convert h1 using 1
      funext k
      fin_cases k <;> rfl)
    refine extM fun s => ?_
    rw [mem_eqRelM]
    constructor
    · intro hsR
      have hsF : s ∈ₘ funsM n X := hRsub s hsR
      refine ⟨mem_funsM.mp hsF, (hconv s hsF).mp ?_⟩
      rcases (h2 s hsF).mp hsR with ⟨a, ha, hae, hbe⟩
      exact ⟨a, ha, by
        convert hae using 1
        funext k
        fin_cases k <;> rfl,
        by
          convert hbe using 1
          funext k
          fin_cases k <;> rfl⟩
    · rintro ⟨hsf, heq⟩
      have hsF : s ∈ₘ funsM n X := mem_funsM.mpr hsf
      rcases (hconv s hsF).mpr heq with ⟨a, ha, hae, hbe⟩
      exact (h2 s hsF).mpr ⟨a, ha,
        by
          convert hae using 1
          funext k
          fin_cases k <;> rfl,
        by
          convert hbe using 1
          funext k
          fin_cases k <;> rfl⟩
  · rintro rfl
    refine ⟨?_, fun s hs => ?_⟩
    · convert hsub.mpr (fun s hs => mem_funsM.mpr (mem_eqRelM.mp hs).1) using 1
      funext k; fin_cases k <;> rfl
    · change s ∈ₘ eqRelM X n i j ↔ _
      rw [mem_eqRelM, and_iff_right (mem_funsM.mp hs), ← hconv s hs]
      constructor
      · rintro ⟨a, ha, hae, hbe⟩
        exact ⟨a, ha,
          by
            convert hae using 1
            funext k
            fin_cases k <;> rfl,
          by
            convert hbe using 1
            funext k
            fin_cases k <;> rfl⟩
      · rintro ⟨a, ha, hae, hbe⟩
        exact ⟨a, ha,
          by
            convert hae using 1
            funext k
            fin_cases k <;> rfl,
          by
            convert hbe using 1
            funext k
            fin_cases k <;> rfl⟩

lemma realize_paramRelD {X n i a R : M} :
    paramRelD.Realize Empty.elim ![X, funsM n X, i, a, R] ↔ R = paramRelM X n i a := by
  simp only [paramRelD, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
    BoundedFormula.realize_iff, realize_memF]
  have hsub : subD.Realize Empty.elim ![R, funsM n X] ↔ R ⊆ₘ funsM n X := realize_subD R (funsM n X)
  constructor
  · rintro ⟨h1, h2⟩
    have hRsub : R ⊆ₘ funsM n X := hsub.mp (by
      convert h1 using 1
      funext k
      fin_cases k <;> rfl)
    refine extM fun s => ?_
    rw [mem_paramRelM]
    constructor
    · intro hsR
      have hsF : s ∈ₘ funsM n X := hRsub s hsR
      have hsf := mem_funsM.mp hsF
      refine ⟨hsf, (realize_appOrEmptyD hsf).mp ?_⟩
      have := (h2 s hsF).mp hsR
      convert this using 1; funext k; fin_cases k <;> rfl
    · rintro ⟨hsf, heq⟩
      have hsF : s ∈ₘ funsM n X := mem_funsM.mpr hsf
      exact (h2 s hsF).mpr (by
        convert (realize_appOrEmptyD hsf).mpr heq using 1
        funext k; fin_cases k <;> rfl)
  · rintro rfl
    refine ⟨?_, fun s hs => ?_⟩
    · convert hsub.mpr (fun s hs => mem_funsM.mpr (mem_paramRelM.mp hs).1) using 1
      funext k; fin_cases k <;> rfl
    · change s ∈ₘ paramRelM X n i a ↔ _
      rw [mem_paramRelM, and_iff_right (mem_funsM.mp hs), ← realize_appOrEmptyD (mem_funsM.mp hs)]
      constructor <;> (intro h; convert h using 1; funext k; fin_cases k <;> rfl)

lemma realize_projRelD {X n R_in R_out : M} :
    projRelD.Realize Empty.elim ![X, n, funsM n X, R_in, R_out] ↔ R_out = projRelM X n R_in := by
  simp only [projRelD, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
    BoundedFormula.realize_iff, realize_memF, realize_bexF]
  have hsub : subD.Realize Empty.elim ![R_out, funsM n X] ↔ R_out ⊆ₘ funsM n X := realize_subD
    R_out (funsM n X)
  have hconv : ∀ s : M,
      (∃ x : M, x ∈ₘ X ∧ ∃ t : M, t ∈ₘ R_in ∧ ∃ p : M, p ∈ₘ t ∧
        opairD.Realize Empty.elim ![p, n, x] ∧ insertD.Realize Empty.elim ![t, p, s]) ↔
      (∃ x : M, x ∈ₘ X ∧ insertM (opairM n x) s ∈ₘ R_in) := by
    intro s; constructor
    · rintro ⟨x, hx, t, ht, p, _, hp, hins⟩
      rw [(realize_opairD p n x).mp hp] at hins
      rw [(realize_insertD t (opairM n x) s).mp hins] at ht
      exact ⟨x, hx, ht⟩
    · rintro ⟨x, hx, ht⟩
      exact ⟨x, hx, insertM (opairM n x) s, ht, opairM n x, mem_insertM.mpr (Or.inl rfl),
        (realize_opairD _ _ _).mpr rfl, (realize_insertD _ _ _).mpr rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hRsub : R_out ⊆ₘ funsM n X := hsub.mp (by
      convert h1 using 1
      funext k
      fin_cases k <;> rfl)
    refine extM fun s => ?_
    rw [mem_projRelM]
    constructor
    · intro hsR
      have hsF : s ∈ₘ funsM n X := hRsub s hsR
      refine ⟨mem_funsM.mp hsF, (hconv s).mp ?_⟩
      rcases (h2 s hsF).mp hsR with ⟨x, hx, t, ht, p, hp, hop, hins⟩
      exact ⟨x, hx, t, ht, p, hp,
        by
          convert hop using 1
          funext k
          fin_cases k <;> rfl,
        by
          convert hins using 1
          funext k
          fin_cases k <;> rfl⟩
    · rintro ⟨hsf, hex⟩
      have hsF : s ∈ₘ funsM n X := mem_funsM.mpr hsf
      rcases (hconv s).mpr hex with ⟨x, hx, t, ht, p, hp, hop, hins⟩
      exact (h2 s hsF).mpr ⟨x, hx, t, ht, p, hp,
        by
          convert hop using 1
          funext k
          fin_cases k <;> rfl,
        by
          convert hins using 1
          funext k
          fin_cases k <;> rfl⟩
  · rintro rfl
    refine ⟨?_, fun s hs => ?_⟩
    · convert hsub.mpr (fun s hs => mem_funsM.mpr (mem_projRelM.mp hs).1) using 1
      funext k; fin_cases k <;> rfl
    · change s ∈ₘ projRelM X n R_in ↔ _
      rw [mem_projRelM, and_iff_right (mem_funsM.mp hs), ← hconv s]
      constructor
      · rintro ⟨x, hx, t, ht, p, hp, hop, hins⟩
        exact ⟨x, hx, t, ht, p, hp,
          by
            convert hop using 1
            funext k
            fin_cases k <;> rfl,
          by
            convert hins using 1
            funext k
            fin_cases k <;> rfl⟩
      · rintro ⟨x, hx, t, ht, p, hp, hop, hins⟩
        exact ⟨x, hx, t, ht, p, hp,
          by
            convert hop using 1
            funext k
            fin_cases k <;> rfl,
          by
            convert hins using 1
            funext k
            fin_cases k <;> rfl⟩

lemma realize_sliceRelD {X R S : M} :
    sliceRelD.Realize Empty.elim ![emptyM M, X, R, S] ↔ S = sliceRelM X R := by
  simp only [sliceRelD, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
    BoundedFormula.realize_iff, realize_memF, realize_bexF]
  have hsub : subD.Realize Empty.elim ![S, X] ↔ S ⊆ₘ X := realize_subD S X
  have hconv : ∀ x : M,
      (∃ q : M, q ∈ₘ R ∧ ∃ p : M, p ∈ₘ q ∧ opairD.Realize Empty.elim ![p, emptyM M, x] ∧
        singD.Realize Empty.elim ![q, p]) ↔
      singM (opairM (emptyM M) x) ∈ₘ R := by
    intro x; constructor
    · rintro ⟨q, hq, p, _, hp, hs⟩
      rw [(realize_opairD p (emptyM M) x).mp hp] at hs
      rw [(realize_singD q (opairM (emptyM M) x)).mp hs] at hq
      exact hq
    · intro hq
      exact ⟨singM (opairM (emptyM M) x), hq, opairM (emptyM M) x, mem_singM.mpr rfl,
        (realize_opairD _ _ _).mpr rfl, (realize_singD _ _).mpr rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hSsub : S ⊆ₘ X := hsub.mp (by
      convert h1 using 1
      funext k
      fin_cases k <;> rfl)
    refine extM fun x => ?_
    rw [mem_sliceRelM]
    constructor
    · intro hxS
      have hxX : x ∈ₘ X := hSsub x hxS
      refine ⟨hxX, (hconv x).mp ?_⟩
      rcases (h2 x hxX).mp hxS with ⟨q, hq, p, hp, hop, hsg⟩
      exact ⟨q, hq, p, hp,
        by
          convert hop using 1
          funext k
          fin_cases k <;> rfl,
        by
          convert hsg using 1
          funext k
          fin_cases k <;> rfl⟩
    · rintro ⟨hxX, hq⟩
      rcases (hconv x).mpr hq with ⟨q, hq, p, hp, hop, hsg⟩
      exact (h2 x hxX).mpr ⟨q, hq, p, hp,
        by
          convert hop using 1
          funext k
          fin_cases k <;> rfl,
        by
          convert hsg using 1
          funext k
          fin_cases k <;> rfl⟩
  · rintro rfl
    refine ⟨?_, fun x hx => ?_⟩
    · convert hsub.mpr (fun x hx => (mem_sliceRelM.mp hx).1) using 1
      funext k; fin_cases k <;> rfl
    · have hx' : x ∈ₘ X := hx
      change x ∈ₘ sliceRelM X R ↔ _
      rw [mem_sliceRelM, and_iff_right hx', ← hconv x]
      constructor
      · rintro ⟨q, hq, p, hp, hop, hsg⟩
        exact ⟨q, hq, p, hp,
          by
            convert hop using 1
            funext k
            fin_cases k <;> rfl,
          by
            convert hsg using 1
            funext k
            fin_cases k <;> rfl⟩
      · rintro ⟨q, hq, p, hp, hop, hsg⟩
        exact ⟨q, hq, p, hp,
          by
            convert hop using 1
            funext k
            fin_cases k <;> rfl,
          by
            convert hsg using 1
            funext k
            fin_cases k <;> rfl⟩

lemma realize_evalAtomArgsD {X tag n i j a y : M} (hn : n ∈ₘ omegaM M) :
    evalAtomArgsD.Realize Empty.elim
      ![X, insertM (emptyM M) X, funsOmegaM X, ranM (funsOmegaM X), tag, n, i, j, a, y] ↔
      y = evalAtomCode X (opairM tag (opairM n (opairM i (opairM j a)))) := by
  simp only [evalAtomArgsD, realize_bexPairF, realize_bexF, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, realize_eqF, realize_relabelVars]
  have hfs := funsOmegaM_isFunc X
  have hfn_iff : ∀ Fn : M, Fn ∈ₘ ranM (funsOmegaM X) ∧
      memOpairD.Realize Empty.elim ![funsOmegaM X, n, Fn] ↔ Fn = funsM n X := by
    intro Fn; constructor
    · rintro ⟨_, hmem⟩
      have hop := (realize_memOpairD _ _ _).mp hmem
      have h1 := appM_eq_of_mem hfs hop
      rw [funsOmegaM_app X hn] at h1; exact h1.symm
    · rintro rfl
      have hop : opairM n (funsM n X) ∈ₘ funsOmegaM X := by
        rw [← funsOmegaM_app X hn]; exact opairM_appM_mem hfs hn
      exact ⟨(mem_ranM.mpr ⟨n, hop⟩), (realize_memOpairD _ _ _).mpr hop⟩
  have hev : evalAtomCode X (opairM tag (opairM n (opairM i (opairM j a)))) =
      (open Classical in
       if tag = emptyM M then opairM n (memRelM X n i j)
       else if tag = natToM M 1 then opairM n (eqRelM X n i j)
       else opairM n (paramRelM X n i a)) := by
    dsimp only [evalAtomCode]
    rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM,
      sndM_opairM]
  rw [hev]
  constructor
  · rintro ⟨n', R, hy, Fn, hFnR, ⟨hn', hmem⟩, hcases⟩
    have hn'eq : n' = n := hn'
    have hy' : y = opairM n R := by change y = opairM n' R at hy; rw [hn'eq] at hy; exact hy
    have hFn : Fn = funsM n X := (hfn_iff Fn).mp ⟨hFnR, by
      convert hmem using 1
      funext k
      fin_cases k <;> rfl⟩
    subst hFn
    rw [hy']
    rcases hcases with (⟨h0, hm⟩ | ⟨⟨h0, h1⟩, he⟩) | ⟨⟨h0, h1⟩, hp⟩
    · have ht0 : tag = emptyM M := (realize_emptyD tag).mp (by
        convert h0 using 1
        funext k
        fin_cases k; rfl)
      have hR : R = memRelM X n i j := realize_memRelD.mp (by
        convert hm using 1
        funext k
        fin_cases k <;> rfl)
      simp only [eq_true ht0, ↓reduceIte, hR]
    · have ht0 : tag ≠ emptyM M := fun h => h0 (by
        convert (realize_emptyD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      have ht1 : tag = natToM M 1 := (realize_isOneD tag).mp (by
        convert h1 using 1
        funext k
        fin_cases k; rfl)
      have hR : R = eqRelM X n i j := realize_eqRelD.mp (by
        convert he using 1
        funext k
        fin_cases k <;> rfl)
      simp only [eq_false ht0, eq_true ht1, ↓reduceIte, hR]
    · have ht0 : tag ≠ emptyM M := fun h => h0 (by
        convert (realize_emptyD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      have ht1 : tag ≠ natToM M 1 := fun h => h1 (by
        convert (realize_isOneD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      have hR : R = paramRelM X n i a := realize_paramRelD.mp (by
        convert hp using 1
        funext k
        fin_cases k <;> rfl)
      simp only [eq_false ht0, eq_false ht1, ↓reduceIte, hR]
  · rintro rfl
    rcases (hfn_iff (funsM n X)).mpr rfl with ⟨hFnR, hFnMem⟩
    classical
    split_ifs with ht0 ht1
    · refine ⟨n, memRelM X n i j, rfl, funsM n X, hFnR, ⟨rfl, ?_⟩, Or.inl (Or.inl ⟨?_, ?_⟩)⟩
      · convert hFnMem using 1; funext k; fin_cases k <;> rfl
      · convert (realize_emptyD tag).mpr ht0 using 1; funext k; fin_cases k; rfl
      · convert realize_memRelD.mpr rfl using 1
        · funext k; fin_cases k <;> rfl
    · refine ⟨n, eqRelM X n i j, rfl, funsM n X, hFnR, ⟨rfl, ?_⟩, Or.inl (Or.inr ⟨⟨?_, ?_⟩, ?_⟩)⟩
      · convert hFnMem using 1; funext k; fin_cases k <;> rfl
      · intro h; exact ht0 ((realize_emptyD tag).mp (by
          convert h using 1
          funext k
          fin_cases k; rfl))
      · convert (realize_isOneD tag).mpr ht1 using 1; funext k; fin_cases k; rfl
      · convert realize_eqRelD.mpr rfl using 1
        · funext k; fin_cases k <;> rfl
    · refine ⟨n, paramRelM X n i a, rfl, funsM n X, hFnR, ⟨rfl, ?_⟩, Or.inr ⟨⟨?_, ?_⟩, ?_⟩⟩
      · convert hFnMem using 1; funext k; fin_cases k <;> rfl
      · intro h; exact ht0 ((realize_emptyD tag).mp (by
          convert h using 1
          funext k
          fin_cases k; rfl))
      · intro h; exact ht1 ((realize_isOneD tag).mp (by
          convert h using 1
          funext k
          fin_cases k; rfl))
      · convert realize_paramRelD.mpr rfl using 1
        · funext k; fin_cases k <;> rfl

lemma realize_evalAtomD {X c y : M} (hc : c ∈ₘ atomCodeSpace X) :
    evalAtomD.Realize Empty.elim ![X, insertM (emptyM M) X, funsOmegaM X, ranM (funsOmegaM X), c,
      y] ↔
      y = evalAtomCode X c := by
  rcases mem_prodM.mp hc with ⟨tag, _, c1, hc1, rfl⟩
  rcases mem_prodM.mp hc1 with ⟨n, hn, c2, hc2, rfl⟩
  rcases mem_prodM.mp hc2 with ⟨i, _, c3, hc3, rfl⟩
  rcases mem_prodM.mp hc3 with ⟨j, _, a, _, rfl⟩
  simp only [evalAtomD, realize_bexPairF, realize_relabelVars]
  constructor
  · rintro ⟨t', c1', h1, n', c2', h2, i', c3', h3, j', a', h4, harg⟩
    rcases opairM_inj h1 with ⟨rfl, rfl⟩
    rcases opairM_inj h2 with ⟨rfl, rfl⟩
    rcases opairM_inj h3 with ⟨rfl, rfl⟩
    rcases opairM_inj h4 with ⟨rfl, rfl⟩
    exact (realize_evalAtomArgsD hn).mp (by
      convert harg using 1
      funext k
      fin_cases k <;> rfl)
  · intro hy
    refine ⟨tag, _, rfl, n, _, rfl, i, _, rfl, j, a, rfl, ?_⟩
    convert (realize_evalAtomArgsD hn).mpr hy using 1; funext k; fin_cases k <;> rfl

private theorem realize_function_space (X : M) :
    ∀ k Fn : M, k ∈ₘ omegaM M →
      (Fn ∈ₘ ranM (funsOmegaM X) ∧ memOpairD.Realize Empty.elim ![funsOmegaM X, k, Fn] ↔ Fn =
        funsM k X) := by
  have hfs := funsOmegaM_isFunc X
  intro k Fn hk; constructor
  · rintro ⟨_, hmem⟩
    have hop := (realize_memOpairD _ _ _).mp hmem
    have h1 := appM_eq_of_mem hfs hop
    rw [funsOmegaM_app X hk] at h1; exact h1.symm
  · rintro rfl
    have hop : opairM k (funsM k X) ∈ₘ funsOmegaM X := by
      rw [← funsOmegaM_app X hk]; exact opairM_appM_mem hfs hk
    exact ⟨(mem_ranM.mpr ⟨k, hop⟩), (realize_memOpairD _ _ _).mpr hop⟩

private theorem evalStepCode_pair (X tag n R1 m R2 : M) :
    evalStepCode X (opairM tag (opairM (opairM n R1) (opairM m R2))) =
      (open Classical in
       if tag = emptyM M then opairM n R1
       else if tag = natToM M 1 then opairM n (funsM n X \ₘ R1)
       else if tag = natToM M 2 then (if m = n then opairM n (R1 ∩ₘ R2) else opairM n R1)
       else if h : ∃ k : M, k ∈ₘ omegaM M ∧ n = succOrdM k then
         opairM (Classical.choose h) (projRelM X (Classical.choose h) R1)
       else opairM n R1) := by
    dsimp only [evalStepCode]
    rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM, fstM_opairM,
      sndM_opairM]

lemma realize_evalStepArgsD {X tag p q y : M}
    (hp : ∃ n R1 : M, n ∈ₘ omegaM M ∧ p = opairM n R1)
    (hq : ∃ m R2 : M, q = opairM m R2) :
    evalStepArgsD.Realize Empty.elim ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X), tag, p, q,
      y] ↔
      y = evalStepCode X (opairM tag (opairM p q)) := by
  rcases hp with ⟨n, R1, hn, rfl⟩
  rcases hq with ⟨m, R2, rfl⟩
  simp only [evalStepArgsD, realize_bexPairF, realize_bexF, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, realize_eqF, realize_relabelVars]
  have hfn_iff := realize_function_space X
  have hsucc_ex : (∃ k : M, k ∈ₘ omegaM M ∧ succOrdD.Realize Empty.elim ![n, k]) ↔
      (∃ k : M, k ∈ₘ omegaM M ∧ n = succOrdM k) :=
    ⟨fun ⟨k, hk, hs⟩ => ⟨k, hk, (realize_succOrdD n k).mp hs⟩,
     fun ⟨k, hk, hs⟩ => ⟨k, hk, (realize_succOrdD n k).mpr hs⟩⟩
  have hev := evalStepCode_pair X tag n R1 m R2
  rw [hev]
  constructor
  · rintro ⟨n', R1', hp', m', R2', hq', hcases⟩
    rcases opairM_inj hp' with ⟨rfl, rfl⟩
    rcases opairM_inj hq' with ⟨rfl, rfl⟩
    rcases hcases with ((⟨h0, hy⟩ | ⟨⟨h0, h1⟩, n2, R', hy, Fn, hFnR, ⟨hn2, hmem⟩, hsd⟩) |
      ⟨⟨⟨h0, h1⟩, h2⟩, h2cases⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3cases⟩
    · have ht0 : tag = emptyM M := (realize_emptyD tag).mp (by
        convert h0 using 1
        funext k
        fin_cases k; rfl)
      simp only [eq_true ht0, ↓reduceIte]; exact hy
    · have ht0 : tag ≠ emptyM M := fun h => h0 (by
        convert (realize_emptyD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      have ht1 : tag = natToM M 1 := (realize_isOneD tag).mp (by
        convert h1 using 1
        funext k
        fin_cases k; rfl)
      have hn2' : n2 = n := hn2
      have hy' : y = opairM n R' := by change y = opairM n2 R' at hy; rw [hn2'] at hy; exact hy
      have hFn : Fn = funsM n X := (hfn_iff n Fn hn).mp ⟨hFnR, by
        convert hmem using 1
        funext k
        fin_cases k <;> rfl⟩
      subst hFn
      have hR' : R' = funsM n X \ₘ R1 := (realize_sdiffD R' (funsM n X) R1).mp (by
        convert hsd using 1
        funext k
        fin_cases k <;> rfl)
      simp only [eq_false ht0, eq_true ht1, ↓reduceIte, hy', hR']
    · have ht0 : tag ≠ emptyM M := fun h => h0 (by
        convert (realize_emptyD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      have ht1 : tag ≠ natToM M 1 := fun h => h1 (by
        convert (realize_isOneD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      have ht2 : tag = natToM M 2 := (realize_isTwoD tag).mp (by
        convert h2 using 1
        funext k
        fin_cases k; rfl)
      simp only [eq_false ht0, eq_false ht1, eq_true ht2, ↓reduceIte]
      rcases h2cases with ⟨hmn, n2, R', hy, hn2, hint⟩ | ⟨hmn, hy⟩
      · have hmn' : m = n := hmn
        have hn2' : n2 = n := hn2
        have hy' : y = opairM n R' := by change y = opairM n2 R' at hy; rw [hn2'] at hy; exact hy
        have hR' : R' = R1 ∩ₘ R2 := (realize_interD R' R1 R2).mp (by
          convert hint using 1
          funext k
          fin_cases k <;> rfl)
        simp only [eq_true hmn', ↓reduceIte, hy', hR']
      · have hmn' : m ≠ n := hmn
        simp only [eq_false hmn', ↓reduceIte]; exact hy
    · have ht0 : tag ≠ emptyM M := fun h => h0 (by
        convert (realize_emptyD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      have ht1 : tag ≠ natToM M 1 := fun h => h1 (by
        convert (realize_isOneD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      have ht2 : tag ≠ natToM M 2 := fun h => h2 (by
        convert (realize_isTwoD tag).mpr h using 1
        funext k
        fin_cases k; rfl)
      simp only [eq_false ht0, eq_false ht1, eq_false ht2, ↓reduceIte]
      rcases h3cases with ⟨k, hk, hsk, k2, R', hy, Fk, hFkR, ⟨hk2, hmem⟩, hpr⟩ | ⟨hnone, hy⟩
      · have hk_eq : n = succOrdM k := (realize_succOrdD n k).mp (by
          convert hsk using 1
          funext i
          fin_cases i <;> rfl)
        have hex : ∃ k' : M, k' ∈ₘ omegaM M ∧ n = succOrdM k' := ⟨k, hk, hk_eq⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hch : Classical.choose hex = k :=
          succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal (Classical.choose_spec hex).1)
            (isOrdinalM_mem omegaM_isOrdinal hk) ((Classical.choose_spec hex).2.symm.trans hk_eq)
        rw [hch]
        have hk2' : k2 = k := hk2
        have hy' : y = opairM k R' := by change y = opairM k2 R' at hy; rw [hk2'] at hy; exact hy
        have hFk : Fk = funsM k X := (hfn_iff k Fk hk).mp ⟨hFkR, by
          convert hmem using 1
          funext i
          fin_cases i <;> rfl⟩
        subst hFk
        have hR' : R' = projRelM X k R1 := realize_projRelD.mp (by
          convert hpr using 1
          funext i
          fin_cases i <;> rfl)
        rw [hy', hR']
      · have hno : ¬ ∃ k' : M, k' ∈ₘ omegaM M ∧ n = succOrdM k' := fun ⟨k', hk', hsk'⟩ =>
          hnone ⟨k', hk', by
            convert (realize_succOrdD n k').mpr hsk' using 1
            funext i
            fin_cases i <;> rfl⟩
        rw [dite_eq_right fun h => (hno h).elim]; exact hy
  · rintro rfl
    refine ⟨n, R1, rfl, m, R2, rfl, ?_⟩
    classical
    split_ifs with ht0 ht1 ht2 hmn hex
    · exact Or.inl (Or.inl (Or.inl ⟨by
        convert (realize_emptyD tag).mpr ht0 using 1
        funext i
        fin_cases i; rfl, rfl⟩))
    · rcases (hfn_iff n (funsM n X) hn).mpr rfl with ⟨hFnR, hFnMem⟩
      refine Or.inl (Or.inl (Or.inr ⟨⟨fun h => ht0 ((realize_emptyD tag).mp (by
        convert h using 1
        funext i
        fin_cases i; rfl)),
        by
          convert (realize_isOneD tag).mpr ht1 using 1
          funext i
          fin_cases i; rfl⟩,
        n, funsM n X \ₘ R1, rfl, funsM n X, hFnR, ⟨rfl, ?_⟩, ?_⟩))
      · convert hFnMem using 1; funext i; fin_cases i <;> rfl
      · convert (realize_sdiffD (funsM n X \ₘ R1) (funsM n X) R1).mpr rfl using 1
        funext i
        fin_cases i <;> rfl
    · refine Or.inl (Or.inr ⟨⟨⟨fun h => ht0 ((realize_emptyD tag).mp (by
        convert h using 1
        funext i
        fin_cases i; rfl)),
        fun h => ht1 ((realize_isOneD tag).mp (by
          convert h using 1
          funext i
          fin_cases i; rfl))⟩,
        by
          convert (realize_isTwoD tag).mpr ht2 using 1
          funext i
          fin_cases i; rfl⟩,
        Or.inl ⟨hmn, n, R1 ∩ₘ R2, rfl, rfl, ?_⟩⟩)
      convert (realize_interD (R1 ∩ₘ R2) R1 R2).mpr rfl using 1; funext i; fin_cases i <;> rfl
    · exact Or.inl (Or.inr ⟨⟨⟨fun h => ht0 ((realize_emptyD tag).mp (by
        convert h using 1
        funext i
        fin_cases i; rfl)),
        fun h => ht1 ((realize_isOneD tag).mp (by
          convert h using 1
          funext i
          fin_cases i; rfl))⟩,
        by
          convert (realize_isTwoD tag).mpr ht2 using 1
          funext i
          fin_cases i; rfl⟩,
        Or.inr ⟨hmn, rfl⟩⟩)
    · have hk : Classical.choose hex ∈ₘ omegaM M := (Classical.choose_spec hex).1
      have hsk : n = succOrdM (Classical.choose hex) := (Classical.choose_spec hex).2
      rcases (hfn_iff (Classical.choose hex) (funsM (Classical.choose hex) X) hk).mpr rfl with
        ⟨hFkR, hFkMem⟩
      refine Or.inr ⟨⟨⟨fun h => ht0 ((realize_emptyD tag).mp (by
        convert h using 1
        funext i
        fin_cases i; rfl)),
        fun h => ht1 ((realize_isOneD tag).mp (by
          convert h using 1
          funext i
          fin_cases i; rfl))⟩,
        fun h => ht2 ((realize_isTwoD tag).mp (by
          convert h using 1
          funext i
          fin_cases i; rfl))⟩,
        Or.inl ⟨Classical.choose hex, hk, ?_, Classical.choose hex, projRelM X (Classical.choose
          hex) R1, rfl,
          funsM (Classical.choose hex) X, hFkR, ⟨rfl, ?_⟩, ?_⟩⟩
      · convert (realize_succOrdD n (Classical.choose hex)).mpr hsk using 1
        funext i
        fin_cases i <;> rfl
      · convert hFkMem using 1; funext i; fin_cases i <;> rfl
      · convert realize_projRelD.mpr rfl using 1
        · funext i; fin_cases i <;> rfl
    · refine Or.inr ⟨⟨⟨fun h => ht0 ((realize_emptyD tag).mp (by
        convert h using 1
        funext i
        fin_cases i; rfl)),
        fun h => ht1 ((realize_isOneD tag).mp (by
          convert h using 1
          funext i
          fin_cases i; rfl))⟩,
        fun h => ht2 ((realize_isTwoD tag).mp (by
          convert h using 1
          funext i
          fin_cases i; rfl))⟩,
        Or.inr ⟨fun ⟨k, hk, hsk⟩ => hex ⟨k, hk, (realize_succOrdD n k).mp (by
          convert hsk using 1
          funext i
          fin_cases i <;> rfl)⟩, rfl⟩⟩

lemma realize_stage0D {X S0 : M} :
    stage0D.Realize Empty.elim ![omegaM M, X, insertM (emptyM M) X, funsOmegaM X, ranM
      (funsOmegaM X), S0] ↔
      S0 = stage0M X := by
  simp only [stage0D, realize_bexF, BoundedFormula.realize_inf, realize_ballF, realize_relabelVars]
  have hmem_s0 : ∀ y : M, y ∈ₘ stage0M X ↔
      ∃ tag n i j a : M, tag ∈ₘ natToM M 3 ∧ n ∈ₘ omegaM M ∧ i ∈ₘ omegaM M ∧ j ∈ₘ omegaM M ∧
        a ∈ₘ insertM (emptyM M) X ∧ y = evalAtomCode X (opairM tag (opairM n (opairM i
          (opairM j a)))) := by
    intro y; rw [stage0M, mem_imageM]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases mem_prodM.mp hc with ⟨tag, htag, c1, hc1, rfl⟩
      rcases mem_prodM.mp hc1 with ⟨n, hn, c2, hc2, rfl⟩
      rcases mem_prodM.mp hc2 with ⟨i, hi, c3, hc3, rfl⟩
      rcases mem_prodM.mp hc3 with ⟨j, hj, a, ha, rfl⟩
      exact ⟨tag, n, i, j, a, htag, hn, hi, hj, ha, rfl⟩
    · rintro ⟨tag, n, i, j, a, htag, hn, hi, hj, ha, rfl⟩
      exact ⟨opairM tag (opairM n (opairM i (opairM j a))),
        opairM_mem_prodM.mpr ⟨htag, opairM_mem_prodM.mpr ⟨hn, opairM_mem_prodM.mpr ⟨hi,
          opairM_mem_prodM.mpr ⟨hj, ha⟩⟩⟩⟩, rfl⟩
  constructor
  · rintro ⟨three, _, h3, hfwd, hbwd⟩
    have h3eq : three = natToM M 3 := (realize_isThreeD three).mp (by
      convert h3 using 1
      funext k
      fin_cases k; rfl)
    subst h3eq
    refine extM fun y => ?_
    rw [hmem_s0]
    constructor
    · intro hy
      rcases hfwd y hy with ⟨tag, htag, n, hn, i, hi, j, hj, a, ha, hev⟩
      refine ⟨tag, n, i, j, a, htag, hn, hi, hj, ha, (realize_evalAtomArgsD hn).mp ?_⟩
      convert hev using 1; funext k; fin_cases k <;> rfl
    · rintro ⟨tag, n, i, j, a, htag, hn, hi, hj, ha, rfl⟩
      rcases hbwd tag htag n hn i hi j hj a ha with ⟨y', hy', hev⟩
      have heq : y' = evalAtomCode X (opairM tag (opairM n (opairM i (opairM j a)))) :=
        (realize_evalAtomArgsD hn).mp (by
          convert hev using 1
          funext k
          fin_cases k <;> rfl)
      exact heq ▸ hy'
  · rintro rfl
    refine ⟨natToM M 3, natToM_mem_omegaM 3, by
      convert (realize_isThreeD (natToM M 3)).mpr rfl using 1
      · funext k; fin_cases k; rfl, ?_, ?_⟩
    · intro y hy
      rcases (hmem_s0 y).mp hy with ⟨tag, n, i, j, a, htag, hn, hi, hj, ha, rfl⟩
      refine ⟨tag, htag, n, hn, i, hi, j, hj, a, ha, ?_⟩
      convert (realize_evalAtomArgsD hn).mpr rfl using 1
      · funext k; fin_cases k <;> rfl
    · intro tag htag n hn i hi j hj a ha
      refine ⟨evalAtomCode X (opairM tag (opairM n (opairM i (opairM j a)))),
        (hmem_s0 _).mpr ⟨tag, n, i, j, a, htag, hn, hi, hj, ha, rfl⟩, ?_⟩
      convert (realize_evalAtomArgsD hn).mpr rfl using 1
      · funext k; fin_cases k <;> rfl

lemma realize_stageStepD {X S S' : M}
    (hS : ∀ p : M, p ∈ₘ S → ∃ n R : M, n ∈ₘ omegaM M ∧ p = opairM n R) :
    stageStepD.Realize Empty.elim ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X), S, S'] ↔
      S' = stageStepM X S := by
  simp only [stageStepD, realize_bexF, BoundedFormula.realize_inf, realize_ballF,
    realize_relabelVars]
  have hmem_ss : ∀ y : M, y ∈ₘ stageStepM X S ↔
      ∃ tag p q : M, tag ∈ₘ natToM M 4 ∧ p ∈ₘ S ∧ q ∈ₘ S ∧ y = evalStepCode X (opairM tag
        (opairM p q)) := by
    intro y; rw [stageStepM, mem_imageM]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases mem_prodM.mp hc with ⟨tag, htag, pq, hpq, rfl⟩
      rcases mem_prodM.mp hpq with ⟨p, hp, q, hq, rfl⟩
      exact ⟨tag, p, q, htag, hp, hq, rfl⟩
    · rintro ⟨tag, p, q, htag, hp, hq, rfl⟩
      exact ⟨opairM tag (opairM p q), opairM_mem_prodM.mpr ⟨htag, opairM_mem_prodM.mpr ⟨hp, hq⟩⟩,
        rfl⟩
  constructor
  · rintro ⟨four, _, h4, hfwd, hbwd⟩
    have h4eq : four = natToM M 4 := (realize_isFourD four).mp (by
      convert h4 using 1
      funext k
      fin_cases k; rfl)
    subst h4eq
    refine extM fun y => ?_
    rw [hmem_ss]
    constructor
    · intro hy
      rcases hfwd y hy with ⟨tag, htag, p, hp, q, hq, hev⟩
      rcases hS q hq with ⟨m, R2, _, hqeq⟩
      refine ⟨tag, p, q, htag, hp, hq, (realize_evalStepArgsD (hS p hp) ⟨m, R2, hqeq⟩).mp ?_⟩
      convert hev using 1; funext k; fin_cases k <;> rfl
    · rintro ⟨tag, p, q, htag, hp, hq, rfl⟩
      rcases hbwd tag htag p hp q hq with ⟨y', hy', hev⟩
      rcases hS q hq with ⟨m, R2, _, hqeq⟩
      have heq : y' = evalStepCode X (opairM tag (opairM p q)) :=
        (realize_evalStepArgsD (hS p hp) ⟨m, R2, hqeq⟩).mp (by
          convert hev using 1
          funext k
          fin_cases k <;> rfl)
      exact heq ▸ hy'
  · rintro rfl
    refine ⟨natToM M 4, natToM_mem_omegaM 4, by
      convert (realize_isFourD (natToM M 4)).mpr rfl using 1
      · funext k; fin_cases k; rfl, ?_, ?_⟩
    · intro y hy
      rcases (hmem_ss y).mp hy with ⟨tag, p, q, htag, hp, hq, rfl⟩
      rcases hS q hq with ⟨m, R2, _, hqeq⟩
      refine ⟨tag, htag, p, hp, q, hq, ?_⟩
      convert (realize_evalStepArgsD (hS p hp) ⟨m, R2, hqeq⟩).mpr rfl using 1
      · funext k; fin_cases k <;> rfl
    · intro tag htag p hp q hq
      rcases hS q hq with ⟨m, R2, _, hqeq⟩
      refine ⟨evalStepCode X (opairM tag (opairM p q)),
        (hmem_ss _).mpr ⟨tag, p, q, htag, hp, hq, rfl⟩, ?_⟩
      convert (realize_evalStepArgsD (hS p hp) ⟨m, R2, hqeq⟩).mpr rfl using 1
      · funext k; fin_cases k <;> rfl

/-- Every element of `stageSeqM X ⬝ₘ k` (`k ∈ ωₘ`) is a pair `(n, R)` with `n ∈ ωₘ` and `R ⊆ funsM
  n X`. -/
lemma stageSeqM_elems (X : M) :
    ∀ k : M, k ∈ₘ omegaM M →
      ∀ p : M, p ∈ₘ (stageSeqM X ⬝ₘ k) →
        ∃ n R : M, n ∈ₘ omegaM M ∧ R ⊆ₘ funsM n X ∧ p = opairM n R := by
  have hP : Def1 M (fun k => ∀ p : M, p ∈ₘ (stageSeqM X ⬝ₘ k) →
      ∃ n R : M, n ∈ₘ omegaM M ∧ R ⊆ₘ funsM n X ∧ p = opairM n R) := by
    have hsub_fn : Def2 M (fun R n => R ⊆ₘ funsM n X) := by
      have h3 : Def3 M (fun R n F => funsM n X = F ∧ R ⊆ₘ F) :=
        (Def3.of_def2_12 (DefFn2.fix_right defFn2_funsM X)).and (Def3.of_def2_02 def2_subM)
      exact (Def2.ex_of_def3 h3).iff_of_equiv fun R n =>
        ⟨fun ⟨F, hF, hs⟩ => hF.symm ▸ hs, fun hs => ⟨funsM n X, rfl, hs⟩⟩
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 2 ∈ₘ omegaM M ∧ xs 3 ⊆ₘ funsM (xs 2) X ∧ xs 1 = opairM (xs 2) (xs 3)) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM M)))).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) hsub_fn)).and
       ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) defFn2_opairM)).iff_of_equiv
          (fun xs => eq_comm)))
    have h3 : Def3 M (fun _ p n => ∃ R : M, n ∈ₘ omegaM M ∧ R ⊆ₘ funsM n X ∧ p = opairM n R) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have hmem_st : Def2 M (fun k p => p ∈ₘ (stageSeqM X ⬝ₘ k)) := by
      have h3m : Def3 M (fun k p S => (stageSeqM X ⬝ₘ k) = S ∧ p ∈ₘ S) :=
        (Def3.of_def2_02 (DefFn2.fix_left defFn2_appM (stageSeqM X))).and (Def3.of_def2_12 Def2.mem)
      exact (Def2.ex_of_def3 h3m).iff_of_equiv fun k p =>
        ⟨fun ⟨S, hS, hm⟩ => hS.symm ▸ hm, fun hm => ⟨stageSeqM X ⬝ₘ k, rfl, hm⟩⟩
    have h2 : Def2 M (fun k p => p ∈ₘ (stageSeqM X ⬝ₘ k) →
        ∃ n R : M, n ∈ₘ omegaM M ∧ R ⊆ₘ funsM n X ∧ p = opairM n R) :=
      hmem_st.imp (Def2.ex_of_def3 h3)
    exact Def1.all_of_def2 h2
  refine fun k hk => omegaM_ind hP ?_ (fun n hn ih => ?_) k hk
  · intro p hp
    rw [stageSeqM_zero, stage0M, mem_imageM] at hp
    rcases hp with ⟨c, hc, rfl⟩
    rcases mem_prodM.mp hc with ⟨tag, _, c1, hc1, rfl⟩
    rcases mem_prodM.mp hc1 with ⟨n, hn, c2, hc2, rfl⟩
    rcases mem_prodM.mp hc2 with ⟨i, _, c3, hc3, rfl⟩
    rcases mem_prodM.mp hc3 with ⟨j, _, a, _, rfl⟩
    dsimp only [evalAtomCode]; simp only [fstM_opairM, sndM_opairM]
    split_ifs
    · exact ⟨n, memRelM X n i j, hn, fun s hs => mem_funsM.mpr (mem_memRelM.mp hs).1, rfl⟩
    · exact ⟨n, eqRelM X n i j, hn, fun s hs => mem_funsM.mpr (mem_eqRelM.mp hs).1, rfl⟩
    · exact ⟨n, paramRelM X n i a, hn, fun s hs => mem_funsM.mpr (mem_paramRelM.mp hs).1, rfl⟩
  · intro p hp
    rw [stageSeqM_succ X hn, stageStepM, mem_imageM] at hp
    rcases hp with ⟨c, hc, rfl⟩
    rcases mem_prodM.mp hc with ⟨tag, _, pq, hpq, rfl⟩
    rcases mem_prodM.mp hpq with ⟨p1, hp1, p2, hp2, rfl⟩
    rcases ih p1 hp1 with ⟨m1, R1, hm1, hR1, rfl⟩
    rcases ih p2 hp2 with ⟨m2, R2, _, _, rfl⟩
    dsimp only [evalStepCode]; simp only [fstM_opairM, sndM_opairM]
    split_ifs with h0 h1 h2 h12 hex
    · exact ⟨m1, R1, hm1, hR1, rfl⟩
    · exact ⟨m1, funsM m1 X \ₘ R1, hm1, fun s hs => (mem_sdiffM.mp hs).1, rfl⟩
    · exact ⟨m1, R1 ∩ₘ R2, hm1, fun s hs => hR1 s (mem_interM.mp hs).1, rfl⟩
    · exact ⟨m1, R1, hm1, hR1, rfl⟩
    · generalize_proofs hex'
      exact ⟨Classical.choose hex', projRelM X (Classical.choose hex') R1, (Classical.choose_spec
        hex').1,
        fun s hs => mem_funsM.mpr (mem_projRelM.mp hs).1, rfl⟩
    · exact ⟨m1, R1, hm1, hR1, rfl⟩

lemma realize_stageSeqD {X st Rst : M} :
    stageSeqD.Realize Empty.elim ![omegaM M, X, insertM (emptyM M) X, funsOmegaM X, ranM
      (funsOmegaM X), st, Rst] ↔
      st = stageSeqM X ∧ Rst = ranM (stageSeqM X) := by
  simp only [stageSeqD, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
    realize_bexF]
  constructor
  · rintro ⟨⟨⟨hfn, hran⟩, ⟨z, _, hz0, S0, _, hS0m, hS0d⟩⟩, hstep⟩
    have hstfn : IsFuncM st (omegaM M) Rst := (realize_isFuncD st (omegaM M) Rst).mp (by
      convert hfn using 1
      funext i
      fin_cases i <;> rfl)
    have hzeq : z = emptyM M := (realize_emptyD z).mp (by
      convert hz0 using 1
      funext i
      fin_cases i; rfl)
    subst hzeq
    have hS0app : (st ⬝ₘ emptyM M) = S0 := appM_eq_of_mem hstfn ((realize_memOpairD _ _ _).mp (by
      convert hS0m using 1
      funext i
      fin_cases i <;> rfl))
    have hS0eq : S0 = stage0M X := realize_stage0D.mp (by
      convert hS0d using 1
      funext i
      fin_cases i <;> rfl)
    have hag : ∀ k : M, k ∈ₘ omegaM M → (st ⬝ₘ k) = (stageSeqM X ⬝ₘ k) := by
      have hP : Def1 M (fun k => (st ⬝ₘ k) = (stageSeqM X ⬝ₘ k)) :=
        DefFn1.eq_fn (DefFn2.fix_left defFn2_appM st) (DefFn2.fix_left defFn2_appM (stageSeqM X))
      refine fun k hk => omegaM_ind hP ?_ (fun n hn ih => ?_) k hk
      · rw [hS0app, hS0eq, stageSeqM_zero]
      · rcases hstep n hn with ⟨sn, _, hsn, Sn, _, Ssn, _, ⟨hSnm, hSsnm⟩, hssd⟩
        have hsneq : sn = succOrdM n := (realize_succOrdD sn n).mp (by
          convert hsn using 1
          funext i
          fin_cases i <;> rfl)
        subst hsneq
        have hSn : (st ⬝ₘ n) = Sn := appM_eq_of_mem hstfn ((realize_memOpairD _ _ _).mp (by
          convert hSnm using 1
          funext i
          fin_cases i <;> rfl))
        have hSsn : (st ⬝ₘ succOrdM n) = Ssn := appM_eq_of_mem hstfn ((realize_memOpairD _ _ _).mp
          (by
            convert hSsnm using 1
            funext i
            fin_cases i <;> rfl))
        have hSn_eq : Sn = (stageSeqM X ⬝ₘ n) := hSn.symm.trans ih
        subst hSn_eq
        have hSsn_eq : Ssn = stageStepM X (stageSeqM X ⬝ₘ n) :=
          (realize_stageStepD fun p hp => by
            rcases stageSeqM_elems X n hn p hp with ⟨m, R, hm, _, rfl⟩; exact ⟨m, R, hm, rfl⟩).mp
              (by
                convert hssd using 1
                funext i
                fin_cases i <;> rfl)
        rw [hSsn, hSsn_eq, stageSeqM_succ X hn]
    have hsteq : st = stageSeqM X := by
      have hst2 := stageSeqM_isFunc X
      refine extM fun p => ⟨fun hp => ?_, fun hp => ?_⟩
      · rcases mem_prodM.mp (hstfn.1 p hp) with ⟨k, hk, v, _, rfl⟩
        have hv : v = (stageSeqM X ⬝ₘ k) := (appM_eq_of_mem hstfn hp).symm.trans (hag k hk)
        rw [hv]; exact opairM_appM_mem hst2 hk
      · rcases mem_prodM.mp (hst2.1 p hp) with ⟨k, hk, v, _, rfl⟩
        have hv : v = (st ⬝ₘ k) := (appM_eq_of_mem hst2 hp).symm.trans (hag k hk).symm
        rw [hv]; exact opairM_appM_mem hstfn hk
    subst hsteq
    refine ⟨rfl, extM fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · rcases hran y hy with ⟨k, _, hkm⟩
      exact mem_ranM.mpr ⟨k, (realize_memOpairD _ _ _).mp (by
        convert hkm using 1
        funext i
        fin_cases i <;> rfl)⟩
    · rcases mem_ranM.mp hy with ⟨k, hk⟩
      exact (opairM_mem_prodM.mp (hstfn.1 _ hk)).2
  · rintro ⟨rfl, rfl⟩
    have hfn := stageSeqM_isFunc X
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · convert (realize_isFuncD _ _ _).mpr hfn using 1; funext i; fin_cases i <;> rfl
    · intro y hy
      rcases mem_ranM.mp hy with ⟨k, hk⟩
      refine ⟨k, (opairM_mem_prodM.mp (hfn.1 _ hk)).1, ?_⟩
      convert (realize_memOpairD _ _ _).mpr hk using 1; funext i; fin_cases i <;> rfl
    · have h0 := mem_omegaM_zero (M := M)
      refine ⟨emptyM M, h0, by
        convert (realize_emptyD (emptyM M)).mpr rfl using 1
        funext i
        fin_cases i; rfl,
        stageSeqM X ⬝ₘ emptyM M, appM_mem hfn h0, ?_, ?_⟩
      · convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hfn h0) using 1
        funext i
        fin_cases i <;> rfl
      · convert realize_stage0D.mpr (stageSeqM_zero X) using 1; funext i; fin_cases i <;> rfl
    · intro k hk
      have hsk := mem_omegaM_succ hk
      refine ⟨succOrdM k, hsk, by
        convert (realize_succOrdD _ _).mpr rfl using 1
        · funext i; fin_cases i <;> rfl,
        stageSeqM X ⬝ₘ k, appM_mem hfn hk, stageSeqM X ⬝ₘ succOrdM k, appM_mem hfn hsk,
        ⟨?_, ?_⟩, ?_⟩
      · convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hfn hk) using 1
        funext i
        fin_cases i <;> rfl
      · convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hfn hsk) using 1
        funext i
        fin_cases i <;> rfl
      · convert (realize_stageStepD fun p hp => by
          rcases stageSeqM_elems X k hk p hp with ⟨m, R, hm, _, rfl⟩; exact ⟨m, R, hm, rfl⟩).mpr
            (stageSeqM_succ X hk) using 1
        funext i; fin_cases i <;> rfl

lemma realize_defPowD {X D : M} :
    defPowD.Realize Empty.elim ![omegaM M, X, ranM (stageSeqM X), D] ↔ D = defPowM X := by
  simp only [defPowD, realize_bexF, BoundedFormula.realize_inf, realize_ballF, realize_bexPairF,
    BoundedFormula.realize_imp, realize_eqF, realize_relabelVars]
  have hmem_dp : ∀ S : M, S ∈ₘ defPowM X ↔
      ∃ St : M, St ∈ₘ ranM (stageSeqM X) ∧ ∃ R : M, opairM (natToM M 1) R ∈ₘ St ∧ S =
        sliceRelM X R := by
    intro S; rw [mem_defPowM]
    constructor
    · rintro ⟨R, hR, rfl⟩
      rcases mem_sUnionM.mp hR with ⟨St, hSt, hp⟩
      exact ⟨St, hSt, R, hp, rfl⟩
    · rintro ⟨St, hSt, R, hp, rfl⟩
      exact ⟨R, mem_sUnionM.mpr ⟨St, hSt, hp⟩, rfl⟩
  have hran_pairs : ∀ St : M, St ∈ₘ ranM (stageSeqM X) → ∀ p : M, p ∈ₘ St → ∃ n R : M, p =
    opairM n R := by
    intro St hSt p hp
    rcases mem_ranM.mp hSt with ⟨k, hk⟩
    have hk_om := (opairM_mem_prodM.mp ((stageSeqM_isFunc X).1 _ hk)).1
    have hSteq : St = (stageSeqM X ⬝ₘ k) := (appM_eq_of_mem (stageSeqM_isFunc X) hk).symm
    rcases stageSeqM_elems X k hk_om p (hSteq ▸ hp) with ⟨n, R, _, _, rfl⟩
    exact ⟨n, R, rfl⟩
  constructor
  · rintro ⟨z, _, hz0, one, _, h1, hfwd, hbwd⟩
    have hzeq : z = emptyM M := (realize_emptyD z).mp (by
      convert hz0 using 1
      funext i
      fin_cases i; rfl)
    have h1eq : one = natToM M 1 := (realize_isOneD one).mp (by
      convert h1 using 1
      funext i
      fin_cases i; rfl)
    subst hzeq; subst h1eq
    refine extM fun S => ?_
    rw [hmem_dp]
    constructor
    · intro hS
      rcases hfwd S hS with ⟨St, hSt, p, hp, n, R, rfl, hn1, hsl⟩
      have hn1' : n = natToM M 1 := hn1
      subst hn1'
      have hSeq : S = sliceRelM X R := realize_sliceRelD.mp (by
        convert hsl using 1
        funext i
        fin_cases i <;> rfl)
      exact ⟨St, hSt, R, hp, hSeq⟩
    · rintro ⟨St, hSt, R, hp, rfl⟩
      rcases hbwd St hSt (opairM (natToM M 1) R) hp with ⟨n', R', hpeq, himp⟩
      rcases opairM_inj hpeq with ⟨rfl, rfl⟩
      rcases himp rfl with ⟨S', hS', hsl⟩
      have hSeq : S' = sliceRelM X R := realize_sliceRelD.mp (by
        convert hsl using 1
        funext i
        fin_cases i <;> rfl)
      exact hSeq ▸ hS'
  · rintro rfl
    refine ⟨emptyM M, mem_omegaM_zero, by
      convert (realize_emptyD (emptyM M)).mpr rfl using 1
      funext i
      fin_cases i; rfl,
      natToM M 1, natToM_mem_omegaM 1, by
        convert (realize_isOneD (natToM M 1)).mpr rfl using 1
        funext i
        fin_cases i; rfl, ?_, ?_⟩
    · intro S hS
      rcases (hmem_dp S).mp hS with ⟨St, hSt, R, hp, rfl⟩
      refine ⟨St, hSt, opairM (natToM M 1) R, hp, natToM M 1, R, rfl, rfl, ?_⟩
      convert realize_sliceRelD.mpr rfl using 1
      · funext i; fin_cases i <;> rfl
    · intro St hSt p hp
      rcases hran_pairs St hSt p hp with ⟨n, R, rfl⟩
      refine ⟨n, R, rfl, fun hn1 => ?_⟩
      have hn1' : n = natToM M 1 := hn1
      subst hn1'
      refine ⟨sliceRelM X R, (hmem_dp _).mpr ⟨St, hSt, R, hp, rfl⟩, ?_⟩
      convert realize_sliceRelD.mpr rfl using 1
      · funext i; fin_cases i <;> rfl

private noncomputable def omegaRecPrefix (F k : M) : M :=
  sepM F (Def1.comp_fn defFn1_fstM (Def1.mem_const (succOrdM k)))

private theorem mem_omegaRecPrefix (F k pr : M) :
    pr ∈ₘ omegaRecPrefix F k ↔ pr ∈ₘ F ∧ fstM pr ∈ₘ succOrdM k :=
  mem_sepM (Def1.comp_fn defFn1_fstM (Def1.mem_const (succOrdM k)))

private def omegaRecPrefixFormula {p : ℕ}
    (stepD : ZFCLanguage.BoundedFormula Empty (p + 2)) : ZFCLanguage.BoundedFormula Empty (p + 4) :=
  let iZ : Fin (p + 4) := ⟨p, by omega⟩
  let iA : Fin (p + 4) := ⟨p + 1, by omega⟩
  let iK : Fin (p + 4) := ⟨p + 2, by omega⟩
  let iS : Fin (p + 4) := ⟨p + 3, by omega⟩
  let prefD : ZFCLanguage.BoundedFormula Empty (p + 4) :=
    -- 1. Every `pr ∈ s` is a pair `(j, v)` with `j = k ∨ j ∈ k`
    ballF iS (bexPairF ⟨p + 4, by omega⟩ (eqF ⟨p + 5, by omega⟩ ⟨p + 2, by omega⟩ ⊔ memF ⟨p + 5,
      by omega⟩ ⟨p + 2, by omega⟩)) ⊓
    -- 2. Single-valued: `∀ pr1 ∈ s, ∀ pr2 ∈ s`, if `fst pr1 = fst pr2` then `snd pr1 = snd pr2`
    ballF iS (ballF ⟨p + 3, by omega⟩ (bexPairF ⟨p + 4, by omega⟩ (bexPairF ⟨p + 5, by omega⟩
      (eqF ⟨p + 6, by omega⟩ ⟨p + 8, by omega⟩ ⟹ eqF ⟨p + 7, by omega⟩ ⟨p + 9, by omega⟩)))) ⊓
    -- 3. `(∅ₘ, a₀) ∈ s`
    relabelVars ![iS, iZ, iA] memOpairD ⊓
    -- 4. `∀ j ∈ k, ∃ p1 ∈ s, ∃ p2 ∈ s`, `p1 = (j, v1) ∧ p2 = (j+1, v2) ∧ stepD(ps, v1, v2)`
    ballF iK (bexF ⟨p + 3, by omega⟩ (bexF ⟨p + 3, by omega⟩
      (bexPairF ⟨p + 5, by omega⟩ (bexPairF ⟨p + 6, by omega⟩
        (eqF ⟨p + 7, by omega⟩ ⟨p + 4, by omega⟩ ⊓
         relabelVars ![⟨p + 9, by omega⟩, ⟨p + 4, by omega⟩] succOrdD ⊓
         relabelVars (fun i : Fin (p + 2) =>
           if h : i.val < p then (⟨i.val, by omega⟩ : Fin (p + 11))
           else if i.val = p then ⟨p + 8, by omega⟩
           else ⟨p + 10, by omega⟩) stepD)))))
  prefD

private theorem omegaRec_vs_eval {p : ℕ} (ps : Fin p → M) (a₀ k s : M) :
    let qs : Fin (p + 2) → M := Fin.snoc (Fin.snoc ps (emptyM M)) a₀
    let iZ : Fin (p + 4) := ⟨p, by omega⟩
    let iA : Fin (p + 4) := ⟨p + 1, by omega⟩
    let iK : Fin (p + 4) := ⟨p + 2, by omega⟩
    let iS : Fin (p + 4) := ⟨p + 3, by omega⟩
    (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) iZ = emptyM M ∧
    (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) iA = a₀ ∧
    (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) iK = k ∧
    (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) iS = s := by
  intro qs iZ iA iK iS
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) ⟨p, by omega⟩ = emptyM M
    simp only [qs, Fin.snoc, Fin.val_castLT, show p < p + 3 by omega, show p < p + 2 by omega,
      show p < p + 1 by omega, lt_irrefl, ↓reduceDIte, cast_eq]
  · change (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) ⟨p + 1, by omega⟩ = a₀
    simp only [qs, Fin.snoc, Fin.val_castLT, show p + 1 < p + 3 by omega, show p + 1 < p
      + 2 by omega,
      lt_irrefl, ↓reduceDIte, cast_eq]
  · change (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) ⟨p + 2, by omega⟩ = k
    simp only [Fin.snoc, Fin.val_castLT, show p + 2 < p + 3 by omega, lt_irrefl, ↓reduceDIte,
      cast_eq]
  · change (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) ⟨p + 3, by omega⟩ = s
    simp only [Fin.snoc, lt_irrefl, ↓reduceDIte, cast_eq]

private theorem omegaRec_step_vec {p : ℕ} (ps : Fin p → M) (a₀ k s : M) :
    let qs : Fin (p + 2) → M := Fin.snoc (Fin.snoc ps (emptyM M)) a₀
    ∀ (j pr1 pr2 j1 v1 j2 v2 : M),
    (fun i : Fin (p + 2) =>
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc qs k) s) j) pr1) pr2) j1) v1) j2) v2 : Fin (p + 11) → M)
        (if h : i.val < p then ⟨i.val, by omega⟩
         else if i.val = p then ⟨p + 8, by omega⟩
         else ⟨p + 10, by omega⟩)) =
    Fin.snoc (Fin.snoc ps v1) v2 := by
  intro qs j pr1 pr2 j1 v1 j2 v2
  funext ⟨i, hi⟩
  by_cases h1 : i < p
  · simp only [h1, ↓reduceDIte, qs, Fin.snoc, Fin.val_castLT,
      show i < p + 10 by omega, show i < p + 9 by omega, show i < p + 8 by omega,
      show i < p + 7 by omega, show i < p + 6 by omega, show i < p + 5 by omega,
      show i < p + 4 by omega, show i < p + 3 by omega, show i < p + 2 by omega,
      show i < p + 1 by omega, cast_eq]; rfl
  · by_cases h2 : i = p
    · subst h2
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Fin.snoc, Fin.val_castLT,
        show i + 8 < i + 10 by omega, show i + 8 < i + 9 by omega,
        show i < i + 1 by omega, cast_eq]
    · have h3 : i = p + 1 := by omega
      subst h3
      simp only [show ¬ (p + 1 < p) by omega, ↓reduceDIte, show ¬ (p + 1 = p) by omega,
        ↓reduceIte,
        Fin.snoc, show ¬ (p + 10 < p + 10) by omega, show ¬ (p + 1 < p + 1) by omega, cast_eq]

private theorem omegaRecPrefix_of_realize {p : ℕ}
    {stepD : ZFCLanguage.BoundedFormula Empty (p + 2)} {ps : Fin p → M} {a₀ F k s : M}
    (hFfn : IsFuncM F (omegaM M) (ranM F)) (hF0 : (F ⬝ₘ emptyM M) = a₀)
    (hFstep : ∀ k y : M, k ∈ₘ omegaM M →
      (stepD.Realize Empty.elim (Fin.snoc (Fin.snoc ps (F ⬝ₘ k)) y) ↔ y = (F ⬝ₘ succOrdM k)))
    (hk : k ∈ₘ omegaM M) :
    (omegaRecPrefixFormula stepD).Realize Empty.elim
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps (emptyM M)) a₀) k) s) →
      s = omegaRecPrefix F k := by
  let qs : Fin (p + 2) → M := Fin.snoc (Fin.snoc ps (emptyM M)) a₀
  let iZ : Fin (p + 4) := ⟨p, by omega⟩
  let iA : Fin (p + 4) := ⟨p + 1, by omega⟩
  let iK : Fin (p + 4) := ⟨p + 2, by omega⟩
  let iS : Fin (p + 4) := ⟨p + 3, by omega⟩
  let pref := omegaRecPrefix F
  have hmem_pref := mem_omegaRecPrefix F
  have hvs_eval := omegaRec_vs_eval ps a₀ k s
  have hstep_vec := omegaRec_step_vec ps a₀ k s
  have hmem_op_eval : (memOpairD.Realize Empty.elim
      (Fin.snoc (Fin.snoc qs k) s ∘ ![iS, iZ, iA])) ↔ opairM (emptyM M) a₀ ∈ₘ s := by
    have hv : (Fin.snoc (Fin.snoc qs k) s ∘ ![iS, iZ, iA]) = ![s, emptyM M, a₀] := by
      funext i
      fin_cases i
      · exact hvs_eval.2.2.2
      · exact hvs_eval.1
      · exact hvs_eval.2.1
    rw [hv]; exact realize_memOpairD s (emptyM M) a₀
  simp only [omegaRecPrefixFormula, BoundedFormula.realize_inf, realize_ballF, realize_bexPairF,
    realize_bexF, BoundedFormula.realize_sup, BoundedFormula.realize_imp, realize_eqF, realize_memF,
    realize_relabelVars]
  have hs_eq := hvs_eval.2.2.2
  have hk_eq := hvs_eval.2.2.1
  rw [hmem_op_eval]
  rintro ⟨⟨⟨hdom, huniq⟩, h0m⟩, hst⟩
  -- Show by `omegaM_ind` that for every `j ∈ succOrdM k`, `opairM j (F ⬝ₘ j) ∈ₘ s`!
  have hhas : ∀ j : M, j ∈ₘ omegaM M → j ∈ₘ succOrdM k → opairM j (F ⬝ₘ j) ∈ₘ s := by
    have hQ : Def1 M (fun j => j ∈ₘ succOrdM k → opairM j (F ⬝ₘ j) ∈ₘ s) :=
      (Def1.mem_const (succOrdM k)).imp
        (Def1.comp_fn (DefFn1.comp2 Def2.eq (DefFn2.fix_left defFn2_appM F) defFn2_opairM)
          (Def1.mem_const s))
    refine fun j hj => omegaM_ind hQ ?_ (fun m hm ih => ?_) j hj
    · intro _; rw [hF0]; exact h0m
    · intro hsm
      have hmk : m ∈ₘ k := by
        have hord_k := isOrdinalM_mem omegaM_isOrdinal hk
        rcases mem_succOrdM.mp hsm with heq | hlt
        · rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
        · exact hord_k.1 (succOrdM m) hlt m (mem_succOrdM.mpr (Or.inl rfl))
      have hm_in : opairM m (F ⬝ₘ m) ∈ₘ s := ih (mem_succOrdM.mpr (Or.inr hmk))
      have hmk' : m ∈ₘ (Fin.snoc (Fin.snoc qs k) s : Fin (p + 4) → M) iK := by
        rwa [hk_eq]
      rcases hst m hmk' with ⟨pr1, hpr1, pr2, hpr2, j1, v1, hp1eq, j2, v2, hp2eq, ⟨hj1,
        hsucc⟩, hsd⟩
      have hj1eq : j1 = m := by
        simpa only [Fin.snoc, Fin.val_castLT, show p + 7 < p + 10 by omega, show p + 7 < p
          + 9 by omega,
          show p + 7 < p + 8 by omega, show ¬ (p + 7 < p + 7) by omega,
          show p + 4 < p + 10 by omega, show p + 4 < p + 9 by omega, show p + 4 < p
            + 8 by omega,
          show p + 4 < p + 7 by omega, show p + 4 < p + 6 by omega, show p + 4 < p
            + 5 by omega,
          show ¬ (p + 4 < p + 4) by omega, ↓reduceDIte, cast_eq] using hj1
      subst j1
      have hpr1s : pr1 ∈ₘ s := by
        have : (Fin.snoc (Fin.snoc (Fin.snoc qs k) s) m : Fin (p + 5) → M) ⟨p + 3, by omega⟩ =
          s := by
          simp only [Fin.snoc, Fin.val_castLT, show p + 3 < p + 4 by omega, show ¬ (p + 3 < p
            + 3) by omega, ↓reduceDIte, cast_eq]
        rw [this] at hpr1; exact hpr1
      have hpr2s : pr2 ∈ₘ s := by
        have : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc qs k) s) m) pr1 : Fin (p + 6) → M) ⟨p
          + 3, by omega⟩ = s := by
          simp only [Fin.snoc, Fin.val_castLT, show p + 3 < p + 5 by omega, show p + 3 < p
            + 4 by omega,
            show ¬ (p + 3 < p + 3) by omega, ↓reduceDIte, cast_eq]
        rw [this] at hpr2; exact hpr2
      have hp1_val : pr1 = opairM m v1 := by
        simpa only [Fin.snoc, Fin.val_castLT, show p + 5 < p + 6 by omega, show ¬ (p + 5 < p
          + 5) by omega, ↓reduceDIte, cast_eq] using hp1eq
      have hp2_val : pr2 = opairM j2 v2 := by
        simpa only [Fin.snoc, Fin.val_castLT, show p + 6 < p + 8 by omega, show p + 6 < p
          + 7 by omega,
          show ¬ (p + 6 < p + 6) by omega, ↓reduceDIte, cast_eq] using hp2eq
      have hv1 : v1 = (F ⬝ₘ m) := by
        have hu := huniq pr1 (by rw [hs_eq]; exact hpr1s) (opairM m (F ⬝ₘ m)) (by
          simp only [Fin.snoc, Fin.val_castLT, show p + 3 < p + 4 by omega, show ¬ (p + 3 < p
            + 3) by omega, ↓reduceDIte, cast_eq]; exact hm_in)
        rcases hu with ⟨a1, b1, ha1, a2, b2, ha2, himp⟩
        have ha1' : pr1 = opairM a1 b1 := by
          simpa only [Fin.snoc, Fin.val_castLT, show p + 4 < p + 5 by omega, show ¬ (p + 4 < p
            + 4) by omega, ↓reduceDIte, cast_eq] using ha1
        have ha2' : opairM m (F ⬝ₘ m) = opairM a2 b2 := by
          simpa only [Fin.snoc, Fin.val_castLT, show p + 5 < p + 7 by omega, show p + 5 < p
            + 6 by omega,
            show ¬ (p + 5 < p + 5) by omega, ↓reduceDIte, cast_eq] using ha2
        rcases opairM_inj (hp1_val.symm.trans ha1') with ⟨rfl, rfl⟩
        rcases opairM_inj ha2' with ⟨rfl, rfl⟩
        have heq := himp (by
          simp only [Fin.snoc, Fin.val_castLT, show p + 6 < p + 9 by omega, show p + 6 < p
            + 8 by omega,
            show p + 6 < p + 7 by omega, show ¬ (p + 6 < p + 6) by omega,
            show p + 8 < p + 9 by omega, show ¬ (p + 8 < p + 8) by omega, ↓reduceDIte,
              cast_eq])
        simpa only [Fin.snoc, Fin.val_castLT, show p + 7 < p + 9 by omega, show p + 7 < p
          + 8 by omega,
          show ¬ (p + 7 < p + 7) by omega, show ¬ (p + 9 < p + 9) by omega, ↓reduceDIte,
            cast_eq] using heq
      subst v1
      have hj2eq : j2 = succOrdM m := (realize_succOrdD j2 m).mp (by
        convert hsucc using 1; funext i; match i with
        | ⟨0, _⟩ =>
          change j2 = (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc qs k) s) m) pr1) pr2) m) (F ⬝ₘ m)) j2) v2 : Fin (p + 11) → M)
              ⟨p + 9, by omega⟩
          simp only [Fin.snoc, Fin.val_castLT, show p + 9 < p + 10 by omega, show ¬ (p + 9 < p
            + 9) by omega, ↓reduceDIte, cast_eq]
        | ⟨1, _⟩ =>
          change m = (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc qs k) s) m) pr1) pr2) m) (F ⬝ₘ m)) j2) v2 : Fin (p + 11) → M)
              ⟨p + 4, by omega⟩
          simp only [Fin.snoc, Fin.val_castLT,
            show p + 4 < p + 10 by omega, show p + 4 < p + 9 by omega, show p + 4 < p
              + 8 by omega,
            show p + 4 < p + 7 by omega, show p + 4 < p + 6 by omega, show p + 4 < p
              + 5 by omega,
            show ¬ (p + 4 < p + 4) by omega, ↓reduceDIte, cast_eq])
      subst j2
      have hv2 : v2 = (F ⬝ₘ succOrdM m) := (hFstep m v2 hm).mp (by
        convert hsd using 1
        exact (hstep_vec m pr1 pr2 m (F ⬝ₘ m) (succOrdM m) v2).symm)
      rw [← hv2, ← hp2_val]; exact hpr2s
  -- Now `s = pref k` by extensionality!
  refine extM fun pr => ?_
  rw [hmem_pref]
  constructor
  · intro hprs
    rcases hdom pr (by rw [hs_eq]; exact hprs) with ⟨j, v, hp, hjk⟩
    have hpeq : pr = opairM j v := by
      simpa only [Fin.snoc, lt_irrefl, ↓reduceDIte, cast_eq] using hp
    have hj_in : j ∈ₘ succOrdM k := by
      rw [mem_succOrdM]
      simpa only [Fin.snoc, Fin.val_castLT, show p + 5 < p + 6 by omega, show ¬ (p + 5 < p
        + 5) by omega,
        show p + 2 < p + 6 by omega, show p + 2 < p + 5 by omega, show p + 2 < p + 4 by omega,
        show p + 2 < p + 3 by omega, show ¬ (p + 2 < p + 2) by omega, ↓reduceDIte, cast_eq]
          using hjk
    have hj_om : j ∈ₘ omegaM M := by
      rcases mem_succOrdM.mp hj_in with rfl | hlt
      · exact hk
      · exact omegaM_isOrdinal.1 k hk j hlt
    have hjF : opairM j (F ⬝ₘ j) ∈ₘ s := hhas j hj_om hj_in
    have hv : v = (F ⬝ₘ j) := by
      have hu := huniq pr (by rw [hs_eq]; exact hprs) (opairM j (F ⬝ₘ j)) (by
        simp only [Fin.snoc, Fin.val_castLT, show p + 3 < p + 4 by omega, show ¬ (p + 3 < p
          + 3) by omega, ↓reduceDIte, cast_eq]; exact hjF)
      rcases hu with ⟨a1, b1, ha1, a2, b2, ha2, himp⟩
      have ha1' : pr = opairM a1 b1 := by
        simpa only [Fin.snoc, Fin.val_castLT, show p + 4 < p + 5 by omega, show ¬ (p + 4 < p
          + 4) by omega, ↓reduceDIte, cast_eq] using ha1
      have ha2' : opairM j (F ⬝ₘ j) = opairM a2 b2 := by
        simpa only [Fin.snoc, Fin.val_castLT, show p + 5 < p + 7 by omega, show p + 5 < p
          + 6 by omega,
          show ¬ (p + 5 < p + 5) by omega, ↓reduceDIte, cast_eq] using ha2
      rcases opairM_inj (hpeq.symm.trans ha1') with ⟨rfl, rfl⟩
      rcases opairM_inj ha2' with ⟨rfl, rfl⟩
      have heq := himp (by
        simp only [Fin.snoc, Fin.val_castLT, show p + 6 < p + 9 by omega, show p + 6 < p
          + 8 by omega,
          show p + 6 < p + 7 by omega, show ¬ (p + 6 < p + 6) by omega,
          show p + 8 < p + 9 by omega, show ¬ (p + 8 < p + 8) by omega, ↓reduceDIte, cast_eq])
      simpa only [Fin.snoc, Fin.val_castLT, show p + 7 < p + 9 by omega, show p + 7 < p
        + 8 by omega,
        show ¬ (p + 7 < p + 7) by omega, show ¬ (p + 9 < p + 9) by omega, ↓reduceDIte,
          cast_eq] using heq
    rw [hpeq, hv, fstM_opairM]
    exact ⟨opairM_appM_mem hFfn hj_om, hj_in⟩
  · rintro ⟨hprF, hfst⟩
    rcases mem_prodM.mp (hFfn.1 pr hprF) with ⟨j, hj, v, _, rfl⟩
    rw [fstM_opairM] at hfst
    have hv : v = (F ⬝ₘ j) := (appM_eq_of_mem hFfn hprF).symm
    rw [hv]; exact hhas j hj hfst

private theorem realize_omegaRecPrefix {p : ℕ}
    {stepD : ZFCLanguage.BoundedFormula Empty (p + 2)} {ps : Fin p → M} {a₀ F k s : M}
    (hFfn : IsFuncM F (omegaM M) (ranM F)) (hF0 : (F ⬝ₘ emptyM M) = a₀)
    (hFstep : ∀ k y : M, k ∈ₘ omegaM M →
      (stepD.Realize Empty.elim (Fin.snoc (Fin.snoc ps (F ⬝ₘ k)) y) ↔ y = (F ⬝ₘ succOrdM k)))
    (hk : k ∈ₘ omegaM M) :
    s = omegaRecPrefix F k → (omegaRecPrefixFormula stepD).Realize Empty.elim
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps (emptyM M)) a₀) k) s) := by
  let qs : Fin (p + 2) → M := Fin.snoc (Fin.snoc ps (emptyM M)) a₀
  let iZ : Fin (p + 4) := ⟨p, by omega⟩
  let iA : Fin (p + 4) := ⟨p + 1, by omega⟩
  let iK : Fin (p + 4) := ⟨p + 2, by omega⟩
  let iS : Fin (p + 4) := ⟨p + 3, by omega⟩
  let pref := omegaRecPrefix F
  have hmem_pref := mem_omegaRecPrefix F
  have hvs_eval := omegaRec_vs_eval ps a₀ k s
  have hstep_vec := omegaRec_step_vec ps a₀ k s
  have hmem_op_eval : (memOpairD.Realize Empty.elim
      (Fin.snoc (Fin.snoc qs k) s ∘ ![iS, iZ, iA])) ↔ opairM (emptyM M) a₀ ∈ₘ s := by
    have hv : (Fin.snoc (Fin.snoc qs k) s ∘ ![iS, iZ, iA]) = ![s, emptyM M, a₀] := by
      funext i
      fin_cases i
      · exact hvs_eval.2.2.2
      · exact hvs_eval.1
      · exact hvs_eval.2.1
    rw [hv]; exact realize_memOpairD s (emptyM M) a₀
  simp only [omegaRecPrefixFormula, BoundedFormula.realize_inf, realize_ballF, realize_bexPairF,
    realize_bexF, BoundedFormula.realize_sup, BoundedFormula.realize_imp, realize_eqF, realize_memF,
    realize_relabelVars]
  have hs_eq := hvs_eval.2.2.2
  have hk_eq := hvs_eval.2.2.1
  rw [hmem_op_eval]
  rintro rfl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro pr hpr
    rw [hs_eq, hmem_pref] at hpr
    rcases mem_prodM.mp (hFfn.1 pr hpr.1) with ⟨j, _, v, _, rfl⟩
    refine ⟨j, v, by simp only [Fin.snoc, lt_irrefl, ↓reduceDIte, cast_eq], ?_⟩
    rw [fstM_opairM, mem_succOrdM] at hpr
    simpa only [Fin.snoc, Fin.val_castLT, show p + 5 < p + 6 by omega, show ¬ (p + 5 < p
      + 5) by omega,
      show p + 2 < p + 6 by omega, show p + 2 < p + 5 by omega, show p + 2 < p + 4 by omega,
      show p + 2 < p + 3 by omega, show ¬ (p + 2 < p + 2) by omega, ↓reduceDIte, cast_eq]
        using hpr.2
  · intro pr1 hpr1 pr2 hpr2
    rw [hs_eq, hmem_pref] at hpr1
    have hpr2' : pr2 ∈ₘ pref k := by
      have : (Fin.snoc (Fin.snoc (Fin.snoc qs k) (pref k)) pr1 : Fin (p + 5) → M) ⟨p + 3,
        by omega⟩ = pref k := by
        simp only [Fin.snoc, Fin.val_castLT, show p + 3 < p + 4 by omega, show ¬ (p + 3 < p
          + 3) by omega, ↓reduceDIte, cast_eq]
      rw [this] at hpr2; exact hpr2
    rw [hmem_pref] at hpr2'
    rcases mem_prodM.mp (hFfn.1 pr1 hpr1.1) with ⟨j1, _, v1, _, rfl⟩
    rcases mem_prodM.mp (hFfn.1 pr2 hpr2'.1) with ⟨j2, _, v2, _, rfl⟩
    refine ⟨j1, v1, by simp only [Fin.snoc, Fin.val_castLT, show p + 4 < p + 5 by omega,
      show ¬ (p + 4 < p + 4) by omega, ↓reduceDIte, cast_eq],
      j2, v2, by simp only [Fin.snoc, Fin.val_castLT, show p + 5 < p + 7 by omega, show p
        + 5 < p + 6 by omega, show ¬ (p + 5 < p + 5) by omega, ↓reduceDIte, cast_eq],
      fun hj => ?_⟩
    have hjeq : j1 = j2 := by
      simpa only [Fin.snoc, Fin.val_castLT, show p + 6 < p + 9 by omega, show p + 6 < p
        + 8 by omega,
        show p + 6 < p + 7 by omega, show ¬ (p + 6 < p + 6) by omega,
        show p + 8 < p + 9 by omega, show ¬ (p + 8 < p + 8) by omega, ↓reduceDIte, cast_eq]
          using hj
    subst hjeq
    have hv : v1 = v2 := (appM_eq_of_mem hFfn hpr1.1).symm.trans (appM_eq_of_mem hFfn hpr2'.1)
    simpa only [Fin.snoc, Fin.val_castLT, show p + 7 < p + 9 by omega, show p + 7 < p
      + 8 by omega,
      show ¬ (p + 7 < p + 7) by omega, show ¬ (p + 9 < p + 9) by omega, ↓reduceDIte,
        cast_eq] using hv
  · rw [hmem_pref, fstM_opairM]
    refine ⟨by rw [← hF0]; exact opairM_appM_mem hFfn mem_omegaM_zero, ?_⟩
    have hord_k := isOrdinalM_mem omegaM_isOrdinal hk
    rcases ord_trichotomy isOrdinalM_empty hord_k with hlt | heq | hgt
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)
    · exact (notMem_emptyM k hgt).elim
  · intro j hj
    rw [hk_eq] at hj
    have hj_om : j ∈ₘ omegaM M := omegaM_isOrdinal.1 k hk j hj
    have hsj_om : succOrdM j ∈ₘ omegaM M := mem_omegaM_succ hj_om
    have hord_k := isOrdinalM_mem omegaM_isOrdinal hk
    have hsj_le : succOrdM j ∈ₘ succOrdM k := by
      have hord_j := isOrdinalM_mem omegaM_isOrdinal hj_om
      rcases ord_trichotomy (isOrdinalM_succ hord_j) hord_k with hlt | heq | hgt
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
      · rcases mem_succOrdM.mp hgt with hjk | hlt
        · rw [hjk] at hj; exact (mem_irreflM j hj).elim
        · exact (mem_irreflM j (hord_j.1 k hlt j hj)).elim
    have hp1m : opairM j (F ⬝ₘ j) ∈ₘ pref k :=
      (hmem_pref k _).mpr ⟨opairM_appM_mem hFfn hj_om, by
        rw [fstM_opairM]
        exact mem_succOrdM.mpr (Or.inr hj)⟩
    have hp2m : opairM (succOrdM j) (F ⬝ₘ succOrdM j) ∈ₘ pref k :=
      (hmem_pref k _).mpr ⟨opairM_appM_mem hFfn hsj_om, by rw [fstM_opairM]; exact hsj_le⟩
    refine ⟨opairM j (F ⬝ₘ j), ?_, opairM (succOrdM j) (F ⬝ₘ succOrdM j), ?_,
      j, F ⬝ₘ j, ?_, succOrdM j, F ⬝ₘ succOrdM j, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [Fin.snoc, Fin.val_castLT, show p + 3 < p + 4 by omega, show ¬ (p + 3 < p
      + 3) by omega, ↓reduceDIte, cast_eq]; exact hp1m
    · simp only [Fin.snoc, Fin.val_castLT, show p + 3 < p + 5 by omega, show p + 3 < p
      + 4 by omega,
        show ¬ (p + 3 < p + 3) by omega, ↓reduceDIte, cast_eq]; exact hp2m
    · simp only [Fin.snoc, Fin.val_castLT, show p + 5 < p + 6 by omega, show ¬ (p + 5 < p
      + 5) by omega, ↓reduceDIte, cast_eq]
    · simp only [Fin.snoc, Fin.val_castLT, show p + 6 < p + 8 by omega, show p + 6 < p
      + 7 by omega,
        show ¬ (p + 6 < p + 6) by omega, ↓reduceDIte, cast_eq]
    · simp only [Fin.snoc, Fin.val_castLT, show p + 7 < p + 10 by omega, show p + 7 < p
      + 9 by omega,
        show p + 7 < p + 8 by omega, show ¬ (p + 7 < p + 7) by omega,
        show p + 4 < p + 10 by omega, show p + 4 < p + 9 by omega, show p + 4 < p
          + 8 by omega,
        show p + 4 < p + 7 by omega, show p + 4 < p + 6 by omega, show p + 4 < p + 5 by omega,
        show ¬ (p + 4 < p + 4) by omega, ↓reduceDIte, cast_eq]
    · convert (realize_succOrdD (succOrdM j) j).mpr rfl using 1; funext i; match i with
      | ⟨0, _⟩ =>
        change (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc qs k) (pref k)) j) (opairM j (F ⬝ₘ j)))
          (opairM (succOrdM j) (F ⬝ₘ succOrdM j))) j) (F ⬝ₘ j)) (succOrdM j)) (F ⬝ₘ succOrdM
            j) : Fin (p + 11) → M)
          ⟨p + 9, by omega⟩ = succOrdM j
        simp only [Fin.snoc, Fin.val_castLT, show p + 9 < p + 10 by omega, show ¬ (p + 9 < p
          + 9) by omega, ↓reduceDIte, cast_eq]
      | ⟨1, _⟩ =>
        change (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc qs k) (pref k)) j) (opairM j (F ⬝ₘ j)))
          (opairM (succOrdM j) (F ⬝ₘ succOrdM j))) j) (F ⬝ₘ j)) (succOrdM j)) (F ⬝ₘ succOrdM
            j) : Fin (p + 11) → M)
          ⟨p + 4, by omega⟩ = j
        simp only [Fin.snoc, Fin.val_castLT,
          show p + 4 < p + 10 by omega, show p + 4 < p + 9 by omega, show p + 4 < p
            + 8 by omega,
          show p + 4 < p + 7 by omega, show p + 4 < p + 6 by omega, show p + 4 < p
            + 5 by omega,
          show ¬ (p + 4 < p + 4) by omega, ↓reduceDIte, cast_eq]
    · convert (hFstep j (F ⬝ₘ succOrdM j) hj_om).mpr rfl using 1
      exact hstep_vec j (opairM j (F ⬝ₘ j)) (opairM (succOrdM j) (F ⬝ₘ succOrdM j))
        j (F ⬝ₘ j) (succOrdM j) (F ⬝ₘ succOrdM j)

/-- General Δ₀ `ωₘ`-recursion closure in `InL`:
if `F : ωₘ → ranM F` starts at `F ⬝ₘ 0 = a₀ ∈ InL`, has a Δ₀ step relation `stepD`
uniquely determining `F ⬝ₘ (k+1)` from `F ⬝ₘ k` (with `InL` parameters `ps`), and satisfies
`∀ k ∈ ωₘ, InL (F ⬝ₘ k)`, then `InL F ∧ InL (ranM F)`! -/
lemma InL_omegaRec_delta0 {p : ℕ} {stepD : ZFCLanguage.BoundedFormula Empty (p + 2)}
    (hstep : IsDelta0 stepD) {ps : Fin p → M} (hps : ∀ i, InL (ps i))
    {a₀ F : M} (ha₀ : InL a₀) (hFfn : IsFuncM F (omegaM M) (ranM F))
    (hF0 : (F ⬝ₘ emptyM M) = a₀)
    (hFstep : ∀ k y : M, k ∈ₘ omegaM M →
      (stepD.Realize Empty.elim (Fin.snoc (Fin.snoc ps (F ⬝ₘ k)) y) ↔ y = (F ⬝ₘ succOrdM k)))
    (hFinL : ∀ k : M, k ∈ₘ omegaM M → InL (F ⬝ₘ k)) :
    InL F ∧ InL (ranM F) := by
  have hω : InL (omegaM M) := InL_of_ord omegaM_isOrdinal
  -- For each `k ∈ ωₘ`, let `pref k := sepM F (fun pr => fstM pr ∈ₘ succOrdM k)` (`F` restricted
  -- to `k + 1`).
  let pref := omegaRecPrefix F
  have hmem_pref := mem_omegaRecPrefix F
  have hpref_InL : ∀ k : M, k ∈ₘ omegaM M → InL (pref k) := by
    have hP : Def1 M (fun k => InL (pref k)) := by
      have hfst_mem : Def2 M (fun k pr => fstM pr ∈ₘ succOrdM k) := by
        have h4 : Definable M (fun xs : Fin 4 → M => fstM (xs 1) = xs 2 ∧ succOrdM (xs 0) = xs 3 ∧
          xs 2 ∈ₘ xs 3) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 4)) defFn1_fstM)).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_succOrdM)).and
           (Definable.mem 2 3))
        have h3 : Def3 M (fun k pr a => ∃ b, fstM pr = a ∧ succOrdM k = b ∧ a ∈ₘ b) :=
          (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun k pr =>
          ⟨fun ⟨a, b, ha, hb, hab⟩ => ha.symm ▸ hb.symm ▸ hab, fun h => ⟨fstM pr, succOrdM k, rfl,
            rfl, h⟩⟩
      have h2 : Def2 M (fun k s => s = pref k ∧ InL s) := by
        have h3 : Def3 M (fun k s pr => pr ∈ₘ s ↔ pr ∈ₘ F ∧ fstM pr ∈ₘ succOrdM k) :=
          (Def3.of_def2_12 Def2.mem.swap).iff
            ((Def3.of_def1_2 (Def1.mem_const F)).and (Def3.of_def2_02 hfst_mem))
        exact ((Def2.all_of_def3 h3).iff_of_equiv fun k s =>
          ⟨fun h => extM fun pr => (h pr).trans (hmem_pref k pr).symm,
           fun h pr => h ▸ (hmem_pref k pr)⟩).and (Def2.of_def1_right def1_InL)
      exact (Def1.ex_of_def2 h2).iff_of_equiv fun k =>
        ⟨fun ⟨s, hs, hL⟩ => hs ▸ hL, fun hL => ⟨pref k, rfl, hL⟩⟩
    refine fun k hk => omegaM_ind hP ?_ (fun n hn ih => ?_) k hk
    · have h0eq : pref (emptyM M) = singM (opairM (emptyM M) a₀) := extM fun pr => by
        rw [hmem_pref, mem_singM]
        constructor
        · rintro ⟨hprF, hfst⟩
          rcases mem_prodM.mp (hFfn.1 pr hprF) with ⟨j, _, v, _, rfl⟩
          rw [fstM_opairM] at hfst
          have hj : j = emptyM M := by
            rcases mem_succOrdM.mp hfst with rfl | hlt
            · rfl
            · exact (notMem_emptyM j hlt).elim
          subst hj
          have hv : v = a₀ := (appM_eq_of_mem hFfn hprF).symm.trans hF0
          rw [hv]
        · rintro rfl
          refine ⟨?_, by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inl rfl)⟩
          rw [← hF0]; exact opairM_appM_mem hFfn mem_omegaM_zero
      rw [h0eq]; exact InL_sing (InL_opair InL_empty ha₀)
    · have hseq : pref (succOrdM n) = insertM (opairM (succOrdM n) (F ⬝ₘ succOrdM n)) (pref n) :=
      extM fun pr => by
        rw [hmem_pref, mem_insertM, hmem_pref]
        constructor
        · rintro ⟨hprF, hfst⟩
          rcases mem_succOrdM.mp hfst with heq | hlt
          · left
            rcases mem_prodM.mp (hFfn.1 pr hprF) with ⟨j, _, v, _, rfl⟩
            rw [fstM_opairM] at heq; subst heq
            have hv : v = (F ⬝ₘ succOrdM n) := (appM_eq_of_mem hFfn hprF).symm
            rw [hv]
          · right; exact ⟨hprF, hlt⟩
        · rintro (rfl | ⟨hprF, hlt⟩)
          · exact ⟨opairM_appM_mem hFfn (mem_omegaM_succ hn),
              by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inl rfl)⟩
          · exact ⟨hprF, mem_succOrdM.mpr (Or.inr hlt)⟩
      rw [hseq]
      exact InL_insert (InL_opair (InL_trans hω (mem_omegaM_succ hn)) (hFinL _ (mem_omegaM_succ
        hn))) ih
  -- Build Δ₀ formula `prefD` with `p + 4` vars: `0..p-1 = ps`, `p = ∅ₘ`, `p+1 = a₀`, `p+2 = k`,
  -- `p+3 = s`
  -- asserting `s = pref k`!
  let prefD := omegaRecPrefixFormula stepD
  have hprefD_d0 : IsDelta0 prefD :=
    IsDelta0.and (IsDelta0.and (IsDelta0.and
      (IsDelta0.ball _ (isDelta0_bexPairF _ (IsDelta0.or (IsDelta0.eqF _ _) (IsDelta0.memF _ _))))
      (IsDelta0.ball _ (IsDelta0.ball _ (isDelta0_bexPairF _ (isDelta0_bexPairF _
        (IsDelta0.imp (IsDelta0.eqF _ _) (IsDelta0.eqF _ _)))))))
      (IsDelta0.relabel _ isDelta0_memOpairD))
      (IsDelta0.ball _ (IsDelta0.bex _ (IsDelta0.bex _ (isDelta0_bexPairF _ (isDelta0_bexPairF _
        (IsDelta0.and (IsDelta0.and (IsDelta0.eqF _ _) (IsDelta0.relabel _ isDelta0_succOrdD))
          (IsDelta0.relabel _ hstep)))))))
  let qs : Fin (p + 2) → M := Fin.snoc (Fin.snoc ps (emptyM M)) a₀
  have hqs_InL : ∀ i : Fin (p + 2), InL (qs i) := fun ⟨i, hi⟩ => by
    by_cases h1 : i < p
    · have : qs ⟨i, hi⟩ = ps ⟨i, h1⟩ := by
        simp only [qs, Fin.snoc, Fin.val_castLT, h1, show i < p + 1 by omega, ↓reduceDIte,
          cast_eq]; rfl
      rw [this]; exact hps ⟨i, h1⟩
    · by_cases h2 : i = p
      · subst h2
        have : qs ⟨i, hi⟩ = emptyM M := by
          simp only [qs, Fin.snoc, Fin.val_castLT, show i < i + 1 by omega, lt_irrefl,
            ↓reduceDIte, cast_eq]
        rw [this]; exact InL_empty
      · have h3 : i = p + 1 := by omega
        subst h3
        have : qs ⟨p + 1, hi⟩ = a₀ := by
          simp only [qs, Fin.snoc, lt_irrefl, ↓reduceDIte, cast_eq]
        rw [this]; exact ha₀
  -- Verify `prefD` uniquely characterizes `s = pref k` for every `k ∈ ωₘ`!
  have hprefD_iff : ∀ k s : M, k ∈ₘ omegaM M →
      (prefD.Realize Empty.elim (Fin.snoc (Fin.snoc qs k) s) ↔ s = pref k) :=
    fun _ _ hk => ⟨omegaRecPrefix_of_realize hFfn hF0 hFstep hk,
      realize_omegaRecPrefix hFfn hF0 hFstep hk⟩
  -- Apply `InL_rep_delta0` to collect `{pref k | k ∈ ωₘ} ∈ InL`, then `sUnionM` = `F`!
  rcases InL_rep_delta0 (n := p + 2) hprefD_d0 hω qs hqs_InL
    (fun k hk s1 s2 _ _ hs1 hs2 => ((hprefD_iff k s1 hk).mp hs1).trans ((hprefD_iff k s2 hk).mp
      hs2).symm)
    with ⟨B, hBL, hBspec⟩
  have hFeq : sUnionM B = F := extM fun pr => by
    rw [mem_sUnionM]
    constructor
    · rintro ⟨s, hsB, hprs⟩
      rcases ((hBspec s).mp hsB).2 with ⟨k, hk, hsd⟩
      rw [(hprefD_iff k s hk).mp hsd, hmem_pref] at hprs
      exact hprs.1
    · intro hprF
      rcases mem_prodM.mp (hFfn.1 pr hprF) with ⟨k, hk, v, _, rfl⟩
      refine ⟨pref k, (hBspec (pref k)).mpr ⟨hpref_InL k hk, k, hk, (hprefD_iff k (pref k) hk).mpr
        rfl⟩,
        (hmem_pref k _).mpr ⟨hprF, by rw [fstM_opairM]; exact mem_succOrdM.mpr (Or.inl rfl)⟩⟩
  have hFL : InL F := hFeq ▸ InL_sUnion hBL
  -- Also `ranM F ∈ InL` by `InL_rep_delta0` projecting `snd` of each `pr ∈ F`!
  let sndD : ZFCLanguage.BoundedFormula Empty 2 := bexPairF 0 (eqF 3 1)
  have hsndD : IsDelta0 sndD := isDelta0_bexPairF 0 (IsDelta0.eqF 3 1)
  have hsnd_iff : ∀ k v y : M, sndD.Realize Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 (opairM k v))
    y) ↔ y = v := by
    intro k v y
    simp only [sndD, realize_bexPairF, realize_eqF]
    constructor
    · rintro ⟨a, b, hop, heq⟩
      rcases opairM_inj hop with ⟨_, h2⟩
      exact heq.symm.trans h2.symm
    · rintro rfl; exact ⟨k, y, rfl, rfl⟩
  rcases InL_rep_delta0 (n := 0) hsndD hFL Fin.elim0 (fun i => i.elim0)
    (fun pr hpr y1 y2 _ _ hy1 hy2 => by
      rcases mem_prodM.mp (hFfn.1 pr hpr) with ⟨k, _, v, _, rfl⟩
      exact ((hsnd_iff k v y1).mp hy1).trans ((hsnd_iff k v y2).mp hy2).symm)
    with ⟨R, hRL, hRspec⟩
  have hReq : R = ranM F := extM fun y => by
    rw [hRspec, mem_ranM]
    constructor
    · rintro ⟨_, pr, hprF, hy⟩
      rcases mem_prodM.mp (hFfn.1 pr hprF) with ⟨k, _, v, _, rfl⟩
      have hyv : y = v := (hsnd_iff k v y).mp hy
      rw [hyv]; exact ⟨k, hprF⟩
    · rintro ⟨k, hkF⟩
      have hk : k ∈ₘ omegaM M := (opairM_mem_prodM.mp (hFfn.1 _ hkF)).1
      have hy : y = (F ⬝ₘ k) := (appM_eq_of_mem hFfn hkF).symm
      exact ⟨hy ▸ hFinL k hk, opairM k y, hkF, (hsnd_iff k y y).mpr rfl⟩
  exact ⟨hFL, hReq ▸ hRL⟩

private theorem InL_stage0M {X : M} (hX : InL X) :
    InL (stage0M X) := by
  have hω : InL (omegaM M) := InL_of_ord omegaM_isOrdinal
  have hX0 : InL (insertM (emptyM M) X) := InL_insert InL_empty hX
  rcases InL_funsOmegaM hX with ⟨hfsL, hRfsL⟩
  have h3L : InL (natToM M 3) := InL_of_ord (isOrdinalM_mem omegaM_isOrdinal (natToM_mem_omegaM
    3))
  have hAC_L : InL (atomCodeSpace X) :=
    InL_prod h3L (InL_prod hω (InL_prod hω (InL_prod hω hX0)))
  have h_ev_InL : ∀ c : M, c ∈ₘ atomCodeSpace X → InL (evalAtomCode X c) := by
    intro c hc
    rcases mem_prodM.mp hc with ⟨tag, _, c1, hc1, rfl⟩
    rcases mem_prodM.mp hc1 with ⟨n, hn, c2, hc2, rfl⟩
    rcases mem_prodM.mp hc2 with ⟨i, hi, c3, hc3, rfl⟩
    rcases mem_prodM.mp hc3 with ⟨j, hj, a, ha, rfl⟩
    have hnL : InL n := InL_trans hω hn
    have hiL : InL i := InL_trans hω hi
    have hjL : InL j := InL_trans hω hj
    have haL : InL a := InL_trans hX0 ha
    have hFnL : InL (funsM n X) := InL_funsM hX hn
    dsimp only [evalAtomCode]; simp only [fstM_opairM, sndM_opairM]
    split_ifs
    · have hR_L : InL (memRelM X n i j) := by
        let φ : ZFCLanguage.BoundedFormula Empty 5 :=
          bexF 1 (bexF 1 (relabelVars ![0, 4, 2, 5] appOrEmptyD ⊓
            (relabelVars ![0, 4, 3, 6] appOrEmptyD ⊓ memF 5 6)))
        have hφ : IsDelta0 φ :=
          IsDelta0.bex 1 (IsDelta0.bex 1 (IsDelta0.and (IsDelta0.relabel _ isDelta0_appOrEmptyD)
            (IsDelta0.and (IsDelta0.relabel _ isDelta0_appOrEmptyD) (IsDelta0.memF 5 6))))
        rcases InL_sep_delta0 (n := 4) hφ hFnL ![X, insertM (emptyM M) X, i, j]
          (by
            intro k
            fin_cases k
            · exact hX
            · exact hX0
            · exact hiL
            · exact hjL)
          with ⟨B, hBL, hBspec⟩
        have hBeq : B = memRelM X n i j := extM fun s => by
          rw [hBspec, mem_memRelM]
          constructor
          · rintro ⟨hsF, hsφ⟩
            have hsf := mem_funsM.mp hsF
            refine ⟨hsf, ?_⟩
            simp only [φ, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars,
              realize_memF] at hsφ
            rcases hsφ with ⟨u, _, v, _, hu, hv, huv⟩
            have hu' : (s ⬝ₘ i) = u := (realize_appOrEmptyD hsf).mp (by
              convert hu using 1
              funext k
              fin_cases k <;> rfl)
            have hv' : (s ⬝ₘ j) = v := (realize_appOrEmptyD hsf).mp (by
              convert hv using 1
              funext k
              fin_cases k <;> rfl)
            rw [hu', hv']; exact huv
          · rintro ⟨hsf, hlt⟩
            have hsF : s ∈ₘ funsM n X := mem_funsM.mpr hsf
            refine ⟨hsF, ?_⟩
            simp only [φ, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars,
              realize_memF]
            have hmem_X0 : ∀ idx : M, (s ⬝ₘ idx) ∈ₘ insertM (emptyM M) X := fun idx => by
              by_cases hidx : idx ∈ₘ n
              · exact mem_insertM.mpr (Or.inr (appM_mem hsf hidx))
              · have hnone : ¬ ∃ b : M, opairM idx b ∈ₘ s := fun ⟨b, hib⟩ =>
                  hidx (opairM_mem_prodM.mp (hsf.1 _ hib)).1
                have hv : (s ⬝ₘ idx) = emptyM M := by dsimp only [appM]; exact dite_eq_right fun
                  ⟨b, hib, _⟩ => (hnone ⟨b, hib⟩).elim
                rw [hv]; exact mem_insertM.mpr (Or.inl rfl)
            refine ⟨s ⬝ₘ i, hmem_X0 i, s ⬝ₘ j, hmem_X0 j, ?_, ?_, hlt⟩
            · convert (realize_appOrEmptyD (i := i) hsf).mpr rfl using 1
              funext k
              fin_cases k <;> rfl
            · convert (realize_appOrEmptyD (i := j) hsf).mpr rfl using 1
              funext k
              fin_cases k <;> rfl
        exact hBeq ▸ hBL
      exact InL_opair hnL hR_L
    · have hR_L : InL (eqRelM X n i j) := by
        let φ : ZFCLanguage.BoundedFormula Empty 5 :=
          bexF 1 (relabelVars ![0, 4, 2, 5] appOrEmptyD ⊓ relabelVars ![0, 4, 3, 5] appOrEmptyD)
        have hφ : IsDelta0 φ :=
          IsDelta0.bex 1 (IsDelta0.and (IsDelta0.relabel _ isDelta0_appOrEmptyD)
            (IsDelta0.relabel _ isDelta0_appOrEmptyD))
        rcases InL_sep_delta0 (n := 4) hφ hFnL ![X, insertM (emptyM M) X, i, j]
          (by
            intro k
            fin_cases k
            · exact hX
            · exact hX0
            · exact hiL
            · exact hjL)
          with ⟨B, hBL, hBspec⟩
        have hBeq : B = eqRelM X n i j := extM fun s => by
          rw [hBspec, mem_eqRelM]
          constructor
          · rintro ⟨hsF, hsφ⟩
            have hsf := mem_funsM.mp hsF
            refine ⟨hsf, ?_⟩
            simp only [φ, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars] at hsφ
            rcases hsφ with ⟨u, _, hu, hv⟩
            rw [(realize_appOrEmptyD hsf).mp (by
              convert hu using 1
              funext k
              fin_cases k <;> rfl),
                (realize_appOrEmptyD hsf).mp (by
                  convert hv using 1
                  funext k
                  fin_cases k <;> rfl)]
          · rintro ⟨hsf, heq⟩
            have hsF : s ∈ₘ funsM n X := mem_funsM.mpr hsf
            refine ⟨hsF, ?_⟩
            simp only [φ, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
            have hmem_X0 : (s ⬝ₘ i) ∈ₘ insertM (emptyM M) X := by
              by_cases hidx : i ∈ₘ n
              · exact mem_insertM.mpr (Or.inr (appM_mem hsf hidx))
              · have hnone : ¬ ∃ b : M, opairM i b ∈ₘ s := fun ⟨b, hib⟩ =>
                  hidx (opairM_mem_prodM.mp (hsf.1 _ hib)).1
                have hv : (s ⬝ₘ i) = emptyM M := by dsimp only [appM]; exact dite_eq_right fun
                  ⟨b, hib, _⟩ => (hnone ⟨b, hib⟩).elim
                rw [hv]; exact mem_insertM.mpr (Or.inl rfl)
            refine ⟨s ⬝ₘ i, hmem_X0, ?_, ?_⟩
            · convert (realize_appOrEmptyD (i := i) hsf).mpr rfl using 1
              funext k
              fin_cases k <;> rfl
            · convert (realize_appOrEmptyD hsf).mpr heq.symm using 1; funext k; fin_cases k <;> rfl
        exact hBeq ▸ hBL
      exact InL_opair hnL hR_L
    · have hR_L : InL (paramRelM X n i a) := by
        let φ : ZFCLanguage.BoundedFormula Empty 4 := relabelVars ![0, 3, 1, 2] appOrEmptyD
        have hφ : IsDelta0 φ := IsDelta0.relabel _ isDelta0_appOrEmptyD
        rcases InL_sep_delta0 (n := 3) hφ hFnL ![X, i, a]
          (by
            intro k
            fin_cases k
            · exact hX
            · exact hiL
            · exact haL)
          with ⟨B, hBL, hBspec⟩
        have hBeq : B = paramRelM X n i a := extM fun s => by
          rw [hBspec, mem_paramRelM]
          constructor
          · rintro ⟨hsF, hsφ⟩
            have hsf := mem_funsM.mp hsF
            exact ⟨hsf, (realize_appOrEmptyD hsf).mp (by
              simp only [φ, realize_relabelVars] at hsφ
              convert hsφ using 1; funext k; fin_cases k <;> rfl)⟩
          · rintro ⟨hsf, heq⟩
            refine ⟨mem_funsM.mpr hsf, ?_⟩
            simp only [φ, realize_relabelVars]
            convert (realize_appOrEmptyD hsf).mpr heq using 1; funext k; fin_cases k <;> rfl
        exact hBeq ▸ hBL
      exact InL_opair hnL hR_L
  rcases InL_rep_delta0 (n := 4) isDelta0_evalAtomD hAC_L
    ![X, insertM (emptyM M) X, funsOmegaM X, ranM (funsOmegaM X)]
    (by
      intro i
      fin_cases i
      · exact hX
      · exact hX0
      · exact hfsL
      · exact hRfsL)
    (fun c hc y1 y2 _ _ hy1 hy2 =>
      ((realize_evalAtomD hc).mp (by
        convert hy1 using 1
        funext i
        fin_cases i <;> rfl)).trans
      ((realize_evalAtomD hc).mp (by
        convert hy2 using 1
        funext i
        fin_cases i <;> rfl)).symm)
    with ⟨B, hBL, hBspec⟩
  have hBeq : B = stage0M X := extM fun y => by
    rw [hBspec, stage0M, mem_imageM]
    constructor
    · rintro ⟨_, c, hc, hy⟩
      exact ⟨c, hc, ((realize_evalAtomD hc).mp (by
        convert hy using 1
        funext i
        fin_cases i <;> rfl)).symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨h_ev_InL c hc, c, hc, by
        convert (realize_evalAtomD hc).mpr rfl using 1
        funext i
        fin_cases i <;> rfl⟩
  exact hBeq ▸ hBL

/-- `InL` is closed under `stageSeqM` and `ranM (stageSeqM X)`! -/
lemma InL_stageSeqM {X : M} (hX : InL X) :
    InL (stageSeqM X) ∧ InL (ranM (stageSeqM X)) := by
  have hω : InL (omegaM M) := InL_of_ord omegaM_isOrdinal
  rcases InL_funsOmegaM hX with ⟨hfsL, hRfsL⟩
  have hS0_L := InL_stage0M hX
  -- Prove `∀ k ∈ ωₘ, InL (stageSeqM X ⬝ₘ k)` by `omegaM_ind`!
  have hval_InL : ∀ k : M, k ∈ₘ omegaM M → InL (stageSeqM X ⬝ₘ k) := by
    have hP : Def1 M (fun k => InL (stageSeqM X ⬝ₘ k)) :=
      Def1.comp_fn (DefFn2.fix_left defFn2_appM (stageSeqM X)) def1_InL
    refine fun k hk => omegaM_ind hP ?_ (fun n hn ih => ?_) k hk
    · rw [stageSeqM_zero]; exact hS0_L
    · set Sn := stageSeqM X ⬝ₘ n
      have hSnL : InL Sn := ih
      have h4L : InL (natToM M 4) := InL_of_ord (isOrdinalM_mem omegaM_isOrdinal
        (natToM_mem_omegaM 4))
      have hDomS_L : InL (natToM M 4 ×ₘ (Sn ×ₘ Sn)) := InL_prod h4L (InL_prod hSnL hSnL)
      have h_ev_InL : ∀ c : M, c ∈ₘ (natToM M 4 ×ₘ (Sn ×ₘ Sn)) → InL (evalStepCode X c) := by
        intro c hc
        rcases mem_prodM.mp hc with ⟨tag, _, pq, hpq, rfl⟩
        rcases mem_prodM.mp hpq with ⟨p1, hp1, p2, hp2, rfl⟩
        have hp1L : InL p1 := InL_trans hSnL hp1
        have hp2L : InL p2 := InL_trans hSnL hp2
        rcases stageSeqM_elems X n hn p1 hp1 with ⟨m1, R1, hm1, _, rfl⟩
        rcases stageSeqM_elems X n hn p2 hp2 with ⟨m2, R2, _, _, rfl⟩
        have hm1L : InL m1 := InL_trans hω hm1
        have hR1L : InL R1 := InL_trans (InL_trans hp1L (mem_pairM.mpr (Or.inr rfl)))
          (mem_pairM.mpr (Or.inr rfl))
        have hR2L : InL R2 := InL_trans (InL_trans hp2L (mem_pairM.mpr (Or.inr rfl)))
          (mem_pairM.mpr (Or.inr rfl))
        dsimp only [evalStepCode]; simp only [fstM_opairM, sndM_opairM]
        split_ifs with h0 h1 h2 h12 hex
        · exact hp1L
        · have hsdL : InL (funsM m1 X \ₘ R1) := by
            rcases InL_sep_delta0 (n := 1) (φ := ∼ (memF 1 0)) (IsDelta0.not (IsDelta0.memF 1 0))
              (InL_funsM hX hm1) ![R1] (fun i => by match i with | ⟨0, _⟩ => exact hR1L) with ⟨B,
                hBL, hBspec⟩
            have hBeq : B = funsM m1 X \ₘ R1 := extM fun s => by
              rw [hBspec, mem_sdiffM]; simp only [BoundedFormula.realize_not, realize_memF]; rfl
            exact hBeq ▸ hBL
          exact InL_opair hm1L hsdL
        · have hintL : InL (R1 ∩ₘ R2) := by
            rcases InL_sep_delta0 (n := 1) (φ := memF 1 0) (IsDelta0.memF 1 0)
              hR1L ![R2] (fun i => by match i with | ⟨0, _⟩ => exact hR2L) with ⟨B, hBL, hBspec⟩
            have hBeq : B = R1 ∩ₘ R2 := extM fun s => by
              rw [hBspec, mem_interM]; simp only [realize_memF]; rfl
            exact hBeq ▸ hBL
          exact InL_opair hm1L hintL
        · exact hp1L
        · generalize_proofs hex'
          have hk' : Classical.choose hex' ∈ₘ omegaM M := (Classical.choose_spec hex').1
          have hk'L : InL (Classical.choose hex') := InL_trans hω hk'
          have hprL : InL (projRelM X (Classical.choose hex') R1) := by
            let k' := Classical.choose hex'
            let φ : ZFCLanguage.BoundedFormula Empty 4 :=
              bexF 0 (bexF 2 (bexF 5 (relabelVars ![6, 1, 4] opairD ⊓ relabelVars ![5, 6,
                3] insertD)))
            have hφ : IsDelta0 φ :=
              IsDelta0.bex 0 (IsDelta0.bex 2 (IsDelta0.bex 5
                (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD) (IsDelta0.relabel _
                  isDelta0_insertD))))
            rcases InL_sep_delta0 (n := 3) hφ (InL_funsM hX hk') ![X, k', R1]
              (by
                intro i
                fin_cases i
                · exact hX
                · exact hk'L
                · exact hR1L)
              with ⟨B, hBL, hBspec⟩
            have hBeq : B = projRelM X k' R1 := extM fun s => by
              rw [hBspec, mem_projRelM, mem_funsM]
              refine and_congr_right fun _ => ?_
              simp only [φ, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
              constructor
              · rintro ⟨x, hx, t, ht, p, _, hop, hins⟩
                have hpeq : p = opairM k' x := (realize_opairD p k' x).mp (by
                  convert hop using 1
                  funext i
                  fin_cases i <;> rfl)
                subst hpeq
                have hteq : t = insertM (opairM k' x) s := (realize_insertD t (opairM k' x) s).mp
                  (by
                    convert hins using 1
                    funext i
                    fin_cases i <;> rfl)
                exact ⟨x, hx, hteq ▸ ht⟩
              · rintro ⟨x, hx, ht⟩
                exact ⟨x, hx, insertM (opairM k' x) s, ht, opairM k' x, mem_insertM.mpr
                  (Or.inl rfl),
                  by
                    convert (realize_opairD (opairM k' x) k' x).mpr rfl using 1
                    funext i
                    fin_cases i <;> rfl,
                  by
                    convert (realize_insertD (insertM (opairM k' x) s) (opairM k' x) s).mpr rfl
                      using 1
                    funext i
                    fin_cases i <;> rfl⟩
            exact hBeq ▸ hBL
          exact InL_opair hk'L hprL
        · exact hp1L
      have hreal_ev : ∀ c y : M, c ∈ₘ (natToM M 4 ×ₘ (Sn ×ₘ Sn)) →
          (evalStepD.Realize Empty.elim ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X), c, y] ↔
            y = evalStepCode X c) := by
        intro c y hc
        rcases mem_prodM.mp hc with ⟨tag, _, pq, hpq, rfl⟩
        rcases mem_prodM.mp hpq with ⟨p1, hp1, p2, hp2, rfl⟩
        rcases stageSeqM_elems X n hn p1 hp1 with ⟨m1, R1, hm1, _, hp1eq⟩
        rcases stageSeqM_elems X n hn p2 hp2 with ⟨m2, R2, _, _, hp2eq⟩
        simp only [evalStepD, realize_bexPairF, realize_relabelVars]
        constructor
        · rintro ⟨t', pq', h1, p1', p2', h2, harg⟩
          rcases opairM_inj h1 with ⟨rfl, rfl⟩
          rcases opairM_inj h2 with ⟨rfl, rfl⟩
          exact (realize_evalStepArgsD ⟨m1, R1, hm1, hp1eq⟩ ⟨m2, R2, hp2eq⟩).mp (by
            convert harg using 1
            funext i
            fin_cases i <;> rfl)
        · intro hy
          refine ⟨tag, _, rfl, p1, p2, rfl, ?_⟩
          convert (realize_evalStepArgsD ⟨m1, R1, hm1, hp1eq⟩ ⟨m2, R2, hp2eq⟩).mpr hy using 1
          funext i; fin_cases i <;> rfl
      rcases InL_rep_delta0 (n := 4) isDelta0_evalStepD hDomS_L
        ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X)]
        (by
          intro i
          fin_cases i
          · exact hω
          · exact hX
          · exact hfsL
          · exact hRfsL)
        (fun c hc y1 y2 _ _ hy1 hy2 =>
          ((hreal_ev c y1 hc).mp (by
            convert hy1 using 1
            funext i
            fin_cases i <;> rfl)).trans
          ((hreal_ev c y2 hc).mp (by
            convert hy2 using 1
            funext i
            fin_cases i <;> rfl)).symm)
        with ⟨B, hBL, hBspec⟩
      have hBeq : B = stageStepM X Sn := extM fun y => by
        rw [hBspec, stageStepM, mem_imageM]
        constructor
        · rintro ⟨_, c, hc, hy⟩
          exact ⟨c, hc, ((hreal_ev c y hc).mp (by
            convert hy using 1
            funext i
            fin_cases i <;> rfl)).symm⟩
        · rintro ⟨c, hc, rfl⟩
          exact ⟨h_ev_InL c hc, c, hc, by
            convert (hreal_ev c _ hc).mpr rfl using 1
            funext i
            fin_cases i <;> rfl⟩
      rw [stageSeqM_succ X hn]; exact hBeq ▸ hBL
  -- Apply `InL_omegaRec_delta0` with `stageStepD`!
  exact InL_omegaRec_delta0 (p := 4) isDelta0_stageStepD
    (ps := ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X)])
    (by
      intro i
      fin_cases i
      · exact hω
      · exact hX
      · exact hfsL
      · exact hRfsL)
    hS0_L (stageSeqM_isFunc X) (stageSeqM_zero X)
    (fun k y hk => by
      have hv : Fin.snoc (Fin.snoc ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X)] (stageSeqM X
        ⬝ₘ k)) y =
          ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X), stageSeqM X ⬝ₘ k, y] := by
        funext i; fin_cases i <;> rfl
      rw [hv, stageSeqM_succ X hk]
      exact realize_stageStepD fun p hp => by
        rcases stageSeqM_elems X k hk p hp with ⟨m, R, hm, _, rfl⟩; exact ⟨m, R, hm, rfl⟩)
    hval_InL

/-- `InL` is closed under `defPowM`! -/
lemma InL_defPowM {X : M} (hX : InL X) : InL (defPowM X) := by
  rcases InL_stageSeqM hX with ⟨_, hRstL⟩
  have hRelL : InL (relDefM X) := InL_sUnion hRstL
  have h1L : InL (natToM M 1) := InL_of_ord (isOrdinalM_mem omegaM_isOrdinal (natToM_mem_omegaM 1))
  -- Separate `U := {(1, R) ∈ relDefM X}` via Δ₀ separation, then project `sliceRelM X R` via
  -- `InL_rep_delta0`!
  let isUnaryD : ZFCLanguage.BoundedFormula Empty 2 := bexPairF 1 (eqF 2 0)
  have hisUnaryD : IsDelta0 isUnaryD := isDelta0_bexPairF 1 (IsDelta0.eqF 2 0)
  rcases InL_sep_delta0 (n := 1) hisUnaryD hRelL ![natToM M 1]
    (fun i => by match i with | ⟨0, _⟩ => exact h1L) with ⟨U, hUL, hUspec⟩
  let slMapD : ZFCLanguage.BoundedFormula Empty 4 := bexPairF 2 (relabelVars ![0, 1, 5,
    3] sliceRelD)
  have hslMapD : IsDelta0 slMapD := isDelta0_bexPairF 2 (IsDelta0.relabel _ isDelta0_sliceRelD)
  have hsl_InL : ∀ R : M, InL R → InL (sliceRelM X R) := fun R hRL => by
    let φ : ZFCLanguage.BoundedFormula Empty 3 :=
      bexF 1 (bexF 3 (relabelVars ![4, 0, 2] opairD ⊓ relabelVars ![3, 4] singD))
    have hφ : IsDelta0 φ :=
      IsDelta0.bex 1 (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _ isDelta0_opairD)
        (IsDelta0.relabel _ isDelta0_singD)))
    rcases InL_sep_delta0 (n := 2) hφ hX ![emptyM M, R]
      (fun i => by match i with | ⟨0, _⟩ => exact InL_empty | ⟨1, _⟩ => exact hRL) with ⟨S, hSL,
        hSspec⟩
    have hSeq : S = sliceRelM X R := extM fun x => by
      rw [hSspec, mem_sliceRelM]
      refine and_congr_right fun _ => ?_
      simp only [φ, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
      constructor
      · rintro ⟨q, hq, p, _, hop, hsg⟩
        have hpeq : p = opairM (emptyM M) x := (realize_opairD p (emptyM M) x).mp (by
          convert hop using 1
          funext i
          fin_cases i <;> rfl)
        subst hpeq
        have hqeq : q = singM (opairM (emptyM M) x) := (realize_singD q _).mp (by
          convert hsg using 1
          funext i
          fin_cases i <;> rfl)
        exact hqeq ▸ hq
      · intro hq
        exact ⟨singM (opairM (emptyM M) x), hq, opairM (emptyM M) x, mem_singM.mpr rfl,
          by
            convert (realize_opairD _ _ _).mpr rfl using 1
            · funext i; fin_cases i <;> rfl,
          by
            convert (realize_singD _ _).mpr rfl using 1
            · funext i; fin_cases i <;> rfl⟩
    exact hSeq ▸ hSL
  rcases InL_rep_delta0 (n := 2) hslMapD hUL ![emptyM M, X]
    (fun i => by match i with | ⟨0, _⟩ => exact InL_empty | ⟨1, _⟩ => exact hX)
    (fun p hp y1 y2 _ _ hy1 hy2 => by
      rcases (hUspec p).mp hp with ⟨_, hpu⟩
      simp only [isUnaryD, realize_bexPairF, realize_eqF] at hpu
      rcases hpu with ⟨n, R, rfl, _⟩
      simp only [slMapD, realize_bexPairF, realize_relabelVars] at hy1 hy2
      rcases hy1 with ⟨n1, R1, hop1, hsl1⟩
      rcases hy2 with ⟨n2, R2, hop2, hsl2⟩
      rcases opairM_inj hop1 with ⟨rfl, rfl⟩
      rcases opairM_inj hop2 with ⟨rfl, rfl⟩
      exact (realize_sliceRelD.mp (by
        convert hsl1 using 1
        funext i
        fin_cases i <;> rfl)).trans
        (realize_sliceRelD.mp (by
          convert hsl2 using 1
          funext i
          fin_cases i <;> rfl)).symm)
    with ⟨D, hDL, hDspec⟩
  have hDeq : D = defPowM X := extM fun S => by
    rw [hDspec, mem_defPowM]
    constructor
    · rintro ⟨_, p, hpU, hmap⟩
      rcases (hUspec p).mp hpU with ⟨hpRel, hpu⟩
      simp only [isUnaryD, realize_bexPairF, realize_eqF] at hpu
      rcases hpu with ⟨n, R, rfl, hn1⟩
      have hn1' : n = natToM M 1 := hn1
      subst hn1'
      simp only [slMapD, realize_bexPairF, realize_relabelVars] at hmap
      rcases hmap with ⟨n', R', hop, hsl⟩
      rcases opairM_inj hop with ⟨rfl, rfl⟩
      exact ⟨R, hpRel, (realize_sliceRelD.mp (by
        convert hsl using 1
        funext i
        fin_cases i <;> rfl)).symm⟩
    · rintro ⟨R, hR, rfl⟩
      have hpL : InL (opairM (natToM M 1) R) := InL_trans hRelL hR
      have hRL : InL R := InL_trans (InL_trans hpL (mem_pairM.mpr (Or.inr rfl))) (mem_pairM.mpr
        (Or.inr rfl))
      refine ⟨hsl_InL R hRL, opairM (natToM M 1) R, (hUspec _).mpr ⟨hR, by
        simp only [isUnaryD, realize_bexPairF, realize_eqF]; exact ⟨natToM M 1, R, rfl, rfl⟩⟩, ?_⟩
      simp only [slMapD, realize_bexPairF, realize_relabelVars]
      refine ⟨natToM M 1, R, rfl, ?_⟩
      convert realize_sliceRelD.mpr rfl using 1
      · funext i; fin_cases i <;> rfl
  exact hDeq ▸ hDL

end StageSeqRealize

end Constructible
end Erdos1127
