/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Constructible.WellOrderWitness
import Mathlib.Tactic.FinCases

/-!
# Canonical Well-Order `<_L`, `LModel M ⊨ ZFC`, and the Condensation Lemma

1. Simultaneous transfinite recursion `levelWithOrderM α = (levelM α, levelOrderM α)` and the
global canonical
   well-order `LtL` on `InL` (`woL_M_isWellOrder`, `woL_M_agrees`, `woL_M_initial_seg`,
   `ltL_iff_woL_M`, `ltL_initial_seg`, `ltL_least`).
2. Δ₀ sequence-witness formula `wolSeqWitD` certifying `(levelM β, levelOrderM β)` for all `β ≤ α`,
   yielding `InL_woL_M`, `LModel_models_axChoice`, and `LModel_models_ZFC : LModel M ⊨ ZFC`.
3. Finite condensation axioms `levelExistsSentence`, `veqLSentence`, `successorExistsSentence`
and formula `ltLF` for `<_L`,
   with the **Condensation Lemma** (`condensation_L`): any transitive set `T : M` realizing
   `{levelExistsSentence, veqLSentence, successorExistsSentence}` equals `levelM γ` (where `γ = T
   ∩ Ord`) and realizes `ltLF`
   as the restriction of `LtL`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Constructible

open ZFCLanguage Model

/-! ### 1. Coherent Well-Order Hierarchy `levelWithOrderM` and `levelOrderM` -/

section WellOrderHierarchy

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-- Step functional for simultaneous transfinite recursion `(levelM α, levelOrderM α)`:
- `dom f = ∅ₘ` → `(∅ₘ, ∅ₘ)`,
- `dom f = succOrdM β` → `(defPowM (fst (f ⬝ₘ β)), extendWOM (fst (f ⬝ₘ β)) (snd (f ⬝ₘ β)))`,
- limit → `(sUnionM (image fst (ran f)), sUnionM (image snd (ran f)))`. -/
noncomputable def LWOStepG (f : M) : M :=
  open Classical in
  if domM f = emptyM M then opairM (emptyM M) (emptyM M)
  else if h : ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β then
    let p := f ⬝ₘ Classical.choose h
    opairM (defPowM (fstM p)) (extendWOM (fstM p) (sndM p))
  else
    opairM (sUnionM (imageM (ranM f) defFn1_fstM)) (sUnionM (imageM (ranM f) defFn1_sndM))

lemma defFn1_LWOStepG : DefFn1 M (LWOStepG (M := M)) := by
  have h0 : Def1 M (fun f => domM f = emptyM M) :=
    Def1.comp_fn defFn1_domM (Def1.eq_const (emptyM M))
  have hs_rel : Def2 M (fun f β => IsOrdinalM β ∧ domM f = succOrdM β) := by
    have h3 : Def3 M (fun f β d => domM f = d ∧ succOrdM β = d) :=
      (Def3.of_def2_02 defFn1_domM).and (Def3.of_def2_12 defFn1_succOrdM)
    exact (Def2.of_def1_right def1_isOrdinalM).and
      ((Def2.ex_of_def3 h3).iff_of_equiv fun f β =>
        ⟨fun ⟨d, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨succOrdM β, h, rfl⟩⟩)
  have hs_ex : Def1 M (fun f => ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β) :=
    Def1.ex_of_def2 hs_rel
  have hstep_p : DefFn1 M (fun p => opairM (defPowM (fstM p)) (extendWOM (fstM p) (sndM p))) :=
    DefFn1.comp2 (DefFn1.comp defFn1_fstM defFn1_defPowM)
      (DefFn1.comp2 defFn1_fstM defFn1_sndM defFn2_extendWOM) defFn2_opairM
  have hs_val : Def2 M (fun f y => ∃ β : M, (IsOrdinalM β ∧ domM f = succOrdM β) ∧
      opairM (defPowM (fstM (f ⬝ₘ β))) (extendWOM (fstM (f ⬝ₘ β)) (sndM (f ⬝ₘ β))) = y) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (xs 0 ⬝ₘ xs 2) = xs 3 ∧
        opairM (defPowM (fstM (xs 3))) (extendWOM (fstM (xs 3)) (sndM (xs 3))) = xs 1) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 4)) defFn2_appM)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 4)) hstep_p))
    have h3_st : Def3 M (fun f y β =>
        opairM (defPowM (fstM (f ⬝ₘ β))) (extendWOM (fstM (f ⬝ₘ β)) (sndM (f ⬝ₘ β))) = y) :=
      (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, hv, hd⟩ => hv ▸ hd, fun h => ⟨xs 0 ⬝ₘ xs 2, rfl, h⟩⟩
    exact Def2.ex_of_def3 ((Def3.of_def2_02 hs_rel).and h3_st)
  have hlim_fst : DefFn1 M (fun f => sUnionM (imageM (ranM f) defFn1_fstM)) := by
    have himg : DefFn1 M (fun A => imageM A defFn1_fstM) := by
      have h3 : Def3 M (fun A B y => y ∈ₘ B ↔ ∃ p, p ∈ₘ A ∧ fstM p = y) := by
        have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 ∧ fstM (xs 3) = xs 2) :=
          (Definable.mem 3 0).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) defFn1_fstM))
        exact (Def3.of_def2_12 Def2.mem.swap).iff
          ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      exact (Def2.all_of_def3 h3).iff_of_equiv fun A B =>
        ⟨fun h => extM fun y => (mem_imageM defFn1_fstM).trans (h y).symm,
         fun h y => h ▸ (mem_imageM defFn1_fstM)⟩
    exact DefFn1.comp (DefFn1.comp defFn1_ranM himg) defFn1_sUnionM
  have hlim_snd : DefFn1 M (fun f => sUnionM (imageM (ranM f) defFn1_sndM)) := by
    have himg : DefFn1 M (fun A => imageM A defFn1_sndM) := by
      have h3 : Def3 M (fun A B y => y ∈ₘ B ↔ ∃ p, p ∈ₘ A ∧ sndM p = y) := by
        have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 ∧ sndM (xs 3) = xs 2) :=
          (Definable.mem 3 0).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) defFn1_sndM))
        exact (Def3.of_def2_12 Def2.mem.swap).iff
          ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
      exact (Def2.all_of_def3 h3).iff_of_equiv fun A B =>
        ⟨fun h => extM fun y => (mem_imageM defFn1_sndM).trans (h y).symm,
         fun h y => h ▸ (mem_imageM defFn1_sndM)⟩
    exact DefFn1.comp (DefFn1.comp defFn1_ranM himg) defFn1_sUnionM
  have hlim : DefFn1 M (fun f =>
      opairM (sUnionM (imageM (ranM f) defFn1_fstM)) (sUnionM (imageM (ranM f) defFn1_sndM))) :=
    DefFn1.comp2 hlim_fst hlim_snd defFn2_opairM
  refine (((Def2.of_def1_left h0).and (Def2.of_def1_right (Def1.eq_const (opairM (emptyM M)
    (emptyM M))))).or
    (((Def2.of_def1_left h0.not).and hs_val).or
     ((Def2.of_def1_left h0.not).and ((Def2.of_def1_left hs_ex.not).and hlim)))).iff_of_equiv
       fun f y => ?_
  dsimp only [LWOStepG]
  by_cases hdom0 : domM f = emptyM M
  · simp only [eq_true hdom0, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false, eq_comm]
  · simp only [eq_false hdom0, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
    by_cases hsucc : ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β
    · simp only [hsucc, ↓reduceDIte, not_true_eq_false, false_and, or_false]
      have hch := Classical.choose_spec hsucc
      constructor
      · rintro ⟨β, ⟨hβ, hdomβ⟩, hy⟩
        have hβeq : Classical.choose hsucc = β :=
          succOrdM_inj hch.1 hβ (hch.2.symm.trans hdomβ)
        rwa [hβeq]
      · rintro rfl; exact ⟨Classical.choose hsucc, hch, rfl⟩
    · simp only [hsucc, ↓reduceDIte, not_false_eq_true, true_and]
      constructor
      · rintro (⟨β, hβ, _⟩ | hy)
        · exact (hsucc ⟨β, hβ⟩).elim
        · exact hy
      · intro hy; exact Or.inr hy

/-- Simultaneous constructible level & well-order `(levelM α, levelOrderM α)`. -/
noncomputable def levelWithOrderM (α : M) : M :=
  open Classical in
  if h : IsOrdinalM α then LWOStepG (Classical.choose (transfinite_rec defFn1_LWOStepG α h))
  else opairM (emptyM M) (emptyM M)

/-- Canonical constructible well-order `levelOrderM α` on `levelM α`. -/
noncomputable def levelOrderM (α : M) : M := sndM (levelWithOrderM α)

lemma LWO_M_spec {α : M} (hα : IsOrdinalM α) :
    ∃ f : M, IsApproxM (LWOStepG (M := M)) α f ∧ levelWithOrderM α = LWOStepG f := by
  dsimp only [levelWithOrderM]; simp only [hα, ↓reduceDIte]
  exact ⟨Classical.choose (transfinite_rec defFn1_LWOStepG α hα),
    Classical.choose_spec (transfinite_rec defFn1_LWOStepG α hα), rfl⟩

lemma LWO_M_eq_of_approx {α f : M} (hα : IsOrdinalM α) (hf : IsApproxM (LWOStepG (M := M)) α f) :
    levelWithOrderM α = LWOStepG f := by
  obtain ⟨f', hf', hEq⟩ := LWO_M_spec hα
  rw [hEq, isApproxM_unique hf' hf]

lemma LWO_M_app_of_approx {α β f : M} (hα : IsOrdinalM α) (hf : IsApproxM (LWOStepG (M := M)) α f)
    (hβα : β ∈ₘ α) : (f ⬝ₘ β) = levelWithOrderM β := by
  have hβ_ord : IsOrdinalM β := isOrdinalM_mem hα hβα
  have hfn_r := isFuncM_restrict hf.2.1 (hα.1 β hβα)
  have hfn_ran : IsFuncM (restrictM f β) β (ranM (restrictM f β)) :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (hfn_r.1 p hp) with ⟨a, ha, b, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩,
     fun a ha => by
      obtain ⟨b, _, hab, huniq⟩ := hfn_r.2 a ha
      exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩⟩
  have hrest : IsApproxM (LWOStepG (M := M)) β (restrictM f β) := by
    refine ⟨hβ_ord, hfn_ran, fun γ hγβ => ?_⟩
    have hγα : γ ∈ₘ α := hα.1 β hβα γ hγβ
    have hres_eq : restrictM (restrictM f β) γ = restrictM f γ := by
      apply extM; intro p
      simp only [mem_restrictM]
      constructor
      · rintro ⟨⟨hpf, _⟩, hpγ⟩; exact ⟨hpf, hpγ⟩
      · rintro ⟨hpf, hpγ⟩
        refine ⟨⟨hpf, ?_⟩, hpγ⟩
        rcases hpγ with ⟨a₁, ha₁, b₁, heq⟩
        exact ⟨a₁, hβ_ord.1 γ hγβ a₁ ha₁, b₁, heq⟩
    rw [appM_restrict hf.2.1 (hα.1 β hβα) hγβ, hres_eq, hf.2.2 γ hγα]
  rw [hf.2.2 β hβα, LWO_M_eq_of_approx hβ_ord hrest]

lemma defFn1_LWO_M : DefFn1 M (levelWithOrderM (M := M)) := by
  have hpos : Def2 M (fun α y => IsOrdinalM α ∧ ∃ f : M, IsApproxM (LWOStepG (M := M)) α f ∧
    LWOStepG f = y) :=
    (Def2.of_def1_left def1_isOrdinalM).and
      (Def2.ex_of_def3 ((Def3.of_def2_02 (isApproxM_def2 defFn1_LWOStepG)).and
        (Def3.of_def2_12 defFn1_LWOStepG.swap)))
  refine (hpos.or ((Def2.of_def1_left def1_isOrdinalM.not).and
    (Def2.of_def1_right (Def1.eq_const (opairM (emptyM M) (emptyM M)))))).iff_of_equiv fun α y => ?_
  dsimp only [levelWithOrderM]
  by_cases hα : IsOrdinalM α
  · simp only [eq_true hα, ↓reduceDIte, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hspec := Classical.choose_spec (transfinite_rec defFn1_LWOStepG α hα)
      rw [isApproxM_unique hspec hf]
    · rintro rfl
      exact ⟨Classical.choose (transfinite_rec defFn1_LWOStepG α hα),
        Classical.choose_spec (transfinite_rec defFn1_LWOStepG α hα), rfl⟩
  · simp only [eq_false hα, ↓reduceDIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]

lemma defFn1_woL_M : DefFn1 M (levelOrderM (M := M)) :=
  (DefFn1.comp defFn1_LWO_M defFn1_sndM).iff_of_equiv fun _ _ => Iff.rfl

lemma LWO_M_zero : levelWithOrderM (emptyM M) = opairM (emptyM M) (emptyM M) := by
  obtain ⟨f, hf, hEq⟩ := LWO_M_spec (isOrdinalM_empty (M := M))
  rw [hEq, LWOStepG, domM_eq_of_isFuncM hf.2.1]; simp only [↓reduceIte]

lemma LWO_M_succ {α : M} (hα : IsOrdinalM α) :
    levelWithOrderM (succOrdM α) =
      opairM (defPowM (fstM (levelWithOrderM α))) (extendWOM (fstM (levelWithOrderM α)) (sndM
        (levelWithOrderM α))) := by
  have hsα : IsOrdinalM (succOrdM α) := isOrdinalM_succ hα
  obtain ⟨f, hf, hEq⟩ := LWO_M_spec hsα
  have hdom : domM f = succOrdM α := domM_eq_of_isFuncM hf.2.1
  have hne : domM f ≠ emptyM M := by
    rw [hdom]; intro h; exact notMem_emptyM α (h ▸ mem_succOrdM.mpr (Or.inl rfl))
  have hex : ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β := ⟨α, hα, hdom⟩
  have hch : Classical.choose hex = α :=
    succOrdM_inj (Classical.choose_spec hex).1 hα ((Classical.choose_spec hex).2.symm.trans hdom)
  rw [hEq, LWOStepG]
  simp only [eq_false hne, ↓reduceIte, hex, ↓reduceDIte]
  rw [hch, LWO_M_app_of_approx hsα hf (mem_succOrdM.mpr (Or.inl rfl))]

lemma LWO_M_limit {μ : M} (hμ : IsLimitOrdM μ) :
    levelWithOrderM μ =
      opairM (sUnionM (imageM μ (DefFn1.comp defFn1_LWO_M defFn1_fstM)))
             (sUnionM (imageM μ defFn1_woL_M)) := by
  obtain ⟨f, hf, hEq⟩ := LWO_M_spec hμ.1
  have hdom : domM f = μ := domM_eq_of_isFuncM hf.2.1
  have hne : domM f ≠ emptyM M := fun h0 => by
    obtain ⟨a, ha⟩ := hμ.2.1
    exact notMem_emptyM a (h0 ▸ hdom ▸ ha)
  have hns : ¬ ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β := by
    rintro ⟨β, _, hdomβ⟩
    have hβμ : β ∈ₘ μ := by rw [← hdom, hdomβ]; exact mem_succOrdM.mpr (Or.inl rfl)
    obtain ⟨b, hbμ, hβb⟩ := hμ.2.2 β hβμ
    have hb_s : b ∈ₘ succOrdM β := by rw [← hdomβ, hdom]; exact hbμ
    rcases mem_succOrdM.mp hb_s with rfl | hbβ
    · exact mem_irreflM _ hβb
    · exact mem_asymmM hβb hbβ
  rw [hEq, LWOStepG]
  simp only [eq_false hne, ↓reduceIte, hns, ↓reduceDIte]
  have hran : ranM f = imageM μ defFn1_LWO_M := extM fun y => by
    rw [mem_ranM, mem_imageM]
    constructor
    · rintro ⟨β, hβf⟩
      have hβμ : β ∈ₘ μ := (opairM_mem_prodM.mp (hf.2.1.1 _ hβf)).1
      exact ⟨β, hβμ, (LWO_M_app_of_approx hμ.1 hf hβμ).symm.trans (appM_eq_of_mem hf.2.1 hβf)⟩
    · rintro ⟨β, hβμ, rfl⟩
      exact ⟨β, LWO_M_app_of_approx hμ.1 hf hβμ ▸ opairM_appM_mem hf.2.1 hβμ⟩
  congr 1
  · congr 1; refine extM fun x => ?_
    rw [mem_imageM, mem_imageM, hran]
    constructor
    · rintro ⟨p, hp, rfl⟩; rcases (mem_imageM defFn1_LWO_M).mp hp with ⟨β, hβμ, rfl⟩; exact ⟨β,
      hβμ, rfl⟩
    · rintro ⟨β, hβμ, rfl⟩
      exact ⟨levelWithOrderM β, (mem_imageM defFn1_LWO_M).mpr ⟨β, hβμ, rfl⟩, rfl⟩
  · congr 1; refine extM fun x => ?_
    rw [mem_imageM, mem_imageM, hran]
    constructor
    · rintro ⟨p, hp, rfl⟩; rcases (mem_imageM defFn1_LWO_M).mp hp with ⟨β, hβμ, rfl⟩; exact ⟨β,
      hβμ, rfl⟩
    · rintro ⟨β, hβμ, rfl⟩
      exact ⟨levelWithOrderM β, (mem_imageM defFn1_LWO_M).mpr ⟨β, hβμ, rfl⟩, rfl⟩

lemma LWO_M_fst {α : M} (hα : IsOrdinalM α) : fstM (levelWithOrderM α) = levelM α := by
  have hP : Def1 M (fun β => fstM (levelWithOrderM β) = levelM β) :=
    DefFn1.eq_fn (DefFn1.comp defFn1_LWO_M defFn1_fstM) defFn1_L_M
  refine ord_ind hP (fun β hβ ih => ?_) α hα
  rcases ord_cases hβ with rfl | ⟨γ, hγ, rfl⟩ | hlim
  · rw [LWO_M_zero, fstM_opairM, L_M_zero]
  · rw [LWO_M_succ hγ, fstM_opairM, L_M_succ hγ, ih γ (mem_succOrdM.mpr (Or.inl rfl))]
  · rw [LWO_M_limit hlim, fstM_opairM, L_M_limit hlim]
    refine extM fun x => by
      simp only [mem_sUnionM, mem_imageM]
      constructor
      · rintro ⟨S, ⟨γ, hγβ, rfl⟩, hx⟩; exact ⟨levelM γ, ⟨γ, hγβ, rfl⟩, ih γ hγβ ▸ hx⟩
      · rintro ⟨S, ⟨γ, hγβ, rfl⟩, hx⟩
        exact ⟨fstM (levelWithOrderM γ), ⟨γ, hγβ, rfl⟩, (ih γ hγβ).symm ▸ hx⟩

lemma LWO_M_eq_opair {α : M} (hα : IsOrdinalM α) : levelWithOrderM α =
  opairM (levelM α) (levelOrderM α) := by
  rcases ord_cases hα with rfl | ⟨γ, hγ, rfl⟩ | hlim
  · rw [LWO_M_zero, levelOrderM, LWO_M_zero, sndM_opairM, L_M_zero]
  · rw [LWO_M_succ hγ, levelOrderM, LWO_M_succ hγ, sndM_opairM, L_M_succ hγ, LWO_M_fst hγ]
  · rw [LWO_M_limit hlim, levelOrderM, LWO_M_limit hlim, sndM_opairM, L_M_limit hlim]
    congr 1; refine extM fun x => by
      simp only [mem_sUnionM, mem_imageM]
      constructor
      · rintro ⟨S, ⟨γ, hγ, rfl⟩, hx⟩
        exact ⟨levelM γ, ⟨γ, hγ, rfl⟩, LWO_M_fst (isOrdinalM_mem hlim.1
        hγ) ▸ hx⟩
      · rintro ⟨S, ⟨γ, hγ, rfl⟩, hx⟩; exact ⟨fstM (levelWithOrderM γ), ⟨γ, hγ, rfl⟩, (LWO_M_fst
        (isOrdinalM_mem hlim.1 hγ)).symm ▸ hx⟩

lemma woL_M_zero : levelOrderM (emptyM M) = emptyM M := by
  rw [levelOrderM, LWO_M_zero, sndM_opairM]

lemma woL_M_succ {α : M} (hα : IsOrdinalM α) :
    levelOrderM (succOrdM α) = extendWOM (levelM α) (levelOrderM α) := by
  rw [levelOrderM, LWO_M_succ hα, sndM_opairM, LWO_M_fst hα]; rfl

lemma woL_M_limit {μ : M} (hμ : IsLimitOrdM μ) :
    levelOrderM μ = sUnionM (imageM μ defFn1_woL_M) := by
  rw [levelOrderM, LWO_M_limit hμ, sndM_opairM]

lemma mem_woL_M_limit {μ p : M} (hμ : IsLimitOrdM μ) :
    p ∈ₘ levelOrderM μ ↔ ∃ β : M, β ∈ₘ μ ∧ p ∈ₘ levelOrderM β := by
  rw [woL_M_limit hμ, mem_sUnionM]
  constructor
  · rintro ⟨W, hW, hp⟩; rcases (mem_imageM defFn1_woL_M).mp hW with ⟨β, hβ, rfl⟩; exact ⟨β, hβ, hp⟩
  · rintro ⟨β, hβ, hp⟩; exact ⟨levelOrderM β, (mem_imageM defFn1_woL_M).mpr ⟨β, hβ, rfl⟩, hp⟩

private lemma def2_stageMem : Def2 M (fun γ x => x ∈ₘ levelM γ) :=
  def2_mem_L_M.swap

private lemma def3_mem_woL_M : Def3 M (fun γ x y => opairM x y ∈ₘ levelOrderM γ) := by
  have h4 : Definable M (fun xs : Fin 4 → M => levelOrderM (xs 0) = xs 3 ∧ opairM (xs 1)
    (xs 2) ∈ₘ xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_woL_M)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 1, 2] : Fin 3 → Fin 4)) def3_mem_opairM))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨W, hW, hm⟩ => hW ▸ hm, fun hm => ⟨levelOrderM (xs 0), rfl, hm⟩⟩

private lemma def1_woL_M_props : Def1 M (fun α =>
    IsWellOrderM (levelM α) (levelOrderM α) ∧
    (∀ β : M, β ∈ₘ α → levelOrderM β ⊆ₘ levelOrderM α) ∧
    (∀ β : M, β ∈ₘ α → ∀ x y : M, x ∈ₘ levelM β → y ∈ₘ levelM β →
      (opairM x y ∈ₘ levelOrderM α ↔ opairM x y ∈ₘ levelOrderM β)) ∧
    (∀ β : M, β ∈ₘ α → ∀ x y : M, x ∈ₘ levelM β → y ∈ₘ levelM α → ¬ (y ∈ₘ levelM β) →
      opairM x y ∈ₘ levelOrderM α)) := by
  have hWO_def : Def1 M (fun γ => IsWellOrderM (levelM γ) (levelOrderM γ)) := by
    have hsub : Def1 M (fun γ => levelOrderM γ ⊆ₘ (levelM γ ×ₘ levelM γ)) := by
      have h3 : Def3 M (fun γ P W => (levelM γ ×ₘ levelM γ) = P ∧ levelOrderM γ = W ∧ W ⊆ₘ P) :=
        (Def3.of_def2_01 (DefFn1.comp2 defFn1_L_M defFn1_L_M defFn2_prodM)).and
        ((Def3.of_def2_02 defFn1_woL_M).and (Def3.of_def2_12 def2_subM.swap))
      exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun γ =>
        ⟨fun ⟨P, W, hP, hW, hs⟩ => hP ▸ hW ▸ hs, fun hs => ⟨levelM γ ×ₘ levelM γ, levelOrderM γ,
          rfl, rfl, hs⟩⟩
    have hirr : Def1 M (fun γ => ∀ x, x ∈ₘ levelM γ → ¬ (opairM x x ∈ₘ levelOrderM γ)) :=
      Def1.all_of_def2 (def2_stageMem.imp (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 1, 1] : Fin 3 → Fin 2)) def3_mem_woL_M)).not)
    have htr : Def1 M (fun γ => ∀ x y z, x ∈ₘ levelM γ → y ∈ₘ levelM γ → z ∈ₘ levelM γ →
        opairM x y ∈ₘ levelOrderM γ → opairM y z ∈ₘ levelOrderM γ →
          opairM x z ∈ₘ levelOrderM γ) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (xs 1 ∈ₘ levelM (xs 0) ∧ xs 2 ∈ₘ levelM (xs 0) ∧ xs 3 ∈ₘ levelM (xs 0) ∧
           opairM (xs 1) (xs 2) ∈ₘ levelOrderM (xs 0) ∧
             opairM (xs 2) (xs 3) ∈ₘ levelOrderM (xs 0)) →
          opairM (xs 1) (xs 3) ∈ₘ levelOrderM (xs 0)) :=
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 1] : Fin 2 →
          Fin 4)) def2_stageMem)).and
         ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 2] : Fin 2 →
           Fin 4)) def2_stageMem)).and
         ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 3] : Fin 2 →
           Fin 4)) def2_stageMem)).and
         ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 1, 2] : Fin 3
           → Fin 4)) def3_mem_woL_M)).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 2, 3] : Fin 3
            → Fin 4)) def3_mem_woL_M)))))).imp
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 1, 3] : Fin 3 →
          Fin 4)) def3_mem_woL_M))
      have h3 : Def3 M (fun γ x y => ∀ z, x ∈ₘ levelM γ → y ∈ₘ levelM γ → z ∈ₘ levelM γ →
          opairM x y ∈ₘ levelOrderM γ → opairM y z ∈ₘ levelOrderM γ →
            opairM x z ∈ₘ levelOrderM γ) :=
        (Definable.all h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h z h1 h2 h3 h4 h5 => h z ⟨h1, h2, h3, h4, h5⟩, fun h z ⟨h1, h2, h3, h4,
            h5⟩ => h z h1 h2 h3 h4 h5⟩
      exact Def1.all_of_def2 (Def2.all_of_def3 h3)
    have htri : Def1 M (fun γ => ∀ x y, x ∈ₘ levelM γ → y ∈ₘ levelM γ →
        opairM x y ∈ₘ levelOrderM γ ∨ x = y ∨ opairM y x ∈ₘ levelOrderM γ) := by
      have h3 : Def3 M (fun γ x y => (x ∈ₘ levelM γ ∧ y ∈ₘ levelM γ) →
          opairM x y ∈ₘ levelOrderM γ ∨ x = y ∨ opairM y x ∈ₘ levelOrderM γ) :=
        ((Def3.of_def2_01 def2_stageMem).and (Def3.of_def2_02 def2_stageMem)).imp
          (def3_mem_woL_M.or ((Definable.eq 1 2).or
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 2, 1] :
              Fin 3 → Fin 3)) def3_mem_woL_M))))
      exact Def1.all_of_def2 ((Def2.all_of_def3 h3).iff_of_equiv fun γ x =>
        ⟨fun h y h1 h2 => h y ⟨h1, h2⟩, fun h y ⟨h1, h2⟩ => h y h1 h2⟩)
    have hwf : Def1 M (fun γ => ∀ S, S ⊆ₘ levelM γ → (∃ x, x ∈ₘ S) →
        ∃ m, m ∈ₘ S ∧ ∀ y, y ∈ₘ S → y = m ∨ opairM m y ∈ₘ levelOrderM γ) := by
      have hsub_L : Def2 M (fun γ S => S ⊆ₘ levelM γ) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_L_M).and (Def3.of_def2_12
          def2_subM))).iff_of_equiv fun γ S =>
          ⟨fun ⟨L, hL, hs⟩ => hL.symm ▸ hs, fun hs => ⟨levelM γ, rfl, hs⟩⟩
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 1 → (xs 3 = xs 2 ∨ opairM (xs 2)
        (xs 3) ∈ₘ levelOrderM (xs 0))) :=
        (Definable.mem 3 1).imp ((Definable.eq 3 2).or
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 2, 3] : Fin 3
            → Fin 4)) def3_mem_woL_M)))
      have h3_min : Def3 M (fun γ S m => m ∈ₘ S ∧ ∀ y, y ∈ₘ S → y =
        m ∨ opairM m y ∈ₘ levelOrderM γ) :=
        (Def3.of_def2_12 Def2.mem.swap).and ((Definable.all h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          rfl)
      have hne : Def2 M (fun _ S => ∃ x, x ∈ₘ S) := Def2.of_def1_right (Def1.ex_of_def2
        Def2.mem.swap)
      exact Def1.all_of_def2 (((hsub_L.and hne).imp (Def2.ex_of_def3 h3_min)).iff_of_equiv
        fun γ S =>
        ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ => h h1 h2⟩)
    exact hsub.and (hirr.and (htr.and (htri.and hwf)))
  have hmono_def : Def1 M (fun γ => ∀ β, β ∈ₘ γ → levelOrderM β ⊆ₘ levelOrderM γ) := by
    have h4 : Definable M (fun xs : Fin 4 → M => levelOrderM (xs 1) = xs 2 ∧
      levelOrderM (xs 0) = xs 3 ∧
      xs 2 ⊆ₘ xs 3) :=
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![1, 2] : Fin 2 →
        Fin 4)) defFn1_woL_M)).and
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 3] : Fin 2 →
        Fin 4)) defFn1_woL_M)).and
       (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![2, 3] : Fin 2 →
         Fin 4)) def2_subM)))
    have h3 : Def3 M (fun γ β W1 => ∃ W2, levelOrderM β = W1 ∧ levelOrderM γ = W2 ∧ W1 ⊆ₘ W2) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h2 : Def2 M (fun γ β => levelOrderM β ⊆ₘ levelOrderM γ) :=
      (Def2.ex_of_def3 h3).iff_of_equiv fun γ β =>
        ⟨fun ⟨W1, W2, h1, h2, hs⟩ => h1.symm ▸ h2.symm ▸ hs, fun hs => ⟨levelOrderM β,
          levelOrderM γ, rfl,
          rfl, hs⟩⟩
    exact Def1.all_of_def2 (Def2.mem.swap.imp h2)
  have hag_def : Def1 M (fun γ => ∀ β, β ∈ₘ γ → ∀ x y, x ∈ₘ levelM β → y ∈ₘ levelM β →
      (opairM x y ∈ₘ levelOrderM γ ↔ opairM x y ∈ₘ levelOrderM β)) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (xs 1 ∈ₘ xs 0 ∧ xs 2 ∈ₘ levelM (xs 1) ∧ xs 3 ∈ₘ levelM (xs 1)) →
        (opairM (xs 2) (xs 3) ∈ₘ levelOrderM (xs 0) ↔
          opairM (xs 2) (xs 3) ∈ₘ levelOrderM (xs 1))) :=
      ((Definable.mem 1 0).and
       ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![1, 2] : Fin 2 →
         Fin 4)) def2_stageMem)).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![1, 3] : Fin 2 →
          Fin 4)) def2_stageMem)))).imp
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 2, 3] : Fin 3 →
        Fin 4)) def3_mem_woL_M)).iff
       (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![1, 2, 3] : Fin 3 →
         Fin 4)) def3_mem_woL_M)))
    have h3 : Def3 M (fun γ β x => ∀ y, β ∈ₘ γ → x ∈ₘ levelM β → y ∈ₘ levelM β →
        (opairM x y ∈ₘ levelOrderM γ ↔ opairM x y ∈ₘ levelOrderM β)) :=
      (Definable.all h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h y h1 h2 h3 => h y ⟨h1, h2, h3⟩, fun h y ⟨h1, h2, h3⟩ => h y h1 h2 h3⟩
    exact Def1.all_of_def2 ((Def2.all_of_def3 h3).iff_of_equiv fun γ β =>
      ⟨fun h h1 x y h2 h3 => h x y h1 h2 h3, fun h x y h1 h2 h3 => h h1 x y h2 h3⟩)
  have his_def : Def1 M (fun γ => ∀ β, β ∈ₘ γ → ∀ x y, x ∈ₘ levelM β → y ∈ₘ levelM γ →
    ¬ (y ∈ₘ levelM β) →
      opairM x y ∈ₘ levelOrderM γ) := by
    have h4 : Definable M (fun xs : Fin 4 → M =>
        (xs 1 ∈ₘ xs 0 ∧ xs 2 ∈ₘ levelM (xs 1) ∧ xs 3 ∈ₘ levelM (xs 0) ∧ ¬ (xs 3 ∈ₘ levelM (xs 1))) →
        opairM (xs 2) (xs 3) ∈ₘ levelOrderM (xs 0)) :=
      ((Definable.mem 1 0).and
       ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![1, 2] : Fin 2 →
         Fin 4)) def2_stageMem)).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 3] : Fin 2 →
          Fin 4)) def2_stageMem)).and
         (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![1, 3] : Fin 2 →
           Fin 4)) def2_stageMem)).not))).imp
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![0, 2, 3] : Fin 3 →
        Fin 4)) def3_mem_woL_M))
    have h3 : Def3 M (fun γ β x => ∀ y, β ∈ₘ γ → x ∈ₘ levelM β → y ∈ₘ levelM γ → ¬ (y ∈ₘ levelM β) →
        opairM x y ∈ₘ levelOrderM γ) :=
      (Definable.all h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun h y h1 h2 h3 h4 => h y ⟨h1, h2, h3, h4⟩, fun h y ⟨h1, h2, h3, h4⟩ => h y h1 h2
          h3 h4⟩
    exact Def1.all_of_def2 ((Def2.all_of_def3 h3).iff_of_equiv fun γ β =>
      ⟨fun h h1 x y h2 h3 h4 => h x y h1 h2 h3 h4, fun h x y h1 h2 h3 h4 => h h1 x y h2 h3 h4⟩)
  exact hWO_def.and (hmono_def.and (hag_def.and his_def))

/-- Joint transfinite induction: for every ordinal `α`:
1. `IsWellOrderM (levelM α) (levelOrderM α)`,
2. For all `β ∈ₘ α`, `levelOrderM β ⊆ₘ levelOrderM α`,
3. For all `β ∈ₘ α` and `x, y ∈ₘ levelM β`, `(x, y) ∈ₘ levelOrderM α ↔ (x, y) ∈ₘ levelOrderM β`,
4. For all `β ∈ₘ α`, `x ∈ₘ levelM β`, `y ∈ₘ levelM α \ levelM β`, `(x, y) ∈ₘ levelOrderM α`. -/
lemma woL_M_props {α : M} (hα : IsOrdinalM α) :
    IsWellOrderM (levelM α) (levelOrderM α) ∧
    (∀ β : M, β ∈ₘ α → levelOrderM β ⊆ₘ levelOrderM α) ∧
    (∀ β : M, β ∈ₘ α → ∀ x y : M, x ∈ₘ levelM β → y ∈ₘ levelM β →
      (opairM x y ∈ₘ levelOrderM α ↔ opairM x y ∈ₘ levelOrderM β)) ∧
    (∀ β : M, β ∈ₘ α → ∀ x y : M, x ∈ₘ levelM β → y ∈ₘ levelM α → ¬ (y ∈ₘ levelM β) →
      opairM x y ∈ₘ levelOrderM α) := by
  refine ord_ind def1_woL_M_props (fun γ hγ ih => ?_) α hα
  rcases ord_cases hγ with rfl | ⟨δ, hδ, rfl⟩ | hlim
  · refine ⟨?_, fun β hβ => (notMem_emptyM β hβ).elim, fun β hβ => (notMem_emptyM β hβ).elim,
      fun β hβ => (notMem_emptyM β hβ).elim⟩
    rw [L_M_zero, woL_M_zero]
    exact ⟨fun p hp => (notMem_emptyM p hp).elim, fun x hx => (notMem_emptyM x hx).elim,
      fun x _ _ hx => (notMem_emptyM x hx).elim, fun x _ hx => (notMem_emptyM x hx).elim,
      fun S hS ⟨x, hx⟩ => (notMem_emptyM x (hS x hx)).elim⟩
  · have hδ_mem : δ ∈ₘ succOrdM δ := mem_succOrdM.mpr (Or.inl rfl)
    obtain ⟨hWOδ, hmonoδ, hagδ, hisδ⟩ := ih δ hδ_mem
    have htrδ : IsTransitiveM (levelM δ) := L_M_isTransitive hδ
    have hWO_s : IsWellOrderM (levelM (succOrdM δ)) (levelOrderM (succOrdM δ)) := by
      rw [L_M_succ hδ, woL_M_succ hδ]; exact isWellOrderM_extendWOM htrδ hWOδ
    have hstep_sub : levelOrderM δ ⊆ₘ levelOrderM (succOrdM δ) := fun p hp => by
      rcases mem_prodM.mp (hWOδ.1 p hp) with ⟨a, ha, b, hb, rfl⟩
      rw [woL_M_succ hδ]; exact (extendWOM_agrees htrδ ha hb).mpr hp
    refine ⟨hWO_s, fun β hβ => ?_, fun β hβ x y hx hy => ?_, fun β hβ x y hx hy hny => ?_⟩
    · rcases mem_succOrdM.mp hβ with rfl | hβδ
      · exact hstep_sub
      · exact fun p hp => hstep_sub p (hmonoδ β hβδ p hp)
    · rcases mem_succOrdM.mp hβ with rfl | hβδ
      · rw [woL_M_succ hδ]; exact extendWOM_agrees htrδ hx hy
      · have hxδ := L_M_mono (isOrdinalM_mem hδ hβδ) hδ (hδ.1 β hβδ) x hx
        have hyδ := L_M_mono (isOrdinalM_mem hδ hβδ) hδ (hδ.1 β hβδ) y hy
        rw [woL_M_succ hδ, extendWOM_agrees htrδ hxδ hyδ]
        exact hagδ β hβδ x y hx hy
    · rcases mem_succOrdM.mp hβ with rfl | hβδ
      · rw [L_M_succ hδ] at hy; rw [woL_M_succ hδ]; exact extendWOM_initial_seg htrδ hx hy hny
      · by_cases hyδ : y ∈ₘ levelM δ
        · exact hstep_sub _ (hisδ β hβδ x y hx hyδ hny)
        · have hxδ := L_M_mono (isOrdinalM_mem hδ hβδ) hδ (hδ.1 β hβδ) x hx
          rw [L_M_succ hδ] at hy; rw [woL_M_succ hδ]; exact extendWOM_initial_seg htrδ hxδ hy hyδ
  · -- Limit case `hlim : IsLimitOrdM γ`!
    have hmono_lim : ∀ β : M, β ∈ₘ γ → levelOrderM β ⊆ₘ levelOrderM γ := fun β hβ p hp =>
      (mem_woL_M_limit hlim).mpr ⟨β, hβ, hp⟩
    have hag_lim : ∀ β : M, β ∈ₘ γ → ∀ x y : M, x ∈ₘ levelM β → y ∈ₘ levelM β →
        (opairM x y ∈ₘ levelOrderM γ ↔ opairM x y ∈ₘ levelOrderM β) := fun β hβ x y hx hy => by
      constructor
      · intro hxy
        rcases (mem_woL_M_limit hlim).mp hxy with ⟨δ, hδ, hxyδ⟩
        rcases ord_trichotomy (isOrdinalM_mem hlim.1 hβ) (isOrdinalM_mem hlim.1 hδ) with hlt | rfl
          | hgt
        · exact ((ih δ hδ).2.2.1 β hlt x y hx hy).mp hxyδ
        · exact hxyδ
        · exact (ih β hβ).2.1 δ hgt _ hxyδ
      · exact hmono_lim β hβ _
    have his_lim : ∀ β : M, β ∈ₘ γ → ∀ x y : M, x ∈ₘ levelM β → y ∈ₘ levelM γ → ¬ (y ∈ₘ levelM β) →
        opairM x y ∈ₘ levelOrderM γ := fun β hβ x y hx hy hny => by
      rw [L_M_limit hlim, mem_sUnionM] at hy
      rcases hy with ⟨Lδ, hLδ, hyδ⟩
      rcases (mem_imageM defFn1_L_M).mp hLδ with ⟨δ, hδ, rfl⟩
      rcases ord_trichotomy (isOrdinalM_mem hlim.1 hβ) (isOrdinalM_mem hlim.1 hδ) with hlt | rfl
        | hgt
      · exact hmono_lim δ hδ _ ((ih δ hδ).2.2.2 β hlt x y hx hyδ hny)
      · exact (hny hyδ).elim
      · exact (hny (L_M_mono (isOrdinalM_mem hlim.1 hδ) (isOrdinalM_mem hlim.1 hβ)
        ((isOrdinalM_mem hlim.1 hβ).1 δ hgt) y hyδ)).elim
    have hWO_lim : IsWellOrderM (levelM γ) (levelOrderM γ) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases (mem_woL_M_limit hlim).mp hp with ⟨β, hβ, hpβ⟩
        rcases mem_prodM.mp ((ih β hβ).1.1 p hpβ) with ⟨a, ha, b, hb, rfl⟩
        exact opairM_mem_prodM.mpr ⟨L_M_mono (isOrdinalM_mem hlim.1 hβ) hlim.1 (hlim.1.1 β hβ) a ha,
          L_M_mono (isOrdinalM_mem hlim.1 hβ) hlim.1 (hlim.1.1 β hβ) b hb⟩
      · intro x hx hxx
        rw [L_M_limit hlim, mem_sUnionM] at hx
        rcases hx with ⟨_, hLβ, hxβ⟩; rcases (mem_imageM defFn1_L_M).mp hLβ with ⟨β, hβ, rfl⟩
        exact (ih β hβ).1.2.1 x hxβ ((hag_lim β hβ x x hxβ hxβ).mp hxx)
      · intro x y z hx hy hz hxy hyz
        rw [L_M_limit hlim, mem_sUnionM] at hx hy hz
        rcases hx with ⟨_, hL1, hx1⟩; rcases (mem_imageM defFn1_L_M).mp hL1 with ⟨β1, hβ1, rfl⟩
        rcases hy with ⟨_, hL2, hy2⟩; rcases (mem_imageM defFn1_L_M).mp hL2 with ⟨β2, hβ2, rfl⟩
        rcases hz with ⟨_, hL3, hz3⟩; rcases (mem_imageM defFn1_L_M).mp hL3 with ⟨β3, hβ3, rfl⟩
        have hmax12 : ∃ δ, δ ∈ₘ γ ∧ x ∈ₘ levelM δ ∧ y ∈ₘ levelM δ := by
          rcases ord_trichotomy (isOrdinalM_mem hlim.1 hβ1) (isOrdinalM_mem hlim.1 hβ2) with hlt
            | rfl | hgt
          · exact ⟨β2, hβ2, L_M_mono (isOrdinalM_mem hlim.1 hβ1) (isOrdinalM_mem hlim.1 hβ2)
            ((isOrdinalM_mem hlim.1 hβ2).1 β1 hlt) x hx1, hy2⟩
          · exact ⟨β1, hβ1, hx1, hy2⟩
          · exact ⟨β1, hβ1, hx1, L_M_mono (isOrdinalM_mem hlim.1 hβ2) (isOrdinalM_mem hlim.1 hβ1)
            ((isOrdinalM_mem hlim.1 hβ1).1 β2 hgt) y hy2⟩
        rcases hmax12 with ⟨δ1, hδ1, hxδ1, hyδ1⟩
        have hmax : ∃ δ, δ ∈ₘ γ ∧ x ∈ₘ levelM δ ∧ y ∈ₘ levelM δ ∧ z ∈ₘ levelM δ := by
          rcases ord_trichotomy (isOrdinalM_mem hlim.1 hδ1) (isOrdinalM_mem hlim.1 hβ3) with hlt
            | rfl | hgt
          · exact ⟨β3, hβ3, L_M_mono (isOrdinalM_mem hlim.1 hδ1) (isOrdinalM_mem hlim.1 hβ3)
            ((isOrdinalM_mem hlim.1 hβ3).1 δ1 hlt) x hxδ1,
              L_M_mono (isOrdinalM_mem hlim.1 hδ1) (isOrdinalM_mem hlim.1 hβ3) ((isOrdinalM_mem
                hlim.1 hβ3).1 δ1 hlt) y hyδ1, hz3⟩
          · exact ⟨δ1, hδ1, hxδ1, hyδ1, hz3⟩
          · exact ⟨δ1, hδ1, hxδ1, hyδ1, L_M_mono (isOrdinalM_mem hlim.1 hβ3) (isOrdinalM_mem
            hlim.1 hδ1) ((isOrdinalM_mem hlim.1 hδ1).1 β3 hgt) z hz3⟩
        rcases hmax with ⟨δ, hδ, hxδ, hyδ, hzδ⟩
        exact (hag_lim δ hδ x z hxδ hzδ).mpr ((ih δ hδ).1.2.2.1 x y z hxδ hyδ hzδ
          ((hag_lim δ hδ x y hxδ hyδ).mp hxy) ((hag_lim δ hδ y z hyδ hzδ).mp hyz))
      · intro x y hx hy
        rw [L_M_limit hlim, mem_sUnionM] at hx hy
        rcases hx with ⟨_, hL1, hx1⟩; rcases (mem_imageM defFn1_L_M).mp hL1 with ⟨β1, hβ1, rfl⟩
        rcases hy with ⟨_, hL2, hy2⟩; rcases (mem_imageM defFn1_L_M).mp hL2 with ⟨β2, hβ2, rfl⟩
        have hmax : ∃ δ, δ ∈ₘ γ ∧ x ∈ₘ levelM δ ∧ y ∈ₘ levelM δ := by
          rcases ord_trichotomy (isOrdinalM_mem hlim.1 hβ1) (isOrdinalM_mem hlim.1 hβ2) with hlt
            | rfl | hgt
          · exact ⟨β2, hβ2, L_M_mono (isOrdinalM_mem hlim.1 hβ1) (isOrdinalM_mem hlim.1 hβ2)
            ((isOrdinalM_mem hlim.1 hβ2).1 β1 hlt) x hx1, hy2⟩
          · exact ⟨β1, hβ1, hx1, hy2⟩
          · exact ⟨β1, hβ1, hx1, L_M_mono (isOrdinalM_mem hlim.1 hβ2) (isOrdinalM_mem hlim.1 hβ1)
            ((isOrdinalM_mem hlim.1 hβ1).1 β2 hgt) y hy2⟩
        rcases hmax with ⟨δ, hδ, hxδ, hyδ⟩
        rcases (ih δ hδ).1.2.2.2.1 x y hxδ hyδ with h1 | h2 | h3
        · exact Or.inl ((hag_lim δ hδ x y hxδ hyδ).mpr h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ((hag_lim δ hδ y x hyδ hxδ).mpr h3))
      · -- Well-foundedness of `levelOrderM γ`: pick the least `β ∈ₘ γ` with `S ∩ levelM β ≠ ∅`!
        intro S hS ⟨a₀, ha₀⟩
        have ha₀' := hS a₀ ha₀
        rw [L_M_limit hlim, mem_sUnionM] at ha₀'
        rcases ha₀' with ⟨_, hL0, ha₀β⟩; rcases (mem_imageM defFn1_L_M).mp hL0 with ⟨β₀, hβ₀, rfl⟩
        have hSβ_def : Def1 M (fun β => ∃ x, x ∈ₘ S ∧ x ∈ₘ levelM β) :=
          Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const S)).and def2_stageMem)
        obtain ⟨β, hβ_ord, ⟨a₁, ha₁S, ha₁β⟩, hβ_min⟩ :=
          ord_least hSβ_def ⟨β₀, isOrdinalM_mem hlim.1 hβ₀, ⟨a₀, ha₀, ha₀β⟩⟩
        have hβγ : β ∈ₘ γ := by
          rcases ord_trichotomy hβ_ord (isOrdinalM_mem hlim.1 hβ₀) with hlt | rfl | hgt
          · exact hlim.1.1 β₀ hβ₀ β hlt
          · exact hβ₀
          · exact (hβ_min β₀ hgt ⟨a₀, ha₀, ha₀β⟩).elim
        set Sβ := S ∩ₘ levelM β
        have hSβ_sub : Sβ ⊆ₘ levelM β := fun y hy => (mem_interM.mp hy).2
        obtain ⟨m, hmSβ, hm_min⟩ := (ih β hβγ).1.2.2.2.2 Sβ hSβ_sub ⟨a₁, mem_interM.mpr ⟨ha₁S,
          ha₁β⟩⟩
        have hmS : m ∈ₘ S := (mem_interM.mp hmSβ).1
        have hmβ : m ∈ₘ levelM β := (mem_interM.mp hmSβ).2
        refine ⟨m, hmS, fun y hyS => ?_⟩
        by_cases hyβ : y ∈ₘ levelM β
        · rcases hm_min y (mem_interM.mpr ⟨hyS, hyβ⟩) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (hmono_lim β hβγ _ hlt)
        · exact Or.inr (his_lim β hβγ m y hmβ (hS y hyS) hyβ)
    exact ⟨hWO_lim, hmono_lim, hag_lim, his_lim⟩

lemma woL_M_isWellOrder {α : M} (hα : IsOrdinalM α) : IsWellOrderM (levelM α) (levelOrderM α) :=
  (woL_M_props hα).1

lemma woL_M_mono {α β : M} (hα : IsOrdinalM α) (hβα : β ∈ₘ α) : levelOrderM β ⊆ₘ levelOrderM α :=
  (woL_M_props hα).2.1 β hβα

lemma woL_M_agrees {α β x y : M} (hα : IsOrdinalM α) (hβα : β ∈ₘ α)
    (hx : x ∈ₘ levelM β) (hy : y ∈ₘ levelM β) :
    opairM x y ∈ₘ levelOrderM α ↔ opairM x y ∈ₘ levelOrderM β :=
  (woL_M_props hα).2.2.1 β hβα x y hx hy

lemma woL_M_initial_seg {α β x y : M} (hα : IsOrdinalM α) (hβα : β ∈ₘ α)
    (hx : x ∈ₘ levelM β) (hy : y ∈ₘ levelM α) (hny : ¬ (y ∈ₘ levelM β)) :
    opairM x y ∈ₘ levelOrderM α :=
  (woL_M_props hα).2.2.2 β hβα x y hx hy hny

/-- Global canonical well-order `<_L` on the constructible class `InL`. -/
def LtL (x y : M) : Prop := ∃ α : M, IsOrdinalM α ∧ opairM x y ∈ₘ levelOrderM α

lemma ltL_iff_woL_M {α x y : M} (hα : IsOrdinalM α) (hx : x ∈ₘ levelM α) (hy : y ∈ₘ levelM α) :
    LtL x y ↔ opairM x y ∈ₘ levelOrderM α := by
  constructor
  · rintro ⟨β, hβ, hxy⟩
    rcases ord_trichotomy hα hβ with hlt | rfl | hgt
    · exact (woL_M_agrees hβ hlt hx hy).mp hxy
    · exact hxy
    · exact woL_M_mono hα hgt _ hxy
  · intro hxy; exact ⟨α, hα, hxy⟩

lemma ltL_irrefl (x : M) : ¬ LtL x x := by
  rintro ⟨α, hα, hxx⟩
  have hx : x ∈ₘ levelM α := (opairM_mem_prodM.mp ((woL_M_isWellOrder hα).1 _ hxx)).1
  exact (woL_M_isWellOrder hα).2.1 x hx hxx

lemma ltL_trans {x y z : M} (h1 : LtL x y) (h2 : LtL y z) : LtL x z := by
  rcases h1 with ⟨α, hα, hxy⟩; rcases h2 with ⟨β, hβ, hyz⟩
  have hxα : x ∈ₘ levelM α := (opairM_mem_prodM.mp ((woL_M_isWellOrder hα).1 _ hxy)).1
  have hyα : y ∈ₘ levelM α := (opairM_mem_prodM.mp ((woL_M_isWellOrder hα).1 _ hxy)).2
  have hyβ : y ∈ₘ levelM β := (opairM_mem_prodM.mp ((woL_M_isWellOrder hβ).1 _ hyz)).1
  have hzβ : z ∈ₘ levelM β := (opairM_mem_prodM.mp ((woL_M_isWellOrder hβ).1 _ hyz)).2
  rcases ord_trichotomy hα hβ with hlt | rfl | hgt
  · exact ⟨β, hβ, (woL_M_isWellOrder hβ).2.2.1 x y z (L_M_mono hα hβ (hβ.1 α hlt) x hxα) hyβ hzβ
      (woL_M_mono hβ hlt _ hxy) hyz⟩
  · exact ⟨α, hα, (woL_M_isWellOrder hα).2.2.1 x y z hxα hyα hzβ hxy hyz⟩
  · exact ⟨α, hα, (woL_M_isWellOrder hα).2.2.1 x y z hxα hyα (L_M_mono hβ hα (hα.1 β hgt) z hzβ)
      hxy (woL_M_mono hα hgt _ hyz)⟩

lemma ltL_trichotomy {x y : M} (hx : InL x) (hy : InL y) : LtL x y ∨ x = y ∨ LtL y x := by
  rcases hx with ⟨α, hα, hxα⟩; rcases hy with ⟨β, hβ, hyβ⟩
  rcases ord_trichotomy hα hβ with hlt | rfl | hgt
  · rcases (woL_M_isWellOrder hβ).2.2.2.1 x y (L_M_mono hα hβ (hβ.1 α hlt) x hxα) hyβ with h1 | h2
    | h3
    · exact Or.inl ⟨β, hβ, h1⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨β, hβ, h3⟩)
  · rcases (woL_M_isWellOrder hα).2.2.2.1 x y hxα hyβ with h1 | h2 | h3
    · exact Or.inl ⟨α, hα, h1⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨α, hα, h3⟩)
  · rcases (woL_M_isWellOrder hα).2.2.2.1 x y hxα (L_M_mono hβ hα (hα.1 β hgt) y hyβ) with h1 | h2
    | h3
    · exact Or.inl ⟨α, hα, h1⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨α, hα, h3⟩)

/-- Every `levelM γ` is an initial segment of `(InL, LtL)`! -/
lemma ltL_initial_seg {γ x y : M} (hγ : IsOrdinalM γ) (hx : x ∈ₘ levelM γ) (hy : InL y)
    (hyx : LtL y x) : y ∈ₘ levelM γ := by
  by_contra hny
  rcases hy with ⟨α, hα, hyα⟩
  rcases ord_trichotomy hγ hα with hlt | rfl | hgt
  · have hxy : LtL x y := ⟨α, hα, woL_M_initial_seg hα hlt hx hyα hny⟩
    exact ltL_irrefl x (ltL_trans hxy hyx)
  · exact hny hyα
  · exact hny (L_M_mono hα hγ (hγ.1 α hgt) y hyα)

/-- Every nonempty `InL` set has an `LtL`-least element! -/
lemma ltL_least {S : M} (hS : InL S) (hne : ∃ a : M, a ∈ₘ S) :
    ∃ m : M, m ∈ₘ S ∧ ∀ y : M, y ∈ₘ S → y = m ∨ LtL m y := by
  rcases hS with ⟨α, hα, hSα⟩
  have hSsub : S ⊆ₘ levelM α := L_M_isTransitive hα S hSα
  obtain ⟨m, hmS, hmin⟩ := (woL_M_isWellOrder hα).2.2.2.2 S hSsub hne
  exact ⟨m, hmS, fun y hy => (hmin y hy).imp id fun hlt => ⟨α, hα, hlt⟩⟩

end WellOrderHierarchy

/-! ### 2. Δ₀ Sequence Witness `wolSeqWitD`, `InL_woL_M`, and `LModel M ⊨ ZFC` -/

/-- `wolSeqWitD`: vars `0=α, 1=ω, 2=F, 3=RF, 4=Aux, 5=RAux`:
purely Δ₀ certificate that `α` is an ordinal, `ω = ωₘ`, `F` is the canonical function on
`succOrdM α` with `F ⬝ₘ β = (levelM β, levelOrderM β)`, `RF = ranM F`, `Aux` is the canonical
function
on `α` with `Aux ⬝ₘ β = stepAuxM (levelM β) (levelOrderM β)`, and `RAux = ranM Aux`. -/
def wolSeqWitD : ZFCLanguage.BoundedFormula Empty 6 :=
  -- 1. `IsOrdinal α ∧ IsOmega ω`
  relabelVars ![0] isOrdinalD ⊓
  relabelVars ![1] isOmegaD ⊓
  -- 2. `F` is a function on `succOrdM α` with exact range `RF`:
  ballF 2 (bexPairF 6 ((memF 7 0 ⊔ eqF 7 0) ⊓ memF 8 3)) ⊓
  ballF 2 (ballF 2 (bexPairF 6 (bexPairF 7 (eqF 8 10 ⟹ eqF 9 11)))) ⊓
  ballF 0 (bexF 3 (relabelVars ![2, 6, 7] memOpairD)) ⊓
  bexF 3 (relabelVars ![2, 0, 6] memOpairD) ⊓
  ballF 3 (bexF 2 (bexPairF 7 (eqF 9 6))) ⊓
  -- 3. `Aux` is a function on `α` with exact range `RAux`:
  relabelVars ![4, 0, 5] isFuncD ⊓
  ballF 5 (bexF 0 (relabelVars ![4, 7, 6] memOpairD)) ⊓
  -- 4. Zero clause: `(∅ₘ, (∅ₘ, ∅ₘ)) ∈ F`:
  bexF 1 (relabelVars ![6] emptyD ⊓ bexF 3 (relabelVars ![2, 6, 7] memOpairD ⊓
    bexPairF 7 (relabelVars ![8] emptyD ⊓ relabelVars ![9] emptyD))) ⊓
  -- 5. Successor clause: for every `β ∈ α`, `stepWitD` connects `F(β)` to `F(β+1)` via `Aux(β)`:
  -- 6=β, 7=pr2∈F, 8=β', 9=p2, 10=p1∈RF, 11=A∈RAux, 12=L1, 13=W1, 14=L2, 15=W2
  ballF 0 (bexF 2 (bexPairF 7 (relabelVars ![8, 6] succOrdD ⊓
    bexF 3 (relabelVars ![2, 6, 10] memOpairD ⊓
      bexF 5 (relabelVars ![4, 6, 11] memOpairD ⊓
        bexPairF 10 (bexPairF 9 (relabelVars ![1, 12, 13, 14, 15, 11] stepWitD))))))) ⊓
  -- 6. Limit clause: for every `(μ, p) ∈ F` with `IsLimitOrd μ`, `p = (⋃_{β<μ} fst(F β), ⋃_{β<μ}
  -- snd(F β))`:
  -- 6=pr∈F, 7=μ, 8=p, 9=Lμ, 10=Wμ
  ballF 2 (bexPairF 6 (relabelVars ![7] isLimitOrdD ⟹ bexPairF 8
    (ballF 9 (bexF 7 (bexF 3 (relabelVars ![2, 12, 13] memOpairD ⊓ bexPairF 13 (memF 11 14)))) ⊓
     ballF 7 (ballF 3 (relabelVars ![2, 11, 12] memOpairD ⟹ bexPairF 12 (relabelVars ![13,
       9] subD))) ⊓
     ballF 10 (bexF 7 (bexF 3 (relabelVars ![2, 12, 13] memOpairD ⊓ bexPairF 13 (memF 11 15)))) ⊓
     ballF 7 (ballF 3 (relabelVars ![2, 11, 12] memOpairD ⟹ bexPairF 12 (relabelVars ![14,
       10] subD))))))

lemma isDelta0_wolSeqWitD : IsDelta0 wolSeqWitD :=
  IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and
    (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and
      (IsDelta0.relabel _ isDelta0_isOrdinalD)
      (IsDelta0.relabel _ isDelta0_isOmegaD))
      (IsDelta0.ball 2 (isDelta0_bexPairF 6 (IsDelta0.and (IsDelta0.or (IsDelta0.memF 7 0)
        (IsDelta0.eqF 7 0)) (IsDelta0.memF 8 3)))))
      (IsDelta0.ball 2 (IsDelta0.ball 2 (isDelta0_bexPairF 6 (isDelta0_bexPairF 7 (IsDelta0.imp
        (IsDelta0.eqF 8 10) (IsDelta0.eqF 9 11)))))))
      (IsDelta0.ball 0 (IsDelta0.bex 3 (IsDelta0.relabel _ isDelta0_memOpairD))))
      (IsDelta0.bex 3 (IsDelta0.relabel _ isDelta0_memOpairD)))
      (IsDelta0.ball 3 (IsDelta0.bex 2 (isDelta0_bexPairF 7 (IsDelta0.eqF 9 6)))))
      (IsDelta0.relabel _ isDelta0_isFuncD))
      (IsDelta0.ball 5 (IsDelta0.bex 0 (IsDelta0.relabel _ isDelta0_memOpairD))))
      (IsDelta0.bex 1 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD)
        (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
          (isDelta0_bexPairF 7 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD)
            (IsDelta0.relabel _ isDelta0_emptyD))))))))
      (IsDelta0.ball 0 (IsDelta0.bex 2 (isDelta0_bexPairF 7 (IsDelta0.and (IsDelta0.relabel _
        isDelta0_succOrdD)
        (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
          (IsDelta0.bex 5 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
            (isDelta0_bexPairF 10 (isDelta0_bexPairF 9 (IsDelta0.relabel _
              isDelta0_stepWitD))))))))))))
      (IsDelta0.ball 2 (isDelta0_bexPairF 6 (IsDelta0.imp (IsDelta0.relabel _ isDelta0_isLimitOrdD)
        (isDelta0_bexPairF 8 (IsDelta0.and (IsDelta0.and (IsDelta0.and
          (IsDelta0.ball 9 (IsDelta0.bex 7 (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _
            isDelta0_memOpairD)
            (isDelta0_bexPairF 13 (IsDelta0.memF 11 14))))))
          (IsDelta0.ball 7 (IsDelta0.ball 3 (IsDelta0.imp (IsDelta0.relabel _ isDelta0_memOpairD)
            (isDelta0_bexPairF 12 (IsDelta0.relabel _ isDelta0_subD))))))
          (IsDelta0.ball 10 (IsDelta0.bex 7 (IsDelta0.bex 3 (IsDelta0.and (IsDelta0.relabel _
            isDelta0_memOpairD)
            (isDelta0_bexPairF 13 (IsDelta0.memF 11 15)))))))
          (IsDelta0.ball 7 (IsDelta0.ball 3 (IsDelta0.imp (IsDelta0.relabel _ isDelta0_memOpairD)
            (isDelta0_bexPairF 12 (IsDelta0.relabel _ isDelta0_subD))))))))))

section WolSeqProps

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-- Full uniqueness of `stepWitD`, including `Aux = stepAuxM X R`! -/
lemma stepWitD_unique_full {ω X R D W Aux : M}
    (h : stepWitD.Realize Empty.elim ![ω, X, R, D, W, Aux]) :
    ω = omegaM M ∧ D = defPowM X ∧ W = extendWOM X R ∧ Aux = stepAuxM X R := by
  have hbase := stepWitD_unique h
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_⟩
  rcases hbase with ⟨rfl, rfl, rfl⟩
  simp only [stepWitD, realize_bexPairF, realize_bexF, realize_ballF, BoundedFormula.realize_inf,
    realize_relabelVars] at h
  rcases h with ⟨X0, a1, ha0, fs, a2, ha1, Rfs, a3, ha2, st, a4, ha3, Rst, a5, ha4, sw, Rsw, ha5,
    ⟨⟨⟨⟨⟨⟨⟨z, _, hz0, hX0ins⟩, hfs⟩, hRfs⟩, hst⟩, _⟩, hsw⟩, _⟩⟩
  obtain ⟨_, hfsfn, hfsapp⟩ := funsOmegaD_unique (by
    convert hfs using 1; funext k; fin_cases k <;> rfl)
  have hzeq : z = emptyM M := (realize_emptyD z).mp (by
    convert hz0 using 1
    funext k; fin_cases k; rfl)
  subst hzeq
  have hX0eq : X0 = insertM (emptyM M) X := (realize_insertD X0 (emptyM M) X).mp (by
    convert hX0ins using 1; funext k; fin_cases k <;> rfl)
  subst hX0eq
  have hfseq : fs = funsOmegaM X := by
    have hfn2 := funsOmegaM_isFunc X
    refine extM fun pr => ⟨fun hpr => ?_, fun hpr => ?_⟩
    · rcases mem_prodM.mp (hfsfn.1 pr hpr) with ⟨n, hn, v, _, rfl⟩
      have hv : v = (funsOmegaM X ⬝ₘ n) := ((appM_eq_of_mem hfsfn hpr).symm.trans
        (hfsapp n hn)).trans (funsOmegaM_app X hn).symm
      rw [hv]; exact opairM_appM_mem hfn2 hn
    · rcases mem_prodM.mp (hfn2.1 pr hpr) with ⟨n, hn, v, _, rfl⟩
      have hv : v = (fs ⬝ₘ n) := ((appM_eq_of_mem hfn2 hpr).symm.trans (funsOmegaM_app X
        hn)).trans (hfsapp n hn).symm
      rw [hv]; exact opairM_appM_mem hfsfn hn
  subst hfseq
  have hRfseq : Rfs = ranM (funsOmegaM X) := extM fun y => ⟨fun hy => by
    rcases hRfs y hy with ⟨k, _, hkm⟩
    exact mem_ranM.mpr ⟨k, (realize_memOpairD _ _ _).mp (by
      convert hkm using 1; funext i; fin_cases i <;> rfl)⟩,
    fun hy => by rcases mem_ranM.mp hy with ⟨k, hk⟩; exact (opairM_mem_prodM.mp (hfsfn.1 _ hk)).2⟩
  subst hRfseq
  obtain ⟨hsteq, hRsteq⟩ := (realize_stageSeqD (X := X) (st := st) (Rst := Rst)).mp (by
    convert hst using 1; funext i; fin_cases i <;> rfl)
  subst hsteq; subst hRsteq
  obtain ⟨hsweq, hRsweq⟩ := (realize_stageWOSeqD (X := X) (R := R) (sw := sw) (Rsw := Rsw)).mp (by
    convert hsw using 1; funext i; fin_cases i <;> rfl)
  subst hsweq; subst hRsweq
  have ha0' : Aux = opairM (insertM (emptyM M) X) a1 := ha0
  have ha1' : a1 = opairM (funsOmegaM X) a2 := ha1
  have ha2' : a2 = opairM (ranM (funsOmegaM X)) a3 := ha2
  have ha3' : a3 = opairM (stageSeqM X) a4 := ha3
  have ha4' : a4 = opairM (ranM (stageSeqM X)) a5 := ha4
  have ha5' : a5 = opairM (stageWOSeqM X R) (ranM (stageWOSeqM X R)) := ha5
  rw [ha0', ha1', ha2', ha3', ha4', ha5']; rfl

lemma defFn1_stepAuxL : DefFn1 M (fun β => stepAuxM (levelM β) (levelOrderM β)) := by
  let ψ : ZFCLanguage.BoundedFormula Empty 4 :=
    ∃' (∃' (∃' (relabelVars ![4, 0, 1, 5, 6, 3] stepWitD)))
  have hstepAux_def : DefFn2 M (stepAuxM (M := M)) := by
    let φ : ZFCLanguage.BoundedFormula Empty 3 :=
      ∃' (∃' (∃' (relabelVars ![3, 0, 1, 4, 5, 2] stepWitD)))
    refine (Definable.of_boundedFormula (M := M) φ).iff_of_equiv fun xs => ?_
    simp only [φ, BoundedFormula.realize_ex, realize_relabelVars]
    have hvec : ∀ ω D W : M,
        (Fin.snoc (Fin.snoc (Fin.snoc xs ω) D) W ∘ ![3, 0, 1, 4, 5, 2]) = ![ω, xs 0, xs 1, D, W,
          xs 2] := by
      intro ω D W; funext i; fin_cases i <;> rfl
    constructor
    · rintro ⟨ω, D, W, h⟩; rw [hvec] at h; exact (stepWitD_unique_full h).2.2.2.symm
    · intro heq; have heq' : stepAuxM (xs 0) (xs 1) = xs 2 := heq
      refine ⟨omegaM M, defPowM (xs 0), extendWOM (xs 0) (xs 1), ?_⟩
      rw [hvec, ← heq']; exact stepWitD_realize (xs 0) (xs 1)
  exact DefFn1.comp2 defFn1_L_M defFn1_woL_M hstepAux_def

/-- Canonical sequence `wolSeqF α := {(β, levelWithOrderM β) | β ≤ α}`. -/
noncomputable def wolSeqF (α : M) : M := mkFuncM (succOrdM α) defFn1_LWO_M

/-- Canonical auxiliary sequence `wolSeqAux α := {(β, stepAuxM (levelM β) (levelOrderM β)) | β <
α}`. -/
noncomputable def wolSeqAux (α : M) : M := mkFuncM α defFn1_stepAuxL

lemma wolSeqF_isFunc (α : M) : IsFuncM (wolSeqF α) (succOrdM α) (ranM (wolSeqF α)) := by
  have hfn := isFuncM_mkFuncM (X := succOrdM α) (Y := imageM (succOrdM α) defFn1_LWO_M)
    defFn1_LWO_M (fun β hβ => (mem_imageM defFn1_LWO_M).mpr ⟨β, hβ, rfl⟩)
  have hran : ranM (wolSeqF α) = imageM (succOrdM α) defFn1_LWO_M := extM fun y => by
    rw [mem_ranM, mem_imageM]
    constructor
    · rintro ⟨β, hβ⟩
      have hβs := (opairM_mem_prodM.mp (hfn.1 _ hβ)).1
      exact ⟨β, hβs, (appM_mkFuncM (Y := imageM (succOrdM α) defFn1_LWO_M) defFn1_LWO_M
        (fun x hx => (mem_imageM defFn1_LWO_M).mpr ⟨x, hx, rfl⟩) hβs).symm.trans (appM_eq_of_mem
          hfn hβ)⟩
    · rintro ⟨β, hβs, rfl⟩
      exact ⟨β, appM_mkFuncM (Y := imageM (succOrdM α) defFn1_LWO_M) defFn1_LWO_M
        (fun x hx => (mem_imageM defFn1_LWO_M).mpr ⟨x, hx, rfl⟩) hβs ▸ opairM_appM_mem hfn hβs⟩
  rw [hran]; exact hfn

lemma wolSeqF_app {α β : M} (hβ : β ∈ₘ succOrdM α) : (wolSeqF α ⬝ₘ β) = levelWithOrderM β :=
  appM_mkFuncM (Y := imageM (succOrdM α) defFn1_LWO_M) defFn1_LWO_M
    (fun x hx => (mem_imageM defFn1_LWO_M).mpr ⟨x, hx, rfl⟩) hβ

lemma wolSeqAux_isFunc (α : M) : IsFuncM (wolSeqAux α) α (ranM (wolSeqAux α)) := by
  have hfn := isFuncM_mkFuncM (X := α) (Y := imageM α defFn1_stepAuxL)
    defFn1_stepAuxL (fun β hβ => (mem_imageM defFn1_stepAuxL).mpr ⟨β, hβ, rfl⟩)
  have hran : ranM (wolSeqAux α) = imageM α defFn1_stepAuxL := extM fun y => by
    rw [mem_ranM, mem_imageM]
    constructor
    · rintro ⟨β, hβ⟩
      have hβα := (opairM_mem_prodM.mp (hfn.1 _ hβ)).1
      exact ⟨β, hβα, (appM_mkFuncM (Y := imageM α defFn1_stepAuxL) defFn1_stepAuxL
        (fun x hx => (mem_imageM defFn1_stepAuxL).mpr ⟨x, hx, rfl⟩) hβα).symm.trans
          (appM_eq_of_mem hfn hβ)⟩
    · rintro ⟨β, hβα, rfl⟩
      exact ⟨β, appM_mkFuncM (Y := imageM α defFn1_stepAuxL) defFn1_stepAuxL
        (fun x hx => (mem_imageM defFn1_stepAuxL).mpr ⟨x, hx, rfl⟩) hβα ▸ opairM_appM_mem hfn hβα⟩
  rw [hran]; exact hfn

lemma wolSeqAux_app {α β : M} (hβ : β ∈ₘ α) : (wolSeqAux α ⬝ₘ β) =
  stepAuxM (levelM β) (levelOrderM β) :=
  appM_mkFuncM (Y := imageM α defFn1_stepAuxL) defFn1_stepAuxL
    (fun x hx => (mem_imageM defFn1_stepAuxL).mpr ⟨x, hx, rfl⟩) hβ

/-- `wolSeqWitD` uniquely determines `ω = ωₘ`, `F = wolSeqF α`, `RF = ranM F`,
`Aux = wolSeqAux α`, `RAux = ranM Aux`! -/
lemma wolSeqWitD_unique {α ω F RF Aux RAux : M}
    (h : wolSeqWitD.Realize Empty.elim ![α, ω, F, RF, Aux, RAux]) :
    IsOrdinalM α ∧ ω = omegaM M ∧ F = wolSeqF α ∧ RF = ranM (wolSeqF α) ∧
      Aux = wolSeqAux α ∧ RAux = ranM (wolSeqAux α) := by
  simp only [wolSeqWitD, BoundedFormula.realize_inf, realize_ballF, realize_bexF, realize_bexPairF,
    BoundedFormula.realize_sup, BoundedFormula.realize_imp, realize_memF, realize_eqF,
    realize_relabelVars] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hord, hω⟩, hFdom⟩, hFuniq⟩, hFtot1⟩, hFtot2⟩, hRF⟩, hAuxfn⟩, hRAux⟩,
    hzero⟩, hsucc⟩, hlim⟩
  have hα : IsOrdinalM α := (realize_isOrdinalD α).mp (by
    convert hord using 1
    funext k; fin_cases k; rfl)
  have hωeq : ω = omegaM M := (realize_isOmegaD ω).mp (by
    convert hω using 1
    funext k; fin_cases k; rfl)
  subst hωeq
  have hFfn : IsFuncM F (succOrdM α) RF := by
    refine ⟨fun pr hpr => ?_, fun β hβ => ?_⟩
    · rcases hFdom pr hpr with ⟨β, v, rfl, hβα, hvRF⟩
      exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (hβα.symm), hvRF⟩
    · have hex : ∃ v : M, v ∈ₘ RF ∧ opairM β v ∈ₘ F := by
        rcases mem_succOrdM.mp hβ with hβα | hβα
        · rcases hFtot2 with ⟨v, hvRF, hvF⟩
          rw [hβα]
          exact ⟨v, hvRF, (realize_memOpairD F α v).mp (by
            convert hvF using 1
            funext k; fin_cases k <;> rfl)⟩
        · rcases hFtot1 β hβα with ⟨v, hvRF, hvF⟩
          exact ⟨v, hvRF, (realize_memOpairD F β v).mp (by
            convert hvF using 1
            funext k; fin_cases k <;> rfl)⟩
      rcases hex with ⟨v, hvRF, hvF⟩
      refine ⟨v, hvRF, hvF, fun v' hv'F => ?_⟩
      rcases hFuniq (opairM β v') hv'F (opairM β v) hvF with ⟨a1, b1, h1, a2, b2, h2, himp⟩
      rcases opairM_inj h1 with ⟨rfl, rfl⟩
      rcases opairM_inj h2 with ⟨rfl, rfl⟩
      exact himp rfl
  have hAfn : IsFuncM Aux α RAux := (realize_isFuncD Aux α RAux).mp (by
    convert hAuxfn using 1; funext k; fin_cases k <;> rfl)
  -- Show by `ord_ind` that for every `β ∈ succOrdM α`, `(F ⬝ₘ β) = levelWithOrderM β`!
  have hFag : ∀ β : M, β ∈ₘ succOrdM α → (F ⬝ₘ β) = levelWithOrderM β := by
    have hP : Def1 M (fun β => β ∈ₘ succOrdM α → (F ⬝ₘ β) = levelWithOrderM β) :=
      (Def1.mem_const (succOrdM α)).imp (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM F) defFn1_LWO_M)
    refine fun β hβ => ord_ind hP (fun γ hγ ih hγs => ?_) β (isOrdinalM_mem (isOrdinalM_succ hα)
      hβ) hβ
    rcases ord_cases hγ with rfl | ⟨δ, hδ, rfl⟩ | hμ
    · rcases hzero with ⟨z, _, hz0, p, _, hpF, L0, W0, rfl, hL0, hW0⟩
      have hzeq : z = emptyM M := (realize_emptyD z).mp (by
        convert hz0 using 1
        funext k; fin_cases k; rfl)
      have hL0eq : L0 = emptyM M := (realize_emptyD L0).mp (by
        convert hL0 using 1
        funext k; fin_cases k; rfl)
      have hW0eq : W0 = emptyM M := (realize_emptyD W0).mp (by
        convert hW0 using 1
        funext k; fin_cases k; rfl)
      subst hzeq; subst hL0eq; subst hW0eq
      have hop : opairM (emptyM M) (opairM (emptyM M) (emptyM M)) ∈ₘ F :=
        (realize_memOpairD _ _ _).mp (by convert hpF using 1; funext k; fin_cases k <;> rfl)
      rw [appM_eq_of_mem hFfn hop, LWO_M_zero]
    · have hδα : δ ∈ₘ α := by
        rcases mem_succOrdM.mp hγs with heq | hlt
        · rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
        · exact hα.1 (succOrdM δ) hlt δ (mem_succOrdM.mpr (Or.inl rfl))
      have hδs : δ ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr hδα)
      rcases hsucc δ hδα with ⟨pr2, hpr2F, β', p2, rfl, hβ's, p1, _, hp1F, A, _, _, L1, W1, hp1eq,
        L2, W2, hp2eq, hsw⟩
      have hβ'eq : β' = succOrdM δ := (realize_succOrdD β' δ).mp (by
        convert hβ's using 1; funext k; fin_cases k <;> rfl)
      subst hβ'eq
      have hp1app : (F ⬝ₘ δ) = p1 := appM_eq_of_mem hFfn ((realize_memOpairD _ _ _).mp (by
        convert hp1F using 1; funext k; fin_cases k <;> rfl))
      have hp2app : (F ⬝ₘ succOrdM δ) = p2 := appM_eq_of_mem hFfn hpr2F
      have hih := ih δ (mem_succOrdM.mpr (Or.inl rfl)) hδs
      have hL1W1 : opairM L1 W1 = opairM (levelM δ) (levelOrderM δ) :=
        hp1eq.symm.trans (hp1app.symm.trans (hih.trans (LWO_M_eq_opair hδ)))
      rcases opairM_inj hL1W1 with ⟨rfl, rfl⟩
      obtain ⟨_, hL2, hW2⟩ := stepWitD_unique (by
        convert hsw using 1; funext k; fin_cases k <;> rfl)
      have hp2eq' : p2 = opairM L2 W2 := hp2eq
      rw [hp2app, hp2eq', hL2, hW2, LWO_M_eq_opair (isOrdinalM_succ hδ), L_M_succ hδ, woL_M_succ hδ]
      rfl
    · have hprF : opairM γ (F ⬝ₘ γ) ∈ₘ F := opairM_appM_mem hFfn hγs
      rcases hlim (opairM γ (F ⬝ₘ γ)) hprF with ⟨μ', p', hop', himp⟩
      rcases opairM_inj hop' with ⟨rfl, rfl⟩
      rcases himp (by convert (realize_isLimitOrdD γ).mpr hμ using 1; funext k; fin_cases k; rfl)
        with ⟨Lμ, Wμ, hpeq, ⟨⟨⟨hL1, hL2⟩, hW1⟩, hW2⟩⟩
      have hLeq : Lμ = levelM γ := extM fun x => by
        rw [L_M_limit hμ, mem_sUnionM]
        constructor
        · intro hx
          rcases hL1 x hx with ⟨β, hβγ, q, _, hqF, Lq, Wq, rfl, hxL⟩
          have hβs : β ∈ₘ succOrdM α := (isOrdinalM_succ hα).1 γ hγs β hβγ
          have hqapp : (F ⬝ₘ β) = opairM Lq Wq := appM_eq_of_mem hFfn ((realize_memOpairD _ _
            _).mp (by
            convert hqF using 1; funext k; fin_cases k <;> rfl))
          have hLq : Lq = levelM β := by
            have := (hqapp.symm.trans (ih β hβγ hβs)).trans (LWO_M_eq_opair (isOrdinalM_mem hμ.1
              hβγ))
            exact (opairM_inj this).1
          exact ⟨levelM β, (mem_imageM defFn1_L_M).mpr ⟨β, hβγ, rfl⟩, hLq ▸ hxL⟩
        · rintro ⟨S, hS, hxS⟩
          rcases (mem_imageM defFn1_L_M).mp hS with ⟨β, hβγ, rfl⟩
          have hβs : β ∈ₘ succOrdM α := (isOrdinalM_succ hα).1 γ hγs β hβγ
          have hq := hL2 β hβγ (F ⬝ₘ β) (appM_mem hFfn hβs) (by
            convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hFfn hβs) using 1
            funext k; fin_cases k <;> rfl)
          rcases hq with ⟨Lq, Wq, hqeq, hsub⟩
          have hLq : Lq = levelM β := by
            have := (hqeq.symm.trans (ih β hβγ hβs)).trans (LWO_M_eq_opair (isOrdinalM_mem hμ.1
              hβγ))
            exact (opairM_inj this).1
          have hsub' : Lq ⊆ₘ Lμ := (realize_subD Lq Lμ).mp (by
            convert hsub using 1
            funext k; fin_cases k <;> rfl)
          exact hsub' x (hLq.symm ▸ hxS)
      have hWeq : Wμ = levelOrderM γ := extM fun x => by
        rw [mem_woL_M_limit hμ]
        constructor
        · intro hx
          rcases hW1 x hx with ⟨β, hβγ, q, _, hqF, Lq, Wq, rfl, hxW⟩
          have hβs : β ∈ₘ succOrdM α := (isOrdinalM_succ hα).1 γ hγs β hβγ
          have hqapp : (F ⬝ₘ β) = opairM Lq Wq := appM_eq_of_mem hFfn ((realize_memOpairD _ _
            _).mp (by
            convert hqF using 1; funext k; fin_cases k <;> rfl))
          have hWq : Wq = levelOrderM β := by
            have := (hqapp.symm.trans (ih β hβγ hβs)).trans (LWO_M_eq_opair (isOrdinalM_mem hμ.1
              hβγ))
            exact (opairM_inj this).2
          exact ⟨β, hβγ, hWq ▸ hxW⟩
        · rintro ⟨β, hβγ, hxW⟩
          have hβs : β ∈ₘ succOrdM α := (isOrdinalM_succ hα).1 γ hγs β hβγ
          have hq := hW2 β hβγ (F ⬝ₘ β) (appM_mem hFfn hβs) (by
            convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hFfn hβs) using 1
            funext k; fin_cases k <;> rfl)
          rcases hq with ⟨Lq, Wq, hqeq, hsub⟩
          have hWq : Wq = levelOrderM β := by
            have := (hqeq.symm.trans (ih β hβγ hβs)).trans (LWO_M_eq_opair (isOrdinalM_mem hμ.1
              hβγ))
            exact (opairM_inj this).2
          have hsub' : Wq ⊆ₘ Wμ := (realize_subD Wq Wμ).mp (by
            convert hsub using 1
            funext k; fin_cases k <;> rfl)
          exact hsub' x (hWq.symm ▸ hxW)
      have hpeq' : (F ⬝ₘ γ) = opairM Lμ Wμ := hpeq
      rw [hpeq', hLeq, hWeq, LWO_M_eq_opair hμ.1]
  have hFeq : F = wolSeqF α := by
    have hF2 := wolSeqF_isFunc α
    refine extM fun pr => ⟨fun hpr => ?_, fun hpr => ?_⟩
    · rcases mem_prodM.mp (hFfn.1 pr hpr) with ⟨β, hβ, v, _, rfl⟩
      have hv : v = (wolSeqF α ⬝ₘ β) := ((appM_eq_of_mem hFfn hpr).symm.trans (hFag β hβ)).trans
        (wolSeqF_app hβ).symm
      rw [hv]; exact opairM_appM_mem hF2 hβ
    · rcases mem_prodM.mp (hF2.1 pr hpr) with ⟨β, hβ, v, _, rfl⟩
      have hv : v = (F ⬝ₘ β) := ((appM_eq_of_mem hF2 hpr).symm.trans (wolSeqF_app hβ)).trans
        (hFag β hβ).symm
      rw [hv]; exact opairM_appM_mem hFfn hβ
  subst hFeq
  have hRFeq : RF = ranM (wolSeqF α) := extM fun y => ⟨fun hy => by
    rcases hRF y hy with ⟨pr, hpr, a, b, rfl, hby⟩
    have hby' : b = y := hby
    exact mem_ranM.mpr ⟨a, hby' ▸ hpr⟩,
    fun hy => by rcases mem_ranM.mp hy with ⟨β, hβ⟩; exact (opairM_mem_prodM.mp (hFfn.1 _ hβ)).2⟩
  subst hRFeq
  have hAag : ∀ β : M, β ∈ₘ α → (Aux ⬝ₘ β) = stepAuxM (levelM β) (levelOrderM β) := fun β hβα => by
    have hβ_ord := isOrdinalM_mem hα hβα
    have hβs : β ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr hβα)
    rcases hsucc β hβα with ⟨pr2, hpr2F, β', p2, rfl, _, p1, _, hp1F, A, _, hAF, L1, W1, hp1eq,
      L2, W2, _, hsw⟩
    have hp1app : (wolSeqF α ⬝ₘ β) = p1 := appM_eq_of_mem hFfn ((realize_memOpairD _ _ _).mp (by
      convert hp1F using 1; funext k; fin_cases k <;> rfl))
    have hAapp : (Aux ⬝ₘ β) = A := appM_eq_of_mem hAfn ((realize_memOpairD _ _ _).mp (by
      convert hAF using 1; funext k; fin_cases k <;> rfl))
    have hL1W1 : opairM L1 W1 = opairM (levelM β) (levelOrderM β) :=
      hp1eq.symm.trans (hp1app.symm.trans ((wolSeqF_app hβs).trans (LWO_M_eq_opair hβ_ord)))
    rcases opairM_inj hL1W1 with ⟨rfl, rfl⟩
    have hAeq := (stepWitD_unique_full (by
      convert hsw using 1; funext k; fin_cases k <;> rfl)).2.2.2
    exact hAapp.trans hAeq
  have hAeq : Aux = wolSeqAux α := by
    have hA2 := wolSeqAux_isFunc α
    refine extM fun pr => ⟨fun hpr => ?_, fun hpr => ?_⟩
    · rcases mem_prodM.mp (hAfn.1 pr hpr) with ⟨β, hβ, v, _, rfl⟩
      have hv : v = (wolSeqAux α ⬝ₘ β) := ((appM_eq_of_mem hAfn hpr).symm.trans (hAag β hβ)).trans
        (wolSeqAux_app hβ).symm
      rw [hv]; exact opairM_appM_mem hA2 hβ
    · rcases mem_prodM.mp (hA2.1 pr hpr) with ⟨β, hβ, v, _, rfl⟩
      have hv : v = (Aux ⬝ₘ β) := ((appM_eq_of_mem hA2 hpr).symm.trans (wolSeqAux_app hβ)).trans
        (hAag β hβ).symm
      rw [hv]; exact opairM_appM_mem hAfn hβ
  subst hAeq
  have hRAeq : RAux = ranM (wolSeqAux α) := extM fun y => ⟨fun hy => by
    rcases hRAux y hy with ⟨β, _, hβm⟩
    exact mem_ranM.mpr ⟨β, (realize_memOpairD _ _ _).mp (by
      convert hβm using 1; funext k; fin_cases k <;> rfl)⟩,
    fun hy => by rcases mem_ranM.mp hy with ⟨β, hβ⟩; exact (opairM_mem_prodM.mp (hAfn.1 _ hβ)).2⟩
  exact ⟨hα, rfl, rfl, rfl, rfl, hRAeq⟩

lemma wolSeqWitD_realize {α : M} (hα : IsOrdinalM α) :
    wolSeqWitD.Realize Empty.elim ![α, omegaM M, wolSeqF α, ranM (wolSeqF α), wolSeqAux α, ranM
      (wolSeqAux α)] := by
  have hFfn := wolSeqF_isFunc α
  have hAfn := wolSeqAux_isFunc α
  simp only [wolSeqWitD, BoundedFormula.realize_inf, realize_ballF, realize_bexF, realize_bexPairF,
    BoundedFormula.realize_sup, BoundedFormula.realize_imp, realize_memF, realize_eqF,
    realize_relabelVars]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · convert (realize_isOrdinalD α).mpr hα using 1; funext k; fin_cases k; rfl
  · convert (realize_isOmegaD (omegaM M)).mpr rfl using 1; funext k; fin_cases k; rfl
  · intro pr hpr
    rcases mem_prodM.mp (hFfn.1 pr hpr) with ⟨β, hβ, v, hv, rfl⟩
    exact ⟨β, v, rfl, (mem_succOrdM.mp hβ).symm, hv⟩
  · intro pr1 hpr1 pr2 hpr2
    rcases mem_prodM.mp (hFfn.1 pr1 hpr1) with ⟨a1, _, b1, _, rfl⟩
    rcases mem_prodM.mp (hFfn.1 pr2 hpr2) with ⟨a2, _, b2, _, rfl⟩
    exact ⟨a1, b1, rfl, a2, b2, rfl, fun h => by
      have ha : a1 = a2 := h; subst ha
      exact (appM_eq_of_mem hFfn hpr1).symm.trans (appM_eq_of_mem hFfn hpr2)⟩
  · intro β hβα
    have hβs : β ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr hβα)
    refine ⟨wolSeqF α ⬝ₘ β, appM_mem hFfn hβs, ?_⟩
    convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hFfn hβs) using 1
    funext k; fin_cases k <;> rfl
  · have hαs : α ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inl rfl)
    refine ⟨wolSeqF α ⬝ₘ α, appM_mem hFfn hαs, ?_⟩
    convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hFfn hαs) using 1
    funext k; fin_cases k <;> rfl
  · intro v hv
    rcases mem_ranM.mp hv with ⟨β, hβ⟩
    exact ⟨opairM β v, hβ, β, v, rfl, rfl⟩
  · convert (realize_isFuncD _ _ _).mpr hAfn using 1; funext k; fin_cases k <;> rfl
  · intro y hy
    rcases mem_ranM.mp hy with ⟨β, hβ⟩
    refine ⟨β, (opairM_mem_prodM.mp (hAfn.1 _ hβ)).1, ?_⟩
    convert (realize_memOpairD _ _ _).mpr hβ using 1; funext k; fin_cases k <;> rfl
  · have h0s : emptyM M ∈ₘ succOrdM α := by
      rcases ord_trichotomy isOrdinalM_empty hα with hlt | heq | hgt
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
      · exact (notMem_emptyM α hgt).elim
    refine ⟨emptyM M, mem_omegaM_zero,
      by convert (realize_emptyD (emptyM M)).mpr rfl using 1; funext k; fin_cases k; rfl,
      wolSeqF α ⬝ₘ emptyM M, appM_mem hFfn h0s,
      by
        convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hFfn h0s) using 1
        funext k; fin_cases k <;> rfl,
      emptyM M, emptyM M, (wolSeqF_app h0s).trans LWO_M_zero,
      by convert (realize_emptyD (emptyM M)).mpr rfl using 1; funext k; fin_cases k; rfl,
      by convert (realize_emptyD (emptyM M)).mpr rfl using 1; funext k; fin_cases k; rfl⟩
  · intro β hβα
    have hβ_ord := isOrdinalM_mem hα hβα
    have hβs : β ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inr hβα)
    have hsβs : succOrdM β ∈ₘ succOrdM α := by
      rcases ord_trichotomy (isOrdinalM_succ hβ_ord) hα with hlt | heq | hgt
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
      · rcases mem_succOrdM.mp hgt with hba | hlt
        · rw [hba] at hβα; exact (mem_irreflM β hβα).elim
        · exact (mem_irreflM β (hβ_ord.1 α hlt β hβα)).elim
    refine ⟨opairM (succOrdM β) (wolSeqF α ⬝ₘ succOrdM β), opairM_appM_mem hFfn hsβs,
      succOrdM β, wolSeqF α ⬝ₘ succOrdM β, rfl,
      by convert (realize_succOrdD (succOrdM β) β).mpr rfl using 1; funext k; fin_cases k <;> rfl,
      wolSeqF α ⬝ₘ β, appM_mem hFfn hβs,
      by
        convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hFfn hβs) using 1
        funext k; fin_cases k <;> rfl,
      wolSeqAux α ⬝ₘ β, appM_mem hAfn hβα,
      by
        convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hAfn hβα) using 1
        funext k; fin_cases k <;> rfl,
      levelM β, levelOrderM β, (wolSeqF_app hβs).trans (LWO_M_eq_opair hβ_ord),
      levelM (succOrdM β), levelOrderM (succOrdM β), (wolSeqF_app hsβs).trans (LWO_M_eq_opair
        (isOrdinalM_succ hβ_ord)), ?_⟩
    convert stepWitD_realize (levelM β) (levelOrderM β) using 1
    funext k
    match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => exact L_M_succ hβ_ord
    | ⟨4, _⟩ => exact woL_M_succ hβ_ord
    | ⟨5, _⟩ => exact wolSeqAux_app hβα
  · intro pr hpr
    rcases mem_prodM.mp (hFfn.1 pr hpr) with ⟨μ, hμs, p, _, rfl⟩
    have hpeq : p = levelWithOrderM μ := (appM_eq_of_mem hFfn hpr).symm.trans (wolSeqF_app hμs)
    refine ⟨μ, p, rfl, fun hlim => ?_⟩
    have hμ : IsLimitOrdM μ := (realize_isLimitOrdD μ).mp (by
      convert hlim using 1
      funext k; fin_cases k; rfl)
    refine ⟨levelM μ, levelOrderM μ, hpeq.trans (LWO_M_eq_opair hμ.1), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro x hx
      have hx' : x ∈ₘ levelM μ := hx
      rw [L_M_limit hμ, mem_sUnionM] at hx'
      rcases hx' with ⟨S, hS, hxS⟩; rcases (mem_imageM defFn1_L_M).mp hS with ⟨β, hβμ, rfl⟩
      have hβs : β ∈ₘ succOrdM α := (isOrdinalM_succ hα).1 μ hμs β hβμ
      refine ⟨β, hβμ, wolSeqF α ⬝ₘ β, appM_mem hFfn hβs,
        by
          convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hFfn hβs) using 1
          funext k; fin_cases k <;> rfl,
        levelM β, levelOrderM β, (wolSeqF_app hβs).trans (LWO_M_eq_opair (isOrdinalM_mem hμ.1
          hβμ)), hxS⟩
    · intro β hβμ q _ hqF
      have hβs : β ∈ₘ succOrdM α := (isOrdinalM_succ hα).1 μ hμs β hβμ
      have hqapp : q = levelWithOrderM β := (appM_eq_of_mem hFfn ((realize_memOpairD _ _ _).mp (by
        convert hqF using 1; funext k; fin_cases k <;> rfl))).symm.trans (wolSeqF_app hβs)
      refine ⟨levelM β, levelOrderM β, hqapp.trans (LWO_M_eq_opair (isOrdinalM_mem hμ.1 hβμ)), ?_⟩
      convert (realize_subD (levelM β) (levelM μ)).mpr (L_M_mono (isOrdinalM_mem hμ.1 hβμ) hμ.1
        (hμ.1.1 β hβμ)) using 1
      funext k; fin_cases k <;> rfl
    · intro x hx
      rcases (mem_woL_M_limit hμ).mp hx with ⟨β, hβμ, hxβ⟩
      have hβs : β ∈ₘ succOrdM α := (isOrdinalM_succ hα).1 μ hμs β hβμ
      refine ⟨β, hβμ, wolSeqF α ⬝ₘ β, appM_mem hFfn hβs,
        by
          convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hFfn hβs) using 1
          funext k; fin_cases k <;> rfl,
        levelM β, levelOrderM β, (wolSeqF_app hβs).trans (LWO_M_eq_opair (isOrdinalM_mem hμ.1
          hβμ)), hxβ⟩
    · intro β hβμ q _ hqF
      have hβs : β ∈ₘ succOrdM α := (isOrdinalM_succ hα).1 μ hμs β hβμ
      have hqapp : q = levelWithOrderM β := (appM_eq_of_mem hFfn ((realize_memOpairD _ _ _).mp (by
        convert hqF using 1; funext k; fin_cases k <;> rfl))).symm.trans (wolSeqF_app hβs)
      refine ⟨levelM β, levelOrderM β, hqapp.trans (LWO_M_eq_opair (isOrdinalM_mem hμ.1 hβμ)), ?_⟩
      convert (realize_subD (levelOrderM β) (levelOrderM μ)).mpr (woL_M_mono hμ.1 hβμ) using 1
      funext k; fin_cases k <;> rfl

private lemma InL_ran_of_pairs {G : M} (hGL : InL G)
    (hGpr : ∀ pr : M, pr ∈ₘ G → ∃ a b : M, pr = opairM a b) : InL (ranM G) := by
  let sndD : ZFCLanguage.BoundedFormula Empty 2 := bexPairF 0 (eqF 3 1)
  have hsndD : IsDelta0 sndD := isDelta0_bexPairF 0 (IsDelta0.eqF 3 1)
  rcases InL_rep_delta0 (n := 0) hsndD hGL Fin.elim0 (fun i => i.elim0)
    (fun pr hpr y1 y2 _ _ hy1 hy2 => by
      rcases hGpr pr hpr with ⟨a, b, rfl⟩
      simp only [sndD, realize_bexPairF, realize_eqF] at hy1 hy2
      rcases hy1 with ⟨a1, b1, h1, he1⟩; rcases hy2 with ⟨a2, b2, h2, he2⟩
      rcases opairM_inj h1 with ⟨_, hb1⟩; rcases opairM_inj h2 with ⟨_, hb2⟩
      exact (he1.symm.trans hb1.symm).trans (he2.symm.trans hb2.symm).symm) with ⟨R, hRL,
        hRspec⟩
  have hReq : R = ranM G := extM fun y => by
    rw [hRspec, mem_ranM]
    constructor
    · rintro ⟨_, pr, hprG, hy⟩
      simp only [sndD, realize_bexPairF, realize_eqF] at hy
      rcases hy with ⟨a, b, hpeq, hby⟩
      have hby' : b = y := hby
      exact ⟨a, by rw [← hby', ← hpeq]; exact hprG⟩
    · rintro ⟨a, haG⟩
      have hpL : InL (opairM a y) := InL_trans hGL haG
      have hyL : InL y := InL_trans (InL_trans hpL (mem_pairM.mpr (Or.inr rfl)))
        (mem_pairM.mpr (Or.inr rfl))
      exact ⟨hyL, opairM a y, haG, by simp only [sndD, realize_bexPairF, realize_eqF]; exact
        ⟨a, y, rfl, rfl⟩⟩
  exact hReq ▸ hRL

private lemma InL_wolSeq_limit {β : M} (hμ : IsLimitOrdM β)
    (hih : ∀ γ : M, γ ∈ₘ β →
      InL (wolSeqF γ) ∧ InL (ranM (wolSeqF γ)) ∧ InL (wolSeqAux γ) ∧ InL (ranM (wolSeqAux γ))) :
    InL (wolSeqF β) ∧ InL (ranM (wolSeqF β)) ∧ InL (wolSeqAux β) ∧ InL (ranM (wolSeqAux β)) := by
  have hω : InL (omegaM M) := InL_of_ord omegaM_isOrdinal
  have hβL : InL β := InL_of_ord hμ.1
  -- Δ₀ formula `packD` (vars `0=ω, 1=γ, 2=pack`): `pack = (F, (RF, (Aux, RAux)))` satisfying
  -- `wolSeqWitD`!
  let packD : ZFCLanguage.BoundedFormula Empty 3 :=
    bexPairF 2 (bexPairF 4 (bexPairF 6 (relabelVars ![1, 0, 3, 5, 7, 8] wolSeqWitD)))
  have hpackD : IsDelta0 packD :=
    isDelta0_bexPairF 2 (isDelta0_bexPairF 4 (isDelta0_bexPairF 6 (IsDelta0.relabel _
      isDelta0_wolSeqWitD)))
  have hpack_iff : ∀ γ pk : M, γ ∈ₘ β →
      (packD.Realize Empty.elim ![omegaM M, γ, pk] ↔
        pk = opairM (wolSeqF γ) (opairM (ranM (wolSeqF γ)) (opairM (wolSeqAux γ) (ranM
          (wolSeqAux γ))))) := by
    intro γ pk hγβ
    simp only [packD, realize_bexPairF, realize_relabelVars]
    constructor
    · rintro ⟨F, p1, h1, RF, p2, h2, Aux, RAux, h3, hw⟩
      obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := wolSeqWitD_unique (α := γ) (ω := omegaM M)
        (F := F) (RF := RF) (Aux := Aux) (RAux := RAux) (by
        convert hw using 1; funext k; fin_cases k <;> rfl)
      have h1' : pk = opairM (wolSeqF γ) p1 := h1
      have h2' : p1 = opairM (ranM (wolSeqF γ)) p2 := h2
      have h3' : p2 = opairM (wolSeqAux γ) (ranM (wolSeqAux γ)) := h3
      rw [h1', h2', h3']
    · rintro rfl
      refine ⟨wolSeqF γ, _, rfl, ranM (wolSeqF γ), _, rfl, wolSeqAux γ, ranM (wolSeqAux γ),
        rfl, ?_⟩
      convert wolSeqWitD_realize (isOrdinalM_mem hμ.1 hγβ) using 1
      funext k; fin_cases k <;> rfl
  rcases InL_rep_delta0 (n := 1) hpackD hβL ![omegaM M] (fun i => by fin_cases i; exact hω)
    (fun γ hγ y1 y2 _ _ hy1 hy2 =>
      ((hpack_iff γ y1 hγ).mp (by convert hy1 using 1; funext k; fin_cases k <;> rfl)).trans
      ((hpack_iff γ y2 hγ).mp (by convert hy2 using 1; funext k; fin_cases k <;> rfl)).symm)
    with ⟨Packs, hPacksL, hPacksSpec⟩
  have hmem_Packs : ∀ γ : M, γ ∈ₘ β →
      opairM (wolSeqF γ) (opairM (ranM (wolSeqF γ)) (opairM (wolSeqAux γ) (ranM
        (wolSeqAux γ)))) ∈ₘ Packs := fun γ hγ => by
    obtain ⟨h1, h2, h3, h4⟩ := hih γ hγ
    refine (hPacksSpec _).mpr ⟨InL_opair h1 (InL_opair h2 (InL_opair h3 h4)), γ, hγ, ?_⟩
    convert (hpack_iff γ _ hγ).mpr rfl using 1; funext k; fin_cases k <;> rfl
  -- Project `F_γ` from each pack via `InL_rep_delta0` → `sUnionM` gives `F_lim := {(γ,
  -- levelWithOrderM
  -- γ) | γ ∈ β} ∈ InL`!
  let fstD : ZFCLanguage.BoundedFormula Empty 2 := bexPairF 0 (eqF 2 1)
  have hfstD : IsDelta0 fstD := isDelta0_bexPairF 0 (IsDelta0.eqF 2 1)
  rcases InL_rep_delta0 (n := 0) hfstD hPacksL Fin.elim0 (fun i => i.elim0)
    (fun pk _ y1 y2 _ _ hy1 hy2 => by
      simp only [fstD, realize_bexPairF, realize_eqF] at hy1 hy2
      rcases hy1 with ⟨a1, b1, h1, ha1⟩; rcases hy2 with ⟨a2, b2, h2, ha2⟩
      rcases opairM_inj (h1.symm.trans h2) with ⟨rfl, rfl⟩; exact ha1.symm.trans ha2) with
        ⟨Fs, hFsL, hFsSpec⟩
  have hFlimL : InL (sUnionM Fs) := InL_sUnion hFsL
  -- Project `Aux_γ` from each pack (`fst (snd (snd pk))`) via `InL_rep_delta0` → `sUnionM`
  -- gives `wolSeqAux β ∈ InL`!
  let auxProjD : ZFCLanguage.BoundedFormula Empty 2 :=
    bexPairF 0 (bexPairF 3 (bexPairF 5 (eqF 6 1)))
  have hauxProjD : IsDelta0 auxProjD :=
    isDelta0_bexPairF 0 (isDelta0_bexPairF 3 (isDelta0_bexPairF 5 (IsDelta0.eqF 6 1)))
  rcases InL_rep_delta0 (n := 0) hauxProjD hPacksL Fin.elim0 (fun i => i.elim0)
    (fun pk _ y1 y2 _ _ hy1 hy2 => by
      simp only [auxProjD, realize_bexPairF, realize_eqF] at hy1 hy2
      rcases hy1 with ⟨_, p1, h1, _, p2, h2, a1, _, h3, e1⟩
      rcases hy2 with ⟨_, q1, k1, _, q2, k2, a2, _, k3, e2⟩
      rcases opairM_inj (h1.symm.trans k1) with ⟨rfl, rfl⟩
      rcases opairM_inj (h2.symm.trans k2) with ⟨rfl, rfl⟩
      rcases opairM_inj (h3.symm.trans k3) with ⟨rfl, rfl⟩
      exact e1.symm.trans e2) with ⟨As, hAsL, hAsSpec⟩
  have hAβ_eq : sUnionM As = wolSeqAux β := extM fun pr => by
    rw [mem_sUnionM]
    constructor
    · rintro ⟨A, hA, hprA⟩
      rcases ((hAsSpec A).mp hA).2 with ⟨pk, hpk, hproj⟩
      rcases ((hPacksSpec pk).mp hpk).2 with ⟨γ, hγβ, hpkd⟩
      have hpkeq := (hpack_iff γ pk hγβ).mp (by
        convert hpkd using 1
        funext k; fin_cases k <;> rfl)
      subst hpkeq
      simp only [auxProjD, realize_bexPairF, realize_eqF] at hproj
      rcases hproj with ⟨_, _, h1, _, _, h2, a1, _, h3, ha1⟩
      rcases opairM_inj h1 with ⟨rfl, rfl⟩
      rcases opairM_inj h2 with ⟨rfl, rfl⟩
      rcases opairM_inj h3 with ⟨rfl, rfl⟩
      have hAeq : A = wolSeqAux γ := ha1.symm
      rw [hAeq] at hprA
      rcases mem_prodM.mp ((wolSeqAux_isFunc γ).1 pr hprA) with ⟨δ, hδγ, v, _, rfl⟩
      have hδβ : δ ∈ₘ β := hμ.1.1 γ hγβ δ hδγ
      have hv : v = stepAuxM (levelM δ) (levelOrderM δ) := (appM_eq_of_mem (wolSeqAux_isFunc γ)
        hprA).symm.trans (wolSeqAux_app hδγ)
      rw [hv, ← wolSeqAux_app hδβ]; exact opairM_appM_mem (wolSeqAux_isFunc β) hδβ
    · intro hpr
      rcases mem_prodM.mp ((wolSeqAux_isFunc β).1 pr hpr) with ⟨δ, hδβ, v, _, rfl⟩
      have hv : v = stepAuxM (levelM δ) (levelOrderM δ) := (appM_eq_of_mem (wolSeqAux_isFunc β)
        hpr).symm.trans (wolSeqAux_app hδβ)
      obtain ⟨γ, hγβ, hδγ⟩ := hμ.2.2 δ hδβ
      refine ⟨wolSeqAux γ, (hAsSpec _).mpr ⟨(hih γ hγβ).2.2.1, _, hmem_Packs γ hγβ, ?_⟩, ?_⟩
      · simp only [auxProjD, realize_bexPairF, realize_eqF]
        exact ⟨wolSeqF γ, _, rfl, ranM (wolSeqF γ), _, rfl, wolSeqAux γ, ranM (wolSeqAux γ),
          rfl, rfl⟩
      · rw [hv, ← wolSeqAux_app hδγ]; exact opairM_appM_mem (wolSeqAux_isFunc γ) hδγ
  have hAβL : InL (wolSeqAux β) := hAβ_eq ▸ InL_sUnion hAsL
  -- Check `sUnionM Fs = {(δ, levelWithOrderM δ) | δ ∈ β}`:
  have hFlim_mem : ∀ pr : M, pr ∈ₘ sUnionM Fs ↔ ∃ δ : M, δ ∈ₘ β ∧ pr =
    opairM δ (levelWithOrderM δ) :=
    fun pr => by
    rw [mem_sUnionM]
    constructor
    · rintro ⟨Fγ, hFγ, hprF⟩
      rcases ((hFsSpec Fγ).mp hFγ).2 with ⟨pk, hpk, hproj⟩
      rcases ((hPacksSpec pk).mp hpk).2 with ⟨γ, hγβ, hpkd⟩
      have hpkeq := (hpack_iff γ pk hγβ).mp (by
        convert hpkd using 1
        funext k; fin_cases k <;> rfl)
      subst hpkeq
      simp only [fstD, realize_bexPairF, realize_eqF] at hproj
      rcases hproj with ⟨a1, b1, h1, ha1⟩
      rcases opairM_inj h1 with ⟨rfl, rfl⟩
      have hFeq : Fγ = wolSeqF γ := ha1.symm
      subst hFeq
      rcases mem_prodM.mp ((wolSeqF_isFunc γ).1 pr hprF) with ⟨δ, hδs, v, _, rfl⟩
      have hδβ : δ ∈ₘ β := by
        rcases mem_succOrdM.mp hδs with rfl | hδγ
        · exact hγβ
        · exact hμ.1.1 γ hγβ δ hδγ
      have hv : v = levelWithOrderM δ := (appM_eq_of_mem (wolSeqF_isFunc γ) hprF).symm.trans
        (wolSeqF_app hδs)
      exact ⟨δ, hδβ, hv ▸ rfl⟩
    · rintro ⟨δ, hδβ, rfl⟩
      refine ⟨wolSeqF δ, (hFsSpec _).mpr ⟨(hih δ hδβ).1, _, hmem_Packs δ hδβ, ?_⟩, ?_⟩
      · simp only [fstD, realize_bexPairF, realize_eqF]; exact ⟨wolSeqF δ, _, rfl, rfl⟩
      · have hδs : δ ∈ₘ succOrdM δ := mem_succOrdM.mpr (Or.inl rfl)
        rw [← wolSeqF_app hδs]; exact opairM_appM_mem (wolSeqF_isFunc δ) hδs
  -- Now `ranM (sUnionM Fs) = {levelWithOrderM δ | δ ∈ β} ∈ InL`, so `levelM β, levelOrderM β ∈
  -- InL`!
  have hRanFlimL : InL (ranM (sUnionM Fs)) :=
    InL_ran_of_pairs hFlimL fun pr hpr => by rcases (hFlim_mem pr).mp hpr with ⟨δ, _, rfl⟩; exact
      ⟨δ, levelWithOrderM δ, rfl⟩
  have hLβL : InL (levelM β) := ⟨succOrdM β, isOrdinalM_succ hμ.1, L_M_mem_succ hμ.1⟩
  -- Project `snd (levelWithOrderM δ) = levelOrderM δ` from `ranM (sUnionM Fs)` via
  -- `InL_rep_delta0` →
  -- `sUnionM = levelOrderM β ∈ InL`!
  let sndD : ZFCLanguage.BoundedFormula Empty 2 := bexPairF 0 (eqF 3 1)
  have hsndD : IsDelta0 sndD := isDelta0_bexPairF 0 (IsDelta0.eqF 3 1)
  rcases InL_rep_delta0 (n := 0) hsndD hRanFlimL Fin.elim0 (fun i => i.elim0)
    (fun p _ y1 y2 _ _ hy1 hy2 => by
      simp only [sndD, realize_bexPairF, realize_eqF] at hy1 hy2
      rcases hy1 with ⟨a1, b1, h1, he1⟩; rcases hy2 with ⟨a2, b2, h2, he2⟩
      rcases opairM_inj (h1.symm.trans h2) with ⟨rfl, rfl⟩; exact he1.symm.trans he2) with
        ⟨Ws, hWsL, hWsSpec⟩
  have hWβ_eq : sUnionM Ws = levelOrderM β := extM fun x => by
    rw [mem_sUnionM, mem_woL_M_limit hμ]
    constructor
    · rintro ⟨W, hW, hxW⟩
      rcases ((hWsSpec W).mp hW).2 with ⟨p, hp, hproj⟩
      rcases mem_ranM.mp hp with ⟨δ, hδp⟩
      rcases (hFlim_mem _).mp hδp with ⟨δ', hδ'β, hop⟩
      rcases opairM_inj hop with ⟨hδeq, hpeq⟩
      rw [hpeq, LWO_M_eq_opair (isOrdinalM_mem hμ.1 hδ'β)] at hproj
      simp only [sndD, realize_bexPairF, realize_eqF] at hproj
      rcases hproj with ⟨a1, b1, h1, hb1⟩
      rcases opairM_inj h1 with ⟨rfl, rfl⟩
      have hb1' : levelOrderM δ' = W := hb1
      exact ⟨δ', hδ'β, hb1'.symm ▸ hxW⟩
    · rintro ⟨δ, hδβ, hxδ⟩
      have hp_in : levelWithOrderM δ ∈ₘ ranM (sUnionM Fs) :=
        mem_ranM.mpr ⟨δ, (hFlim_mem _).mpr ⟨δ, hδβ, rfl⟩⟩
      have hpL : InL (levelWithOrderM δ) := InL_trans hRanFlimL hp_in
      have hWδL : InL (levelOrderM δ) := by
        rw [LWO_M_eq_opair (isOrdinalM_mem hμ.1 hδβ)] at hpL
        exact InL_trans (InL_trans hpL (mem_pairM.mpr (Or.inr rfl))) (mem_pairM.mpr
          (Or.inr rfl))
      refine ⟨levelOrderM δ, (hWsSpec _).mpr ⟨hWδL, levelWithOrderM δ, hp_in, ?_⟩, hxδ⟩
      rw [LWO_M_eq_opair (isOrdinalM_mem hμ.1 hδβ)]
      simp only [sndD, realize_bexPairF, realize_eqF]; exact ⟨levelM δ, levelOrderM δ, rfl, rfl⟩
  have hWβL : InL (levelOrderM β) := hWβ_eq ▸ InL_sUnion hWsL
  have hFβ_eq : wolSeqF β = insertM (opairM β (opairM (levelM β) (levelOrderM β))) (sUnionM Fs)
    := extM
    fun pr => by
    rw [mem_insertM, hFlim_mem]
    constructor
    · intro hpr
      rcases mem_prodM.mp ((wolSeqF_isFunc β).1 pr hpr) with ⟨δ, hδs, v, _, rfl⟩
      have hv : v = levelWithOrderM δ := (appM_eq_of_mem (wolSeqF_isFunc β) hpr).symm.trans
        (wolSeqF_app
        hδs)
      rcases mem_succOrdM.mp hδs with rfl | hδβ
      · left; rw [hv, LWO_M_eq_opair hμ.1]
      · right; exact ⟨δ, hδβ, hv ▸ rfl⟩
    · rintro (rfl | ⟨δ, hδβ, rfl⟩)
      · have hβs : β ∈ₘ succOrdM β := mem_succOrdM.mpr (Or.inl rfl)
        rw [← LWO_M_eq_opair hμ.1, ← wolSeqF_app hβs]; exact opairM_appM_mem (wolSeqF_isFunc
          β) hβs
      · have hδs : δ ∈ₘ succOrdM β := mem_succOrdM.mpr (Or.inr hδβ)
        rw [← wolSeqF_app hδs]; exact opairM_appM_mem (wolSeqF_isFunc β) hδs
  have hFβL : InL (wolSeqF β) := hFβ_eq ▸ InL_insert (InL_opair hβL (InL_opair hLβL hWβL))
    hFlimL
  refine ⟨hFβL, ?_, hAβL, ?_⟩
  · apply InL_ran_of_pairs hFβL
    intro pr hpr
    rcases mem_prodM.mp ((wolSeqF_isFunc _).1 pr hpr) with ⟨a, _, b, _, rfl⟩
    exact ⟨a, b, rfl⟩
  · apply InL_ran_of_pairs hAβL
    intro pr hpr
    rcases mem_prodM.mp ((wolSeqAux_isFunc _).1 pr hpr) with ⟨a, _, b, _, rfl⟩
    exact ⟨a, b, rfl⟩

/-- For every ordinal `α`, the canonical sequence witness
`(wolSeqF α, ranM (wolSeqF α), wolSeqAux α, ranM (wolSeqAux α))` lies in `InL`! -/
lemma InL_wolSeq {α : M} (hα : IsOrdinalM α) :
    InL (wolSeqF α) ∧ InL (ranM (wolSeqF α)) ∧ InL (wolSeqAux α) ∧ InL (ranM (wolSeqAux α)) := by
  -- Define the `Def1` predicate `h0 β : ∃ F RF Aux RAux ω, wolSeqWitD(β,ω,F,RF,Aux,RAux) ∧ all
  -- InL`:
  let φ : ZFCLanguage.BoundedFormula Empty 5 := ∃' (relabelVars ![0, 5, 1, 2, 3, 4] wolSeqWitD)
  have h4 : Definable M (fun xs : Fin 5 → M =>
      (∃ ω, wolSeqWitD.Realize Empty.elim ![xs 0, ω, xs 1, xs 2, xs 3, xs 4]) ∧
      InL (xs 1) ∧ InL (xs 2) ∧ InL (xs 3) ∧ InL (xs 4)) := by
    have hφ : Definable M (fun xs : Fin 5 → M => ∃ ω, wolSeqWitD.Realize Empty.elim ![xs 0, ω,
      xs 1, xs 2, xs 3, xs 4]) :=
      (Definable.of_boundedFormula (M := M) φ).iff_of_equiv fun xs => by
        simp only [φ, BoundedFormula.realize_ex, realize_relabelVars]
        refine exists_congr fun ω => ?_
        apply Iff.of_eq; congr 1; funext k; fin_cases k <;> rfl
    exact hφ.and
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![1] : Fin 1 →
        Fin 5)) def1_InL)).and
       ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![2] : Fin 1 →
         Fin 5)) def1_InL)).and
        ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![3] : Fin 1 →
          Fin 5)) def1_InL)).and
         (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![4] : Fin 1 →
           Fin 5)) def1_InL)))))
  have h3 : Definable M (fun xs : Fin 4 → M => ∃ RAux, (∃ ω, wolSeqWitD.Realize Empty.elim ![xs 0,
    ω, xs 1, xs 2, xs 3, RAux]) ∧
      InL (xs 1) ∧ InL (xs 2) ∧ InL (xs 3) ∧ InL RAux) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h2 : Def3 M (fun β F RF => ∃ Aux RAux, (∃ ω, wolSeqWitD.Realize Empty.elim ![β, ω, F, RF,
    Aux, RAux]) ∧
      InL F ∧ InL RF ∧ InL Aux ∧ InL RAux) :=
    (Definable.ex h3).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h0 : Def1 M (fun β => ∃ F RF Aux RAux, (∃ ω, wolSeqWitD.Realize Empty.elim ![β, ω, F, RF,
    Aux, RAux]) ∧
      InL F ∧ InL RF ∧ InL Aux ∧ InL RAux) :=
    Def1.ex_of_def2 (Def2.ex_of_def3 h2)
  have hmain : ∃ F RF Aux RAux, (∃ ω, wolSeqWitD.Realize Empty.elim ![α, ω, F, RF, Aux, RAux]) ∧
      InL F ∧ InL RF ∧ InL Aux ∧ InL RAux := by
    refine ord_ind h0 (fun β hβ ih => ?_) α hα
    -- Helper: extract the `InL` tuple for any `γ ∈ β` from `ih`:
    have hih : ∀ γ : M, γ ∈ₘ β →
        InL (wolSeqF γ) ∧ InL (ranM (wolSeqF γ)) ∧ InL (wolSeqAux γ) ∧ InL (ranM (wolSeqAux γ)) :=
          fun γ hγ => by
      rcases ih γ hγ with ⟨F, RF, Aux, RAux, ⟨ω, hw⟩, hFL, hRFL, hAL, hRAL⟩
      obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := wolSeqWitD_unique hw
      exact ⟨hFL, hRFL, hAL, hRAL⟩
    have hgoal_of : InL (wolSeqF β) → InL (ranM (wolSeqF β)) → InL (wolSeqAux β) → InL (ranM
      (wolSeqAux β)) →
        ∃ F RF Aux RAux, (∃ ω, wolSeqWitD.Realize Empty.elim ![β, ω, F, RF, Aux, RAux]) ∧
          InL F ∧ InL RF ∧ InL Aux ∧ InL RAux := fun h1 h2 h3 h4 =>
      ⟨wolSeqF β, ranM (wolSeqF β), wolSeqAux β, ranM (wolSeqAux β), ⟨omegaM M, wolSeqWitD_realize
        hβ⟩, h1, h2, h3, h4⟩
    rcases ord_cases hβ with rfl | ⟨γ, hγ, rfl⟩ | hμ
    · -- Base `β = ∅ₘ`:
      have hF0 : wolSeqF (emptyM M) = singM (opairM (emptyM M) (opairM (emptyM M) (emptyM M))) :=
        extM fun pr => by
        rw [mem_singM]
        constructor
        · intro hpr
          rcases mem_prodM.mp ((wolSeqF_isFunc (emptyM M)).1 pr hpr) with ⟨δ, hδ, v, _, rfl⟩
          have hδ0 : δ = emptyM M := (mem_succOrdM.mp hδ).elim id fun h => (notMem_emptyM δ h).elim
          subst hδ0
          have hv : v = opairM (emptyM M) (emptyM M) :=
            ((appM_eq_of_mem (wolSeqF_isFunc (emptyM M)) hpr).symm.trans (wolSeqF_app hδ)).trans
              LWO_M_zero
          rw [hv]
        · rintro rfl
          have h0s : emptyM M ∈ₘ succOrdM (emptyM M) := mem_succOrdM.mpr (Or.inl rfl)
          rw [← LWO_M_zero, ← wolSeqF_app h0s]; exact opairM_appM_mem (wolSeqF_isFunc
            (emptyM M)) h0s
      have hA0 : wolSeqAux (emptyM M) = emptyM M := extM fun pr => by
        simp only [notMem_emptyM, iff_false]
        intro hpr
        rcases mem_prodM.mp ((wolSeqAux_isFunc (emptyM M)).1 pr hpr) with ⟨δ, hδ, _, _, _⟩
        exact notMem_emptyM δ hδ
      have hF0L : InL (wolSeqF (emptyM M)) := by rw [hF0]; exact InL_sing (InL_opair InL_empty
        (InL_opair InL_empty InL_empty))
      have hA0L : InL (wolSeqAux (emptyM M)) := by rw [hA0]; exact InL_empty
      exact hgoal_of hF0L
        (InL_ran_of_pairs hF0L fun pr hpr => by
          rcases mem_prodM.mp ((wolSeqF_isFunc _).1 pr hpr) with ⟨a, _, b, _, rfl⟩
          exact ⟨a, b, rfl⟩)
        hA0L
        (InL_ran_of_pairs hA0L fun pr hpr => by
          rcases mem_prodM.mp ((wolSeqAux_isFunc _).1 pr hpr) with ⟨a, _, b, _, rfl⟩
          exact ⟨a, b, rfl⟩)
    · -- Successor `β = succOrdM γ`:
      obtain ⟨hFγL, hRFγL, hAγL, _⟩ := hih γ (mem_succOrdM.mpr (Or.inl rfl))
      have hγL : InL γ := InL_of_ord hγ
      have hsγL : InL (succOrdM γ) := InL_of_ord (isOrdinalM_succ hγ)
      have hLWOγ_L : InL (levelWithOrderM γ) := by
        have hγs : γ ∈ₘ succOrdM γ := mem_succOrdM.mpr (Or.inl rfl)
        rw [← wolSeqF_app hγs]; exact InL_trans hRFγL (appM_mem (wolSeqF_isFunc γ) hγs)
      have hLγL : InL (levelM γ) := by
        rw [LWO_M_eq_opair hγ] at hLWOγ_L
        exact InL_trans (InL_trans hLWOγ_L (mem_pairM.mpr (Or.inl rfl))) (mem_singM.mpr rfl)
      have hWγL : InL (levelOrderM γ) := by
        rw [LWO_M_eq_opair hγ] at hLWOγ_L
        exact InL_trans (InL_trans hLWOγ_L (mem_pairM.mpr (Or.inr rfl))) (mem_pairM.mpr
          (Or.inr rfl))
      have hFs_eq : wolSeqF (succOrdM γ) =
          insertM (opairM (succOrdM γ) (opairM (defPowM (levelM γ)) (extendWOM (levelM γ)
            (levelOrderM γ))))
            (wolSeqF γ) :=
        extM fun pr => by
          rw [mem_insertM]
          constructor
          · intro hpr
            rcases mem_prodM.mp ((wolSeqF_isFunc (succOrdM γ)).1 pr hpr) with ⟨δ, hδ, v, _, rfl⟩
            have hv : v = levelWithOrderM δ := (appM_eq_of_mem (wolSeqF_isFunc (succOrdM γ))
              hpr).symm.trans
              (wolSeqF_app hδ)
            rw [hv]
            rcases mem_succOrdM.mp hδ with rfl | hδs
            · left; rw [LWO_M_eq_opair (isOrdinalM_succ hγ), L_M_succ hγ, woL_M_succ hγ]
            · right; rw [← wolSeqF_app hδs]; exact opairM_appM_mem (wolSeqF_isFunc γ) hδs
          · rintro (rfl | hpr)
            · have hs : succOrdM γ ∈ₘ succOrdM (succOrdM γ) := mem_succOrdM.mpr (Or.inl rfl)
              rw [← L_M_succ hγ, ← woL_M_succ hγ, ← LWO_M_eq_opair (isOrdinalM_succ hγ),
                ← wolSeqF_app hs]
              exact opairM_appM_mem (wolSeqF_isFunc (succOrdM γ)) hs
            · rcases mem_prodM.mp ((wolSeqF_isFunc γ).1 pr hpr) with ⟨δ, hδ, v, _, rfl⟩
              have hv : v = levelWithOrderM δ := (appM_eq_of_mem (wolSeqF_isFunc γ) hpr).symm.trans
                (wolSeqF_app hδ)
              have hδ' : δ ∈ₘ succOrdM (succOrdM γ) := mem_succOrdM.mpr (Or.inr hδ)
              rw [hv, ← wolSeqF_app hδ']; exact opairM_appM_mem (wolSeqF_isFunc (succOrdM γ)) hδ'
      have hAs_eq : wolSeqAux (succOrdM γ) =
          insertM (opairM γ (stepAuxM (levelM γ) (levelOrderM γ))) (wolSeqAux γ) :=
        extM fun pr => by
          rw [mem_insertM]
          constructor
          · intro hpr
            rcases mem_prodM.mp ((wolSeqAux_isFunc (succOrdM γ)).1 pr hpr) with ⟨δ, hδ, v, _, rfl⟩
            have hv : v = stepAuxM (levelM δ) (levelOrderM δ) :=
              (appM_eq_of_mem (wolSeqAux_isFunc (succOrdM γ)) hpr).symm.trans (wolSeqAux_app hδ)
            rw [hv]
            rcases mem_succOrdM.mp hδ with rfl | hδγ
            · left; rfl
            · right; rw [← wolSeqAux_app hδγ]; exact opairM_appM_mem (wolSeqAux_isFunc γ) hδγ
          · rintro (rfl | hpr)
            · have hγs : γ ∈ₘ succOrdM γ := mem_succOrdM.mpr (Or.inl rfl)
              rw [← wolSeqAux_app hγs]; exact opairM_appM_mem (wolSeqAux_isFunc (succOrdM γ)) hγs
            · rcases mem_prodM.mp ((wolSeqAux_isFunc γ).1 pr hpr) with ⟨δ, hδ, v, _, rfl⟩
              have hv : v = stepAuxM (levelM δ) (levelOrderM δ) :=
                (appM_eq_of_mem (wolSeqAux_isFunc γ) hpr).symm.trans (wolSeqAux_app hδ)
              have hδ' : δ ∈ₘ succOrdM γ := mem_succOrdM.mpr (Or.inr hδ)
              rw [hv, ← wolSeqAux_app hδ']; exact opairM_appM_mem (wolSeqAux_isFunc (succOrdM γ))
                hδ'
      have hFsL : InL (wolSeqF (succOrdM γ)) :=
        hFs_eq ▸ InL_insert (InL_opair hsγL (InL_opair (InL_defPowM hLγL) (InL_extendWOM hLγL
          hWγL))) hFγL
      have hAsL : InL (wolSeqAux (succOrdM γ)) :=
        hAs_eq ▸ InL_insert (InL_opair hγL (InL_stepAuxM hLγL hWγL)) hAγL
      exact hgoal_of hFsL
        (InL_ran_of_pairs hFsL fun pr hpr => by
          rcases mem_prodM.mp ((wolSeqF_isFunc _).1 pr hpr) with ⟨a, _, b, _, rfl⟩
          exact ⟨a, b, rfl⟩)
        hAsL
        (InL_ran_of_pairs hAsL fun pr hpr => by
          rcases mem_prodM.mp ((wolSeqAux_isFunc _).1 pr hpr) with ⟨a, _, b, _, rfl⟩
          exact ⟨a, b, rfl⟩)
    · obtain ⟨hFβL, hRFβL, hAβL, hRAβL⟩ := InL_wolSeq_limit hμ hih
      exact hgoal_of hFβL hRFβL hAβL hRAβL
  rcases hmain with ⟨F, RF, Aux, RAux, ⟨ω, hw⟩, h1, h2, h3, h4⟩
  obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := wolSeqWitD_unique hw
  exact ⟨h1, h2, h3, h4⟩

/-- For every ordinal `α`, the canonical well-order `levelOrderM α` belongs to `InL`! -/
lemma InL_woL_M {α : M} (hα : IsOrdinalM α) : InL (levelOrderM α) := by
  have hRF := (InL_wolSeq hα).2.1
  have hαs : α ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inl rfl)
  have hLWO : InL (levelWithOrderM α) := by
    rw [← wolSeqF_app hαs]; exact InL_trans hRF (appM_mem (wolSeqF_isFunc α) hαs)
  rw [LWO_M_eq_opair hα] at hLWO
  exact InL_trans (InL_trans hLWO (mem_pairM.mpr (Or.inr rfl))) (mem_pairM.mpr (Or.inr rfl))

/-- `LModel M` satisfies the Axiom of Choice (`axChoice`), choosing the `levelOrderM α`-least
element
of every `a ∈ₘ A` via Δ₀ separation! -/
lemma LModel_models_axChoice : LModel M ⊨ axChoice := by
  rw [axChoice, Sentence.Realize, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_ballF, realize_bexF,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memF, realize_eqF,
    z0, z1, z2, z3, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff]
  intro A hnonempty
  have hUA_L : InL (sUnionM A.val) := InL_sUnion A.property
  rcases hUA_L with ⟨α, hα, hUA_in⟩
  have hUA_sub : sUnionM A.val ⊆ₘ levelM α := L_M_isTransitive hα _ hUA_in
  have hW_L : InL (levelOrderM α) := InL_woL_M hα
  have hWO := woL_M_isWellOrder hα
  -- Separate `C := {(a, x) ∈ A ×ₘ ⋃ A | x ∈ a ∧ ∀ y ∈ a, y = x ∨ (x, y) ∈ levelOrderM α}` via
  -- `InL_sep_delta0`!
  let φ : ZFCLanguage.BoundedFormula Empty 2 :=
    bexPairF 1 (memF 3 2 ⊓ ballF 2 (eqF 4 3 ⊔ relabelVars ![0, 3, 4] memOpairD))
  have hφ : IsDelta0 φ :=
    isDelta0_bexPairF 1 (IsDelta0.and (IsDelta0.memF 3 2)
      (IsDelta0.ball 2 (IsDelta0.or (IsDelta0.eqF 4 3) (IsDelta0.relabel _ isDelta0_memOpairD))))
  rcases InL_sep_delta0 (n := 1) hφ (InL_prod A.property ⟨α, hα, hUA_in⟩) ![levelOrderM α]
    (fun i => by match i with | ⟨0, _⟩ => exact hW_L) with ⟨C, hCL, hCspec⟩
  have hmem_C : ∀ a x : M, opairM a x ∈ₘ C ↔
      a ∈ₘ A.val ∧ x ∈ₘ a ∧ ∀ y : M, y ∈ₘ a → y = x ∨ opairM x y ∈ₘ levelOrderM α := fun a x => by
    rw [hCspec, opairM_mem_prodM]
    constructor
    · rintro ⟨⟨haA, _⟩, hreal⟩
      simp only [φ, realize_bexPairF, BoundedFormula.realize_inf, realize_memF, realize_ballF,
        BoundedFormula.realize_sup, realize_eqF, realize_relabelVars] at hreal
      rcases hreal with ⟨a', x', hop, hxa, hmin⟩
      rcases opairM_inj hop with ⟨rfl, rfl⟩
      refine ⟨haA, hxa, fun y hy => (hmin y hy).imp id fun hlt => ?_⟩
      exact (realize_memOpairD (levelOrderM α) x y).mp (by
        convert hlt using 1
        funext k; fin_cases k <;> rfl)
    · rintro ⟨haA, hxa, hmin⟩
      refine ⟨⟨haA, mem_sUnionM.mpr ⟨a, haA, hxa⟩⟩, ?_⟩
      simp only [φ, realize_bexPairF, BoundedFormula.realize_inf, realize_memF, realize_ballF,
        BoundedFormula.realize_sup, realize_eqF, realize_relabelVars]
      refine ⟨a, x, rfl, hxa, fun y hy => (hmin y hy).imp id fun hlt => ?_⟩
      convert (realize_memOpairD (levelOrderM α) x y).mpr hlt using 1; funext k; fin_cases k <;> rfl
  -- Helper: `opairF` and `memOpairF` in `LModel M` agree with `opairM` in `M`!
  have hop_L : ∀ {n : ℕ} (v : Empty → LModel M) (i j k : Fin n) (xs : Fin n → LModel M),
      (opairF i j k).Realize v xs ↔ (xs i).val = opairM (xs j).val (xs k).val := by
    intro n v i j k xs
    simp only [opairF, pairF, singF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
      realize_memF, realize_eqF, z0, z1, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff]
    constructor
    · rintro ⟨s1, s2, ⟨hs1, hs2⟩, hp⟩
      have hs1_eq : s1.val = singM (xs j).val := extM fun z => by
        rw [mem_singM]; constructor
        · intro hz; exact congrArg Subtype.val ((hs1 ⟨z, InL_trans s1.property hz⟩).mp hz)
        · rintro rfl; exact (hs1 (xs j)).mpr rfl
      have hs2_eq : s2.val = pairM (xs j).val (xs k).val := extM fun z => by
        rw [mem_pairM]; constructor
        · intro hz
          exact ((hs2 ⟨z, InL_trans s2.property hz⟩).mp hz).imp (congrArg Subtype.val)
            (congrArg Subtype.val)
        · rintro (rfl | rfl)
          · exact (hs2 (xs j)).mpr (Or.inl rfl)
          · exact (hs2 (xs k)).mpr (Or.inr rfl)
      exact extM fun z => by
        rw [opairM, mem_pairM, ← hs1_eq, ← hs2_eq]
        constructor
        · intro hz
          exact ((hp ⟨z, InL_trans (xs i).property hz⟩).mp hz).imp (congrArg Subtype.val)
            (congrArg Subtype.val)
        · rintro (rfl | rfl)
          · exact (hp s1).mpr (Or.inl rfl)
          · exact (hp s2).mpr (Or.inr rfl)
    · intro hpeq
      refine ⟨⟨singM (xs j).val, InL_sing (xs j).property⟩,
        ⟨pairM (xs j).val (xs k).val, InL_pair (xs j).property (xs k).property⟩,
        ⟨fun z => by rw [mem_singM, Subtype.ext_iff],
         fun z => by rw [mem_pairM, Subtype.ext_iff, Subtype.ext_iff]⟩,
        fun z => by rw [hpeq, opairM, mem_pairM, Subtype.ext_iff, Subtype.ext_iff]⟩
  have hmemOp_L : ∀ {n : ℕ} (v : Empty → LModel M) (i j k : Fin n) (xs : Fin n → LModel M),
      (memOpairF i j k).Realize v xs ↔ opairM (xs j).val (xs k).val ∈ₘ (xs i).val := by
    intro n v i j k xs
    simp only [memOpairF, realize_bexF, LModel_mem_iff, hop_L, z0, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨fun ⟨p, hp, hpeq⟩ => hpeq ▸ hp, fun hm => ⟨⟨opairM (xs j).val (xs k).val, InL_opair
      (xs j).property (xs k).property⟩, hm, rfl⟩⟩
  refine ⟨⟨C, hCL⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · -- Totality: every `a ∈ₘ A` has its `levelOrderM α`-least element `m ∈ₘ a` paired in `C`!
    intro a haA
    rcases hnonempty a haA with ⟨x₀, hx₀⟩
    have ha_sub : a.val ⊆ₘ levelM α := fun y hy => hUA_sub y (mem_sUnionM.mpr ⟨a.val, haA, hy⟩)
    obtain ⟨m, hma, hmin⟩ := hWO.2.2.2.2 a.val ha_sub ⟨x₀.val, hx₀⟩
    have hmL : InL m := InL_trans a.property hma
    refine ⟨⟨m, hmL⟩, hma, ?_⟩
    rw [hmemOp_L]; exact (hmem_C a.val m).mpr ⟨haA, hma, hmin⟩
  · -- Domain/range: every `p ∈ₘ C` is `opairM a x` with `a ∈ₘ A` and `x ∈ₘ a`!
    intro p hpC
    rcases (hCspec p.val).mp hpC with ⟨hprod, _⟩
    rcases mem_prodM.mp hprod with ⟨a, haA, x, _, hpeq⟩
    have haL : InL a := InL_trans A.property haA
    have hxL : InL x := InL_trans (InL_trans (hpeq ▸ p.property) (mem_pairM.mpr (Or.inr rfl)))
      (mem_pairM.mpr (Or.inr rfl))
    have hxa : x ∈ₘ a := ((hmem_C a x).mp (hpeq ▸ hpC)).2.1
    refine ⟨⟨a, haL⟩, haA, ⟨x, hxL⟩, hxa, ?_⟩
    rw [hop_L]; exact hpeq
  · -- Functionality: `(a, x₁) ∈ C ∧ (a, x₂) ∈ C → x₁ = x₂`!
    intro a _ x1 x2 ⟨h1, h2⟩
    rw [hmemOp_L] at h1 h2
    obtain ⟨haA, hx1, hmin1⟩ := (hmem_C a.val x1.val).mp h1
    obtain ⟨_, hx2, hmin2⟩ := (hmem_C a.val x2.val).mp h2
    apply Subtype.ext
    rcases hmin1 x2.val hx2 with heq | h12
    · exact heq.symm
    · rcases hmin2 x1.val hx1 with heq | h21
      · exact heq
      · have hx1L : x1.val ∈ₘ levelM α := hUA_sub x1.val (mem_sUnionM.mpr ⟨a.val, haA, hx1⟩)
        have hx2L : x2.val ∈ₘ levelM α := hUA_sub x2.val (mem_sUnionM.mpr ⟨a.val, haA, hx2⟩)
        exact (hWO.2.1 x1.val hx1L (hWO.2.2.1 x1.val x2.val x1.val hx1L hx2L hx1L h12 h21)).elim

/-- **Gödel's Inner Model Theorem**: for any `M ⊨ ZFC`, the constructible universe `LModel M`
satisfies all axioms of `ZFC`! -/
theorem LModel_models_ZFC : LModel M ⊨ ZFC := by
  rw [Theory.model_iff]
  intro φ hφ
  rcases hφ with (hcore | ⟨n, ψ, rfl⟩) | ⟨n, ψ, rfl⟩
  · rcases hcore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact LModel_models_axExt
    · exact LModel_models_axEmpty
    · exact LModel_models_axPair
    · exact LModel_models_axUnion
    · exact LModel_models_axPower
    · exact LModel_models_axInf
    · exact LModel_models_axReg
    · exact LModel_models_axChoice
  · exact LModel_models_axSep n ψ
  · exact LModel_models_axRep n ψ

end WolSeqProps

/-! ### 3. Finite Condensation Axioms and the Condensation Lemma -/

/-- `levelExistsSentence`: `∀ α, IsOrdinal α → ∃ ω F RF Aux RAux, wolSeqWitD(α, ω, F, RF, Aux,
RAux)`. -/
def levelExistsSentence : ZFCLanguage.Sentence :=
  ∀' (relabelVars ![0] isOrdinalD ⟹ ∃' (∃' (∃' (∃' (∃' wolSeqWitD)))))

/-- `veqLSentence`: `∀ x, ∃ α ω F RF Aux RAux, wolSeqWitD(α, ω, F, RF, Aux, RAux) ∧ ∃ p ∈ RF, (α,
p) ∈ F
  ∧ ∃ L W, p = (L, W) ∧ x ∈ L`. -/
def veqLSentence : ZFCLanguage.Sentence :=
  ∀' (∃' (∃' (∃' (∃' (∃' (∃'
    (relabelVars ![1, 2, 3, 4, 5, 6] wolSeqWitD ⊓
     bexF 4 (relabelVars ![3, 1, 7] memOpairD ⊓ bexPairF 7 (memF 0 8)))))))))

/-- `successorExistsSentence`: `∀ α, IsOrdinal α → ∃ β, succOrdD β α`. -/
def successorExistsSentence : ZFCLanguage.Sentence :=
  ∀' (relabelVars ![0] isOrdinalD ⟹ ∃' (relabelVars ![1, 0] succOrdD))

/-- `ltLF`: 2-ary formula defining the canonical constructible well-order `LtL x y`:
`∃ α ω F RF Aux RAux, wolSeqWitD(α, ω, F, RF, Aux, RAux) ∧ ∃ p ∈ RF, (α, p) ∈ F ∧ ∃ L W, p = (L,
  W) ∧ (x, y) ∈ W`. -/
def ltLF : ZFCLanguage.BoundedFormula Empty 2 :=
  ∃' (∃' (∃' (∃' (∃' (∃'
    (relabelVars ![2, 3, 4, 5, 6, 7] wolSeqWitD ⊓
     bexF 5 (relabelVars ![4, 2, 8] memOpairD ⊓ bexPairF 8 (relabelVars ![10, 0,
       1] memOpairD))))))))

section CondensationProof

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

private lemma realize_LModel_of_delta0 {n : ℕ} {φ : ZFCLanguage.BoundedFormula Empty n} (hd :
  IsDelta0 φ)
    (v : Empty → LModel M) (xs : Fin n → LModel M) :
    φ.Realize v xs ↔ φ.Realize Empty.elim (fun i => (xs i).val) := by
  have hv : v = Empty.elim := funext fun e => e.elim
  subst hv
  exact (realize_subStructure InL φ xs).trans (hd.abs InL (fun _ _ => InL_trans) _ (fun i =>
    (xs i).property))

lemma LModel_models_σ_L_ex : LModel M ⊨ levelExistsSentence := by
  rw [Sentence.Realize, levelExistsSentence, Formula.Realize, BoundedFormula.realize_all]
  intro α
  rw [BoundedFormula.realize_imp]
  intro hα_ord
  have hα : IsOrdinalM α.val := by
    rw [realize_LModel_of_delta0 (IsDelta0.relabel (![0] : Fin 1 → Fin 1) isDelta0_isOrdinalD)]
      at hα_ord
    rw [realize_relabelVars] at hα_ord
    exact (realize_isOrdinalD α.val).mp (by convert hα_ord using 1; funext k; fin_cases k; rfl)
  obtain ⟨hFL, hRFL, hAL, hRAL⟩ := InL_wolSeq hα
  rw [BoundedFormula.realize_ex]; refine ⟨⟨omegaM M, InL_of_ord omegaM_isOrdinal⟩, ?_⟩
  rw [BoundedFormula.realize_ex]; refine ⟨⟨wolSeqF α.val, hFL⟩, ?_⟩
  rw [BoundedFormula.realize_ex]; refine ⟨⟨ranM (wolSeqF α.val), hRFL⟩, ?_⟩
  rw [BoundedFormula.realize_ex]; refine ⟨⟨wolSeqAux α.val, hAL⟩, ?_⟩
  rw [BoundedFormula.realize_ex]; refine ⟨⟨ranM (wolSeqAux α.val), hRAL⟩, ?_⟩
  rw [realize_LModel_of_delta0 isDelta0_wolSeqWitD]
  have hvec : (fun i : Fin 6 => ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (default : Fin 0 → LModel M) α) ⟨omegaM M, InL_of_ord omegaM_isOrdinal⟩)
      ⟨wolSeqF α.val, hFL⟩) ⟨ranM (wolSeqF α.val), hRFL⟩)
      ⟨wolSeqAux α.val, hAL⟩) ⟨ranM (wolSeqAux α.val), hRAL⟩ : Fin 6 → LModel M) i).val) =
      ![α.val, omegaM M, wolSeqF α.val, ranM (wolSeqF α.val),
        wolSeqAux α.val, ranM (wolSeqAux α.val)] := by
    funext k; fin_cases k <;> rfl
  rw [hvec]
  exact wolSeqWitD_realize hα

lemma LModel_models_σ_VeqL : LModel M ⊨ veqLSentence := by
  rw [Sentence.Realize, veqLSentence, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex]
  intro x
  rcases x.property with ⟨α, hα, hxα⟩
  obtain ⟨hFL, hRFL, hAL, hRAL⟩ := InL_wolSeq hα
  let xsL : Fin 7 → LModel M :=
    ![x, ⟨α, InL_of_ord hα⟩, ⟨omegaM M, InL_of_ord omegaM_isOrdinal⟩,
      ⟨wolSeqF α, hFL⟩, ⟨ranM (wolSeqF α), hRFL⟩, ⟨wolSeqAux α, hAL⟩, ⟨ranM (wolSeqAux α), hRAL⟩]
  let φ : ZFCLanguage.BoundedFormula Empty 7 :=
    relabelVars ![1, 2, 3, 4, 5, 6] wolSeqWitD ⊓
      bexF 4 (relabelVars ![3, 1, 7] memOpairD ⊓ bexPairF 7 (memF 0 8))
  have hφd : IsDelta0 φ :=
    IsDelta0.and (IsDelta0.relabel _ isDelta0_wolSeqWitD)
      (IsDelta0.bex 4 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD) (isDelta0_bexPairF 7
        (IsDelta0.memF 0 8))))
  have hreal : φ.Realize Empty.elim (fun i => (xsL i).val) := by
    simp only [φ, BoundedFormula.realize_inf, realize_relabelVars, realize_bexF, realize_bexPairF,
      realize_memF]
    have hαs : α ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inl rfl)
    refine ⟨by convert wolSeqWitD_realize hα using 1; funext k; fin_cases k <;> rfl,
      wolSeqF α ⬝ₘ α, appM_mem (wolSeqF_isFunc α) hαs,
      by convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem (wolSeqF_isFunc α) hαs) using 1
         funext k; fin_cases k <;> rfl,
      levelM α, levelOrderM α, (wolSeqF_app hαs).trans (LWO_M_eq_opair hα), hxα⟩
  have hsub := (realize_subStructure InL φ xsL).mpr (hφd.abs InL (fun _ _ => InL_trans) _
    (fun i => (xsL i).property) |>.mpr hreal)
  refine ⟨xsL 1, xsL 2, xsL 3, xsL 4, xsL 5, xsL 6, ?_⟩
  convert hsub using 1; funext k; fin_cases k <;> rfl

lemma LModel_models_σ_succ : LModel M ⊨ successorExistsSentence := by
  rw [Sentence.Realize, successorExistsSentence, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex]
  intro α hα_ord
  have hα : IsOrdinalM α.val := by
    have h1 := (IsDelta0.relabel (![0] : Fin 1 → Fin 1) isDelta0_isOrdinalD).abs InL
      (fun _ _ => InL_trans) ![α.val] (fun i => by match i with | ⟨0, _⟩ => exact α.property)
    have h2 := realize_subStructure InL (relabelVars (![0] : Fin 1 → Fin 1) isOrdinalD) ![α]
    have h3 : (relabelVars (![0] : Fin 1 → Fin 1) isOrdinalD).Realize Empty.elim ![α.val] :=
      h1.mp (h2.mp (by convert hα_ord using 1; funext k; fin_cases k; rfl))
    rw [realize_relabelVars] at h3
    exact (realize_isOrdinalD α.val).mp (by convert h3 using 1; funext k; fin_cases k; rfl)
  refine ⟨⟨succOrdM α.val, InL_of_ord (isOrdinalM_succ hα)⟩, ?_⟩
  have hsub := (realize_subStructure InL (relabelVars (![1, 0] : Fin 2 → Fin 2) succOrdD)
      ![α, ⟨succOrdM α.val, InL_of_ord (isOrdinalM_succ hα)⟩]).mpr
    ((IsDelta0.relabel (![1, 0] : Fin 2 → Fin 2) isDelta0_succOrdD).abs InL (fun _ _ => InL_trans)
      ![α.val, succOrdM α.val]
      (fun i => by
        match i with
        | ⟨0, _⟩ => exact α.property
        | ⟨1, _⟩ => exact InL_of_ord (isOrdinalM_succ hα)) |>.mpr
      (by
        rw [realize_relabelVars]
        convert (realize_succOrdD (succOrdM α.val) α.val).mpr rfl using 1
        funext k; fin_cases k <;> rfl))
  convert hsub using 1; funext k; fin_cases k <;> rfl

lemma LModel_realize_ltLF (x y : LModel M) :
    ltLF.Realize Empty.elim ![x, y] ↔ LtL x.val y.val := by
  let body : ZFCLanguage.BoundedFormula Empty 8 :=
    relabelVars ![2, 3, 4, 5, 6, 7] wolSeqWitD ⊓
      bexF 5 (relabelVars ![4, 2, 8] memOpairD ⊓ bexPairF 8 (relabelVars ![10, 0, 1] memOpairD))
  have hbodyD : IsDelta0 body :=
    IsDelta0.and (IsDelta0.relabel _ isDelta0_wolSeqWitD)
      (IsDelta0.bex 5 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
        (isDelta0_bexPairF 8 (IsDelta0.relabel _ isDelta0_memOpairD))))
  simp only [ltLF, BoundedFormula.realize_ex]
  constructor
  · rintro ⟨α, ω, F, RF, Aux, RAux, h⟩
    let xsL : Fin 8 → LModel M := ![x, y, α, ω, F, RF, Aux, RAux]
    have hM_body : body.Realize Empty.elim (fun i => (xsL i).val) :=
      (hbodyD.abs InL (fun _ _ => InL_trans) _ (fun i => (xsL i).property)).mp
        ((realize_subStructure InL body xsL).mp (by
          convert h using 1; funext k; fin_cases k <;> rfl))
    simp only [body, BoundedFormula.realize_inf, realize_relabelVars, realize_bexF,
      realize_bexPairF] at hM_body
    rcases hM_body with ⟨hw, p, _, hpF, Lα, Wα, hpeq, hxyW⟩
    have hw' : wolSeqWitD.Realize Empty.elim ![α.val, ω.val, F.val, RF.val, Aux.val, RAux.val] := by
      convert hw using 1; funext k; fin_cases k <;> rfl
    obtain ⟨hα, _, hFeq, _, _, _⟩ := wolSeqWitD_unique hw'
    have hp_mem : opairM α.val p ∈ₘ wolSeqF α.val := hFeq ▸ (realize_memOpairD _ _ _).mp (by
      convert hpF using 1; funext k; fin_cases k <;> rfl)
    have hp_val : p = opairM (levelM α.val) (levelOrderM α.val) :=
      ((appM_eq_of_mem (wolSeqF_isFunc α.val) hp_mem).symm.trans (wolSeqF_app (mem_succOrdM.mpr
        (Or.inl rfl)))).trans (LWO_M_eq_opair hα)
    have hWα : Wα = levelOrderM α.val := (opairM_inj (hpeq.symm.trans hp_val)).2
    have hxy : opairM x.val y.val ∈ₘ levelOrderM α.val :=
      hWα ▸ (realize_memOpairD Wα x.val y.val).mp (by
        convert hxyW using 1; funext k; fin_cases k <;> rfl)
    exact ⟨α.val, hα, hxy⟩
  · rintro ⟨α, hα, hxy⟩
    obtain ⟨hFL, hRFL, hAL, hRAL⟩ := InL_wolSeq hα
    let xsL : Fin 8 → LModel M :=
      ![x, y, ⟨α, InL_of_ord hα⟩, ⟨omegaM M, InL_of_ord omegaM_isOrdinal⟩,
        ⟨wolSeqF α, hFL⟩, ⟨ranM (wolSeqF α), hRFL⟩, ⟨wolSeqAux α, hAL⟩, ⟨ranM (wolSeqAux α), hRAL⟩]
    have hM_body : body.Realize Empty.elim (fun i => (xsL i).val) := by
      simp only [body, BoundedFormula.realize_inf, realize_relabelVars, realize_bexF,
        realize_bexPairF]
      have hαs : α ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inl rfl)
      refine ⟨by convert wolSeqWitD_realize hα using 1; funext k; fin_cases k <;> rfl,
        wolSeqF α ⬝ₘ α, appM_mem (wolSeqF_isFunc α) hαs,
        by convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem (wolSeqF_isFunc α) hαs) using 1
           funext k; fin_cases k <;> rfl,
        levelM α, levelOrderM α, (wolSeqF_app hαs).trans (LWO_M_eq_opair hα),
        by convert (realize_memOpairD (levelOrderM α) x.val y.val).mpr hxy using 1
           funext k; fin_cases k <;> rfl⟩
    have hsub := (realize_subStructure InL body xsL).mpr
      ((hbodyD.abs InL (fun _ _ => InL_trans) _ (fun i => (xsL i).property)).mpr hM_body)
    refine ⟨xsL 2, xsL 3, xsL 4, xsL 5, xsL 6, xsL 7, ?_⟩
    convert hsub using 1; funext k; fin_cases k <;> rfl

private lemma realizeInM_ltLF_iff_of_stageWitnesses {T γ a b : M}
    (hT_tr' : ∀ x y : M, x ∈ₘ T → y ∈ₘ x → y ∈ₘ T)
    (hγ_ord : IsOrdinalM γ)
    (hγ_mem : ∀ x : M, x ∈ₘ γ ↔ x ∈ₘ T ∧ IsOrdinalM x)
    (hT_in_L : ∀ x : M, x ∈ₘ T → ∃ α : M, α ∈ₘ γ ∧ x ∈ₘ levelM α)
    (hT_has_wol : ∀ α : M, α ∈ₘ γ →
      ∃ ω F RF Aux RAux : M, ω ∈ₘ T ∧ F ∈ₘ T ∧ RF ∈ₘ T ∧ Aux ∈ₘ T ∧ RAux ∈ₘ T ∧
        F = wolSeqF α ∧ RF = ranM (wolSeqF α) ∧
        realizeInP (fun z => z ∈ₘ T) wolSeqWitD ![α, ω, F, RF, Aux, RAux])
    (haT : a ∈ₘ T) (hbT : b ∈ₘ T) : realizeInM T ltLF ![a, b] ↔ LtL a b := by
  have hreal_ex : ∀ {k : ℕ} (ψ : ZFCLanguage.BoundedFormula Empty (k + 1)) (xs : Fin k → M),
      realizeInP (fun z => z ∈ₘ T) (∃' ψ) xs ↔
        ∃ a : M, a ∈ₘ T ∧ realizeInP (fun z => z ∈ₘ T) ψ (Fin.snoc xs a) :=
    fun ψ xs => by simp [realizeInP]
  let body : ZFCLanguage.BoundedFormula Empty 8 :=
    relabelVars ![2, 3, 4, 5, 6, 7] wolSeqWitD ⊓
      bexF 5 (relabelVars ![4, 2, 8] memOpairD ⊓ bexPairF 8 (relabelVars ![10, 0, 1] memOpairD))
  have hbodyD : IsDelta0 body :=
    IsDelta0.and (IsDelta0.relabel _ isDelta0_wolSeqWitD)
      (IsDelta0.bex 5 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
        (isDelta0_bexPairF 8 (IsDelta0.relabel _ isDelta0_memOpairD))))
  constructor
  · intro hlt
    rw [ltLF, realizeInM, hreal_ex] at hlt; rcases hlt with ⟨α, hαT, h2⟩
    rw [hreal_ex] at h2; rcases h2 with ⟨ω, hωT, h3⟩
    rw [hreal_ex] at h3; rcases h3 with ⟨F, hFT, h4⟩
    rw [hreal_ex] at h4; rcases h4 with ⟨RF, hRFT, h5⟩
    rw [hreal_ex] at h5; rcases h5 with ⟨Aux, hAuxT, h6⟩
    rw [hreal_ex] at h6; rcases h6 with ⟨RAux, hRAuxT, hb_inT⟩
    have hM_body : body.Realize Empty.elim ![a, b, α, ω, F, RF, Aux, RAux] :=
      (hbodyD.abs (fun z => z ∈ₘ T) hT_tr' ![a, b, α, ω, F, RF, Aux, RAux]
        (fun i => by match i with
          | ⟨0, _⟩ => exact haT | ⟨1, _⟩ => exact hbT | ⟨2, _⟩ => exact hαT | ⟨3, _⟩ => exact hωT
          | ⟨4, _⟩ => exact hFT | ⟨5, _⟩ => exact hRFT | ⟨6, _⟩ => exact hAuxT | ⟨7,
            _⟩ => exact hRAuxT)).mp
        (by
          have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![a,
            b] α) ω) F) RF) Aux) RAux) =
              ![a, b, α, ω, F, RF, Aux, RAux] := by
            funext k; fin_cases k <;> rfl
          rwa [← hvec])
    simp only [body, BoundedFormula.realize_inf, realize_relabelVars, realize_bexF,
      realize_bexPairF] at hM_body
    rcases hM_body with ⟨hw, p, _, hpF, Lα, Wα, hpeq, habW⟩
    have hw' : wolSeqWitD.Realize Empty.elim ![α, ω, F, RF, Aux, RAux] := by
      have hvec : (![a, b, α, ω, F, RF, Aux, RAux] ∘ (![2, 3, 4, 5, 6, 7] : Fin 6 → Fin 8)) = ![α,
        ω, F, RF, Aux, RAux] := by
        funext k; fin_cases k <;> rfl
      rwa [hvec] at hw
    obtain ⟨hα_ord, _, hFeq, _, _, _⟩ := wolSeqWitD_unique hw'
    have hp_mem : opairM α p ∈ₘ wolSeqF α := hFeq ▸ (realize_memOpairD _ _ _).mp (by
      convert hpF using 1; funext k; fin_cases k <;> rfl)
    have hp_val : p = opairM (levelM α) (levelOrderM α) :=
      ((appM_eq_of_mem (wolSeqF_isFunc α) hp_mem).symm.trans (wolSeqF_app (mem_succOrdM.mpr
        (Or.inl rfl)))).trans (LWO_M_eq_opair hα_ord)
    have hWα : Wα = levelOrderM α := (opairM_inj (hpeq.symm.trans hp_val)).2
    have hab : opairM a b ∈ₘ levelOrderM α := hWα ▸ (realize_memOpairD Wα a b).mp (by
      convert habW using 1; funext k; fin_cases k <;> rfl)
    exact ⟨α, hα_ord, hab⟩
  · intro hlt
    rcases hT_in_L a haT with ⟨α1, hα1γ, ha1⟩
    rcases hT_in_L b hbT with ⟨α2, hα2γ, hb2⟩
    have hmax : ∃ α : M, α ∈ₘ γ ∧ a ∈ₘ levelM α ∧ b ∈ₘ levelM α := by
      rcases ord_trichotomy (isOrdinalM_mem hγ_ord hα1γ) (isOrdinalM_mem hγ_ord hα2γ) with h12
        | rfl | h21
      · exact ⟨α2, hα2γ, L_M_mono (isOrdinalM_mem hγ_ord hα1γ) (isOrdinalM_mem hγ_ord hα2γ)
        ((isOrdinalM_mem hγ_ord hα2γ).1 α1 h12) a ha1, hb2⟩
      · exact ⟨α1, hα1γ, ha1, hb2⟩
      · exact ⟨α1, hα1γ, ha1, L_M_mono (isOrdinalM_mem hγ_ord hα2γ) (isOrdinalM_mem hγ_ord hα1γ)
        ((isOrdinalM_mem hγ_ord hα1γ).1 α2 h21) b hb2⟩
    rcases hmax with ⟨α, hαγ, haα, hbα⟩
    have hα_ord := isOrdinalM_mem hγ_ord hαγ
    have hαT : α ∈ₘ T := ((hγ_mem α).mp hαγ).1
    have hab_wo : opairM a b ∈ₘ levelOrderM α := (ltL_iff_woL_M hα_ord haα hbα).mp hlt
    rcases hT_has_wol α hαγ with ⟨ω, F, RF, Aux, RAux, hωT, hFT, hRFT, hAuxT, hRAuxT, hFeq, hRFeq,
      hw_T⟩
    have hw_M : wolSeqWitD.Realize Empty.elim ![α, ω, F, RF, Aux, RAux] :=
      (isDelta0_wolSeqWitD.abs (fun z => z ∈ₘ T) hT_tr' ![α, ω, F, RF, Aux, RAux]
        (fun i => by match i with
          | ⟨0, _⟩ => exact hαT | ⟨1, _⟩ => exact hωT | ⟨2, _⟩ => exact hFT
          | ⟨3, _⟩ => exact hRFT | ⟨4, _⟩ => exact hAuxT | ⟨5, _⟩ => exact hRAuxT)).mp hw_T
    have hM_body : body.Realize Empty.elim ![a, b, α, ω, F, RF, Aux, RAux] := by
      simp only [body, BoundedFormula.realize_inf, realize_relabelVars, realize_bexF,
        realize_bexPairF]
      have hαs : α ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inl rfl)
      have hvec : (![a, b, α, ω, F, RF, Aux, RAux] ∘ (![2, 3, 4, 5, 6, 7] : Fin 6 → Fin 8)) = ![α,
        ω, F, RF, Aux, RAux] := by
        funext k; fin_cases k <;> rfl
      refine ⟨by rwa [hvec],
        wolSeqF α ⬝ₘ α, hRFeq ▸ appM_mem (wolSeqF_isFunc α) hαs,
        by rw [hFeq]; convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem (wolSeqF_isFunc α)
          hαs) using 1
           funext k; fin_cases k <;> rfl,
        levelM α, levelOrderM α, (wolSeqF_app hαs).trans (LWO_M_eq_opair hα_ord),
        by convert (realize_memOpairD (levelOrderM α) a b).mpr hab_wo using 1
           funext k; fin_cases k <;> rfl⟩
    rw [ltLF, realizeInM, hreal_ex]; refine ⟨α, hαT, ?_⟩
    rw [hreal_ex]; refine ⟨ω, hωT, ?_⟩
    rw [hreal_ex]; refine ⟨F, hFT, ?_⟩
    rw [hreal_ex]; refine ⟨RF, hRFT, ?_⟩
    rw [hreal_ex]; refine ⟨Aux, hAuxT, ?_⟩
    rw [hreal_ex]; refine ⟨RAux, hRAuxT, ?_⟩
    have hT_body := (hbodyD.abs (fun z => z ∈ₘ T) hT_tr' ![a, b, α, ω, F, RF, Aux, RAux]
      (fun i => by match i with
        | ⟨0, _⟩ => exact haT | ⟨1, _⟩ => exact hbT | ⟨2, _⟩ => exact hαT | ⟨3, _⟩ => exact hωT
        | ⟨4, _⟩ => exact hFT | ⟨5, _⟩ => exact hRFT | ⟨6, _⟩ => exact hAuxT | ⟨7,
          _⟩ => exact hRAuxT)).mpr hM_body
    have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![a, b] α) ω) F) RF)
      Aux) RAux) =
        ![a, b, α, ω, F, RF, Aux, RAux] := by
      funext k; fin_cases k <;> rfl
    rwa [hvec]
/-- **Gödel's Condensation Lemma** (with canonical well-order absoluteness):
for any transitive set `T : M` realizing `{levelExistsSentence, veqLSentence,
successorExistsSentence}`, letting
`γ := sepM T def1_isOrdinalM` be the set of ordinals in `T`:
1. `IsOrdinalM γ` (and `IsLimitOrdM γ` whenever `T` is nonempty),
2. `T = levelM γ`,
3. `∀ a b ∈ₘ T, realizeInM T ltLF ![a, b] ↔ LtL a b`! -/
theorem condensation_L {T : M} (hT_tr : IsTransitiveM T)
    (h_ex : realizeInM T levelExistsSentence Fin.elim0)
    (h_veq : realizeInM T veqLSentence Fin.elim0)
    (h_succ : realizeInM T successorExistsSentence Fin.elim0) :
    let γ := sepM T def1_isOrdinalM
    IsOrdinalM γ ∧
    ((∃ x : M, x ∈ₘ T) → IsLimitOrdM γ) ∧
    T = levelM γ ∧
    (∀ a b : M, a ∈ₘ T → b ∈ₘ T → (realizeInM T ltLF ![a, b] ↔ LtL a b)) := by
  intro γ
  have hT_tr' : ∀ x y : M, x ∈ₘ T → y ∈ₘ x → y ∈ₘ T := fun x y hx hy => hT_tr x hx y hy
  have hreal_ex : ∀ {k : ℕ} (ψ : ZFCLanguage.BoundedFormula Empty (k + 1)) (xs : Fin k → M),
      realizeInP (fun z => z ∈ₘ T) (∃' ψ) xs ↔ ∃ a : M, a ∈ₘ T ∧ realizeInP (fun z => z ∈ₘ T) ψ
        (Fin.snoc xs a) :=
    fun ψ xs => by simp [realizeInP]
  have hγ_mem : ∀ x : M, x ∈ₘ γ ↔ x ∈ₘ T ∧ IsOrdinalM x := fun _ => mem_sepM def1_isOrdinalM
  have hγ_ord : IsOrdinalM γ := by
    refine ⟨fun α hαγ β hβα => ?_, fun α _ hαα => mem_irreflM α hαα,
      fun α _ β _ δ hδγ hαβ hβδ => ((hγ_mem δ).mp hδγ).2.1 β hβδ α hαβ,
      fun α hαγ β hβγ => ord_trichotomy ((hγ_mem α).mp hαγ).2 ((hγ_mem β).mp hβγ).2⟩
    rcases (hγ_mem α).mp hαγ with ⟨hαT, hα_ord⟩
    exact (hγ_mem β).mpr ⟨hT_tr α hαT β hβα, isOrdinalM_mem hα_ord hβα⟩
  -- Closure of `γ` under `succOrdM`:
  have hγ_succ : ∀ α : M, α ∈ₘ γ → succOrdM α ∈ₘ γ := fun α hαγ => by
    rcases (hγ_mem α).mp hαγ with ⟨hαT, hα_ord⟩
    have h_s : ∀ a : M, a ∈ₘ T →
        realizeInP (fun z => z ∈ₘ T) (relabelVars (![0] : Fin 1 → Fin 1) isOrdinalD) ![a] →
        ∃ b : M, b ∈ₘ T ∧ realizeInP (fun z => z ∈ₘ T) (relabelVars (![1, 0] : Fin 2 →
          Fin 2) succOrdD) ![a, b] := by
      intro a ha hord
      have hs' := h_succ
      rw [successorExistsSentence, realizeInM, realizeInP] at hs'
      have hs1 := hs' a ha
      rw [realizeInP, hreal_ex] at hs1
      rcases hs1 (by convert hord using 1; funext k; fin_cases k; rfl) with ⟨b, hb, hs⟩
      exact ⟨b, hb, by convert hs using 1; funext k; fin_cases k <;> rfl⟩
    have hα_inT : realizeInP (fun z => z ∈ₘ T) (relabelVars (![0] : Fin 1 → Fin 1) isOrdinalD)
      ![α] :=
      ((IsDelta0.relabel (![0] : Fin 1 → Fin 1) isDelta0_isOrdinalD).abs (fun x => x ∈ₘ T) hT_tr'
        ![α]
        (fun i => by match i with | ⟨0, _⟩ => exact hαT)).mpr
        (by
          rw [realize_relabelVars]; convert (realize_isOrdinalD α).mpr hα_ord using 1
          funext k; fin_cases k; rfl)
    rcases h_s α hαT hα_inT with ⟨β, hβT, hβ_inT⟩
    have hβ_M := ((IsDelta0.relabel (![1, 0] : Fin 2 → Fin 2) isDelta0_succOrdD).abs
      (fun x => x ∈ₘ T) hT_tr' ![α, β]
      (fun i => by match i with | ⟨0, _⟩ => exact hαT | ⟨1, _⟩ => exact hβT)).mp hβ_inT
    rw [realize_relabelVars] at hβ_M
    have hβeq : β = succOrdM α := (realize_succOrdD β α).mp (by
      convert hβ_M using 1; funext k; fin_cases k <;> rfl)
    exact (hγ_mem (succOrdM α)).mpr ⟨hβeq ▸ hβT, isOrdinalM_succ hα_ord⟩
  -- For every `α ∈ₘ γ`, `wolSeqF α ∈ₘ T`, hence `levelM α ⊆ₘ T` and `levelOrderM α ∈ₘ T`!
  have hT_has_wol : ∀ α : M, α ∈ₘ γ →
      ∃ ω F RF Aux RAux : M, ω ∈ₘ T ∧ F ∈ₘ T ∧ RF ∈ₘ T ∧ Aux ∈ₘ T ∧ RAux ∈ₘ T ∧
        F = wolSeqF α ∧ RF = ranM (wolSeqF α) ∧
        realizeInP (fun z => z ∈ₘ T) wolSeqWitD ![α, ω, F, RF, Aux, RAux] := fun α hαγ => by
    rcases (hγ_mem α).mp hαγ with ⟨hαT, hα_ord⟩
    have hα_inT : realizeInP (fun z => z ∈ₘ T) (relabelVars (![0] : Fin 1 → Fin 1) isOrdinalD)
      ![α] :=
      ((IsDelta0.relabel (![0] : Fin 1 → Fin 1) isDelta0_isOrdinalD).abs (fun x => x ∈ₘ T) hT_tr'
        ![α]
        (fun i => by match i with | ⟨0, _⟩ => exact hαT)).mpr
        (by
          rw [realize_relabelVars]; convert (realize_isOrdinalD α).mpr hα_ord using 1
          funext k; fin_cases k; rfl)
    have hex' := h_ex
    rw [levelExistsSentence, realizeInM, realizeInP] at hex'
    have hex1 := hex' α hαT
    rw [realizeInP, hreal_ex] at hex1
    rcases hex1 (by convert hα_inT using 1; funext k; fin_cases k; rfl) with ⟨ω, hωT,
      h2⟩
    rw [hreal_ex] at h2; rcases h2 with ⟨F, hFT, h3⟩
    rw [hreal_ex] at h3; rcases h3 with ⟨RF, hRFT, h4⟩
    rw [hreal_ex] at h4; rcases h4 with ⟨Aux, hAuxT, h5⟩
    rw [hreal_ex] at h5; rcases h5 with ⟨RAux, hRAuxT, hw_rel⟩
    have hw_M : wolSeqWitD.Realize Empty.elim ![α, ω, F, RF, Aux, RAux] :=
      (isDelta0_wolSeqWitD.abs (fun x => x ∈ₘ T) hT_tr'
        ![α, ω, F, RF, Aux, RAux] (fun i => by match i with
          | ⟨0, _⟩ => exact hαT | ⟨1, _⟩ => exact hωT | ⟨2, _⟩ => exact hFT
          | ⟨3, _⟩ => exact hRFT | ⟨4, _⟩ => exact hAuxT | ⟨5, _⟩ => exact hRAuxT)).mp
        (by
          have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 α) ω)
            F) RF) Aux) RAux) =
              ![α, ω, F, RF, Aux, RAux] := by
            funext k; fin_cases k <;> rfl
          rwa [← hvec])
    obtain ⟨_, _, hFeq, hRFeq, _, _⟩ := wolSeqWitD_unique hw_M
    have hw_T : realizeInP (fun z => z ∈ₘ T) wolSeqWitD ![α, ω, F, RF, Aux, RAux] :=
      (isDelta0_wolSeqWitD.abs (fun x => x ∈ₘ T) hT_tr' ![α, ω, F, RF, Aux, RAux]
        (fun i => by match i with
          | ⟨0, _⟩ => exact hαT | ⟨1, _⟩ => exact hωT | ⟨2, _⟩ => exact hFT
          | ⟨3, _⟩ => exact hRFT | ⟨4, _⟩ => exact hAuxT | ⟨5, _⟩ => exact hRAuxT)).mpr hw_M
    exact ⟨ω, F, RF, Aux, RAux, hωT, hFT, hRFT, hAuxT, hRAuxT, hFeq, hRFeq, hw_T⟩
  -- For every `x ∈ₘ T`, `∃ α ∈ₘ γ, x ∈ₘ levelM α`!
  have hT_in_L : ∀ x : M, x ∈ₘ T → ∃ α : M, α ∈ₘ γ ∧ x ∈ₘ levelM α := fun x hxT => by
    have hv' := h_veq
    rw [veqLSentence, realizeInM, realizeInP] at hv'
    have hv1 := hv' x hxT
    rw [hreal_ex] at hv1; rcases hv1 with ⟨α, hαT, h2⟩
    rw [hreal_ex] at h2; rcases h2 with ⟨ω, hωT, h3⟩
    rw [hreal_ex] at h3; rcases h3 with ⟨F, hFT, h4⟩
    rw [hreal_ex] at h4; rcases h4 with ⟨RF, hRFT, h5⟩
    rw [hreal_ex] at h5; rcases h5 with ⟨Aux, hAuxT, h6⟩
    rw [hreal_ex] at h6; rcases h6 with ⟨RAux, hRAuxT, hbody⟩
    let φ : ZFCLanguage.BoundedFormula Empty 7 :=
      relabelVars ![1, 2, 3, 4, 5, 6] wolSeqWitD ⊓
        bexF 4 (relabelVars ![3, 1, 7] memOpairD ⊓ bexPairF 7 (memF 0 8))
    have hφd : IsDelta0 φ :=
      IsDelta0.and (IsDelta0.relabel _ isDelta0_wolSeqWitD)
        (IsDelta0.bex 4 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD) (isDelta0_bexPairF 7
          (IsDelta0.memF 0 8))))
    have hM_body : φ.Realize Empty.elim ![x, α, ω, F, RF, Aux, RAux] :=
      (hφd.abs (fun z => z ∈ₘ T) hT_tr' ![x, α, ω, F, RF, Aux, RAux]
        (fun i => by match i with
          | ⟨0, _⟩ => exact hxT | ⟨1, _⟩ => exact hαT | ⟨2, _⟩ => exact hωT | ⟨3, _⟩ => exact hFT
          | ⟨4, _⟩ => exact hRFT | ⟨5, _⟩ => exact hAuxT | ⟨6, _⟩ => exact hRAuxT)).mp
        (by
          have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc Fin.elim0 x) α) ω) F) RF) Aux) RAux) =
              ![x, α, ω, F, RF, Aux, RAux] := by
            funext k; fin_cases k <;> rfl
          rwa [← hvec])
    simp only [φ, BoundedFormula.realize_inf, realize_relabelVars, realize_bexF, realize_bexPairF,
      realize_memF] at hM_body
    rcases hM_body with ⟨hw, p, _, hpF, Lα, Wα, hpeq, hxL⟩
    have hw' : wolSeqWitD.Realize Empty.elim ![α, ω, F, RF, Aux, RAux] := by
      have hvec : (![x, α, ω, F, RF, Aux, RAux] ∘ (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = ![α, ω,
        F, RF, Aux, RAux] := by
        funext k; fin_cases k <;> rfl
      rwa [hvec] at hw
    obtain ⟨hα_ord, _, hFeq, _, _, _⟩ := wolSeqWitD_unique hw'
    have hp_mem : opairM α p ∈ₘ wolSeqF α := hFeq ▸ (realize_memOpairD _ _ _).mp (by
      convert hpF using 1; funext k; fin_cases k <;> rfl)
    have hp_val : p = opairM (levelM α) (levelOrderM α) :=
      ((appM_eq_of_mem (wolSeqF_isFunc α) hp_mem).symm.trans (wolSeqF_app (mem_succOrdM.mpr
        (Or.inl rfl)))).trans (LWO_M_eq_opair hα_ord)
    have hLα : Lα = levelM α := (opairM_inj (hpeq.symm.trans hp_val)).1
    exact ⟨α, (hγ_mem α).mpr ⟨hαT, hα_ord⟩, hLα ▸ hxL⟩
  have hγ_lim : (∃ x : M, x ∈ₘ T) → IsLimitOrdM γ := fun ⟨x, hxT⟩ => by
    rcases hT_in_L x hxT with ⟨α, hαγ, _⟩
    exact ⟨hγ_ord, ⟨α, hαγ⟩, fun β hβγ => ⟨succOrdM β, hγ_succ β hβγ, mem_succOrdM.mpr
      (Or.inl rfl)⟩⟩
  have hT_eq_L : T = levelM γ := extM fun x => by
    constructor
    · intro hxT
      rcases hT_in_L x hxT with ⟨α, hαγ, hxα⟩
      exact L_M_mono (isOrdinalM_mem hγ_ord hαγ) hγ_ord (hγ_ord.1 α hαγ) x hxα
    · intro hxL
      by_cases hne : ∃ y : M, y ∈ₘ T
      · have hlim := hγ_lim hne
        rw [L_M_limit hlim, mem_sUnionM] at hxL
        rcases hxL with ⟨S, hS, hxS⟩; rcases (mem_imageM defFn1_L_M).mp hS with ⟨α, hαγ, rfl⟩
        rcases hT_has_wol α hαγ with ⟨_, F, RF, _, _, _, _, hRFT, _, _, rfl, rfl, _⟩
        have hαs : α ∈ₘ succOrdM α := mem_succOrdM.mpr (Or.inl rfl)
        have hLWO_T : levelWithOrderM α ∈ₘ T := by
          rw [← wolSeqF_app hαs]; exact hT_tr _ hRFT _ (appM_mem (wolSeqF_isFunc α) hαs)
        rw [LWO_M_eq_opair (isOrdinalM_mem hγ_ord hαγ)] at hLWO_T
        have hLα_T : levelM α ∈ₘ T :=
          hT_tr _ (hT_tr _ hLWO_T _ (mem_pairM.mpr (Or.inl rfl))) _ (mem_singM.mpr rfl)
        exact hT_tr _ hLα_T x hxS
      · have hγ0 : γ = emptyM M := extM fun α => by
          simp only [notMem_emptyM, iff_false]
          intro hαγ; exact hne ⟨α, ((hγ_mem α).mp hαγ).1⟩
        rw [hγ0, L_M_zero] at hxL; exact (notMem_emptyM x hxL).elim
  refine ⟨hγ_ord, hγ_lim, hT_eq_L, fun a b haT hbT => ?_⟩
  exact realizeInM_ltLF_iff_of_stageWitnesses hT_tr' hγ_ord hγ_mem hT_in_L hT_has_wol haT hbT

end CondensationProof

end Constructible
end Erdos1127
