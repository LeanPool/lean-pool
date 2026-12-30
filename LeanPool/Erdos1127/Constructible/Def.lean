/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Constructible.Realize

/-!
# Definable Power Set `defPowM` and Canonical Well-Order Extension `extendWOM` in `M ⊨ ZFC`

This module formalizes Kunen's `En(X)` definable-relations operator inside any `M ⊨ ZFC`:

1. **Generic well-order combinators**: `ordWOM α` (ordinal well-order), `lexWOM A R_A B R_B`
   (lexicographic product well-order), `sumWOM A R_A B R_B` (ordered disjoint sum), and
   `induceWOM Idx R_Idx eval` (minimal-code well-order on the image of `eval`).
2. **Kunen's definable relations** `stageSeqM X`, `relDefM X`, and **`defPowM X`**:
   - `defFn1_defPowM`, `defPowM_sub_powerset`, `sub_defPowM_of_trans`,
     `isTransitiveM_defPowM`, `mem_defPowM_self`.
   - `mem_defPowM_of_realizeInM`: every subset of `X` first-order definable over `(X, ∈ₘ)`
     with parameters from `X` belongs to `defPowM X`.
3. **Canonical well-order extension `extendWOM X R`**: extends any well-order `R` on a
   transitive set `X` canonically to a well-order on `defPowM X` having `(X, R)` as an
   initial segment, with `defFn2_extendWOM`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Constructible

open ZFCLanguage Model

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Generic Well-Order Combinators -/

lemma defFn2_prodM : DefFn2 M (prodM (M := M)) := by
  have h6 : Definable M (fun zs : Fin 6 → M =>
      zs 4 ∈ₘ zs 0 ∧ zs 5 ∈ₘ zs 1 ∧ opairM (zs 4) (zs 5) = zs 3) :=
    (Definable.mem 4 0).and ((Definable.mem 5 1).and
      (Definable.iff_of_equiv (fun zs => by simp)
        (Definable.reindex (g := (![4, 5, 3] : Fin 3 → Fin 6)) defFn2_opairM)))
  have h5 : Definable M (fun ys : Fin 5 → M =>
      ∃ b, ys 4 ∈ₘ ys 0 ∧ b ∈ₘ ys 1 ∧ opairM (ys 4) b = ys 3) :=
    (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
  have h4_rhs : Definable M (fun xs : Fin 4 → M =>
      ∃ a b, a ∈ₘ xs 0 ∧ b ∈ₘ xs 1 ∧ opairM a b = xs 3) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 2 ↔ ∃ a b, a ∈ₘ xs 0 ∧ b ∈ₘ xs 1 ∧ opairM a b = xs 3) :=
    (Definable.mem 3 2).iff h4_rhs
  exact (Definable.all h4).iff_of_equiv fun xs => by
    constructor
    · intro h
      refine extM fun p => mem_prodM.trans ?_
      have hp := (h p).symm
      change (∃ a b, a ∈ₘ xs 0 ∧ b ∈ₘ xs 1 ∧ opairM a b = p) ↔ p ∈ₘ xs 2 at hp
      rw [← hp]
      exact ⟨fun ⟨a, ha, b, hb, hpeq⟩ => ⟨a, b, ha, hb, hpeq.symm⟩,
             fun ⟨a, b, ha, hb, hpeq⟩ => ⟨a, ha, b, hb, hpeq.symm⟩⟩
    · intro h p
      change p ∈ₘ xs 2 ↔ ∃ a b, a ∈ₘ xs 0 ∧ b ∈ₘ xs 1 ∧ opairM a b = p
      rw [← h, mem_prodM]
      exact ⟨fun ⟨a, ha, b, hb, hpeq⟩ => ⟨a, b, ha, hb, hpeq.symm⟩,
             fun ⟨a, b, ha, hb, hpeq⟩ => ⟨a, ha, b, hb, hpeq.symm⟩⟩

/-- The canonical `∈ₘ`-well-order on an ordinal `α`. -/
noncomputable def ordWOM (α : M) : M :=
  sepM (α ×ₘ α)
    (Def1.ex_of_def2 (Def2.ex_of_def3
      ((Def3.of_def2_01 defFn1_fstM).and
        ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 Def2.mem)))))

lemma mem_ordWOM {α p : M} : p ∈ₘ ordWOM α ↔ p ∈ₘ (α ×ₘ α) ∧ fstM p ∈ₘ sndM p := by
  simp only [ordWOM, mem_sepM]
  constructor
  · rintro ⟨hp, a, b, ha, hb, hab⟩; exact ⟨hp, ha.symm ▸ hb.symm ▸ hab⟩
  · rintro ⟨hp, hab⟩; exact ⟨hp, fstM p, sndM p, rfl, rfl, hab⟩

lemma opairM_mem_ordWOM {α a b : M} : opairM a b ∈ₘ ordWOM α ↔ a ∈ₘ α ∧ b ∈ₘ α ∧ a ∈ₘ b := by
  rw [mem_ordWOM, opairM_mem_prodM, fstM_opairM, sndM_opairM, and_assoc]

lemma isWellOrderM_ordWOM {α : M} (hα : IsOrdinalM α) : IsWellOrderM α (ordWOM α) := by
  refine ⟨sepM_sub _, fun x hx hxx => mem_irreflM x (opairM_mem_ordWOM.mp hxx).2.2,
    fun x y z hx hy hz hxy hyz => opairM_mem_ordWOM.mpr ⟨hx, hz,
      ord_mem_trans (isOrdinalM_mem hα hz) (opairM_mem_ordWOM.mp hxy).2.2 (opairM_mem_ordWOM.mp
        hyz).2.2⟩,
    fun x y hx hy => ?_, fun S hS ⟨x₀, hx₀⟩ => ?_⟩
  · rcases ord_trichotomy (isOrdinalM_mem hα hx) (isOrdinalM_mem hα hy) with hlt | heq | hgt
    · exact Or.inl (opairM_mem_ordWOM.mpr ⟨hx, hy, hlt⟩)
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (opairM_mem_ordWOM.mpr ⟨hy, hx, hgt⟩))
  · obtain ⟨m, hm_ord, hmS, hm_min⟩ := ord_least (Def1.mem_const S)
      ⟨x₀, isOrdinalM_mem hα (hS x₀ hx₀), hx₀⟩
    refine ⟨m, hmS, fun y hyS => ?_⟩
    rcases ord_trichotomy hm_ord (isOrdinalM_mem hα (hS y hyS)) with hlt | heq | hgt
    · exact Or.inr (opairM_mem_ordWOM.mpr ⟨hS m hmS, hS y hyS, hlt⟩)
    · exact Or.inl heq.symm
    · exact (hm_min y hgt hyS).elim

/-- Lexicographic product well-order `lexWOM A R_A B R_B` on `A ×ₘ B`. -/
noncomputable def lexWOM (A R_A B R_B : M) : M :=
  sepM ((A ×ₘ B) ×ₘ (A ×ₘ B))
    (P := fun p => opairM (fstM (fstM p)) (fstM (sndM p)) ∈ₘ R_A ∨
      (fstM (fstM p) = fstM (sndM p) ∧ opairM (sndM (fstM p)) (sndM (sndM p)) ∈ₘ R_B))
    ((Def1.comp_fn (DefFn1.comp2 (DefFn1.comp defFn1_fstM defFn1_fstM)
      (DefFn1.comp defFn1_sndM defFn1_fstM) defFn2_opairM) (Def1.mem_const R_A)).or
     ((DefFn1.eq_fn (DefFn1.comp defFn1_fstM defFn1_fstM) (DefFn1.comp defFn1_sndM defFn1_fstM)).and
      (Def1.comp_fn (DefFn1.comp2 (DefFn1.comp defFn1_fstM defFn1_sndM)
        (DefFn1.comp defFn1_sndM defFn1_sndM) defFn2_opairM) (Def1.mem_const R_B))))

lemma opairM_mem_lexWOM {A R_A B R_B a₁ b₁ a₂ b₂ : M} :
    opairM (opairM a₁ b₁) (opairM a₂ b₂) ∈ₘ lexWOM A R_A B R_B ↔
      (a₁ ∈ₘ A ∧ b₁ ∈ₘ B) ∧ (a₂ ∈ₘ A ∧ b₂ ∈ₘ B) ∧
      (opairM a₁ a₂ ∈ₘ R_A ∨ (a₁ = a₂ ∧ opairM b₁ b₂ ∈ₘ R_B)) := by
  simp only [lexWOM, mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM, and_assoc]

lemma isWellOrderM_lexWOM {A R_A B R_B : M} (hA : IsWellOrderM A R_A) (hB : IsWellOrderM B R_B) :
    IsWellOrderM (A ×ₘ B) (lexWOM A R_A B R_B) := by
  refine ⟨sepM_sub _, fun p hp hpp => ?_, fun p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h23 => ?_,
    fun p₁ p₂ hp₁ hp₂ => ?_, fun S hS ⟨p₀, hp₀⟩ => ?_⟩
  · rcases mem_prodM.mp hp with ⟨a, ha, b, hb, rfl⟩
    rcases (opairM_mem_lexWOM.mp hpp).2.2 with h1 | ⟨_, h2⟩
    · exact hA.2.1 a ha h1
    · exact hB.2.1 b hb h2
  · rcases mem_prodM.mp hp₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases mem_prodM.mp hp₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    rcases mem_prodM.mp hp₃ with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
    refine opairM_mem_lexWOM.mpr ⟨⟨ha₁, hb₁⟩, ⟨ha₃, hb₃⟩, ?_⟩
    rcases (opairM_mem_lexWOM.mp h12).2.2 with h1 | ⟨rfl, h1⟩ <;>
    rcases (opairM_mem_lexWOM.mp h23).2.2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (hA.2.2.1 a₁ a₂ a₃ ha₁ ha₂ ha₃ h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, hB.2.2.1 b₁ b₂ b₃ hb₁ hb₂ hb₃ h1 h2⟩
  · rcases mem_prodM.mp hp₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases mem_prodM.mp hp₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    rcases hA.2.2.2.1 a₁ a₂ ha₁ ha₂ with hlt | rfl | hgt
    · exact Or.inl (opairM_mem_lexWOM.mpr ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩, Or.inl hlt⟩)
    · rcases hB.2.2.2.1 b₁ b₂ hb₁ hb₂ with hltB | rfl | hgtB
      · exact Or.inl (opairM_mem_lexWOM.mpr ⟨⟨ha₁, hb₁⟩, ⟨ha₁, hb₂⟩, Or.inr ⟨rfl, hltB⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (opairM_mem_lexWOM.mpr ⟨⟨ha₁, hb₂⟩, ⟨ha₁, hb₁⟩, Or.inr ⟨rfl, hgtB⟩⟩))
    · exact Or.inr (Or.inr (opairM_mem_lexWOM.mpr ⟨⟨ha₂, hb₂⟩, ⟨ha₁, hb₁⟩, Or.inl hgt⟩))
  -- Pick `R_A`-least first coordinate `a₀`, then `R_B`-least second coordinate `b₀` in that
  -- fiber!
  · set A' := imageM S defFn1_fstM
    have hA'_sub : A' ⊆ₘ A := fun a ha => by
      rcases (mem_imageM defFn1_fstM).mp ha with ⟨p, hpS, rfl⟩
      rcases mem_prodM.mp (hS p hpS) with ⟨a', ha', _, _, rfl⟩
      rwa [fstM_opairM]
    have hA'_ne : ∃ a : M, a ∈ₘ A' := ⟨fstM p₀, (mem_imageM defFn1_fstM).mpr ⟨p₀, hp₀, rfl⟩⟩
    obtain ⟨a₀, ha₀A', ha₀_min⟩ := hA.2.2.2.2 A' hA'_sub hA'_ne
    set B' := sepM B (Def1.comp_fn (DefFn2.fix_left defFn2_opairM a₀) (Def1.mem_const S))
    have hB'_sub : B' ⊆ₘ B := sepM_sub _
    have hB'_ne : ∃ b : M, b ∈ₘ B' := by
      rcases (mem_imageM defFn1_fstM).mp ha₀A' with ⟨p, hpS, hpa⟩
      rcases mem_prodM.mp (hS p hpS) with ⟨a, _, b, hbB, rfl⟩
      rw [fstM_opairM] at hpa
      exact ⟨b, (mem_sepM _).mpr ⟨hbB, hpa ▸ hpS⟩⟩
    obtain ⟨b₀, hb₀B', hb₀_min⟩ := hB.2.2.2.2 B' hB'_sub hB'_ne
    have hp₀S : opairM a₀ b₀ ∈ₘ S := ((mem_sepM _).mp hb₀B').2
    refine ⟨opairM a₀ b₀, hp₀S, fun q hqS => ?_⟩
    rcases mem_prodM.mp (hS q hqS) with ⟨a, haA, b, hbB, rfl⟩
    have haA' : a ∈ₘ A' := (mem_imageM defFn1_fstM).mpr ⟨opairM a b, hqS, fstM_opairM a b⟩
    rcases ha₀_min a haA' with rfl | hltA
    · have hbB' : b ∈ₘ B' := (mem_sepM _).mpr ⟨hbB, hqS⟩
      rcases hb₀_min b hbB' with rfl | hltB
      · exact Or.inl rfl
      · exact Or.inr (opairM_mem_lexWOM.mpr ⟨⟨haA, hB'_sub _ hb₀B'⟩, ⟨haA, hbB⟩, Or.inr ⟨rfl,
        hltB⟩⟩)
    · exact Or.inr (opairM_mem_lexWOM.mpr ⟨⟨hA'_sub _ ha₀A', hB'_sub _ hb₀B'⟩, ⟨haA, hbB⟩,
      Or.inl hltA⟩)

/-- Minimal-code induced well-order `induceWOM Idx R_Idx eval`: orders `Img = imageM Idx eval`
by comparing the `R_Idx`-least code in `Idx` of each element. -/
noncomputable def induceWOM (Idx R_Idx : M) {eval : M → M} (heval : DefFn1 M eval) : M :=
  let Img := imageM Idx heval
  sepM (Img ×ₘ Img)
    (P := fun p => ∃ i : M,
      (i ∈ₘ Idx ∧ eval i = fstM p ∧
        ∀ i' : M, i' ∈ₘ Idx → eval i' = fstM p → i' = i ∨ opairM i i' ∈ₘ R_Idx) ∧
      ∀ j : M, (j ∈ₘ Idx ∧ eval j = sndM p) → opairM i j ∈ₘ R_Idx) (by
    have hmin : Def2 M (fun a i => i ∈ₘ Idx ∧ eval i = a ∧
        ∀ i' : M, i' ∈ₘ Idx → eval i' = a → i' = i ∨ opairM i i' ∈ₘ R_Idx) := by
      have hord : Def2 M (fun i i' => i' = i ∨ opairM i i' ∈ₘ R_Idx) :=
        Def2.eq.swap.or (Def2.of_def3_third R_Idx (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)))
      have hall : Def2 M (fun a i => ∀ i' : M, (i' ∈ₘ Idx ∧ eval i' = a) → i' = i ∨ opairM i i' ∈ₘ
        R_Idx) :=
        Def2.all_of_def3 (((Def3.of_def1_2 (Def1.mem_const Idx)).and (Def3.of_def2_02
          heval.swap)).imp
          (Def3.of_def2_12 hord))
      exact ((Def2.of_def1_right (Def1.mem_const Idx)).and (heval.swap.and hall)).iff_of_equiv
        fun a i =>
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i' h4 h5 => h3 i' ⟨h4, h5⟩⟩,
         fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i' ⟨h4, h5⟩ => h3 i' h4 h5⟩⟩
    have hlt_all : Def2 M (fun b i => ∀ j : M, (j ∈ₘ Idx ∧ eval j = b) → opairM i j ∈ₘ R_Idx) :=
      Def2.all_of_def3 (((Def3.of_def1_2 (Def1.mem_const Idx)).and (Def3.of_def2_02 heval.swap)).imp
        (Def3.of_def2_12 (Def2.of_def3_third R_Idx (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)))))
    have hrel : Def2 M (fun a b => ∃ i : M,
        (i ∈ₘ Idx ∧ eval i = a ∧ ∀ i' : M, i' ∈ₘ Idx → eval i' = a → i' = i ∨ opairM i i' ∈ₘ
          R_Idx) ∧
        ∀ j : M, (j ∈ₘ Idx ∧ eval j = b) → opairM i j ∈ₘ R_Idx) :=
      Def2.ex_of_def3 ((Def3.of_def2_02 hmin).and (Def3.of_def2_12 hlt_all))
    exact (Def1.ex_of_def2 (Def2.ex_of_def3
      ((Def3.of_def2_01 defFn1_fstM).and ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12
        hrel))))).iff_of_equiv
      fun p => ⟨fun ⟨a, b, ha, hb, hr⟩ => by rw [← ha, ← hb] at hr; exact hr,
                fun hr => ⟨fstM p, sndM p, rfl, rfl, hr⟩⟩)

lemma opairM_mem_induceWOM {Idx R_Idx a b : M} {eval : M → M} (heval : DefFn1 M eval) :
    opairM a b ∈ₘ induceWOM Idx R_Idx heval ↔
      a ∈ₘ imageM Idx heval ∧ b ∈ₘ imageM Idx heval ∧
      ∃ i : M, (i ∈ₘ Idx ∧ eval i = a ∧
          ∀ i' : M, i' ∈ₘ Idx → eval i' = a → i' = i ∨ opairM i i' ∈ₘ R_Idx) ∧
        ∀ j : M, j ∈ₘ Idx → eval j = b → opairM i j ∈ₘ R_Idx := by
  simp only [induceWOM, mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM]
  constructor
  · rintro ⟨⟨ha, hb⟩, i, h1, h2⟩; exact ⟨ha, hb, i, h1, fun j hj1 hj2 => h2 j ⟨hj1, hj2⟩⟩
  · rintro ⟨ha, hb, i, h1, h2⟩; exact ⟨⟨ha, hb⟩, i, h1, fun j ⟨hj1, hj2⟩ => h2 j hj1 hj2⟩

lemma induceWOM_sub {Idx R_Idx : M} {eval : M → M} (heval : DefFn1 M eval) :
    induceWOM Idx R_Idx heval ⊆ₘ (imageM Idx heval ×ₘ imageM Idx heval) := by
  unfold induceWOM
  exact sepM_sub _

lemma isWellOrderM_induceWOM {Idx R_Idx : M} {eval : M → M} (heval : DefFn1 M eval)
    (hWO : IsWellOrderM Idx R_Idx) :
    IsWellOrderM (imageM Idx heval) (induceWOM Idx R_Idx heval) := by
  have hminCode : ∀ a : M, a ∈ₘ imageM Idx heval →
      ∃ i : M, i ∈ₘ Idx ∧ eval i = a ∧
        ∀ i' : M, i' ∈ₘ Idx → eval i' = a → i' = i ∨ opairM i i' ∈ₘ R_Idx := by
    intro a ha
    rcases (mem_imageM heval).mp ha with ⟨i₀, hi₀, rfl⟩
    exact wellOrder_least hWO (Def1.comp_fn heval (Def1.eq_const (eval i₀))) ⟨i₀, hi₀, rfl⟩
  refine ⟨induceWOM_sub heval, fun a _ haa => ?_, fun a b c _ _ _ hab hbc => ?_,
    fun a b ha hb => ?_, fun S hS ⟨a₀, ha₀⟩ => ?_⟩
  · rcases (opairM_mem_induceWOM heval).mp haa with ⟨_, _, i, ⟨hi, hia, _⟩, hlt⟩
    exact hWO.2.1 i hi (hlt i hi hia)
  · rcases (opairM_mem_induceWOM heval).mp hab with ⟨ha, _, i, hi_spec, hlt_ab⟩
    rcases (opairM_mem_induceWOM heval).mp hbc with ⟨_, hc, j, hj_spec, hlt_bc⟩
    refine (opairM_mem_induceWOM heval).mpr ⟨ha, hc, i, hi_spec, fun k hk hkc => ?_⟩
    exact hWO.2.2.1 i j k hi_spec.1 hj_spec.1 hk (hlt_ab j hj_spec.1 hj_spec.2.1) (hlt_bc k hk hkc)
  · obtain ⟨i, hi, hia, himin⟩ := hminCode a ha
    obtain ⟨j, hj, hjb, hjmin⟩ := hminCode b hb
    rcases hWO.2.2.2.1 i j hi hj with hlt | rfl | hgt
    · left
      refine (opairM_mem_induceWOM heval).mpr ⟨ha, hb, i, ⟨hi, hia, himin⟩, fun k hk hkb => ?_⟩
      rcases hjmin k hk hkb with rfl | hjk
      · exact hlt
      · exact hWO.2.2.1 i j k hi hj hk hlt hjk
    · exact Or.inr (Or.inl (hia.symm.trans hjb))
    · right; right
      refine (opairM_mem_induceWOM heval).mpr ⟨hb, ha, j, ⟨hj, hjb, hjmin⟩, fun k hk hka => ?_⟩
      rcases himin k hk hka with rfl | hik
      · exact hgt
      · exact hWO.2.2.1 j i k hj hi hk hgt hik
  · obtain ⟨i₀, hi₀, hi₀a⟩ := (mem_imageM heval).mp (hS a₀ ha₀)
    obtain ⟨i_min, hi_min, heval_S, hmin_prop⟩ := wellOrder_least hWO
      (Def1.comp_fn heval (Def1.mem_const S)) ⟨i₀, hi₀, hi₀a.symm ▸ ha₀⟩
    refine ⟨eval i_min, heval_S, fun b hbS => ?_⟩
    by_cases hba : b = eval i_min
    · exact Or.inl hba
    · right
      refine (opairM_mem_induceWOM heval).mpr ⟨hS _ heval_S, hS b hbS, i_min,
        ⟨hi_min, rfl, fun i' hi' heq => hmin_prop i' hi' (heq.symm ▸ heval_S)⟩, fun j hj hjb => ?_⟩
      rcases hmin_prop j hj (hjb.symm ▸ hbS) with rfl | hlt
      · exact (hba hjb.symm).elim
      · exact hlt

/-! ### 2. Kunen's Definable Relations `relDefM` and `defPowM` -/

/-- Atomic membership relation `{s ∈ₘ funsM n X | (s ⬝ₘ i) ∈ₘ (s ⬝ₘ j)}`. -/
noncomputable def memRelM (X n i j : M) : M :=
  sepM (funsM n X) (P := fun s => (s ⬝ₘ i) ∈ₘ (s ⬝ₘ j))
    ((Def1.ex_of_def2 (Def2.ex_of_def3
      ((Def3.of_def2_01 (DefFn2.fix_right defFn2_appM i)).and
        ((Def3.of_def2_02 (DefFn2.fix_right defFn2_appM j)).and (Def3.of_def2_12
          Def2.mem))))).iff_of_equiv
      fun s => ⟨fun ⟨a, b, ha, hb, hab⟩ => by dsimp only at ha hb; rw [ha, hb]; exact hab,
                fun hab => ⟨s ⬝ₘ i, s ⬝ₘ j, rfl, rfl, hab⟩⟩)

/-- Atomic equality relation `{s ∈ₘ funsM n X | (s ⬝ₘ i) = (s ⬝ₘ j)}`. -/
noncomputable def eqRelM (X n i j : M) : M :=
  sepM (funsM n X) (DefFn1.eq_fn (DefFn2.fix_right defFn2_appM i) (DefFn2.fix_right defFn2_appM j))

/-- Atomic constant-parameter relation `{s ∈ₘ funsM n X | (s ⬝ₘ i) = a}`. -/
noncomputable def paramRelM (X n i a : M) : M :=
  sepM (funsM n X) (Def1.comp_fn (DefFn2.fix_right defFn2_appM i) (Def1.eq_const a))

/-- Existential projection `{s ∈ₘ funsM n X | ∃ x ∈ₘ X, insertM (opairM n x) s ∈ₘ R}`. -/
noncomputable def projRelM (X n R : M) : M :=
  sepM (funsM n X) (P := fun s => ∃ x : M, x ∈ₘ X ∧ insertM (opairM n x) s ∈ₘ R) (by
    have h2 : Def2 M (fun s x => x ∈ₘ X ∧ insertM (opairM n x) s ∈ₘ R) := by
      have h3 : Def3 M (fun s x p => opairM n x = p ∧ insertM p s ∈ₘ R) := by
        have hins3 : Def3 M (fun s p q => insertM p s = q) :=
          Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) defFn2_insertM)
        have hins : Def3 M (fun s _ p => insertM p s ∈ₘ R) :=
          Def3.of_def2_02 ((Def2.ex_of_def3 (hins3.and (Def3.of_def1_2 (Def1.mem_const
            R)))).iff_of_equiv fun s p =>
            ⟨fun ⟨q, hq, hqR⟩ => hq ▸ hqR, fun h => ⟨insertM p s, rfl, h⟩⟩)
        exact (Def3.of_def2_12 (DefFn2.fix_left defFn2_opairM n)).and hins
      exact (Def2.of_def1_right (Def1.mem_const X)).and
        ((Def2.ex_of_def3 h3).iff_of_equiv fun s x =>
          ⟨fun ⟨p, hp, hR⟩ => hp ▸ hR, fun h => ⟨opairM n x, rfl, h⟩⟩)
    exact Def1.ex_of_def2 h2)

/-- Slice a unary relation `R ⊆ₘ funsM 1 X` to the subset `{x ∈ₘ X | singM (opairM ∅ₘ x) ∈ₘ R}`. -/
noncomputable def sliceRelM (X R : M) : M :=
  sepM X (Def1.comp_fn
    (DefFn1.comp (DefFn2.fix_left defFn2_opairM (emptyM M)) defFn1_singM)
    (Def1.mem_const R))

@[simp]
lemma mem_memRelM {X n i j s : M} :
    s ∈ₘ memRelM X n i j ↔ IsFuncM s n X ∧ (s ⬝ₘ i) ∈ₘ (s ⬝ₘ j) := by
  simp only [memRelM, mem_sepM, mem_funsM]

@[simp]
lemma mem_eqRelM {X n i j s : M} :
    s ∈ₘ eqRelM X n i j ↔ IsFuncM s n X ∧ (s ⬝ₘ i) = (s ⬝ₘ j) := by
  simp only [eqRelM, mem_sepM, mem_funsM]

@[simp]
lemma mem_paramRelM {X n i a s : M} :
    s ∈ₘ paramRelM X n i a ↔ IsFuncM s n X ∧ (s ⬝ₘ i) = a := by
  simp only [paramRelM, mem_sepM, mem_funsM]

@[simp]
lemma mem_projRelM {X n R s : M} :
    s ∈ₘ projRelM X n R ↔ IsFuncM s n X ∧ ∃ x : M, x ∈ₘ X ∧ insertM (opairM n x) s ∈ₘ R := by
  simp only [projRelM, mem_sepM, mem_funsM]

@[simp]
lemma mem_sliceRelM {X R x : M} :
    x ∈ₘ sliceRelM X R ↔ x ∈ₘ X ∧ singM (opairM (emptyM M) x) ∈ₘ R := by
  simp only [sliceRelM, mem_sepM]

/-- Code space for atomic relations at stage `0`:
`atomCodeSpace X = natToM M 3 ×ₘ (ωₘ ×ₘ (ωₘ ×ₘ (ωₘ ×ₘ insertM ∅ₘ X)))`. -/
noncomputable def atomCodeSpace (X : M) : M :=
  natToM M 3 ×ₘ (omegaM M ×ₘ (omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X)))

/-- Evaluate an atomic code `(tag, (n, (i, (j, a))))` into an arity-tagged relation `(n, R)`. -/
noncomputable def evalAtomCode (X c : M) : M :=
  open Classical in
  let tag := fstM c
  let n := fstM (sndM c)
  let i := fstM (sndM (sndM c))
  let j := fstM (sndM (sndM (sndM c)))
  let a := sndM (sndM (sndM (sndM c)))
  if tag = emptyM M then opairM n (memRelM X n i j)
  else if tag = natToM M 1 then opairM n (eqRelM X n i j)
  else opairM n (paramRelM X n i a)

/-- Evaluate a step code `(tag, (p, q))` on `S ×ₘ S` into an arity-tagged relation `(n, R)`. -/
noncomputable def evalStepCode (X c : M) : M :=
  open Classical in
  let tag := fstM c
  let p := fstM (sndM c)
  let q := sndM (sndM c)
  let n := fstM p
  let R₁ := sndM p
  let R₂ := sndM q
  if tag = emptyM M then p
  else if tag = natToM M 1 then opairM n (funsM n X \ₘ R₁)
  else if tag = natToM M 2 then
    if fstM q = n then opairM n (R₁ ∩ₘ R₂) else p
  else
    if h : ∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m then
      opairM (Classical.choose h) (projRelM X (Classical.choose h) R₁)
    else p

lemma defFn2_evalAtomCode : DefFn2 M (evalAtomCode (M := M)) := by
  -- Helper definability for `memRelM`, `eqRelM`, `paramRelM` directly via extensionality!
  have hmemR : Definable M (fun xs : Fin 5 → M => memRelM (xs 0) (xs 1) (xs 2) (xs 3) = xs 4) := by
    have h6_lt : Definable M (fun ys : Fin 6 → M => (ys 5 ⬝ₘ ys 2) ∈ₘ (ys 5 ⬝ₘ ys 3)) := by
      have h8 : Definable M (fun ws : Fin 8 → M =>
          (ws 5 ⬝ₘ ws 2) = ws 6 ∧ (ws 5 ⬝ₘ ws 3) = ws 7 ∧ ws 6 ∈ₘ ws 7) :=
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![5, 2, 6] : Fin 3 → Fin 8)) defFn2_appM)).and
        ((Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![5, 3, 7] : Fin 3 → Fin 8)) defFn2_appM)).and
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![6, 7] : Fin 2 → Fin 8)) Def2.mem)))
      have h7 : Definable M (fun zs : Fin 7 → M =>
          ∃ b, (zs 5 ⬝ₘ zs 2) = zs 6 ∧ (zs 5 ⬝ₘ zs 3) = b ∧ zs 6 ∈ₘ b) :=
        (Definable.ex h8).iff_of_equiv fun zs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h7).iff_of_equiv fun ys => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨a, b, ha, hb, hab⟩ => ha.symm ▸ hb.symm ▸ hab,
               fun h => ⟨ys 5 ⬝ₘ ys 2, ys 5 ⬝ₘ ys 3, rfl, rfl, h⟩⟩
    have h6 : Definable M (fun ys : Fin 6 → M =>
        ys 5 ∈ₘ ys 4 ↔ IsFuncM (ys 5) (ys 1) (ys 0) ∧ (ys 5 ⬝ₘ ys 2) ∈ₘ (ys 5 ⬝ₘ ys 3)) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![5, 4] : Fin 2 → Fin 6)) Def2.mem)).iff
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![5, 1, 0] : Fin 3 → Fin 6)) def3_isFuncM)).and h6_lt)
    exact (Definable.all h6).iff_of_equiv fun xs => by
      exact ⟨fun h => extM fun s => mem_memRelM.trans (h s).symm,
             fun h s => by change s ∈ₘ xs 4 ↔ _; rw [← h]; exact mem_memRelM⟩
  have heqR : Definable M (fun xs : Fin 5 → M => eqRelM (xs 0) (xs 1) (xs 2) (xs 3) = xs 4) := by
    have h6_eq : Definable M (fun ys : Fin 6 → M => (ys 5 ⬝ₘ ys 2) = (ys 5 ⬝ₘ ys 3)) := by
      have h7 : Definable M (fun zs : Fin 7 → M => (zs 5 ⬝ₘ zs 2) = zs 6 ∧ (zs 5 ⬝ₘ zs 3) = zs 6) :=
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![5, 2, 6] : Fin 3 → Fin 7)) defFn2_appM)).and
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![5, 3, 6] : Fin 3 → Fin 7)) defFn2_appM))
      exact (Definable.ex h7).iff_of_equiv fun ys => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨ys 5 ⬝ₘ ys 3, h, rfl⟩⟩
    have h6 : Definable M (fun ys : Fin 6 → M =>
        ys 5 ∈ₘ ys 4 ↔ IsFuncM (ys 5) (ys 1) (ys 0) ∧ (ys 5 ⬝ₘ ys 2) = (ys 5 ⬝ₘ ys 3)) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![5, 4] : Fin 2 → Fin 6)) Def2.mem)).iff
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![5, 1, 0] : Fin 3 → Fin 6)) def3_isFuncM)).and h6_eq)
    exact (Definable.all h6).iff_of_equiv fun xs => by
      exact ⟨fun h => extM fun s => mem_eqRelM.trans (h s).symm,
             fun h s => by change s ∈ₘ xs 4 ↔ _; rw [← h]; exact mem_eqRelM⟩
  have hparR : Definable M (fun xs : Fin 5 → M => paramRelM (xs 0) (xs 1) (xs 2) (xs 3) = xs 4) :=
    by
    have h6 : Definable M (fun ys : Fin 6 → M =>
        ys 5 ∈ₘ ys 4 ↔ IsFuncM (ys 5) (ys 1) (ys 0) ∧ (ys 5 ⬝ₘ ys 2) = ys 3) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![5, 4] : Fin 2 → Fin 6)) Def2.mem)).iff
        ((Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![5, 1, 0] : Fin 3 → Fin 6)) def3_isFuncM)).and
         (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![5, 2, 3] : Fin 3 → Fin 6)) defFn2_appM)))
    exact (Definable.all h6).iff_of_equiv fun xs => by
      exact ⟨fun h => extM fun s => mem_paramRelM.trans (h s).symm,
             fun h s => by change s ∈ₘ xs 4 ↔ _; rw [← h]; exact mem_paramRelM⟩
  -- Unpack the 5 fields `(tag, n, i, j, a)` of `c` into 5 existential witnesses!
  have h8 : Definable M (fun ws : Fin 8 → M =>
      fstM (ws 1) = ws 3 ∧
      fstM (sndM (ws 1)) = ws 4 ∧
      fstM (sndM (sndM (ws 1))) = ws 5 ∧
      fstM (sndM (sndM (sndM (ws 1)))) = ws 6 ∧
      sndM (sndM (sndM (sndM (ws 1)))) = ws 7 ∧
      ((ws 3 = emptyM M ∧ opairM (ws 4) (memRelM (ws 0) (ws 4) (ws 5) (ws 6)) = ws 2) ∨
       (ws 3 ≠ emptyM M ∧ ws 3 = natToM M 1 ∧ opairM (ws 4) (eqRelM (ws 0) (ws 4) (ws 5) (ws 6)) =
         ws 2) ∨
       (ws 3 ≠ emptyM M ∧ ws 3 ≠ natToM M 1 ∧ opairM (ws 4) (paramRelM (ws 0) (ws 4) (ws 5)
         (ws 7)) = ws 2))) := by
    have hf1 : DefFn1 M (fun c => fstM (sndM c)) := DefFn1.comp defFn1_sndM defFn1_fstM
    have hf2 : DefFn1 M (fun c => fstM (sndM (sndM c))) :=
      DefFn1.comp (f := sndM) defFn1_sndM hf1
    have hf3 : DefFn1 M (fun c => fstM (sndM (sndM (sndM c)))) :=
      DefFn1.comp (f := sndM) defFn1_sndM hf2
    have hf4 : DefFn1 M (fun c => sndM (sndM (sndM (sndM c)))) :=
      DefFn1.comp (f := sndM) defFn1_sndM
        (DefFn1.comp (f := sndM) defFn1_sndM (DefFn1.comp (f := sndM) defFn1_sndM defFn1_sndM))
    have hb0 : Definable M (fun ws : Fin 8 → M => opairM (ws 4) (memRelM (ws 0) (ws 4) (ws 5)
      (ws 6)) = ws 2) := by
      have h9 : Definable M (fun vs : Fin 9 → M =>
          memRelM (vs 0) (vs 4) (vs 5) (vs 6) = vs 8 ∧ opairM (vs 4) (vs 8) = vs 2) :=
        (Definable.iff_of_equiv (fun vs => by simp)
          (Definable.reindex (g := (![0, 4, 5, 6, 8] : Fin 5 → Fin 9)) hmemR)).and
        (Definable.iff_of_equiv (fun vs => by simp)
          (Definable.reindex (g := (![4, 8, 2] : Fin 3 → Fin 9)) defFn2_opairM))
      exact (Definable.ex h9).iff_of_equiv fun ws => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨R, hR, ho⟩ => hR ▸ ho, fun h => ⟨memRelM (ws 0) (ws 4) (ws 5) (ws 6), rfl, h⟩⟩
    have hb1 : Definable M (fun ws : Fin 8 → M => opairM (ws 4) (eqRelM (ws 0) (ws 4) (ws 5)
      (ws 6)) = ws 2) := by
      have h9 : Definable M (fun vs : Fin 9 → M =>
          eqRelM (vs 0) (vs 4) (vs 5) (vs 6) = vs 8 ∧ opairM (vs 4) (vs 8) = vs 2) :=
        (Definable.iff_of_equiv (fun vs => by simp)
          (Definable.reindex (g := (![0, 4, 5, 6, 8] : Fin 5 → Fin 9)) heqR)).and
        (Definable.iff_of_equiv (fun vs => by simp)
          (Definable.reindex (g := (![4, 8, 2] : Fin 3 → Fin 9)) defFn2_opairM))
      exact (Definable.ex h9).iff_of_equiv fun ws => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨R, hR, ho⟩ => hR ▸ ho, fun h => ⟨eqRelM (ws 0) (ws 4) (ws 5) (ws 6), rfl, h⟩⟩
    have hb2 : Definable M (fun ws : Fin 8 → M => opairM (ws 4) (paramRelM (ws 0) (ws 4) (ws 5)
      (ws 7)) = ws 2) := by
      have h9 : Definable M (fun vs : Fin 9 → M =>
          paramRelM (vs 0) (vs 4) (vs 5) (vs 7) = vs 8 ∧ opairM (vs 4) (vs 8) = vs 2) :=
        (Definable.iff_of_equiv (fun vs => by simp)
          (Definable.reindex (g := (![0, 4, 5, 7, 8] : Fin 5 → Fin 9)) hparR)).and
        (Definable.iff_of_equiv (fun vs => by simp)
          (Definable.reindex (g := (![4, 8, 2] : Fin 3 → Fin 9)) defFn2_opairM))
      exact (Definable.ex h9).iff_of_equiv fun ws => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨R, hR, ho⟩ => hR ▸ ho, fun h => ⟨paramRelM (ws 0) (ws 4) (ws 5) (ws 7), rfl, h⟩⟩
    have htag0 : Definable M (fun ws : Fin 8 → M => ws 3 = emptyM M) :=
      Definable.iff_of_equiv (fun ws => by simp)
        (Definable.reindex (g := (![3] : Fin 1 → Fin 8)) (Def1.eq_const (emptyM M)))
    have htag1 : Definable M (fun ws : Fin 8 → M => ws 3 = natToM M 1) :=
      Definable.iff_of_equiv (fun ws => by simp)
        (Definable.reindex (g := (![3] : Fin 1 → Fin 8)) (Def1.eq_const (natToM M 1)))
    exact (Definable.iff_of_equiv (fun ws => by simp)
        (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 8)) defFn1_fstM)).and
      ((Definable.iff_of_equiv (fun ws => by simp)
        (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 8)) hf1)).and
      ((Definable.iff_of_equiv (fun ws => by simp)
        (Definable.reindex (g := (![1, 5] : Fin 2 → Fin 8)) hf2)).and
      ((Definable.iff_of_equiv (fun ws => by simp)
        (Definable.reindex (g := (![1, 6] : Fin 2 → Fin 8)) hf3)).and
      ((Definable.iff_of_equiv (fun ws => by simp)
        (Definable.reindex (g := (![1, 7] : Fin 2 → Fin 8)) hf4)).and
      ((htag0.and hb0).or ((htag0.not.and (htag1.and hb1)).or (htag0.not.and (htag1.not.and
        hb2))))))))
  -- Peel the 5 existentials one at a time with explicit target types!
  have h7 : Definable M (fun xs : Fin 7 → M => ∃ a : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = xs 4 ∧ fstM (sndM (sndM (xs 1))) = xs 5 ∧
      fstM (sndM (sndM (sndM (xs 1)))) = xs 6 ∧ sndM (sndM (sndM (sndM (xs 1)))) = a ∧
      ((xs 3 = emptyM M ∧ opairM (xs 4) (memRelM (xs 0) (xs 4) (xs 5) (xs 6)) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM (xs 4) (eqRelM (xs 0) (xs 4) (xs 5) (xs 6)) =
         xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ opairM (xs 4) (paramRelM (xs 0) (xs 4) (xs 5) a) =
         xs 2))) :=
    (Definable.ex h8).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h6 : Definable M (fun xs : Fin 6 → M => ∃ j a : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = xs 4 ∧ fstM (sndM (sndM (xs 1))) = xs 5 ∧
      fstM (sndM (sndM (sndM (xs 1)))) = j ∧ sndM (sndM (sndM (sndM (xs 1)))) = a ∧
      ((xs 3 = emptyM M ∧ opairM (xs 4) (memRelM (xs 0) (xs 4) (xs 5) j) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM (xs 4) (eqRelM (xs 0) (xs 4) (xs 5) j) =
         xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ opairM (xs 4) (paramRelM (xs 0) (xs 4) (xs 5) a) =
         xs 2))) :=
    (Definable.ex h7).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h5 : Definable M (fun xs : Fin 5 → M => ∃ i j a : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = xs 4 ∧ fstM (sndM (sndM (xs 1))) = i ∧
      fstM (sndM (sndM (sndM (xs 1)))) = j ∧ sndM (sndM (sndM (sndM (xs 1)))) = a ∧
      ((xs 3 = emptyM M ∧ opairM (xs 4) (memRelM (xs 0) (xs 4) i j) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM (xs 4) (eqRelM (xs 0) (xs 4) i j) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ opairM (xs 4) (paramRelM (xs 0) (xs 4) i a) =
         xs 2))) :=
    (Definable.ex h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h4 : Definable M (fun xs : Fin 4 → M => ∃ n i j a : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = n ∧ fstM (sndM (sndM (xs 1))) = i ∧
      fstM (sndM (sndM (sndM (xs 1)))) = j ∧ sndM (sndM (sndM (sndM (xs 1)))) = a ∧
      ((xs 3 = emptyM M ∧ opairM n (memRelM (xs 0) n i j) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM n (eqRelM (xs 0) n i j) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ opairM n (paramRelM (xs 0) n i a) = xs 2))) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3 : Def3 M (fun X c y => ∃ tag n i j a : M,
      fstM c = tag ∧ fstM (sndM c) = n ∧ fstM (sndM (sndM c)) = i ∧
      fstM (sndM (sndM (sndM c))) = j ∧ sndM (sndM (sndM (sndM c))) = a ∧
      ((tag = emptyM M ∧ opairM n (memRelM X n i j) = y) ∨
       (tag ≠ emptyM M ∧ tag = natToM M 1 ∧ opairM n (eqRelM X n i j) = y) ∨
       (tag ≠ emptyM M ∧ tag ≠ natToM M 1 ∧ opairM n (paramRelM X n i a) = y))) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  refine h3.iff_of_equiv fun X c y => ?_
  constructor
  · rintro ⟨tag, n, i, j, a, rfl, rfl, rfl, rfl, rfl, hcases⟩
    dsimp only [evalAtomCode]
    rcases hcases with ⟨h0, heq⟩ | ⟨h0, h1, heq⟩ | ⟨h0, h1, heq⟩
    · simp only [eq_true h0, ↓reduceIte]; exact heq
    · simp only [eq_false h0, eq_true h1, ↓reduceIte]; exact heq
    · simp only [eq_false h0, eq_false h1, ↓reduceIte]; exact heq
  · intro h
    refine ⟨fstM c, fstM (sndM c), fstM (sndM (sndM c)),
      fstM (sndM (sndM (sndM c))), sndM (sndM (sndM (sndM c))),
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [evalAtomCode] at h
    split_ifs at h with h0 h1
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr (Or.inl ⟨h0, h1, h⟩)
    · exact Or.inr (Or.inr ⟨h0, h1, h⟩)

private lemma definable_projRel_graph :
    Definable M (fun xs : Fin 4 → M => projRelM (xs 0) (xs 1) (xs 2) = xs 3) := by
  have h6 : Definable M (fun zs : Fin 6 → M => zs 5 ∈ₘ zs 0 ∧ insertM (opairM (zs 1) (zs 5))
    (zs 4) ∈ₘ zs 2) := by
    have hins : Definable M (fun zs : Fin 6 → M => insertM (opairM (zs 1) (zs 5)) (zs 4) ∈ₘ zs
      2) := by
      have h8 : Definable M (fun ws : Fin 8 → M =>
          opairM (ws 1) (ws 5) = ws 6 ∧ insertM (ws 6) (ws 4) = ws 7 ∧ ws 7 ∈ₘ ws 2) :=
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![1, 5, 6] : Fin 3 → Fin 8)) defFn2_opairM)).and
        ((Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![6, 4, 7] : Fin 3 → Fin 8)) defFn2_insertM)).and
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![7, 2] : Fin 2 → Fin 8)) Def2.mem)))
      have h7 : Definable M (fun vs : Fin 7 → M =>
          ∃ u, opairM (vs 1) (vs 5) = vs 6 ∧ insertM (vs 6) (vs 4) = u ∧ u ∈ₘ vs 2) :=
        (Definable.ex h8).iff_of_equiv fun vs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h7).iff_of_equiv fun zs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨p, u, hp, hu, hm⟩ => by rw [← hp] at hu; rw [← hu] at hm; exact hm,
               fun h => ⟨opairM (zs 1) (zs 5), insertM (opairM (zs 1) (zs 5)) (zs 4), rfl, rfl,
                 h⟩⟩
    exact (Definable.iff_of_equiv (fun zs => by simp)
      (Definable.reindex (g := (![5, 0] : Fin 2 → Fin 6)) Def2.mem)).and hins
  have h5_ex : Definable M (fun ys : Fin 5 → M =>
      ∃ x, x ∈ₘ ys 0 ∧ insertM (opairM (ys 1) x) (ys 4) ∈ₘ ys 2) :=
    (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
  have h5 : Definable M (fun ys : Fin 5 → M =>
      ys 4 ∈ₘ ys 3 ↔ IsFuncM (ys 4) (ys 1) (ys 0) ∧
        ∃ x, x ∈ₘ ys 0 ∧ insertM (opairM (ys 1) x) (ys 4) ∈ₘ ys 2) :=
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![4, 3] : Fin 2 → Fin 5)) Def2.mem)).iff
      ((Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![4, 1, 0] : Fin 3 → Fin 5)) def3_isFuncM)).and h5_ex)
  exact (Definable.all h5).iff_of_equiv fun xs => by
    exact ⟨fun h => extM fun s => mem_projRelM.trans (h s).symm,
           fun h s => by change s ∈ₘ xs 3 ↔ _; rw [← h]; exact mem_projRelM⟩
-- Unpack `(tag, p, q, n, R₁, R₂)` into 6 witnesses (`Fin 9`: `0=X, 1=c, 2=y, 3=tag, 4=p, 5=q,
-- 6=n, 7=R₁, 8=R₂`)!

private lemma definable_evalStep_cases : Definable M (fun ws : Fin 9 → M =>
      fstM (ws 1) = ws 3 ∧ fstM (sndM (ws 1)) = ws 4 ∧ sndM (sndM (ws 1)) = ws 5 ∧
      fstM (ws 4) = ws 6 ∧ sndM (ws 4) = ws 7 ∧ sndM (ws 5) = ws 8 ∧
      ((ws 3 = emptyM M ∧ ws 4 = ws 2) ∨
       (ws 3 ≠ emptyM M ∧ ws 3 = natToM M 1 ∧ opairM (ws 6) (funsM (ws 6) (ws 0) \ₘ ws 7) = ws 2) ∨
       (ws 3 ≠ emptyM M ∧ ws 3 ≠ natToM M 1 ∧ ws 3 = natToM M 2 ∧
         ((fstM (ws 5) = ws 6 ∧ opairM (ws 6) (ws 7 ∩ₘ ws 8) = ws 2) ∨
          (fstM (ws 5) ≠ ws 6 ∧ ws 4 = ws 2))) ∨
       (ws 3 ≠ emptyM M ∧ ws 3 ≠ natToM M 1 ∧ ws 3 ≠ natToM M 2 ∧
         ((∃ m : M, m ∈ₘ omegaM M ∧ ws 6 = succOrdM m ∧ opairM m (projRelM (ws 0) m (ws 7)) =
           ws 2) ∨
          ((¬ ∃ m : M, m ∈ₘ omegaM M ∧ ws 6 = succOrdM m) ∧ ws 4 = ws 2))))) := by
  have hprojR := definable_projRel_graph (M := M)
  have ht0 : Definable M (fun ws : Fin 9 → M => ws 3 = emptyM M) :=
    Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![3] : Fin 1 → Fin 9)) (Def1.eq_const (emptyM M)))
  have ht1 : Definable M (fun ws : Fin 9 → M => ws 3 = natToM M 1) :=
    Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![3] : Fin 1 → Fin 9)) (Def1.eq_const (natToM M 1)))
  have ht2 : Definable M (fun ws : Fin 9 → M => ws 3 = natToM M 2) :=
    Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![3] : Fin 1 → Fin 9)) (Def1.eq_const (natToM M 2)))
  have hp_eq : Definable M (fun ws : Fin 9 → M => ws 4 = ws 2) := Definable.eq 4 2
  have hcomp : Definable M (fun ws : Fin 9 → M => opairM (ws 6) (funsM (ws 6) (ws 0) \ₘ ws 7) =
    ws 2) := by
    have h11 : Definable M (fun vs : Fin 11 → M =>
        funsM (vs 6) (vs 0) = vs 9 ∧ (vs 9 \ₘ vs 7) = vs 10 ∧ opairM (vs 6) (vs 10) = vs 2) :=
      (Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![6, 0, 9] : Fin 3 → Fin 11)) defFn2_funsM)).and
      ((Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![9, 7, 10] : Fin 3 → Fin 11)) defFn2_sdiffM)).and
      (Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![6, 10, 2] : Fin 3 → Fin 11)) defFn2_opairM)))
    have h10 := (Definable.ex h11).iff_of_equiv fun vs => by simp only [Fin.snoc]; rfl
    exact (Definable.ex h10).iff_of_equiv fun ws => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨F, D, hF, hD, ho⟩ => by rw [← hF] at hD; rw [← hD] at ho; exact ho,
             fun h => ⟨funsM (ws 6) (ws 0), funsM (ws 6) (ws 0) \ₘ ws 7, rfl, rfl, h⟩⟩
  have hfq : Definable M (fun ws : Fin 9 → M => fstM (ws 5) = ws 6) :=
    Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![5, 6] : Fin 2 → Fin 9)) defFn1_fstM)
  have hint : Definable M (fun ws : Fin 9 → M => opairM (ws 6) (ws 7 ∩ₘ ws 8) = ws 2) := by
    have h10 : Definable M (fun vs : Fin 10 → M =>
        (vs 7 ∩ₘ vs 8) = vs 9 ∧ opairM (vs 6) (vs 9) = vs 2) :=
      (Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![7, 8, 9] : Fin 3 → Fin 10)) defFn2_interM)).and
      (Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![6, 9, 2] : Fin 3 → Fin 10)) defFn2_opairM))
    exact (Definable.ex h10).iff_of_equiv fun ws => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨I, hI, ho⟩ => hI ▸ ho, fun h => ⟨ws 7 ∩ₘ ws 8, rfl, h⟩⟩
  have hproj_pos : Definable M (fun ws : Fin 9 → M =>
      ∃ m : M, m ∈ₘ omegaM M ∧ ws 6 = succOrdM m ∧ opairM m (projRelM (ws 0) m (ws 7)) =
        ws 2) := by
    have h11 : Definable M (fun vs : Fin 11 → M =>
        vs 9 ∈ₘ omegaM M ∧ succOrdM (vs 9) = vs 6 ∧
        projRelM (vs 0) (vs 9) (vs 7) = vs 10 ∧ opairM (vs 9) (vs 10) = vs 2) :=
      (Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![9] : Fin 1 → Fin 11)) (Def1.mem_const (omegaM M)))).and
      ((Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![9, 6] : Fin 2 → Fin 11)) defFn1_succOrdM)).and
      ((Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![0, 9, 7, 10] : Fin 4 → Fin 11)) hprojR)).and
      (Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![9, 10, 2] : Fin 3 → Fin 11)) defFn2_opairM))))
    have h10 := (Definable.ex h11).iff_of_equiv fun vs => by simp only [Fin.snoc]; rfl
    exact (Definable.ex h10).iff_of_equiv fun ws => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨m, P, hm, hs, hP, ho⟩ => ⟨m, hm, hs.symm, hP ▸ ho⟩,
             fun ⟨m, hm, hs, ho⟩ => ⟨m, projRelM (ws 0) m (ws 7), hm, hs.symm, rfl, ho⟩⟩
  have hsucc_ex : Definable M (fun ws : Fin 9 → M => ∃ m : M, m ∈ₘ omegaM M ∧ ws 6 =
    succOrdM m) := by
    have h10 : Definable M (fun vs : Fin 10 → M => vs 9 ∈ₘ omegaM M ∧ succOrdM (vs 9) = vs 6) :=
      (Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![9] : Fin 1 → Fin 10)) (Def1.mem_const (omegaM M)))).and
      (Definable.iff_of_equiv (fun vs => by simp)
        (Definable.reindex (g := (![9, 6] : Fin 2 → Fin 10)) defFn1_succOrdM))
    exact (Definable.ex h10).iff_of_equiv fun ws => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨m, hm, hs⟩ => ⟨m, hm, hs.symm⟩, fun ⟨m, hm, hs⟩ => ⟨m, hm, hs.symm⟩⟩
  exact (Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 9)) defFn1_fstM)).and
    ((Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 9)) (DefFn1.comp defFn1_sndM
        defFn1_fstM))).and
    ((Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![1, 5] : Fin 2 → Fin 9)) (DefFn1.comp defFn1_sndM
        defFn1_sndM))).and
    ((Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![4, 6] : Fin 2 → Fin 9)) defFn1_fstM)).and
    ((Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![4, 7] : Fin 2 → Fin 9)) defFn1_sndM)).and
    ((Definable.iff_of_equiv (fun ws => by simp)
      (Definable.reindex (g := (![5, 8] : Fin 2 → Fin 9)) defFn1_sndM)).and
    ((ht0.and hp_eq).or
     ((ht0.not.and (ht1.and hcomp)).or
     ((ht0.not.and (ht1.not.and (ht2.and ((hfq.and hint).or (hfq.not.and hp_eq))))).or
      (ht0.not.and (ht1.not.and (ht2.not.and (hproj_pos.or (hsucc_ex.not.and hp_eq)))))))))))))

lemma defFn2_evalStepCode : DefFn2 M (evalStepCode (M := M)) := by
  have h9 := definable_evalStep_cases (M := M)
  have h8 : Definable M (fun xs : Fin 8 → M => ∃ R₂ : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = xs 4 ∧ sndM (sndM (xs 1)) = xs 5 ∧
      fstM (xs 4) = xs 6 ∧ sndM (xs 4) = xs 7 ∧ sndM (xs 5) = R₂ ∧
      ((xs 3 = emptyM M ∧ xs 4 = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM (xs 6) (funsM (xs 6) (xs 0) \ₘ xs 7) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 = natToM M 2 ∧
         ((fstM (xs 5) = xs 6 ∧ opairM (xs 6) (xs 7 ∩ₘ R₂) = xs 2) ∨
          (fstM (xs 5) ≠ xs 6 ∧ xs 4 = xs 2))) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 ≠ natToM M 2 ∧
         ((∃ m : M, m ∈ₘ omegaM M ∧ xs 6 = succOrdM m ∧ opairM m (projRelM (xs 0) m (xs 7)) =
           xs 2) ∨
          ((¬ ∃ m : M, m ∈ₘ omegaM M ∧ xs 6 = succOrdM m) ∧ xs 4 = xs 2))))) :=
    (Definable.ex h9).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h7 : Definable M (fun xs : Fin 7 → M => ∃ R₁ R₂ : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = xs 4 ∧ sndM (sndM (xs 1)) = xs 5 ∧
      fstM (xs 4) = xs 6 ∧ sndM (xs 4) = R₁ ∧ sndM (xs 5) = R₂ ∧
      ((xs 3 = emptyM M ∧ xs 4 = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM (xs 6) (funsM (xs 6) (xs 0) \ₘ R₁) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 = natToM M 2 ∧
         ((fstM (xs 5) = xs 6 ∧ opairM (xs 6) (R₁ ∩ₘ R₂) = xs 2) ∨
          (fstM (xs 5) ≠ xs 6 ∧ xs 4 = xs 2))) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 ≠ natToM M 2 ∧
         ((∃ m : M, m ∈ₘ omegaM M ∧ xs 6 = succOrdM m ∧ opairM m (projRelM (xs 0) m R₁) = xs 2) ∨
          ((¬ ∃ m : M, m ∈ₘ omegaM M ∧ xs 6 = succOrdM m) ∧ xs 4 = xs 2))))) :=
    (Definable.ex h8).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h6 : Definable M (fun xs : Fin 6 → M => ∃ n R₁ R₂ : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = xs 4 ∧ sndM (sndM (xs 1)) = xs 5 ∧
      fstM (xs 4) = n ∧ sndM (xs 4) = R₁ ∧ sndM (xs 5) = R₂ ∧
      ((xs 3 = emptyM M ∧ xs 4 = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM n (funsM n (xs 0) \ₘ R₁) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 = natToM M 2 ∧
         ((fstM (xs 5) = n ∧ opairM n (R₁ ∩ₘ R₂) = xs 2) ∨
          (fstM (xs 5) ≠ n ∧ xs 4 = xs 2))) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 ≠ natToM M 2 ∧
         ((∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m ∧ opairM m (projRelM (xs 0) m R₁) = xs 2) ∨
          ((¬ ∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m) ∧ xs 4 = xs 2))))) :=
    (Definable.ex h7).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h5 : Definable M (fun xs : Fin 5 → M => ∃ q n R₁ R₂ : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = xs 4 ∧ sndM (sndM (xs 1)) = q ∧
      fstM (xs 4) = n ∧ sndM (xs 4) = R₁ ∧ sndM q = R₂ ∧
      ((xs 3 = emptyM M ∧ xs 4 = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM n (funsM n (xs 0) \ₘ R₁) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 = natToM M 2 ∧
         ((fstM q = n ∧ opairM n (R₁ ∩ₘ R₂) = xs 2) ∨
          (fstM q ≠ n ∧ xs 4 = xs 2))) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 ≠ natToM M 2 ∧
         ((∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m ∧ opairM m (projRelM (xs 0) m R₁) = xs 2) ∨
          ((¬ ∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m) ∧ xs 4 = xs 2))))) :=
    (Definable.ex h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h4 : Definable M (fun xs : Fin 4 → M => ∃ p q n R₁ R₂ : M,
      fstM (xs 1) = xs 3 ∧ fstM (sndM (xs 1)) = p ∧ sndM (sndM (xs 1)) = q ∧
      fstM p = n ∧ sndM p = R₁ ∧ sndM q = R₂ ∧
      ((xs 3 = emptyM M ∧ p = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 = natToM M 1 ∧ opairM n (funsM n (xs 0) \ₘ R₁) = xs 2) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 = natToM M 2 ∧
         ((fstM q = n ∧ opairM n (R₁ ∩ₘ R₂) = xs 2) ∨
          (fstM q ≠ n ∧ p = xs 2))) ∨
       (xs 3 ≠ emptyM M ∧ xs 3 ≠ natToM M 1 ∧ xs 3 ≠ natToM M 2 ∧
         ((∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m ∧ opairM m (projRelM (xs 0) m R₁) = xs 2) ∨
          ((¬ ∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m) ∧ p = xs 2))))) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3 : Def3 M (fun X c y => ∃ tag p q n R₁ R₂ : M,
      fstM c = tag ∧ fstM (sndM c) = p ∧ sndM (sndM c) = q ∧
      fstM p = n ∧ sndM p = R₁ ∧ sndM q = R₂ ∧
      ((tag = emptyM M ∧ p = y) ∨
       (tag ≠ emptyM M ∧ tag = natToM M 1 ∧ opairM n (funsM n X \ₘ R₁) = y) ∨
       (tag ≠ emptyM M ∧ tag ≠ natToM M 1 ∧ tag = natToM M 2 ∧
         ((fstM q = n ∧ opairM n (R₁ ∩ₘ R₂) = y) ∨
          (fstM q ≠ n ∧ p = y))) ∨
       (tag ≠ emptyM M ∧ tag ≠ natToM M 1 ∧ tag ≠ natToM M 2 ∧
         ((∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m ∧ opairM m (projRelM X m R₁) = y) ∨
          ((¬ ∃ m : M, m ∈ₘ omegaM M ∧ n = succOrdM m) ∧ p = y))))) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  refine h3.iff_of_equiv fun X c y => ?_
  constructor
  · rintro ⟨tag, p, q, n, R₁, R₂, rfl, rfl, rfl, rfl, rfl, rfl, hcases⟩
    dsimp only [evalStepCode]
    rcases hcases with ⟨h0, heq⟩ | ⟨h0, h1, heq⟩ | ⟨h0, h1, h2, hc2⟩ | ⟨h0, h1, h2, hc3⟩
    · simp only [eq_true h0, ↓reduceIte]; exact heq
    · simp only [eq_false h0, eq_true h1, ↓reduceIte]; exact heq
    · rcases hc2 with ⟨hfq, heq⟩ | ⟨hfq, heq⟩
      · simp only [eq_false h0, eq_false h1, eq_true h2, eq_true hfq, ↓reduceIte]; exact heq
      · simp only [eq_false h0, eq_false h1, eq_true h2, eq_false hfq, ↓reduceIte]; exact heq
    · rcases hc3 with ⟨m, hm, hsm, heq⟩ | ⟨hnot, heq⟩
      · have hex : ∃ m' : M, m' ∈ₘ omegaM M ∧ fstM (fstM (sndM c)) = succOrdM m' := ⟨m, hm, hsm⟩
        simp only [eq_false h0, eq_false h1, eq_false h2, ↓reduceIte, hex, ↓reduceDIte]
        have hch := Classical.choose_spec hex
        have hmeq : Classical.choose hex = m :=
          succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal hch.1)
            (isOrdinalM_mem omegaM_isOrdinal hm) (hch.2.symm.trans hsm)
        rwa [hmeq]
      · simp only [eq_false h0, eq_false h1, eq_false h2, ↓reduceIte, hnot, ↓reduceDIte]; exact heq
  · intro h
    refine ⟨fstM c, fstM (sndM c), sndM (sndM c),
      fstM (fstM (sndM c)), sndM (fstM (sndM c)), sndM (sndM (sndM c)),
      rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [evalStepCode] at h
    split_ifs at h with h0 h1 h2 hfq hex
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr (Or.inl ⟨h0, h1, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, Or.inl ⟨hfq, h⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, Or.inr ⟨hfq, h⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2,
        Or.inl ⟨Classical.choose hex, (Classical.choose_spec hex).1,
          (Classical.choose_spec hex).2, h⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, Or.inr ⟨hex, h⟩⟩))

/-- Stage `0` of Kunen's definable relations on `X`. -/
noncomputable def stage0M (X : M) : M :=
  imageM (atomCodeSpace X) (DefFn2.fix_left defFn2_evalAtomCode X)

/-- One closure step on a set `S` of arity-tagged relations over `X`. -/
noncomputable def stageStepM (X S : M) : M :=
  imageM (natToM M 4 ×ₘ (S ×ₘ S)) (DefFn2.fix_left defFn2_evalStepCode X)

lemma defFn1_stage0M : DefFn1 M (stage0M (M := M)) := by
  have hcode : DefFn1 M (atomCodeSpace (M := M)) := by
    have h4 : DefFn1 M (fun X => omegaM M ×ₘ insertM (emptyM M) X) :=
      DefFn1.comp (f := fun X => insertM (emptyM M) X) (DefFn2.fix_left defFn2_insertM (emptyM M))
        (DefFn2.fix_left defFn2_prodM (omegaM M))
    have h3 : DefFn1 M (fun X => omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X)) :=
      DefFn1.comp (f := fun X => omegaM M ×ₘ insertM (emptyM M) X) h4
        (DefFn2.fix_left defFn2_prodM (omegaM M))
    have h2 : DefFn1 M (fun X => omegaM M ×ₘ (omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X))) :=
      DefFn1.comp (f := fun X => omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X)) h3
        (DefFn2.fix_left defFn2_prodM (omegaM M))
    exact DefFn1.comp (f := fun X => omegaM M ×ₘ (omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X)))
      h2
      (DefFn2.fix_left defFn2_prodM (natToM M 3))
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 2 ∈ₘ xs 1 ↔ ∃ c, c ∈ₘ atomCodeSpace (xs 0) ∧ evalAtomCode (xs 0) c = xs 2) := by
    have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ atomCodeSpace (ys 0) ∧ evalAtomCode
      (ys 0) (ys 4) = ys 2) := by
      have h6 : Definable M (fun zs : Fin 6 → M => atomCodeSpace (zs 0) = zs 5 ∧ zs 4 ∈ₘ zs 5) :=
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![0, 5] : Fin 2 → Fin 6)) hcode)).and
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) Def2.mem))
      have h5_c : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ atomCodeSpace (ys 0)) :=
        (Definable.ex h6).iff_of_equiv fun ys => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨C, hC, hm⟩ => hC ▸ hm, fun h => ⟨atomCodeSpace (ys 0), rfl, h⟩⟩
      exact h5_c.and (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![0, 4, 2] : Fin 3 → Fin 5)) defFn2_evalAtomCode))
    have h4_rhs : Definable M (fun xs : Fin 4 → M => ∃ c, c ∈ₘ atomCodeSpace (xs 0) ∧ evalAtomCode
      (xs 0) c = xs 2) :=
      (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 1] : Fin 2 → Fin 4)) Def2.mem)).iff h4_rhs
  have h3 : Def3 M (fun X W y => y ∈ₘ W ↔ ∃ c, c ∈ₘ atomCodeSpace X ∧ evalAtomCode X c = y) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 1, 2, 2] : Fin 4 → Fin 3)) h4)
  exact (Def2.all_of_def3 h3).iff_of_equiv fun X W =>
    ⟨fun h => extM fun y => (mem_imageM _).trans (h y).symm,
     fun h y => by rw [← h, stage0M, mem_imageM]⟩

lemma defFn2_stageStepM : DefFn2 M (stageStepM (M := M)) := by
  have hdom : DefFn1 M (fun S => natToM M 4 ×ₘ (S ×ₘ S)) :=
    DefFn1.comp (DefFn2.diag_fn (h := prodM) defFn2_prodM) (DefFn2.fix_left defFn2_prodM
      (natToM M 4))
  have h5 : Definable M (fun ys : Fin 5 → M =>
      ys 4 ∈ₘ (natToM M 4 ×ₘ (ys 1 ×ₘ ys 1)) ∧ evalStepCode (ys 0) (ys 4) = ys 3) := by
    have h6 : Definable M (fun zs : Fin 6 → M => (natToM M 4 ×ₘ (zs 1 ×ₘ zs 1)) = zs 5 ∧
      zs 4 ∈ₘ zs 5) :=
      (Definable.iff_of_equiv (fun zs => by simp)
        (Definable.reindex (g := (![1, 5] : Fin 2 → Fin 6)) hdom)).and
      (Definable.iff_of_equiv (fun zs => by simp)
        (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) Def2.mem))
    have h5_c : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ (natToM M 4 ×ₘ (ys 1 ×ₘ ys 1))) :=
      (Definable.ex h6).iff_of_equiv fun ys => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨D, hD, hm⟩ => hD ▸ hm, fun h => ⟨natToM M 4 ×ₘ (ys 1 ×ₘ ys 1), rfl, h⟩⟩
    exact h5_c.and (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![0, 4, 3] : Fin 3 → Fin 5)) defFn2_evalStepCode))
  have h4_rhs : Definable M (fun xs : Fin 4 → M =>
      ∃ c, c ∈ₘ (natToM M 4 ×ₘ (xs 1 ×ₘ xs 1)) ∧ evalStepCode (xs 0) c = xs 3) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 2 ↔ ∃ c, c ∈ₘ (natToM M 4 ×ₘ (xs 1 ×ₘ xs 1)) ∧ evalStepCode (xs 0) c = xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).iff h4_rhs
  exact (Definable.all h4).iff_of_equiv fun xs => by
    exact ⟨fun h => extM fun y => (mem_imageM _).trans (h y).symm,
           fun h y => by
             change y ∈ₘ xs 2 ↔ ∃ c, c ∈ₘ (natToM M 4 ×ₘ (xs 1 ×ₘ xs 1)) ∧ evalStepCode (xs 0) c = y
             rw [← h, stageStepM, mem_imageM]⟩

/-- The `ωₘ`-sequence of stages `stageSeqM X : ωₘ → ranM (stageSeqM X)`. -/
lemma stageSeqM_exists (X : M) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧
      (F ⬝ₘ emptyM M) = stage0M X ∧
      ∀ k : M, k ∈ₘ omegaM M → (F ⬝ₘ succOrdM k) = stageStepM X (F ⬝ₘ k) :=
  omega_rec (stage0M X) (DefFn2.fix_left defFn2_stageStepM X)

/-- The internal sequence of constructible levels through the given ordinal. -/
noncomputable def stageSeqM (X : M) : M :=
  Classical.choose (stageSeqM_exists X)

lemma stageSeqM_isFunc (X : M) : IsFuncM (stageSeqM X) (omegaM M) (ranM (stageSeqM X)) :=
  (Classical.choose_spec (stageSeqM_exists X)).1

lemma stageSeqM_zero (X : M) : (stageSeqM X ⬝ₘ emptyM M) = stage0M X :=
  (Classical.choose_spec (stageSeqM_exists X)).2.1

lemma stageSeqM_succ (X : M) {k : M} (hk : k ∈ₘ omegaM M) :
    (stageSeqM X ⬝ₘ succOrdM k) = stageStepM X (stageSeqM X ⬝ₘ k) :=
  (Classical.choose_spec (stageSeqM_exists X)).2.2 k hk

lemma stageSeqM_unique {X F : M} (hF : IsFuncM F (omegaM M) (ranM F))
    (h0 : (F ⬝ₘ emptyM M) = stage0M X)
    (hs : ∀ k : M, k ∈ₘ omegaM M → (F ⬝ₘ succOrdM k) = stageStepM X (F ⬝ₘ k)) :
    F = stageSeqM X := by
  have hP : Def1 M (fun k => (F ⬝ₘ k) = (stageSeqM X ⬝ₘ k)) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_appM F) (DefFn2.fix_left defFn2_appM (stageSeqM X))
  refine isFuncM_ext hF (stageSeqM_isFunc X) (omegaM_ind hP ?_ (fun k hk ih => ?_))
  · rw [h0, stageSeqM_zero]
  · rw [hs k hk, stageSeqM_succ X hk, ih]

/-- All definable arity-tagged relations `relDefM X = ⋃_{k ∈ₘ ωₘ} stageSeqM X ⬝ₘ k`. -/
noncomputable def relDefM (X : M) : M :=
  sUnionM (ranM (stageSeqM X))

lemma defFn2_sliceRelM : DefFn2 M (sliceRelM (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ xs 0 ∧ singM (opairM (emptyM M) (xs 3)) ∈ₘ xs 1) := by
    have hsing : DefFn1 M (fun x => singM (opairM (emptyM M) x)) :=
      DefFn1.comp (DefFn2.fix_left defFn2_opairM (emptyM M)) defFn1_singM
    have h5 : Definable M (fun ys : Fin 5 → M => singM (opairM (emptyM M) (ys 3)) = ys 4 ∧
      ys 4 ∈ₘ ys 1) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) hsing)).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem))
    have h4_s : Definable M (fun xs : Fin 4 → M => singM (opairM (emptyM M) (xs 3)) ∈ₘ xs 1) :=
      (Definable.ex h5).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨s, hs, hm⟩ => hs ▸ hm, fun h => ⟨singM (opairM (emptyM M) (xs 3)), rfl, h⟩⟩
    exact (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).iff
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem)).and h4_s)
  exact (Definable.all h4).iff_of_equiv fun xs => by
    exact ⟨fun h => extM fun x => mem_sliceRelM.trans (h x).symm,
           fun h x => by change x ∈ₘ xs 2 ↔ _; rw [← h]; exact mem_sliceRelM⟩

/-- Kunen's definable power set `defPowM X = {sliceRelM X R | (1, R) ∈ₘ relDefM X}`. -/
noncomputable def defPowM (X : M) : M :=
  imageM (sepM (relDefM X) (Def1.comp_fn defFn1_fstM (Def1.eq_const (natToM M 1))))
    (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_sliceRelM X))

lemma isPair_of_mem_relDefM {X p : M} (hp : p ∈ₘ relDefM X) :
    ∃ n R : M, p = opairM n R := by
  have hP : Def1 M (fun k => ∀ q : M, q ∈ₘ (stageSeqM X ⬝ₘ k) → ∃ n R : M, q = opairM n R) := by
    have hpair : Def1 M (fun q => ∃ n R : M, opairM n R = q) :=
      Def1.ex_of_def2 (Def2.ex_of_def3 (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM)))
    have hq_in : Def2 M (fun k q => q ∈ₘ (stageSeqM X ⬝ₘ k)) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM (stageSeqM X))).and
        (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun k q =>
        ⟨fun ⟨S, hS, hqS⟩ => by dsimp only at hS; rwa [hS], fun h => ⟨stageSeqM X ⬝ₘ k, rfl, h⟩⟩
    exact (Def1.all_of_def2 (hq_in.imp (Def2.of_def1_right hpair))).iff_of_equiv fun k =>
      ⟨fun h q hq => by obtain ⟨n, R, heq⟩ := h q hq; exact ⟨n, R, heq.symm⟩,
       fun h q hq => by obtain ⟨n, R, heq⟩ := h q hq; exact ⟨n, R, heq.symm⟩⟩
  have hall : ∀ k : M, k ∈ₘ omegaM M → ∀ q : M, q ∈ₘ (stageSeqM X ⬝ₘ k) → ∃ n R : M, q =
    opairM n R := by
    refine omegaM_ind hP ?_ (fun k hk ih => ?_)
    · intro q hq
      rw [stageSeqM_zero, stage0M, mem_imageM] at hq
      rcases hq with ⟨c, _, rfl⟩
      dsimp only [evalAtomCode]
      split_ifs <;> exact ⟨_, _, rfl⟩
    · intro q hq
      rw [stageSeqM_succ X hk, stageStepM, mem_imageM] at hq
      rcases hq with ⟨c, hc, rfl⟩
      rcases mem_prodM.mp hc with ⟨tag, _, pq, hpq, rfl⟩
      rcases mem_prodM.mp hpq with ⟨p₁, hp₁, p₂, _, rfl⟩
      dsimp only [evalStepCode]
      simp only [fstM_opairM, sndM_opairM]
      split_ifs
      · exact ih p₁ hp₁
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
      · exact ih p₁ hp₁
      · exact ⟨_, _, rfl⟩
      · exact ih p₁ hp₁
  rcases mem_sUnionM.mp hp with ⟨S, hS, hpS⟩
  rcases mem_ranM.mp hS with ⟨k, hk⟩
  have hkω : k ∈ₘ omegaM M := (opairM_mem_prodM.mp ((stageSeqM_isFunc X).1 _ hk)).1
  have hSk : (stageSeqM X ⬝ₘ k) = S := appM_eq_of_mem (stageSeqM_isFunc X) hk
  exact hall k hkω p (hSk.symm ▸ hpS)

lemma mem_defPowM {X S : M} :
    S ∈ₘ defPowM X ↔ ∃ R : M, opairM (natToM M 1) R ∈ₘ relDefM X ∧ sliceRelM X R = S := by
  simp only [defPowM, mem_imageM, mem_sepM]
  constructor
  · rintro ⟨p, ⟨hp, hf1⟩, rfl⟩
    obtain ⟨n, R, rfl⟩ := isPair_of_mem_relDefM hp
    rw [fstM_opairM] at hf1
    rw [sndM_opairM]
    exact ⟨R, hf1 ▸ hp, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨opairM (natToM M 1) R, ⟨hR, fstM_opairM _ _⟩, by rw [sndM_opairM]⟩

lemma defFn1_stageSeqM : DefFn1 M (stageSeqM (M := M)) := by
  have h1 : Def1 M (fun F => IsFuncM F (omegaM M) (ranM F)) :=
    (Def1.ex_of_def2 (defFn1_ranM.and (Def2.of_def3_second (omegaM M) def3_isFuncM))).iff_of_equiv
      fun F =>
      ⟨fun ⟨R, hR, hf⟩ => hR ▸ hf, fun h => ⟨ranM F, rfl, h⟩⟩
  have h2 : Def2 M (fun X F => (F ⬝ₘ emptyM M) = stage0M X) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_stage0M).and
      (Def3.of_def2_12 (Def2.of_def3_second (emptyM M) defFn2_appM)))).iff_of_equiv fun X F =>
      ⟨fun ⟨S, hS, h0⟩ => h0.trans hS.symm, fun h => ⟨stage0M X, rfl, h⟩⟩
  have h3 : Def2 M (fun X F => ∀ k : M, k ∈ₘ omegaM M → (F ⬝ₘ succOrdM k) = stageStepM X
    (F ⬝ₘ k)) := by
    have hLHS : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ succOrdM (xs 2)) = xs 3) := by
      have h5 : Definable M (fun ys : Fin 5 → M => succOrdM (ys 2) = ys 4 ∧ (ys 1 ⬝ₘ ys 4) =
        ys 3) :=
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5)) defFn1_succOrdM)).and
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![1, 4, 3] : Fin 3 → Fin 5)) defFn2_appM))
      exact (Definable.ex h5).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨s, hs, ha⟩ => hs ▸ ha, fun h => ⟨succOrdM (xs 2), rfl, h⟩⟩
    have hRHS : Definable M (fun xs : Fin 4 → M => stageStepM (xs 0) (xs 1 ⬝ₘ xs 2) = xs 3) := by
      have h5 : Definable M (fun ys : Fin 5 → M => (ys 1 ⬝ₘ ys 2) = ys 4 ∧ stageStepM (ys 0)
        (ys 4) = ys 3) :=
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 5)) defFn2_appM)).and
        (Definable.iff_of_equiv (fun ys => by simp)
          (Definable.reindex (g := (![0, 4, 3] : Fin 3 → Fin 5)) defFn2_stageStepM))
      exact (Definable.ex h5).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, hv, hs⟩ => hv ▸ hs, fun h => ⟨xs 1 ⬝ₘ xs 2, rfl, h⟩⟩
    have heq : Def3 M (fun X F k => (F ⬝ₘ succOrdM k) = stageStepM X (F ⬝ₘ k)) :=
      (Definable.ex (hLHS.and hRHS)).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨stageStepM (xs 0) (xs 1 ⬝ₘ xs 2), h,
          rfl⟩⟩
    exact Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const (omegaM M))).imp heq)
  refine ((Def2.of_def1_right h1).and (h2.and h3)).iff_of_equiv fun X F => ?_
  exact ⟨fun ⟨hF, h0, hs⟩ => (stageSeqM_unique hF h0 hs).symm,
         fun h => h ▸ ⟨stageSeqM_isFunc X, stageSeqM_zero X, fun _ hk => stageSeqM_succ X hk⟩⟩

lemma defFn1_relDefM : DefFn1 M (relDefM (M := M)) :=
  DefFn1.comp (f := fun X => ranM (stageSeqM X))
    (DefFn1.comp (f := stageSeqM) defFn1_stageSeqM defFn1_ranM) defFn1_sUnionM

lemma defFn1_defPowM : DefFn1 M (defPowM (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      opairM (natToM M 1) (xs 3) ∈ₘ relDefM (xs 0) ∧ sliceRelM (xs 0) (xs 3) = xs 2) := by
    have h5 : Definable M (fun ys : Fin 5 → M =>
        relDefM (ys 0) = ys 4 ∧ opairM (natToM M 1) (ys 3) ∈ₘ ys 4) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![0, 4] : Fin 2 → Fin 5)) defFn1_relDefM)).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![4, 3] : Fin 2 → Fin 5))
          (Def2.of_def3_second (natToM M 1) def3_mem_opairM)))
    have h4_in : Definable M (fun xs : Fin 4 → M => opairM (natToM M 1) (xs 3) ∈ₘ relDefM (xs 0)) :=
      (Definable.ex h5).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨D, hD, hm⟩ => hD ▸ hm, fun h => ⟨relDefM (xs 0), rfl, h⟩⟩
    exact h4_in.and (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) defFn2_sliceRelM))
  have h3_rhs : Def3 M (fun X _ S => ∃ R, opairM (natToM M 1) R ∈ₘ relDefM X ∧ sliceRelM X R = S) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3 : Def3 M (fun X W S => S ∈ₘ W ↔ ∃ R, opairM (natToM M 1) R ∈ₘ relDefM X ∧ sliceRelM X R
    = S) :=
    (Def3.of_def2_12 Def2.mem.swap).iff h3_rhs
  exact (Def2.all_of_def3 h3).iff_of_equiv fun X W =>
    ⟨fun h => extM fun S => mem_defPowM.trans (h S).symm,
     fun h S => by rw [← h]; exact mem_defPowM⟩

/-! #### Closure Properties of `relDefM` and `defPowM` -/

lemma stageSeqM_mono_step (X : M) {k : M} (hk : k ∈ₘ omegaM M) :
    (stageSeqM X ⬝ₘ k) ⊆ₘ (stageSeqM X ⬝ₘ succOrdM k) := by
  intro p hp
  rw [stageSeqM_succ X hk, stageStepM, mem_imageM]
  refine ⟨opairM (emptyM M) (opairM p p),
    opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega : 0 < 4), opairM_mem_prodM.mpr ⟨hp, hp⟩⟩, ?_⟩
  simp [evalStepCode]

lemma stageSeqM_mono (X : M) {k m : M} (hk : k ∈ₘ omegaM M) (hm : m ∈ₘ omegaM M) (hkm : k ⊆ₘ m) :
    (stageSeqM X ⬝ₘ k) ⊆ₘ (stageSeqM X ⬝ₘ m) := by
  have hP : Def1 M (fun n => k ⊆ₘ n → (stageSeqM X ⬝ₘ k) ⊆ₘ (stageSeqM X ⬝ₘ n)) :=
    (Def1.of_def2_left k def2_subM).imp
      (Def1.comp_fn (DefFn2.fix_left defFn2_appM (stageSeqM X))
        (Def1.of_def2_left (stageSeqM X ⬝ₘ k) def2_subM))
  refine omegaM_ind hP (fun h0 => ?_) (fun n hn ih hsub => ?_) m hm hkm
  · have hk0 : k = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM z (h0 z hz)
    rw [hk0]; exact subM_refl _
  · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hk)
      (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hn))).mp hsub with hlt | heq
    · have hkn : k ⊆ₘ n := by
        rcases mem_succOrdM.mp hlt with rfl | hkn
        · exact subM_refl k
        · exact (isOrdinalM_mem omegaM_isOrdinal hn).1 k hkn
      exact subM_trans (ih hkn) (stageSeqM_mono_step X hn)
    · rw [heq]; exact subM_refl _

lemma mem_relDefM_iff {X p : M} :
    p ∈ₘ relDefM X ↔ ∃ k : M, k ∈ₘ omegaM M ∧ p ∈ₘ (stageSeqM X ⬝ₘ k) := by
  rw [relDefM, mem_sUnionM]
  constructor
  · rintro ⟨S, hS, hpS⟩
    rcases mem_ranM.mp hS with ⟨k, hk⟩
    exact ⟨k, (opairM_mem_prodM.mp ((stageSeqM_isFunc X).1 _ hk)).1,
      (appM_eq_of_mem (stageSeqM_isFunc X) hk) ▸ hpS⟩
  · rintro ⟨k, hk, hpk⟩
    exact ⟨stageSeqM X ⬝ₘ k, mem_ranM.mpr ⟨k, opairM_appM_mem (stageSeqM_isFunc X) hk⟩, hpk⟩

lemma mem_relDefM_memRel {X n i j : M} (hn : n ∈ₘ omegaM M) (hi : i ∈ₘ omegaM M) (hj :
  j ∈ₘ omegaM M) :
    opairM n (memRelM X n i j) ∈ₘ relDefM X := by
  refine mem_relDefM_iff.mpr ⟨emptyM M, mem_omegaM_zero, ?_⟩
  rw [stageSeqM_zero, stage0M, mem_imageM]
  refine ⟨opairM (emptyM M) (opairM n (opairM i (opairM j (emptyM M)))),
    opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega : 0 < 3),
      opairM_mem_prodM.mpr ⟨hn, opairM_mem_prodM.mpr ⟨hi,
        opairM_mem_prodM.mpr ⟨hj, mem_insertM.mpr (Or.inl rfl)⟩⟩⟩⟩, ?_⟩
  simp [evalAtomCode]

lemma mem_relDefM_eqRel {X n i j : M} (hn : n ∈ₘ omegaM M) (hi : i ∈ₘ omegaM M) (hj :
  j ∈ₘ omegaM M) :
    opairM n (eqRelM X n i j) ∈ₘ relDefM X := by
  have h1ne0 : natToM M 1 ≠ emptyM M := fun h0 =>
    notMem_emptyM (emptyM M) (h0 ▸ (mem_succOrdM.mpr (Or.inl rfl) : emptyM M ∈ₘ natToM M 1))
  refine mem_relDefM_iff.mpr ⟨emptyM M, mem_omegaM_zero, ?_⟩
  rw [stageSeqM_zero, stage0M, mem_imageM]
  refine ⟨opairM (natToM M 1) (opairM n (opairM i (opairM j (emptyM M)))),
    opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega : 1 < 3),
      opairM_mem_prodM.mpr ⟨hn, opairM_mem_prodM.mpr ⟨hi,
        opairM_mem_prodM.mpr ⟨hj, mem_insertM.mpr (Or.inl rfl)⟩⟩⟩⟩, ?_⟩
  simp [evalAtomCode, h1ne0]

lemma mem_relDefM_paramRel {X n i a : M} (hn : n ∈ₘ omegaM M) (hi : i ∈ₘ omegaM M) (ha : a ∈ₘ X) :
    opairM n (paramRelM X n i a) ∈ₘ relDefM X := by
  have h02 : emptyM M ∈ₘ natToM M 2 := natToM_lt_of_lt (by omega : 0 < 2)
  have h2ne0 : natToM M 2 ≠ emptyM M := fun h0 => notMem_emptyM (emptyM M) (h0 ▸ h02)
  have h2ne1 : natToM M 2 ≠ natToM M 1 := fun h => by
    have := natToM_inj h; omega
  refine mem_relDefM_iff.mpr ⟨emptyM M, mem_omegaM_zero, ?_⟩
  rw [stageSeqM_zero, stage0M, mem_imageM]
  refine ⟨opairM (natToM M 2) (opairM n (opairM i (opairM (emptyM M) a))),
    opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega : 2 < 3),
      opairM_mem_prodM.mpr ⟨hn, opairM_mem_prodM.mpr ⟨hi,
        opairM_mem_prodM.mpr ⟨mem_omegaM_zero, mem_insertM.mpr (Or.inr ha)⟩⟩⟩⟩, ?_⟩
  simp [evalAtomCode, h2ne0, h2ne1]

lemma mem_relDefM_compl {X n R : M} (hR : opairM n R ∈ₘ relDefM X) :
    opairM n (funsM n X \ₘ R) ∈ₘ relDefM X := by
  have h01 : emptyM M ∈ₘ natToM M 1 := natToM_lt_of_lt (by omega : 0 < 1)
  have h1ne0 : natToM M 1 ≠ emptyM M := fun h0 => notMem_emptyM (emptyM M) (h0 ▸ h01)
  obtain ⟨k, hk, hRk⟩ := mem_relDefM_iff.mp hR
  refine mem_relDefM_iff.mpr ⟨succOrdM k, mem_omegaM_succ hk, ?_⟩
  rw [stageSeqM_succ X hk, stageStepM, mem_imageM]
  refine ⟨opairM (natToM M 1) (opairM (opairM n R) (opairM n R)),
    opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega : 1 < 4), opairM_mem_prodM.mpr ⟨hRk, hRk⟩⟩, ?_⟩
  simp [evalStepCode, h1ne0]

lemma mem_relDefM_inter {X n R₁ R₂ : M} (h₁ : opairM n R₁ ∈ₘ relDefM X) (h₂ : opairM n R₂ ∈ₘ
  relDefM X) :
    opairM n (R₁ ∩ₘ R₂) ∈ₘ relDefM X := by
  have h02 : emptyM M ∈ₘ natToM M 2 := natToM_lt_of_lt (by omega : 0 < 2)
  have h2ne0 : natToM M 2 ≠ emptyM M := fun h0 => notMem_emptyM (emptyM M) (h0 ▸ h02)
  have h2ne1 : natToM M 2 ≠ natToM M 1 := fun h => by
    have := natToM_inj h; omega
  obtain ⟨k₁, hk₁, hR₁⟩ := mem_relDefM_iff.mp h₁
  obtain ⟨k₂, hk₂, hR₂⟩ := mem_relDefM_iff.mp h₂
  set k := k₁ ∪ₘ k₂
  have hk : k ∈ₘ omegaM M := by
    rcases ord_union_eq_max (isOrdinalM_mem omegaM_isOrdinal hk₁)
      (isOrdinalM_mem omegaM_isOrdinal hk₂) with heq | heq
    · dsimp only [k]; rw [heq]; exact hk₁
    · dsimp only [k]; rw [heq]; exact hk₂
  have hR₁k : opairM n R₁ ∈ₘ (stageSeqM X ⬝ₘ k) :=
    stageSeqM_mono X hk₁ hk (fun _ h => mem_unionM.mpr (Or.inl h)) _ hR₁
  have hR₂k : opairM n R₂ ∈ₘ (stageSeqM X ⬝ₘ k) :=
    stageSeqM_mono X hk₂ hk (fun _ h => mem_unionM.mpr (Or.inr h)) _ hR₂
  refine mem_relDefM_iff.mpr ⟨succOrdM k, mem_omegaM_succ hk, ?_⟩
  rw [stageSeqM_succ X hk, stageStepM, mem_imageM]
  refine ⟨opairM (natToM M 2) (opairM (opairM n R₁) (opairM n R₂)),
    opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega : 2 < 4), opairM_mem_prodM.mpr ⟨hR₁k, hR₂k⟩⟩,
      ?_⟩
  simp [evalStepCode, h2ne0, h2ne1]

lemma mem_relDefM_proj {X n R : M} (hn : n ∈ₘ omegaM M) (hR : opairM (succOrdM n) R ∈ₘ relDefM X) :
    opairM n (projRelM X n R) ∈ₘ relDefM X := by
  have h03 : emptyM M ∈ₘ natToM M 3 := natToM_lt_of_lt (by omega : 0 < 3)
  have h3ne0 : natToM M 3 ≠ emptyM M := fun h0 => notMem_emptyM (emptyM M) (h0 ▸ h03)
  have h3ne1 : natToM M 3 ≠ natToM M 1 := fun h => by
    have := natToM_inj h; omega
  have h3ne2 : natToM M 3 ≠ natToM M 2 := fun h => by
    have := natToM_inj h; omega
  obtain ⟨k, hk, hRk⟩ := mem_relDefM_iff.mp hR
  refine mem_relDefM_iff.mpr ⟨succOrdM k, mem_omegaM_succ hk, ?_⟩
  rw [stageSeqM_succ X hk, stageStepM, mem_imageM]
  refine ⟨opairM (natToM M 3) (opairM (opairM (succOrdM n) R) (opairM (succOrdM n) R)),
    opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega : 3 < 4), opairM_mem_prodM.mpr ⟨hRk, hRk⟩⟩, ?_⟩
  dsimp only [evalStepCode]
  rw [fstM_opairM, sndM_opairM, fstM_opairM, fstM_opairM, sndM_opairM]
  have hex : ∃ m : M, m ∈ₘ omegaM M ∧ succOrdM n = succOrdM m := ⟨n, hn, rfl⟩
  simp only [eq_false h3ne0, eq_false h3ne1, eq_false h3ne2, ↓reduceIte, hex, ↓reduceDIte]
  have hch := Classical.choose_spec hex
  have hmeq : Classical.choose hex = n :=
    succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal hch.1) (isOrdinalM_mem omegaM_isOrdinal hn)
      hch.2.symm
  rw [hmeq]

lemma defPowM_sub_powerset (X : M) : defPowM X ⊆ₘ powersetM X := by
  intro S hS
  rcases mem_defPowM.mp hS with ⟨R, _, rfl⟩
  exact mem_powersetM.mpr fun x hx => (mem_sliceRelM.mp hx).1

lemma mem_defPowM_self (X : M) : X ∈ₘ defPowM X := by
  refine mem_defPowM.mpr ⟨eqRelM X (natToM M 1) (emptyM M) (emptyM M),
    mem_relDefM_eqRel (natToM_mem_omegaM 1) mem_omegaM_zero mem_omegaM_zero, ?_⟩
  apply extM; intro x
  rw [mem_sliceRelM, mem_eqRelM]
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, ?_, rfl⟩
    refine ⟨fun p hp => (mem_singM.mp hp) ▸ opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega :
      0 < 1), hx⟩,
      fun a ha => ?_⟩
    rcases mem_succOrdM.mp ha with rfl | h0
    · exact ⟨x, hx, mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩
    · exact (notMem_emptyM a h0).elim

lemma mem_defPowM_empty (X : M) : emptyM M ∈ₘ defPowM X := by
  have hR := mem_relDefM_compl (mem_relDefM_eqRel (X := X) (natToM_mem_omegaM 1) mem_omegaM_zero
    mem_omegaM_zero)
  refine mem_defPowM.mpr ⟨_, hR, ?_⟩
  apply extM; intro x
  rw [mem_sliceRelM, mem_sdiffM, mem_eqRelM]
  constructor
  · rintro ⟨_, h1, h2⟩; exact (h2 ⟨mem_funsM.mp h1, rfl⟩).elim
  · intro h0; exact (notMem_emptyM x h0).elim

lemma sub_defPowM_of_trans {X : M} (hX : IsTransitiveM X) : X ⊆ₘ defPowM X := by
  intro a ha
  -- `a = {x ∈ₘ X | x ∈ₘ a} = sliceRelM X (projRelM X 1 (memRelM X 2 0 1 ∩ₘ paramRelM X 2 1 a))`!
  set R₂ := memRelM X (natToM M 2) (emptyM M) (natToM M 1) ∩ₘ paramRelM X (natToM M 2)
    (natToM M 1) a
  have hR₂ : opairM (natToM M 2) R₂ ∈ₘ relDefM X :=
    mem_relDefM_inter
      (mem_relDefM_memRel (natToM_mem_omegaM 2) mem_omegaM_zero (natToM_mem_omegaM 1))
      (mem_relDefM_paramRel (natToM_mem_omegaM 2) (natToM_mem_omegaM 1) ha)
  have hR₁ : opairM (natToM M 1) (projRelM X (natToM M 1) R₂) ∈ₘ relDefM X :=
    mem_relDefM_proj (natToM_mem_omegaM 1) hR₂
  refine mem_defPowM.mpr ⟨projRelM X (natToM M 1) R₂, hR₁, ?_⟩
  apply extM; intro x
  rw [mem_sliceRelM, mem_projRelM]
  constructor
  · rintro ⟨_, _, y, _, hyR⟩
    rcases mem_interM.mp hyR with ⟨hmem, hpar⟩
    have ht_fn := (mem_memRelM.mp hmem).1
    have h0 : (insertM (opairM (natToM M 1) y) (singM (opairM (emptyM M) x)) ⬝ₘ emptyM M) = x :=
      appM_eq_of_mem ht_fn (mem_insertM.mpr (Or.inr (mem_singM.mpr rfl)))
    have h1 : (insertM (opairM (natToM M 1) y) (singM (opairM (emptyM M) x)) ⬝ₘ natToM M 1) = y :=
      appM_eq_of_mem ht_fn (mem_insertM.mpr (Or.inl rfl))
    have hxa : x ∈ₘ y := by have hm := (mem_memRelM.mp hmem).2; rwa [h0, h1] at hm
    have hya : y = a := h1.symm.trans (mem_paramRelM.mp hpar).2
    exact hya ▸ hxa
  · intro hxa
    have hxX : x ∈ₘ X := hX a ha x hxa
    have hs1 : IsFuncM (singM (opairM (emptyM M) x)) (natToM M 1) X :=
      ⟨fun p hp => (mem_singM.mp hp) ▸ opairM_mem_prodM.mpr ⟨natToM_lt_of_lt (by omega : 0 < 1),
        hxX⟩,
       fun j hj => by
         rcases mem_succOrdM.mp hj with rfl | h0
         · exact ⟨x, hxX, mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩
         · exact (notMem_emptyM j h0).elim⟩
    refine ⟨hxX, hs1, a, ha, ?_⟩
    have ht_eq : insertM (opairM (natToM M 1) a) (singM (opairM (emptyM M) x)) = mkPairTupleM x a
      := by
      apply extM; intro p; simp only [mkPairTupleM, mem_insertM, mem_singM, mem_pairM, or_comm]
    rw [ht_eq, mem_interM, mem_memRelM, mem_paramRelM]
    have ht_fn : IsFuncM (mkPairTupleM x a) (natToM M 2) X := isFuncM_mkPairTupleM hxX ha
    rw [appM_mkPairTupleM_zero hxX ha, appM_mkPairTupleM_one hxX ha]
    exact ⟨⟨ht_fn, hxa⟩, ⟨ht_fn, rfl⟩⟩

lemma isTransitiveM_defPowM {X : M} (hX : IsTransitiveM X) : IsTransitiveM (defPowM X) := by
  intro S hS x hxS
  have hSX : S ⊆ₘ X := mem_powersetM.mp (defPowM_sub_powerset X S hS)
  exact sub_defPowM_of_trans hX x (hSX x hxS)

/-! #### Definability of Every `ZFCLanguage.BoundedFormula` inside `relDefM` and `defPowM` -/

lemma mem_relDefM_of_realizeInM (X : M) :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n),
      ∃ R : M, opairM (natToM M n) R ∈ₘ relDefM X ∧
        ∀ s : M, s ∈ₘ R ↔ IsFuncM s (natToM M n) X ∧ realizeInM X φ (tupleToFin s)
  | n, .falsum => by
      have h0 := mem_relDefM_eqRel (X := X) (natToM_mem_omegaM n) mem_omegaM_zero mem_omegaM_zero
      refine ⟨funsM (natToM M n) X \ₘ eqRelM X (natToM M n) (emptyM M) (emptyM M),
        mem_relDefM_compl h0, fun s => ?_⟩
      simp only [mem_sdiffM, mem_funsM, mem_eqRelM, realizeInM, realizeInP, and_false, iff_false]
      rintro ⟨hs, hnot⟩; exact hnot ⟨hs, trivial⟩
  | n, .equal t₁ t₂ => by
      refine ⟨eqRelM X (natToM M n) (natToM M (termVarIdx t₁).val) (natToM M (termVarIdx t₂).val),
        mem_relDefM_eqRel (natToM_mem_omegaM n) (natToM_mem_omegaM _) (natToM_mem_omegaM _),
          fun s => ?_⟩
      simp only [mem_eqRelM, realizeInM, realizeInP, tupleToFin]
  | n, .rel (l := 2) _ ts => by
      refine ⟨memRelM X (natToM M n) (natToM M (termVarIdx (ts 0)).val) (natToM M (termVarIdx
        (ts 1)).val),
        mem_relDefM_memRel (natToM_mem_omegaM n) (natToM_mem_omegaM _) (natToM_mem_omegaM _),
          fun s => ?_⟩
      simp only [mem_memRelM, realizeInM, realizeInP, tupleToFin]
  | _, .rel (l := 0) r _ => PEmpty.elim r
  | _, .rel (l := 1) r _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | n, .imp φ ψ => by
      obtain ⟨R₁, hR₁, h₁⟩ := mem_relDefM_of_realizeInM X φ
      obtain ⟨R₂, hR₂, h₂⟩ := mem_relDefM_of_realizeInM X ψ
      -- `R₁ → R₂` = `funsM n X \ (R₁ ∩ (funsM n X \ R₂))`!
      set R := funsM (natToM M n) X \ₘ (R₁ ∩ₘ (funsM (natToM M n) X \ₘ R₂))
      refine ⟨R, mem_relDefM_compl (mem_relDefM_inter hR₁ (mem_relDefM_compl hR₂)), fun s => ?_⟩
      simp only [R, mem_sdiffM, mem_funsM, mem_interM, h₁, h₂, realizeInM, realizeInP]
      tauto
  | n, .all φ => by
      obtain ⟨R, hR, hspec⟩ := mem_relDefM_of_realizeInM X φ
      -- `∀ y ∈ X, φ(s, y)` = `funsM n X \ projRelM X n (funsM (n+1) X \ R)`!
      set R' := funsM (natToM M n) X \ₘ projRelM X (natToM M n) (funsM (natToM M (n + 1)) X \ₘ R)
      refine ⟨R', mem_relDefM_compl (mem_relDefM_proj (natToM_mem_omegaM n) (mem_relDefM_compl
        hR)), fun s => ?_⟩
      simp only [R', mem_sdiffM, mem_funsM, mem_projRelM, hspec, realizeInM, realizeInP]
      constructor
      · rintro ⟨hs, hno⟩
        refine ⟨hs, fun y hy => ?_⟩
        by_contra hnot
        apply hno
        refine ⟨hs, y, hy, ?_, fun ⟨_, hok⟩ => hnot ?_⟩
        · -- `insertM (opairM (natToM M n) y) s ∈ funsM (n+1) X`
          refine ⟨fun p hp => ?_, fun a ha => ?_⟩
          · rcases mem_insertM.mp hp with rfl | hp'
            · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hy⟩
            · rcases mem_prodM.mp (hs.1 p hp') with ⟨k, hk, v, hv, rfl⟩
              exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hk), hv⟩
          · rcases mem_succOrdM.mp ha with rfl | han
            · refine ⟨y, hy, mem_insertM.mpr (Or.inl rfl), fun v hv => ?_⟩
              rcases mem_insertM.mp hv with heq | hv'
              · exact (opairM_inj heq).2
              · exact (mem_irreflM _ (opairM_mem_prodM.mp (hs.1 _ hv')).1).elim
            · obtain ⟨v, hvX, hav, huniq⟩ := hs.2 a han
              refine ⟨v, hvX, mem_insertM.mpr (Or.inr hav), fun v' hv' => ?_⟩
              rcases mem_insertM.mp hv' with heq | hv''
              · exact (mem_irreflM _ ((opairM_inj heq).1 ▸ han)).elim
              · exact huniq v' hv''
        · have hins_fn : IsFuncM (insertM (opairM (natToM M n) y) s) (natToM M (n + 1)) X := by
            refine ⟨fun p hp => ?_, fun a ha => ?_⟩
            · rcases mem_insertM.mp hp with rfl | hp'
              · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hy⟩
              · rcases mem_prodM.mp (hs.1 p hp') with ⟨k, hk, v, hv, rfl⟩
                exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hk), hv⟩
            · rcases mem_succOrdM.mp ha with rfl | han
              · refine ⟨y, hy, mem_insertM.mpr (Or.inl rfl), fun v hv => ?_⟩
                rcases mem_insertM.mp hv with heq | hv'
                · exact (opairM_inj heq).2
                · exact (mem_irreflM _ (opairM_mem_prodM.mp (hs.1 _ hv')).1).elim
              · obtain ⟨v, hvX, hav, huniq⟩ := hs.2 a han
                refine ⟨v, hvX, mem_insertM.mpr (Or.inr hav), fun v' hv' => ?_⟩
                rcases mem_insertM.mp hv' with heq | hv''
                · exact (mem_irreflM _ ((opairM_inj heq).1 ▸ han)).elim
                · exact huniq v' hv''
          have htupeq : tupleToFin (n := n + 1) (insertM (opairM (natToM M n) y) s) =
              Fin.snoc (α := fun _ => M) (tupleToFin s) y := by
            funext i
            cases i using Fin.lastCases with
            | last =>
              simp only [tupleToFin, Fin.val_last, Fin.snoc_last]
              exact appM_eq_of_mem hins_fn (mem_insertM.mpr (Or.inl rfl))
            | cast j =>
              have hj_lt : natToM M j.val ∈ₘ natToM M n := natToM_lt_of_lt j.isLt
              have hpair : opairM (natToM M j.val) (s ⬝ₘ natToM M j.val) ∈ₘ insertM (opairM
                (natToM M n) y) s :=
                mem_insertM.mpr (Or.inr (opairM_appM_mem hs hj_lt))
              simpa only [tupleToFin, Fin.val_castSucc, Fin.snoc_castSucc] using appM_eq_of_mem
                hins_fn hpair
          rwa [htupeq] at hok
      · rintro ⟨hs, hall⟩
        refine ⟨hs, ?_⟩
        rintro ⟨_, y, hy, hins_fn, hfail⟩
        apply hfail
        refine ⟨hins_fn, ?_⟩
        have htupeq : tupleToFin (n := n + 1) (insertM (opairM (natToM M n) y) s) =
            Fin.snoc (α := fun _ => M) (tupleToFin s) y := by
          funext i
          cases i using Fin.lastCases with
          | last =>
            simp only [tupleToFin, Fin.val_last, Fin.snoc_last]
            exact appM_eq_of_mem hins_fn (mem_insertM.mpr (Or.inl rfl))
          | cast j =>
            have hj_lt : natToM M j.val ∈ₘ natToM M n := natToM_lt_of_lt j.isLt
            have hpair : opairM (natToM M j.val) (s ⬝ₘ natToM M j.val) ∈ₘ
                insertM (opairM (natToM M n) y) s :=
              mem_insertM.mpr (Or.inr (opairM_appM_mem hs hj_lt))
            simpa only [tupleToFin, Fin.val_castSucc, Fin.snoc_castSucc] using appM_eq_of_mem
              hins_fn hpair
        rw [htupeq]
        exact hall y hy

/-- Every subset of `X` first-order definable over `(X, ∈ₘ)` with parameters `ps` from `X`
belongs to `defPowM X`. -/
theorem mem_defPowM_of_realizeInM (X : M) :
    ∀ {r : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (r + 1)) (ps : Fin r → M),
      (∀ i, ps i ∈ₘ X) →
      ∃ S : M, S ∈ₘ defPowM X ∧
        ∀ x : M, x ∈ₘ S ↔ x ∈ₘ X ∧ realizeInM X φ (Fin.cons x ps) := by
  intro r φ ps hps
  obtain ⟨R₀, hR₀, hspec₀⟩ := mem_relDefM_of_realizeInM X φ
  -- Peel parameters `ps (Fin.last k)` from the right one by one via `paramRelM` + `inter` +
  -- `projRelM`!
  suffices ∀ (k : ℕ) (R : M) (qs : Fin k → M),
      (∀ i, qs i ∈ₘ X) →
      opairM (natToM M (k + 1)) R ∈ₘ relDefM X →
      ∃ R' : M, opairM (natToM M 1) R' ∈ₘ relDefM X ∧
        ∀ x : M, x ∈ₘ X →
          (singM (opairM (emptyM M) x) ∈ₘ R' ↔ finToTuple (Fin.cons x qs) ∈ₘ R) by
    obtain ⟨R', hR', hR'_spec⟩ := this r R₀ ps hps hR₀
    refine ⟨sliceRelM X R', mem_defPowM.mpr ⟨R', hR', rfl⟩, fun x => ?_⟩
    rw [mem_sliceRelM]
    constructor
    · rintro ⟨hxX, hxs⟩
      have hfin := (hR'_spec x hxX).mp hxs
      have hcons : ∀ i : Fin (r + 1), Fin.cons (α := fun _ => M) x ps i ∈ₘ X :=
        Fin.cases hxX hps
      have hreal := (hspec₀ _).mp hfin |>.2
      rw [tupleToFin_finToTuple hcons] at hreal
      exact ⟨hxX, hreal⟩
    · rintro ⟨hxX, hreal⟩
      refine ⟨hxX, (hR'_spec x hxX).mpr ?_⟩
      have hcons : ∀ i : Fin (r + 1), Fin.cons (α := fun _ => M) x ps i ∈ₘ X :=
        Fin.cases hxX hps
      exact (hspec₀ _).mpr ⟨isFuncM_finToTuple hcons, by rw [tupleToFin_finToTuple hcons]; exact
        hreal⟩
  intro k
  induction k with
  | zero =>
    intro R qs _ hR
    refine ⟨R, hR, fun x hxX => ?_⟩
    have heq : finToTuple (Fin.cons (α := fun _ => M) x qs) = singM (opairM (emptyM M) x) := by
      apply extM; intro p
      simp only [finToTuple, mem_insertM, mem_singM, notMem_emptyM, or_false]
      rfl
    rw [heq]
  | succ k ih =>
    intro R qs hqs hR
    set a := qs (Fin.last k)
    have haX : a ∈ₘ X := hqs (Fin.last k)
    set R_cut := projRelM X (natToM M (k + 1))
      (R ∩ₘ paramRelM X (natToM M (k + 1 + 1)) (natToM M (k + 1)) a)
    have hR_cut : opairM (natToM M (k + 1)) R_cut ∈ₘ relDefM X :=
      mem_relDefM_proj (natToM_mem_omegaM (k + 1))
        (mem_relDefM_inter hR (mem_relDefM_paramRel (natToM_mem_omegaM (k + 2)) (natToM_mem_omegaM
          (k + 1)) haX))
    obtain ⟨R', hR', hR'_spec⟩ := ih R_cut (Fin.init qs) (fun i => hqs i.castSucc) hR_cut
    refine ⟨R', hR', fun x hxX => (hR'_spec x hxX).trans ?_⟩
    have hinit_eq : Fin.init (Fin.cons (α := fun _ => M) x qs) = Fin.cons (α := fun _ => M) x
      (Fin.init qs) := by
      funext i; cases i using Fin.cases <;> rfl
    have hlast_eq : Fin.cons (α := fun _ => M) x qs (Fin.last (k + 1)) = a := rfl
    have hcons_all : ∀ i : Fin (k + 2), Fin.cons (α := fun _ => M) x qs i ∈ₘ X :=
      Fin.cases hxX hqs
    have hcons_init : ∀ i : Fin (k + 1), Fin.cons (α := fun _ => M) x (Fin.init qs) i ∈ₘ X :=
      Fin.cases hxX (fun i => hqs i.castSucc)
    have hft_step : finToTuple (Fin.cons (α := fun _ => M) x qs) =
        insertM (opairM (natToM M (k + 1)) a) (finToTuple (Fin.cons (α := fun _ => M) x
          (Fin.init qs))) := by
      change insertM (opairM (natToM M (k + 1)) (Fin.cons (α := fun _ => M) x qs (Fin.last (k
        + 1))))
        (finToTuple (Fin.init (Fin.cons (α := fun _ => M) x qs))) = _
      rw [hinit_eq, hlast_eq]
    rw [mem_projRelM]
    constructor
    · rintro ⟨_, y, _, hy_int⟩
      rcases mem_interM.mp hy_int with ⟨hyR, hyP⟩
      have hfn := (mem_paramRelM.mp hyP).1
      have hya : y = a := by
        have h1 : (insertM (opairM (natToM M (k + 1)) y) (finToTuple (Fin.cons (α := fun _ => M) x
          (Fin.init qs))) ⬝ₘ
            natToM M (k + 1)) = y := appM_eq_of_mem hfn (mem_insertM.mpr (Or.inl rfl))
        exact h1.symm.trans (mem_paramRelM.mp hyP).2
      rw [hft_step, ← hya]; exact hyR
    · intro hfinR
      refine ⟨isFuncM_finToTuple hcons_init, a, haX, ?_⟩
      rw [← hft_step, mem_interM, mem_paramRelM]
      have hfn := isFuncM_finToTuple hcons_all
      refine ⟨hfinR, hfn, ?_⟩
      have heq := congrFun (tupleToFin_finToTuple hcons_all) (Fin.last (k + 1))
      simpa only [tupleToFin, Fin.val_last, hlast_eq] using heq

/-! ### 3. Canonical Well-Order Extension `extendWOM X R` -/

/-- Lexicographic well-order on `atomCodeSpace X` induced by a well-order `R` on `X`. -/
noncomputable def atomCodeWOM (X R : M) : M :=
  -- Put `emptyM M` before all of `X` (if `emptyM M ∉ X`), keeping `R` on `X`!
  let R' := sepM (insertM (emptyM M) X ×ₘ insertM (emptyM M) X)
    ((Def1.comp_fn defFn1_fstM (Def1.mem_const X)).and
      ((Def1.comp_fn defFn1_sndM (Def1.mem_const X)).and (Def1.mem_const R)) |> fun h1 =>
      h1.or ((Def1.comp_fn defFn1_fstM (Def1.eq_const (emptyM M))).and
        ((Def1.comp_fn defFn1_fstM (Def1.mem_const X).not).and
         (Def1.comp_fn defFn1_sndM (Def1.mem_const X)))))
  lexWOM (natToM M 3) (ordWOM (natToM M 3))
    (omegaM M ×ₘ (omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X)))
    (lexWOM (omegaM M) (ordWOM (omegaM M))
      (omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X))
      (lexWOM (omegaM M) (ordWOM (omegaM M))
        (omegaM M ×ₘ insertM (emptyM M) X)
        (lexWOM (omegaM M) (ordWOM (omegaM M)) (insertM (emptyM M) X) R')))

lemma isWellOrderM_atomCodeWOM {X R : M} (hWO : IsWellOrderM X R) :
    IsWellOrderM (atomCodeSpace X) (atomCodeWOM X R) := by
  set X' := insertM (emptyM M) X
  set R' := sepM (X' ×ₘ X')
    (((Def1.comp_fn defFn1_fstM (Def1.mem_const X)).and
      ((Def1.comp_fn defFn1_sndM (Def1.mem_const X)).and (Def1.mem_const R))).or
     ((Def1.comp_fn defFn1_fstM (Def1.eq_const (emptyM M))).and
      ((Def1.comp_fn defFn1_fstM (Def1.mem_const X).not).and
       (Def1.comp_fn defFn1_sndM (Def1.mem_const X)))))
  have hmemR' : ∀ a b : M, opairM a b ∈ₘ R' ↔
      (a ∈ₘ X ∧ b ∈ₘ X ∧ opairM a b ∈ₘ R) ∨ (a = emptyM M ∧ ¬ (a ∈ₘ X) ∧ b ∈ₘ X) := by
    intro a b
    simp only [R', mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      rcases h with ⟨ha, hb, hr⟩ | ⟨rfl, hnot, hb⟩
      · exact ⟨⟨mem_insertM.mpr (Or.inr ha), mem_insertM.mpr (Or.inr hb)⟩, Or.inl ⟨ha, hb, hr⟩⟩
      · exact ⟨⟨mem_insertM.mpr (Or.inl rfl), mem_insertM.mpr (Or.inr hb)⟩, Or.inr ⟨rfl, hnot, hb⟩⟩
  have hWO' : IsWellOrderM X' R' := by
    refine ⟨sepM_sub _, fun a _ haa => ?_, fun a b c _ _ _ hab hbc => ?_,
      fun a b ha hb => ?_, fun S hS ⟨a₀, ha₀⟩ => ?_⟩
    · rcases (hmemR' a a).mp haa with ⟨haX, _, hr⟩ | ⟨_, hnot, haX⟩
      · exact hWO.2.1 a haX hr
      · exact hnot haX
    · rcases (hmemR' a b).mp hab with ⟨ha, hb, h1⟩ | ⟨rfl, hnot, hb⟩
      · rcases (hmemR' b c).mp hbc with ⟨_, hc, h2⟩ | ⟨_, hnotb, _⟩
        · exact (hmemR' a c).mpr (Or.inl ⟨ha, hc, hWO.2.2.1 a b c ha hb hc h1 h2⟩)
        · exact (hnotb hb).elim
      · rcases (hmemR' b c).mp hbc with ⟨_, hc, _⟩ | ⟨_, hnotb, _⟩
        · exact (hmemR' _ c).mpr (Or.inr ⟨rfl, hnot, hc⟩)
        · exact (hnotb hb).elim
    · by_cases haX : a ∈ₘ X <;> by_cases hbX : b ∈ₘ X
      · rcases hWO.2.2.2.1 a b haX hbX with hlt | rfl | hgt
        · exact Or.inl ((hmemR' a b).mpr (Or.inl ⟨haX, hbX, hlt⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ((hmemR' b a).mpr (Or.inl ⟨hbX, haX, hgt⟩)))
      · have hb0 : b = emptyM M := (mem_insertM.mp hb).resolve_right hbX
        exact Or.inr (Or.inr ((hmemR' b a).mpr (Or.inr ⟨hb0, hbX, haX⟩)))
      · have ha0 : a = emptyM M := (mem_insertM.mp ha).resolve_right haX
        exact Or.inl ((hmemR' a b).mpr (Or.inr ⟨ha0, haX, hbX⟩))
      · have ha0 : a = emptyM M := (mem_insertM.mp ha).resolve_right haX
        have hb0 : b = emptyM M := (mem_insertM.mp hb).resolve_right hbX
        exact Or.inr (Or.inl (ha0.trans hb0.symm))
    · by_cases h0 : emptyM M ∈ₘ S ∧ ¬ (emptyM M ∈ₘ X)
      · refine ⟨emptyM M, h0.1, fun y hyS => ?_⟩
        by_cases hyX : y ∈ₘ X
        · exact Or.inr ((hmemR' (emptyM M) y).mpr (Or.inr ⟨rfl, h0.2, hyX⟩))
        · exact Or.inl ((mem_insertM.mp (hS y hyS)).resolve_right hyX)
      · have hSX : S ⊆ₘ X := fun y hyS => by
          by_contra hyX
          have hy0 : y = emptyM M := (mem_insertM.mp (hS y hyS)).resolve_right hyX
          exact h0 ⟨hy0 ▸ hyS, hy0 ▸ hyX⟩
        obtain ⟨m, hmS, hmin⟩ := hWO.2.2.2.2 S hSX ⟨a₀, ha₀⟩
        refine ⟨m, hmS, fun y hyS => ?_⟩
        rcases hmin y hyS with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ((hmemR' m y).mpr (Or.inl ⟨hSX m hmS, hSX y hyS, hlt⟩))
  exact isWellOrderM_lexWOM (isWellOrderM_ordWOM (isOrdinalM_mem omegaM_isOrdinal
    (natToM_mem_omegaM 3)))
    (isWellOrderM_lexWOM (isWellOrderM_ordWOM omegaM_isOrdinal)
      (isWellOrderM_lexWOM (isWellOrderM_ordWOM omegaM_isOrdinal)
        (isWellOrderM_lexWOM (isWellOrderM_ordWOM omegaM_isOrdinal) hWO')))

/-- Simultaneous `(Stage_k(X), WO_k(X))` step function! -/
noncomputable def stageWOStepM (X p : M) : M :=
  let S := fstM p
  let R_S := sndM p
  let Dom := natToM M 4 ×ₘ (S ×ₘ S)
  let R_Dom := lexWOM (natToM M 4) (ordWOM (natToM M 4)) (S ×ₘ S) (lexWOM S R_S S R_S)
  opairM (stageStepM X S) (induceWOM Dom R_Dom (DefFn2.fix_left defFn2_evalStepCode X))

lemma defFn2_lexWOM_fn {A_fn R_A_fn B_fn R_B_fn : M → M}
    (hA : DefFn1 M A_fn) (hRA : DefFn1 M R_A_fn) (hB : DefFn1 M B_fn) (hRB : DefFn1 M R_B_fn) :
    DefFn1 M (fun x => lexWOM (A_fn x) (R_A_fn x) (B_fn x) (R_B_fn x)) := by
  -- Express `p ∈ₘ lexWOM (A x) (RA x) (B x) (RB x)` via 4-variable definability!
  have hmem : Def2 M (fun x p => p ∈ₘ lexWOM (A_fn x) (R_A_fn x) (B_fn x) (R_B_fn x)) := by
    have h6 : Definable M (fun zs : Fin 6 → M =>
        A_fn (zs 0) = zs 2 ∧ R_A_fn (zs 0) = zs 3 ∧ B_fn (zs 0) = zs 4 ∧ R_B_fn (zs 0) = zs 5 ∧
        (zs 1 ∈ₘ ((zs 2 ×ₘ zs 4) ×ₘ (zs 2 ×ₘ zs 4)) ∧
          (opairM (fstM (fstM (zs 1))) (fstM (sndM (zs 1))) ∈ₘ zs 3 ∨
           (fstM (fstM (zs 1)) = fstM (sndM (zs 1)) ∧
            opairM (sndM (fstM (zs 1))) (sndM (sndM (zs 1))) ∈ₘ zs 5)))) := by
      have hprod : Definable M (fun zs : Fin 6 → M => zs 1 ∈ₘ ((zs 2 ×ₘ zs 4) ×ₘ (zs 2 ×ₘ zs 4)))
        := by
        have h8 : Definable M (fun ws : Fin 8 → M =>
            (ws 2 ×ₘ ws 4) = ws 6 ∧ (ws 6 ×ₘ ws 6) = ws 7 ∧ ws 1 ∈ₘ ws 7) :=
          (Definable.iff_of_equiv (fun ws => by simp)
            (Definable.reindex (g := (![2, 4, 6] : Fin 3 → Fin 8)) defFn2_prodM)).and
          ((Definable.iff_of_equiv (fun ws => by simp)
            (Definable.reindex (g := (![6, 6, 7] : Fin 3 → Fin 8)) defFn2_prodM)).and
          (Definable.iff_of_equiv (fun ws => by simp)
            (Definable.reindex (g := (![1, 7] : Fin 2 → Fin 8)) Def2.mem)))
        have h7 := (Definable.ex h8).iff_of_equiv fun vs => by simp only [Fin.snoc]; rfl
        exact (Definable.ex h7).iff_of_equiv fun zs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨P, Q, hP, hQ, hm⟩ => by rw [← hP] at hQ; rw [← hQ] at hm; exact hm,
                 fun h => ⟨zs 2 ×ₘ zs 4, (zs 2 ×ₘ zs 4) ×ₘ (zs 2 ×ₘ zs 4), rfl, rfl, h⟩⟩
      have hff_def : DefFn1 M (fun p => opairM (fstM (fstM p)) (fstM (sndM p))) :=
        DefFn1.comp2 (DefFn1.comp defFn1_fstM defFn1_fstM) (DefFn1.comp defFn1_sndM defFn1_fstM)
          defFn2_opairM
      have hss_def : DefFn1 M (fun p => opairM (sndM (fstM p)) (sndM (sndM p))) :=
        DefFn1.comp2 (DefFn1.comp defFn1_fstM defFn1_sndM) (DefFn1.comp defFn1_sndM defFn1_sndM)
          defFn2_opairM
      have hltA : Definable M (fun zs : Fin 6 → M => opairM (fstM (fstM (zs 1))) (fstM (sndM
        (zs 1))) ∈ₘ zs 3) := by
        have h7 : Definable M (fun vs : Fin 7 → M => opairM (fstM (fstM (vs 1))) (fstM (sndM
          (vs 1))) = vs 6 ∧ vs 6 ∈ₘ vs 3) :=
          (Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![1, 6] : Fin 2 → Fin 7)) hff_def)).and
          (Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![6, 3] : Fin 2 → Fin 7)) Def2.mem))
        exact (Definable.ex h7).iff_of_equiv fun zs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨q, hq, hm⟩ => hq ▸ hm, fun h => ⟨opairM (fstM (fstM (zs 1))) (fstM (sndM
            (zs 1))), rfl, h⟩⟩
      have heqA : Definable M (fun zs : Fin 6 → M => fstM (fstM (zs 1)) = fstM (sndM (zs 1))) :=
        Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![1] : Fin 1 → Fin 6))
            (DefFn1.eq_fn (DefFn1.comp defFn1_fstM defFn1_fstM) (DefFn1.comp defFn1_sndM
              defFn1_fstM)))
      have hltB : Definable M (fun zs : Fin 6 → M => opairM (sndM (fstM (zs 1))) (sndM (sndM
        (zs 1))) ∈ₘ zs 5) := by
        have h7 : Definable M (fun vs : Fin 7 → M => opairM (sndM (fstM (vs 1))) (sndM (sndM
          (vs 1))) = vs 6 ∧ vs 6 ∈ₘ vs 5) :=
          (Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![1, 6] : Fin 2 → Fin 7)) hss_def)).and
          (Definable.iff_of_equiv (fun vs => by simp)
            (Definable.reindex (g := (![6, 5] : Fin 2 → Fin 7)) Def2.mem))
        exact (Definable.ex h7).iff_of_equiv fun zs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨q, hq, hm⟩ => hq ▸ hm, fun h => ⟨opairM (sndM (fstM (zs 1))) (sndM (sndM
            (zs 1))), rfl, h⟩⟩
      exact (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 6)) hA)).and
        ((Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 6)) hRA)).and
        ((Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![0, 4] : Fin 2 → Fin 6)) hB)).and
        ((Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![0, 5] : Fin 2 → Fin 6)) hRB)).and
        (hprod.and (hltA.or (heqA.and hltB))))))
    have h5 : Definable M (fun xs : Fin 5 → M => ∃ rb : M,
        A_fn (xs 0) = xs 2 ∧ R_A_fn (xs 0) = xs 3 ∧ B_fn (xs 0) = xs 4 ∧ R_B_fn (xs 0) = rb ∧
        (xs 1 ∈ₘ ((xs 2 ×ₘ xs 4) ×ₘ (xs 2 ×ₘ xs 4)) ∧
          (opairM (fstM (fstM (xs 1))) (fstM (sndM (xs 1))) ∈ₘ xs 3 ∨
           (fstM (fstM (xs 1)) = fstM (sndM (xs 1)) ∧
            opairM (sndM (fstM (xs 1))) (sndM (sndM (xs 1))) ∈ₘ rb)))) :=
      (Definable.ex h6).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h4 : Definable M (fun xs : Fin 4 → M => ∃ b rb : M,
        A_fn (xs 0) = xs 2 ∧ R_A_fn (xs 0) = xs 3 ∧ B_fn (xs 0) = b ∧ R_B_fn (xs 0) = rb ∧
        (xs 1 ∈ₘ ((xs 2 ×ₘ b) ×ₘ (xs 2 ×ₘ b)) ∧
          (opairM (fstM (fstM (xs 1))) (fstM (sndM (xs 1))) ∈ₘ xs 3 ∨
           (fstM (fstM (xs 1)) = fstM (sndM (xs 1)) ∧
            opairM (sndM (fstM (xs 1))) (sndM (sndM (xs 1))) ∈ₘ rb)))) :=
      (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h3 : Def3 M (fun x p a => ∃ ra b rb : M,
        A_fn x = a ∧ R_A_fn x = ra ∧ B_fn x = b ∧ R_B_fn x = rb ∧
        (p ∈ₘ ((a ×ₘ b) ×ₘ (a ×ₘ b)) ∧
          (opairM (fstM (fstM p)) (fstM (sndM p)) ∈ₘ ra ∨
           (fstM (fstM p) = fstM (sndM p) ∧
            opairM (sndM (fstM p)) (sndM (sndM p)) ∈ₘ rb)))) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    refine (Def2.ex_of_def3 h3).iff_of_equiv fun x p => ?_
    constructor
    · rintro ⟨a, ra, b, rb, rfl, rfl, rfl, rfl, h⟩; exact (mem_sepM _).mpr h
    · intro h; exact ⟨A_fn x, R_A_fn x, B_fn x, R_B_fn x, rfl, rfl, rfl, rfl, (mem_sepM _).mp h⟩
  have h3 : Def3 M (fun x W p => p ∈ₘ W ↔ p ∈ₘ lexWOM (A_fn x) (R_A_fn x) (B_fn x) (R_B_fn x)) :=
    (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 hmem)
  exact (Def2.all_of_def3 h3).iff_of_equiv fun x W =>
    ⟨fun h => (extM h).symm, fun h p => by rw [h]⟩

lemma defFn1_induceWOM_param {Idx_fn R_fn : M → M} {eval : M → M}
    (hIdx : DefFn1 M Idx_fn) (hR : DefFn1 M R_fn) (heval : DefFn1 M eval) :
    DefFn1 M (fun x => induceWOM (Idx_fn x) (R_fn x) heval) := by
  have hmem : Def2 M (fun x p => p ∈ₘ induceWOM (Idx_fn x) (R_fn x) heval) := by
    -- Unpack `Idx = Idx_fn x` and `R = R_fn x`, `a = fstM p`, `b = sndM p`!
    have h4 : Definable M (fun xs : Fin 4 → M =>
        Idx_fn (xs 0) = xs 2 ∧ R_fn (xs 0) = xs 3 ∧
        (∃ i₀ : M, i₀ ∈ₘ xs 2 ∧ eval i₀ = fstM (xs 1)) ∧
        (∃ j₀ : M, j₀ ∈ₘ xs 2 ∧ eval j₀ = sndM (xs 1)) ∧
        (∃ i : M, i ∈ₘ xs 2 ∧ eval i = fstM (xs 1) ∧
          (∀ i' : M, i' ∈ₘ xs 2 → eval i' = fstM (xs 1) → i' = i ∨ opairM i i' ∈ₘ xs 3) ∧
          (∀ j : M, j ∈ₘ xs 2 → eval j = sndM (xs 1) → opairM i j ∈ₘ xs 3)) ∧
        xs 1 = opairM (fstM (xs 1)) (sndM (xs 1))) := by
      have hpair : Definable M (fun xs : Fin 4 → M => xs 1 = opairM (fstM (xs 1)) (sndM (xs 1))) :=
        Definable.iff_of_equiv (fun xs => by simp [eq_comm])
          (Definable.reindex (g := (![1] : Fin 1 → Fin 4))
            (DefFn1.comp2 defFn1_fstM defFn1_sndM defFn2_opairM).eq_self)
      have hevF : Def2 M (fun p i => eval i = fstM p) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12 heval))).iff_of_equiv
          fun p i =>
          ⟨fun ⟨a, ha, hi⟩ => hi.trans ha.symm, fun h => ⟨fstM p, rfl, h⟩⟩
      have hevS : Def2 M (fun p i => eval i = sndM p) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 heval))).iff_of_equiv
          fun p i =>
          ⟨fun ⟨b, hb, hi⟩ => hi.trans hb.symm, fun h => ⟨sndM p, rfl, h⟩⟩
      have hex1 : Definable M (fun xs : Fin 4 → M => ∃ i₀, i₀ ∈ₘ xs 2 ∧ eval i₀ = fstM (xs 1)) := by
        have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 2 ∧ eval (ys 4) = fstM (ys 1)) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 2] : Fin 2 → Fin 5)) Def2.mem)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5)) hevF))
        exact (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have hex2 : Definable M (fun xs : Fin 4 → M => ∃ j₀, j₀ ∈ₘ xs 2 ∧ eval j₀ = sndM (xs 1)) := by
        have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 2 ∧ eval (ys 4) = sndM (ys 1)) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 2] : Fin 2 → Fin 5)) Def2.mem)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5)) hevS))
        exact (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have hexI : Definable M (fun xs : Fin 4 → M =>
          ∃ i : M, i ∈ₘ xs 2 ∧ eval i = fstM (xs 1) ∧
            (∀ i' : M, i' ∈ₘ xs 2 → eval i' = fstM (xs 1) → i' = i ∨ opairM i i' ∈ₘ xs 3) ∧
            (∀ j : M, j ∈ₘ xs 2 → eval j = sndM (xs 1) → opairM i j ∈ₘ xs 3)) := by
        have h6_min : Definable M (fun zs : Fin 6 → M =>
            (zs 5 ∈ₘ zs 2 ∧ eval (zs 5) = fstM (zs 1)) → (zs 5 = zs 4 ∨ opairM (zs 4) (zs 5) ∈ₘ zs
              3)) :=
          ((Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![5, 2] : Fin 2 → Fin 6)) Def2.mem)).and
            (Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![1, 5] : Fin 2 → Fin 6)) hevF))).imp
            ((Definable.eq 5 4).or (Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![3, 4, 5] : Fin 3 → Fin 6)) def3_mem_opairM)))
        have h5_min : Definable M (fun ys : Fin 5 → M =>
            ∀ i', i' ∈ₘ ys 2 → eval i' = fstM (ys 1) → i' = ys 4 ∨ opairM (ys 4) i' ∈ₘ ys 3) :=
          (Definable.all h6_min).iff_of_equiv fun ys => by
            simp only [Fin.snoc]
            exact ⟨fun h i' h1 h2 => h i' ⟨h1, h2⟩, fun h i' ⟨h1, h2⟩ => h i' h1 h2⟩
        have h6_lt : Definable M (fun zs : Fin 6 → M =>
            (zs 5 ∈ₘ zs 2 ∧ eval (zs 5) = sndM (zs 1)) → opairM (zs 4) (zs 5) ∈ₘ zs 3) :=
          ((Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![5, 2] : Fin 2 → Fin 6)) Def2.mem)).and
            (Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![1, 5] : Fin 2 → Fin 6)) hevS))).imp
            (Definable.iff_of_equiv (fun zs => by simp)
              (Definable.reindex (g := (![3, 4, 5] : Fin 3 → Fin 6)) def3_mem_opairM))
        have h5_lt : Definable M (fun ys : Fin 5 → M =>
            ∀ j, j ∈ₘ ys 2 → eval j = sndM (ys 1) → opairM (ys 4) j ∈ₘ ys 3) :=
          (Definable.all h6_lt).iff_of_equiv fun ys => by
            simp only [Fin.snoc]
            exact ⟨fun h j h1 h2 => h j ⟨h1, h2⟩, fun h j ⟨h1, h2⟩ => h j h1 h2⟩
        have h5 : Definable M (fun ys : Fin 5 → M =>
            ys 4 ∈ₘ ys 2 ∧ eval (ys 4) = fstM (ys 1) ∧
              (∀ i', i' ∈ₘ ys 2 → eval i' = fstM (ys 1) → i' = ys 4 ∨ opairM (ys 4) i' ∈ₘ ys 3) ∧
              (∀ j, j ∈ₘ ys 2 → eval j = sndM (ys 1) → opairM (ys 4) j ∈ₘ ys 3)) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 2] : Fin 2 → Fin 5)) Def2.mem)).and
          ((Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5)) hevF)).and (h5_min.and h5_lt))
        exact (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hIdx)).and
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hR)).and
        (hex1.and (hex2.and (hexI.and hpair))))
    have h3 : Def3 M (fun x p Idx => ∃ R : M,
        Idx_fn x = Idx ∧ R_fn x = R ∧
        (∃ i₀ : M, i₀ ∈ₘ Idx ∧ eval i₀ = fstM p) ∧
        (∃ j₀ : M, j₀ ∈ₘ Idx ∧ eval j₀ = sndM p) ∧
        (∃ i : M, i ∈ₘ Idx ∧ eval i = fstM p ∧
          (∀ i' : M, i' ∈ₘ Idx → eval i' = fstM p → i' = i ∨ opairM i i' ∈ₘ R) ∧
          (∀ j : M, j ∈ₘ Idx → eval j = sndM p → opairM i j ∈ₘ R)) ∧
        p = opairM (fstM p) (sndM p)) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    refine (Def2.ex_of_def3 h3).iff_of_equiv fun x p => ?_
    constructor
    · rintro ⟨Idx, R, rfl, rfl, h1, h2, hI, hp⟩
      rw [hp]
      rcases hI with ⟨i, hi1, hi2, hi3, hi4⟩
      exact (opairM_mem_induceWOM heval).mpr
        ⟨(mem_imageM heval).mpr h1, (mem_imageM heval).mpr h2, ⟨i, ⟨hi1, hi2, hi3⟩, hi4⟩⟩
    · intro hp
      have hprod : p ∈ₘ (imageM (Idx_fn x) heval ×ₘ imageM (Idx_fn x) heval) :=
        induceWOM_sub heval _ hp
      rcases mem_prodM.mp hprod with ⟨a, ha, b, hb, hpeq⟩
      rw [hpeq] at hp ⊢
      rcases (opairM_mem_induceWOM heval).mp hp with ⟨_, _, i, ⟨hi1, hi2, hi3⟩, hi4⟩
      refine ⟨Idx_fn x, R_fn x, rfl, rfl, ?_, ?_, ?_, by simp⟩
      · simpa only [fstM_opairM] using (mem_imageM heval).mp ha
      · simpa only [sndM_opairM] using (mem_imageM heval).mp hb
      · exact ⟨i, hi1, by simpa only [fstM_opairM] using hi2,
          by simpa only [fstM_opairM] using hi3, by simpa only [sndM_opairM] using hi4⟩
  have h3 : Def3 M (fun x W p => p ∈ₘ W ↔ p ∈ₘ induceWOM (Idx_fn x) (R_fn x) heval) :=
    (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 hmem)
  exact (Def2.all_of_def3 h3).iff_of_equiv fun x W =>
    ⟨fun h => (extM h).symm, fun h p => by rw [h]⟩

lemma defFn1_stageWOStepM (X : M) : DefFn1 M (stageWOStepM X) := by
  have hDom : DefFn1 M (fun p => natToM M 4 ×ₘ (fstM p ×ₘ fstM p)) :=
    DefFn1.comp (DefFn1.comp2 defFn1_fstM defFn1_fstM defFn2_prodM)
      (DefFn2.fix_left defFn2_prodM (natToM M 4))
  have hR_SS : DefFn1 M (fun p => lexWOM (fstM p) (sndM p) (fstM p) (sndM p)) :=
    defFn2_lexWOM_fn defFn1_fstM defFn1_sndM defFn1_fstM defFn1_sndM
  have hR_Dom : DefFn1 M (fun p => lexWOM (natToM M 4) (ordWOM (natToM M 4))
      (fstM p ×ₘ fstM p) (lexWOM (fstM p) (sndM p) (fstM p) (sndM p))) :=
    defFn2_lexWOM_fn (DefFn1.const _) (DefFn1.const _)
      (DefFn1.comp2 defFn1_fstM defFn1_fstM defFn2_prodM) hR_SS
  exact DefFn1.comp2 (f := fun p => stageStepM X (fstM p))
    (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_stageStepM X))
    (defFn1_induceWOM_param hDom hR_Dom (DefFn2.fix_left defFn2_evalStepCode X))
    defFn2_opairM

/-- Simultaneous `ωₘ`-recursion producing `(stageSeqM X ⬝ₘ k, WO_k(X, R))`! -/
lemma stageWOSeqM_exists (X R : M) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧
      (F ⬝ₘ emptyM M) = opairM (stage0M X)
        (induceWOM (atomCodeSpace X) (atomCodeWOM X R) (DefFn2.fix_left defFn2_evalAtomCode X)) ∧
      ∀ k : M, k ∈ₘ omegaM M → (F ⬝ₘ succOrdM k) = stageWOStepM X (F ⬝ₘ k) :=
  omega_rec (opairM (stage0M X)
    (induceWOM (atomCodeSpace X) (atomCodeWOM X R) (DefFn2.fix_left defFn2_evalAtomCode X)))
    (defFn1_stageWOStepM X)

/-- The internal sequence of well-orders through the given ordinal. -/
noncomputable def stageWOSeqM (X R : M) : M :=
  Classical.choose (stageWOSeqM_exists X R)

lemma stageWOSeqM_fst (X R : M) {k : M} (hk : k ∈ₘ omegaM M) :
    fstM (stageWOSeqM X R ⬝ₘ k) = (stageSeqM X ⬝ₘ k) := by
  have hspec := Classical.choose_spec (stageWOSeqM_exists X R)
  have hP : Def1 M (fun n => fstM (stageWOSeqM X R ⬝ₘ n) = (stageSeqM X ⬝ₘ n)) :=
    DefFn1.eq_fn (DefFn1.comp (DefFn2.fix_left defFn2_appM (stageWOSeqM X R)) defFn1_fstM)
      (DefFn2.fix_left defFn2_appM (stageSeqM X))
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) k hk
  · rw [stageWOSeqM, hspec.2.1, fstM_opairM, stageSeqM_zero]
  · rw [stageWOSeqM, hspec.2.2 n hn, stageWOStepM, fstM_opairM, stageSeqM_succ X hn]
    exact congrArg (stageStepM X) ih

lemma stageWOSeqM_isWO {X R : M} (hWO : IsWellOrderM X R) {k : M} (hk : k ∈ₘ omegaM M) :
    IsWellOrderM (stageSeqM X ⬝ₘ k) (sndM (stageWOSeqM X R ⬝ₘ k)) := by
  -- Prove by `omegaM_ind` that `sndM (stageWOSeqM X R ⬝ₘ k)` well-orders `stageSeqM X ⬝ₘ k`!
  have hspec := Classical.choose_spec (stageWOSeqM_exists X R)
  -- Since `IsWellOrderM` is definable, prove directly via `omegaM_ind` using `Def2` for
  -- `IsWellOrderM`!
  have hWO_def : Def2 M (IsWellOrderM (M := M)) := by
    -- `R ⊆ₘ U ×ₘ U ∧ irrefl ∧ trans ∧ trichot ∧ wf`
    have hsub : Def2 M (fun U R => R ⊆ₘ (U ×ₘ U)) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.diag_fn (h := prodM) defFn2_prodM)).and
        (Def3.of_def2_12 def2_subM))).iff_of_equiv fun U R =>
        ⟨fun ⟨P, hP, hs⟩ => by dsimp only at hP; rwa [hP], fun h => ⟨U ×ₘ U, rfl, h⟩⟩
    have hirr : Def2 M (fun U R => ∀ x, x ∈ₘ U → ¬ (opairM x x ∈ₘ R)) :=
      Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 2] : Fin 3 → Fin 3)) def3_mem_opairM)).not))
    have htr : Def2 M (fun U R => ∀ x y z, x ∈ₘ U → y ∈ₘ U → z ∈ₘ U →
        opairM x y ∈ₘ R → opairM y z ∈ₘ R → opairM x z ∈ₘ R) := by
      have h5 : Definable M (fun ys : Fin 5 → M =>
          (ys 2 ∈ₘ ys 0 ∧ ys 3 ∈ₘ ys 0 ∧ ys 4 ∈ₘ ys 0 ∧ opairM (ys 2) (ys 3) ∈ₘ ys 1 ∧ opairM
            (ys 3) (ys 4) ∈ₘ ys 1) →
          opairM (ys 2) (ys 4) ∈ₘ ys 1) :=
        ((Definable.mem 2 0).and ((Definable.mem 3 0).and ((Definable.mem 4 0).and
          ((Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 5)) def3_mem_opairM)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 3, 4] : Fin 3 → Fin 5)) def3_mem_opairM)))))).imp
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 5)) def3_mem_opairM))
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∀ z, xs 2 ∈ₘ xs 0 → xs 3 ∈ₘ xs 0 → z ∈ₘ xs 0 →
            opairM (xs 2) (xs 3) ∈ₘ xs 1 → opairM (xs 3) z ∈ₘ xs 1 → opairM (xs 2) z ∈ₘ xs 1) :=
        (Definable.all h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h z h1 h2 h3 h4 h5 => h z ⟨h1, h2, h3, h4, h5⟩,
                 fun h z ⟨h1, h2, h3, h4, h5⟩ => h z h1 h2 h3 h4 h5⟩
      have h3 : Def3 M (fun U R x => ∀ y z, x ∈ₘ U → y ∈ₘ U → z ∈ₘ U →
          opairM x y ∈ₘ R → opairM y z ∈ₘ R → opairM x z ∈ₘ R) :=
        (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact Def2.all_of_def3 h3
    have htri : Def2 M (fun U R => ∀ x y, x ∈ₘ U → y ∈ₘ U → opairM x y ∈ₘ R ∨ x = y ∨
      opairM y x ∈ₘ R) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (xs 2 ∈ₘ xs 0 ∧ xs 3 ∈ₘ xs 0) → (opairM (xs 2) (xs 3) ∈ₘ xs 1 ∨ xs 2 = xs 3 ∨ opairM
            (xs 3) (xs 2) ∈ₘ xs 1)) :=
        ((Definable.mem 2 0).and (Definable.mem 3 0)).imp
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) def3_mem_opairM)).or
           ((Definable.eq 2 3).or
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![1, 3, 2] : Fin 3 → Fin 4)) def3_mem_opairM))))
      have h3 : Def3 M (fun U R x => ∀ y, x ∈ₘ U → y ∈ₘ U → opairM x y ∈ₘ R ∨ x = y ∨
        opairM y x ∈ₘ R) :=
        (Definable.all h4).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun h y h1 h2 => h y ⟨h1, h2⟩, fun h y ⟨h1, h2⟩ => h y h1 h2⟩
      exact Def2.all_of_def3 h3
    have hwf : Def2 M (fun U R => ∀ S, S ⊆ₘ U → (∃ x, x ∈ₘ S) →
        ∃ m, m ∈ₘ S ∧ ∀ y, y ∈ₘ S → y = m ∨ opairM m y ∈ₘ R) := by
      have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 2 → (ys 4 = ys 3 ∨ opairM (ys 3)
        (ys 4) ∈ₘ ys 1)) :=
        (Definable.mem 4 2).imp ((Definable.eq 4 3).or
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 3, 4] : Fin 3 → Fin 5)) def3_mem_opairM)))
      have h4_min : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ∧ ∀ y, y ∈ₘ xs 2 → y = xs 3 ∨
        opairM (xs 3) y ∈ₘ xs 1) :=
        (Definable.mem 3 2).and ((Definable.all h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          rfl)
      have h3_ex : Def3 M (fun _ R S => ∃ m, m ∈ₘ S ∧ ∀ y, y ∈ₘ S → y = m ∨ opairM m y ∈ₘ R) :=
        (Definable.ex h4_min).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      have h3_ne : Def3 M (fun _ _ S => ∃ x, x ∈ₘ S) :=
        Def3.of_def1_2 (Def1.ex_of_def2 Def2.mem.swap)
      exact (Def2.all_of_def3 (((Def3.of_def2_02 def2_subM.swap).and h3_ne).imp
        h3_ex)).iff_of_equiv fun U R =>
        ⟨fun h S h1 h2 => h S ⟨h1, h2⟩, fun h S ⟨h1, h2⟩ => h S h1 h2⟩
    exact hsub.and (hirr.and (htr.and (htri.and hwf)))
  have hP : Def1 M (fun n => IsWellOrderM (stageSeqM X ⬝ₘ n) (sndM (stageWOSeqM X R ⬝ₘ n))) := by
    have h3 : Def3 M (fun n S W => (stageSeqM X ⬝ₘ n) = S ∧ sndM (stageWOSeqM X R ⬝ₘ n) = W ∧
      IsWellOrderM S W) :=
      (Def3.of_def2_01 (DefFn2.fix_left defFn2_appM (stageSeqM X))).and
      ((Def3.of_def2_02 (DefFn1.comp (DefFn2.fix_left defFn2_appM (stageWOSeqM X R))
        defFn1_sndM)).and
        (Def3.of_def2_12 hWO_def))
    exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun n =>
      ⟨fun ⟨S, W, hS, hW, hw⟩ => by rw [← hS, ← hW] at hw; exact hw,
       fun hw => ⟨stageSeqM X ⬝ₘ n, sndM (stageWOSeqM X R ⬝ₘ n), rfl, rfl, hw⟩⟩
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) k hk
  · rw [stageSeqM_zero, stageWOSeqM, hspec.2.1, sndM_opairM]
    exact isWellOrderM_induceWOM _ (isWellOrderM_atomCodeWOM hWO)
  · rw [stageSeqM_succ X hn, stageWOSeqM, hspec.2.2 n hn, stageWOStepM, sndM_opairM]
    change IsWellOrderM (stageStepM X (stageSeqM X ⬝ₘ n))
      (induceWOM (natToM M 4 ×ₘ (fstM (stageWOSeqM X R ⬝ₘ n) ×ₘ fstM (stageWOSeqM X R ⬝ₘ n)))
        (lexWOM (natToM M 4) (ordWOM (natToM M 4))
          (fstM (stageWOSeqM X R ⬝ₘ n) ×ₘ fstM (stageWOSeqM X R ⬝ₘ n))
          (lexWOM (fstM (stageWOSeqM X R ⬝ₘ n)) (sndM (stageWOSeqM X R ⬝ₘ n))
            (fstM (stageWOSeqM X R ⬝ₘ n)) (sndM (stageWOSeqM X R ⬝ₘ n))))
        (DefFn2.fix_left defFn2_evalStepCode X))
    rw [stageWOSeqM_fst X R hn]
    exact isWellOrderM_induceWOM _
      (isWellOrderM_lexWOM (isWellOrderM_ordWOM (isOrdinalM_mem omegaM_isOrdinal
        (natToM_mem_omegaM 4)))
        (isWellOrderM_lexWOM ih ih))

/-- Canonical well-order `extendWOM X R` on `defPowM X` extending `(X, R)` with `X` as an initial
  segment! -/
noncomputable def extendWOM (X R : M) : M :=
  sepM (defPowM X ×ₘ defPowM X)
    (P := fun p =>
      (fstM p ∈ₘ X ∧ sndM p ∈ₘ X ∧ opairM (fstM p) (sndM p) ∈ₘ R) ∨
      (fstM p ∈ₘ X ∧ ¬ (sndM p ∈ₘ X)) ∨
      (¬ (fstM p ∈ₘ X) ∧ ¬ (sndM p ∈ₘ X) ∧
        ∃ c : M,
          ((c = opairM (fstM c) (sndM c) ∧ fstM c ∈ₘ omegaM M ∧ opairM (natToM M 1) (sndM c) ∈ₘ
            (stageSeqM X ⬝ₘ fstM c) ∧ sliceRelM X (sndM c) = fstM p) ∧
           ∀ c' : M, (c' = opairM (fstM c') (sndM c') ∧ fstM c' ∈ₘ omegaM M ∧ opairM (natToM M 1)
             (sndM c') ∈ₘ (stageSeqM X ⬝ₘ fstM c') ∧ sliceRelM X (sndM c') = fstM p) →
             c' = c ∨ (fstM c ∈ₘ fstM c' ∨ (fstM c = fstM c' ∧
               opairM (opairM (natToM M 1) (sndM c)) (opairM (natToM M 1) (sndM c')) ∈ₘ sndM
                 (stageWOSeqM X R ⬝ₘ fstM c)))) ∧
          ∀ d : M, (d = opairM (fstM d) (sndM d) ∧ fstM d ∈ₘ omegaM M ∧ opairM (natToM M 1)
            (sndM d) ∈ₘ (stageSeqM X ⬝ₘ fstM d) ∧ sliceRelM X (sndM d) = sndM p) →
            fstM c ∈ₘ fstM d ∨ (fstM c = fstM d ∧
              opairM (opairM (natToM M 1) (sndM c)) (opairM (natToM M 1) (sndM d)) ∈ₘ sndM
                (stageWOSeqM X R ⬝ₘ fstM c)))) (by
    have hCode : Def2 M (fun S kp =>
        kp = opairM (fstM kp) (sndM kp) ∧
        fstM kp ∈ₘ omegaM M ∧ opairM (natToM M 1) (sndM kp) ∈ₘ (stageSeqM X ⬝ₘ fstM kp) ∧
        sliceRelM X (sndM kp) = S) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          opairM (xs 2) (xs 3) = xs 1 ∧
          xs 2 ∈ₘ omegaM M ∧ opairM (natToM M 1) (xs 3) ∈ₘ (stageSeqM X ⬝ₘ xs 2) ∧
          sliceRelM X (xs 3) = xs 0) := by
        have hin : Definable M (fun xs : Fin 4 → M => opairM (natToM M 1) (xs 3) ∈ₘ (stageSeqM X
          ⬝ₘ xs 2)) := by
          have h5 : Definable M (fun ys : Fin 5 → M =>
              (stageSeqM X ⬝ₘ ys 2) = ys 4 ∧ opairM (natToM M 1) (ys 3) ∈ₘ ys 4) :=
            (Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
                (stageSeqM X)))).and
            (Definable.iff_of_equiv (fun ys => by simp)
              (Definable.reindex (g := (![4, 3] : Fin 2 → Fin 5)) (Def2.of_def3_second
                (natToM M 1) def3_mem_opairM)))
          exact (Definable.ex h5).iff_of_equiv fun xs => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨T, hT, hm⟩ => hT ▸ hm, fun h => ⟨stageSeqM X ⬝ₘ xs 2, rfl, h⟩⟩
        exact (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) defFn2_opairM)).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM M)))).and
          (hin.and (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_sliceRelM
              X)))))
      have h3 : Def3 M (fun S kp k => ∃ r : M,
          opairM k r = kp ∧ k ∈ₘ omegaM M ∧ opairM (natToM M 1) r ∈ₘ (stageSeqM X ⬝ₘ k) ∧
          sliceRelM X r = S) :=
        (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      refine (Def2.ex_of_def3 h3).iff_of_equiv fun S kp => ?_
      constructor
      · rintro ⟨k, r, rfl, hk, hst, hsl⟩
        simpa only [fstM_opairM, sndM_opairM] using ⟨trivial, hk, hst, hsl⟩
      · rintro ⟨hp, hk, hst, hsl⟩
        exact ⟨fstM kp, sndM kp, hp.symm, hk, hst, hsl⟩
    have hCodeLt : Def2 M (fun c₁ c₂ =>
        fstM c₁ ∈ₘ fstM c₂ ∨
        (fstM c₁ = fstM c₂ ∧
          opairM (opairM (natToM M 1) (sndM c₁)) (opairM (natToM M 1) (sndM c₂)) ∈ₘ
            sndM (stageWOSeqM X R ⬝ₘ fstM c₁))) := by
      have h1 : Def2 M (fun c₁ c₂ => fstM c₁ ∈ₘ fstM c₂) := by
        have h4 : Definable M (fun xs : Fin 4 → M => fstM (xs 0) = xs 2 ∧ fstM (xs 1) = xs 3 ∧
          xs 2 ∈ₘ xs 3) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) defFn1_fstM)).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_fstM)).and (Definable.mem 2
              3))
        have h3 := (Definable.ex h4).iff_of_equiv (fun xs => by simp only [Fin.snoc]; rfl)
        exact (Definable.ex h3).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨a, b, ha, hb, hab⟩ => ha.symm ▸ hb.symm ▸ hab,
                 fun h => ⟨fstM (xs 0), fstM (xs 1), rfl, rfl, h⟩⟩
      have h2eq : Def2 M (fun c₁ c₂ => fstM c₁ = fstM c₂) := by
        have h3 : Def3 M (fun c₁ c₂ a => fstM c₁ = a ∧ fstM c₂ = a) :=
          (Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12 defFn1_fstM)
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun c₁ c₂ =>
          ⟨fun ⟨a, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨fstM c₂, h, rfl⟩⟩
      have h2lt : Def2 M (fun c₁ c₂ =>
          opairM (opairM (natToM M 1) (sndM c₁)) (opairM (natToM M 1) (sndM c₂)) ∈ₘ
            sndM (stageWOSeqM X R ⬝ₘ fstM c₁)) := by
        have h5 : Definable M (fun ys : Fin 5 → M =>
            sndM (stageWOSeqM X R ⬝ₘ fstM (ys 0)) = ys 2 ∧
            opairM (natToM M 1) (sndM (ys 0)) = ys 3 ∧
            opairM (natToM M 1) (sndM (ys 1)) = ys 4 ∧
            opairM (ys 3) (ys 4) ∈ₘ ys 2) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 5))
              (DefFn1.comp (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM (stageWOSeqM X
                R))) defFn1_sndM))).and
          ((Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 5))
              (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_opairM (natToM M 1))))).and
          ((Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5))
              (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_opairM (natToM M 1))))).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![2, 3, 4] : Fin 3 → Fin 5)) def3_mem_opairM))))
        have h4 := (Definable.ex h5).iff_of_equiv (fun xs => by simp only [Fin.snoc]; rfl)
        have h3 := (Definable.ex h4).iff_of_equiv (fun xs => by simp only [Fin.snoc]; rfl)
        exact (Definable.ex h3).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨W, p₁, p₂, hW, hp₁, hp₂, hm⟩ => hW.symm ▸ hp₁.symm ▸ hp₂.symm ▸ hm,
                 fun h => ⟨sndM (stageWOSeqM X R ⬝ₘ fstM (xs 0)),
                   opairM (natToM M 1) (sndM (xs 0)), opairM (natToM M 1) (sndM (xs 1)), rfl, rfl,
                     rfl, h⟩⟩
      exact h1.or (h2eq.and h2lt)
    have hmin : Def2 M (fun a c =>
        (c = opairM (fstM c) (sndM c) ∧ fstM c ∈ₘ omegaM M ∧ opairM (natToM M 1) (sndM c) ∈ₘ
          (stageSeqM X ⬝ₘ fstM c) ∧ sliceRelM X (sndM c) = a) ∧
        ∀ c' : M, (c' = opairM (fstM c') (sndM c') ∧ fstM c' ∈ₘ omegaM M ∧ opairM (natToM M 1)
          (sndM c') ∈ₘ (stageSeqM X ⬝ₘ fstM c') ∧ sliceRelM X (sndM c') = a) →
          c' = c ∨ (fstM c ∈ₘ fstM c' ∨ (fstM c = fstM c' ∧
            opairM (opairM (natToM M 1) (sndM c)) (opairM (natToM M 1) (sndM c')) ∈ₘ sndM
              (stageWOSeqM X R ⬝ₘ fstM c)))) :=
      hCode.and (Def2.all_of_def3 ((Def3.of_def2_02 hCode).imp (Def3.of_def2_12 (Def2.eq.swap.or
        hCodeLt))))
    have hlt_b : Def2 M (fun b c =>
        ∀ d : M, (d = opairM (fstM d) (sndM d) ∧ fstM d ∈ₘ omegaM M ∧ opairM (natToM M 1)
          (sndM d) ∈ₘ (stageSeqM X ⬝ₘ fstM d) ∧ sliceRelM X (sndM d) = b) →
          fstM c ∈ₘ fstM d ∨ (fstM c = fstM d ∧
            opairM (opairM (natToM M 1) (sndM c)) (opairM (natToM M 1) (sndM d)) ∈ₘ sndM
              (stageWOSeqM X R ⬝ₘ fstM c))) :=
      Def2.all_of_def3 ((Def3.of_def2_02 hCode).imp (Def3.of_def2_12 hCodeLt))
    have hNewLt : Def2 M (fun a b =>
        ∃ c : M,
          ((c = opairM (fstM c) (sndM c) ∧ fstM c ∈ₘ omegaM M ∧ opairM (natToM M 1) (sndM c) ∈ₘ
            (stageSeqM X ⬝ₘ fstM c) ∧ sliceRelM X (sndM c) = a) ∧
           ∀ c' : M, (c' = opairM (fstM c') (sndM c') ∧ fstM c' ∈ₘ omegaM M ∧ opairM (natToM M 1)
             (sndM c') ∈ₘ (stageSeqM X ⬝ₘ fstM c') ∧ sliceRelM X (sndM c') = a) →
             c' = c ∨ (fstM c ∈ₘ fstM c' ∨ (fstM c = fstM c' ∧
               opairM (opairM (natToM M 1) (sndM c)) (opairM (natToM M 1) (sndM c')) ∈ₘ sndM
                 (stageWOSeqM X R ⬝ₘ fstM c)))) ∧
          ∀ d : M, (d = opairM (fstM d) (sndM d) ∧ fstM d ∈ₘ omegaM M ∧ opairM (natToM M 1)
            (sndM d) ∈ₘ (stageSeqM X ⬝ₘ fstM d) ∧ sliceRelM X (sndM d) = b) →
            fstM c ∈ₘ fstM d ∨ (fstM c = fstM d ∧
              opairM (opairM (natToM M 1) (sndM c)) (opairM (natToM M 1) (sndM d)) ∈ₘ sndM
                (stageWOSeqM X R ⬝ₘ fstM c))) :=
      Def2.ex_of_def3 ((Def3.of_def2_02 hmin).and (Def3.of_def2_12 hlt_b))
    have hAB : Def2 M (fun a b =>
        (a ∈ₘ X ∧ b ∈ₘ X ∧ opairM a b ∈ₘ R) ∨
        (a ∈ₘ X ∧ ¬ (b ∈ₘ X)) ∨
        (¬ (a ∈ₘ X) ∧ ¬ (b ∈ₘ X) ∧
          ∃ c : M,
            ((c = opairM (fstM c) (sndM c) ∧ fstM c ∈ₘ omegaM M ∧ opairM (natToM M 1) (sndM c) ∈ₘ
              (stageSeqM X ⬝ₘ fstM c) ∧ sliceRelM X (sndM c) = a) ∧
             ∀ c' : M, (c' = opairM (fstM c') (sndM c') ∧ fstM c' ∈ₘ omegaM M ∧ opairM
               (natToM M 1) (sndM c') ∈ₘ (stageSeqM X ⬝ₘ fstM c') ∧ sliceRelM X (sndM c') = a) →
               c' = c ∨ (fstM c ∈ₘ fstM c' ∨ (fstM c = fstM c' ∧
                 opairM (opairM (natToM M 1) (sndM c)) (opairM (natToM M 1) (sndM c')) ∈ₘ sndM
                   (stageWOSeqM X R ⬝ₘ fstM c)))) ∧
            ∀ d : M, (d = opairM (fstM d) (sndM d) ∧ fstM d ∈ₘ omegaM M ∧ opairM (natToM M 1)
              (sndM d) ∈ₘ (stageSeqM X ⬝ₘ fstM d) ∧ sliceRelM X (sndM d) = b) →
              fstM c ∈ₘ fstM d ∨ (fstM c = fstM d ∧
                opairM (opairM (natToM M 1) (sndM c)) (opairM (natToM M 1) (sndM d)) ∈ₘ sndM
                  (stageWOSeqM X R ⬝ₘ fstM c)))) :=
      (((Def2.of_def1_left (Def1.mem_const X)).and
        ((Def2.of_def1_right (Def1.mem_const X)).and
          (Def2.of_def3_third R (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)))))).or
      (((Def2.of_def1_left (Def1.mem_const X)).and (Def2.of_def1_right (Def1.mem_const X).not)).or
       ((Def2.of_def1_left (Def1.mem_const X).not).and
        ((Def2.of_def1_right (Def1.mem_const X).not).and hNewLt)))
    exact (Def1.ex_of_def2 (Def2.ex_of_def3
      ((Def3.of_def2_01 defFn1_fstM).and ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12
        hAB))))).iff_of_equiv
      fun p => ⟨fun ⟨a, b, ha, hb, hr⟩ => ha.symm ▸ hb.symm ▸ hr, fun hr => ⟨fstM p, sndM p, rfl,
        rfl, hr⟩⟩)

lemma extendWOM_agrees {X R a b : M} (hX : IsTransitiveM X) (ha : a ∈ₘ X) (hb : b ∈ₘ X) :
    opairM a b ∈ₘ extendWOM X R ↔ opairM a b ∈ₘ R := by
  simp only [extendWOM, mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM]
  constructor
  · rintro ⟨_, (⟨_, _, hr⟩ | ⟨_, hnb⟩ | ⟨hna, _⟩)⟩
    · exact hr
    · exact (hnb hb).elim
    · exact (hna ha).elim
  · intro hr
    exact ⟨⟨sub_defPowM_of_trans hX a ha, sub_defPowM_of_trans hX b hb⟩, Or.inl ⟨ha, hb, hr⟩⟩

lemma extendWOM_initial_seg {X R a b : M} (hX : IsTransitiveM X)
    (ha : a ∈ₘ X) (hb : b ∈ₘ defPowM X) (hbX : ¬ (b ∈ₘ X)) :
    opairM a b ∈ₘ extendWOM X R := by
  simp only [extendWOM, mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM]
  exact ⟨⟨sub_defPowM_of_trans hX a ha, hb⟩, Or.inr (Or.inl ⟨ha, hbX⟩)⟩

private def stageCodeLt (X R c₁ c₂ : M) : Prop :=
    fstM c₁ ∈ₘ fstM c₂ ∨
    (fstM c₁ = fstM c₂ ∧
      opairM (opairM (natToM M 1) (sndM c₁)) (opairM (natToM M 1) (sndM c₂)) ∈ₘ
        sndM (stageWOSeqM X R ⬝ₘ fstM c₁))

private theorem stageCodeLt_trans {X R : M} (hWO : IsWellOrderM X R) :
    ∀ c₁ c₂ c₃ : M,
      fstM c₁ ∈ₘ omegaM M → opairM (natToM M 1) (sndM c₁) ∈ₘ (stageSeqM X ⬝ₘ fstM c₁) →
      fstM c₂ ∈ₘ omegaM M → opairM (natToM M 1) (sndM c₂) ∈ₘ (stageSeqM X ⬝ₘ fstM c₂) →
      fstM c₃ ∈ₘ omegaM M → opairM (natToM M 1) (sndM c₃) ∈ₘ (stageSeqM X ⬝ₘ fstM c₃) →
      stageCodeLt X R c₁ c₂ → stageCodeLt X R c₂ c₃ → stageCodeLt X R c₁ c₃ := by
  intro c₁ c₂ c₃ hk₁ hc₁ hk₂ hc₂ hk₃ hc₃ h12 h23
  rcases h12 with h1 | ⟨heq1, h1⟩ <;> rcases h23 with h2 | ⟨heq2, h2⟩
  · exact Or.inl (ord_mem_trans (isOrdinalM_mem omegaM_isOrdinal hk₃) h1 h2)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1.symm ▸ h2)
  · refine Or.inr ⟨heq1.trans heq2, ?_⟩
    exact (stageWOSeqM_isWO hWO hk₁).2.2.1 _ _ _ hc₁ (heq1 ▸ hc₂) ((heq1.trans heq2) ▸ hc₃) h1
      (heq1 ▸ h2)

lemma isWellOrderM_extendWOM {X R : M} (hX : IsTransitiveM X) (hWO : IsWellOrderM X R) :
    IsWellOrderM (defPowM X) (extendWOM X R) := by
  let CodeOf : M → M → Prop := fun S c =>
    c = opairM (fstM c) (sndM c) ∧
    fstM c ∈ₘ omegaM M ∧ opairM (natToM M 1) (sndM c) ∈ₘ (stageSeqM X ⬝ₘ fstM c) ∧
    sliceRelM X (sndM c) = S
  let CodeLt := stageCodeLt X R
  have hmem_ext : ∀ a b : M, opairM a b ∈ₘ extendWOM X R ↔
      a ∈ₘ defPowM X ∧ b ∈ₘ defPowM X ∧
      ((a ∈ₘ X ∧ b ∈ₘ X ∧ opairM a b ∈ₘ R) ∨
       (a ∈ₘ X ∧ ¬ (b ∈ₘ X)) ∨
       (¬ (a ∈ₘ X) ∧ ¬ (b ∈ₘ X) ∧
         ∃ c : M, (CodeOf a c ∧ ∀ c' : M, CodeOf a c' → c' = c ∨ CodeLt c c') ∧
           ∀ d : M, CodeOf b d → CodeLt c d)) := fun a b => by
    simp only [extendWOM, mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM, CodeOf, CodeLt,
      stageCodeLt, and_assoc]
  have hcode_irrefl : ∀ c : M, fstM c ∈ₘ omegaM M → opairM (natToM M 1) (sndM c) ∈ₘ (stageSeqM X
    ⬝ₘ fstM c) →
      ¬ CodeLt c c := by
    intro c hk hc hlt
    rcases hlt with h1 | ⟨_, h2⟩
    · exact mem_irreflM _ h1
    · exact (stageWOSeqM_isWO hWO hk).2.1 _ hc h2
  have hcode_trans := stageCodeLt_trans hWO
  have hmin_code : ∀ S : M, S ∈ₘ defPowM X →
      ∃ c : M, CodeOf S c ∧ ∀ c' : M, CodeOf S c' → c' = c ∨ CodeLt c c' := by
    intro S hS
    rcases mem_defPowM.mp hS with ⟨R₀, hR₀, rfl⟩
    obtain ⟨k₀, hk₀, hR₀k⟩ := mem_relDefM_iff.mp hR₀
    have hPk : Def1 M (fun k => k ∈ₘ omegaM M ∧ ∃ R_S : M, opairM (natToM M 1) R_S ∈ₘ (stageSeqM X
      ⬝ₘ k) ∧
        sliceRelM X R_S = sliceRelM X R₀) := by
      have h3 : Def3 M (fun k R_S T => (stageSeqM X ⬝ₘ k) = T ∧ opairM (natToM M 1) R_S ∈ₘ T) :=
        (Def3.of_def2_02 (DefFn2.fix_left defFn2_appM (stageSeqM X))).and
          (Def3.of_def2_12 (Def2.of_def3_second (natToM M 1) def3_mem_opairM).swap)
      have h2in : Def2 M (fun k R_S => opairM (natToM M 1) R_S ∈ₘ (stageSeqM X ⬝ₘ k)) :=
        (Def2.ex_of_def3 h3).iff_of_equiv fun k R_S =>
          ⟨fun ⟨T, hT, hm⟩ => hT ▸ hm, fun h => ⟨stageSeqM X ⬝ₘ k, rfl, h⟩⟩
      exact (Def1.mem_const (omegaM M)).and
        (Def1.ex_of_def2 (h2in.and (Def2.of_def1_right
          (Def1.comp_fn (DefFn2.fix_left defFn2_sliceRelM X) (Def1.eq_const (sliceRelM X R₀))))))
    obtain ⟨k, hk_ord, ⟨hkω, R₁, hR₁k, hR₁_eq⟩, hk_min⟩ := ord_least hPk
      ⟨k₀, isOrdinalM_mem omegaM_isOrdinal hk₀, hk₀, R₀, hR₀k, rfl⟩
    have hPp : Def1 M (fun p => fstM p = natToM M 1 ∧ sliceRelM X (sndM p) = sliceRelM X R₀) :=
      (Def1.comp_fn defFn1_fstM (Def1.eq_const (natToM M 1))).and
        (Def1.comp_fn (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_sliceRelM X))
          (Def1.eq_const (sliceRelM X R₀)))
    obtain ⟨p, hp_in, ⟨hp1, hp_eq⟩, hp_min⟩ := wellOrder_least (stageWOSeqM_isWO hWO hkω) hPp
      ⟨opairM (natToM M 1) R₁, hR₁k, fstM_opairM _ _, by rw [sndM_opairM]; exact hR₁_eq⟩
    obtain ⟨n_p, R_p, rfl⟩ := isPair_of_mem_relDefM (mem_relDefM_iff.mpr ⟨k, hkω, hp_in⟩)
    rw [fstM_opairM] at hp1; subst hp1; rw [sndM_opairM] at hp_eq
    refine ⟨opairM k R_p, ⟨by simp, by rw [fstM_opairM]; exact hkω,
      by rw [fstM_opairM, sndM_opairM]; exact hp_in, by rw [sndM_opairM]; exact hp_eq⟩, ?_⟩
    rintro c' ⟨hc'p, hk', hc', heq'⟩
    rcases ord_trichotomy hk_ord (isOrdinalM_mem omegaM_isOrdinal hk') with hlt | hkeq | hgt
    · exact Or.inr (Or.inl (by rw [fstM_opairM]; exact hlt))
    · rcases hp_min (opairM (natToM M 1) (sndM c')) (hkeq ▸ hc') ⟨fstM_opairM _ _,
      by rw [sndM_opairM]; exact heq'⟩ with hpeq | hplt
      · left; rw [hc'p, ← hkeq, (opairM_inj hpeq).2]
      · exact Or.inr (Or.inr ⟨by rwa [fstM_opairM], by rwa [fstM_opairM, sndM_opairM]⟩)
    · exact (hk_min _ hgt ⟨hk', sndM c', hc', heq'⟩).elim
  refine ⟨sepM_sub _, fun a _ haa => ?_, fun a b c _ _ _ hab hbc => ?_,
    fun a b ha hb => ?_, fun S hS ⟨a₀, ha₀⟩ => ?_⟩
  · rcases (hmem_ext a a).mp haa with ⟨_, _, (⟨haX, _, hr⟩ | ⟨haX, hna⟩ | ⟨_, _, c, ⟨hc, _⟩, hlt⟩)⟩
    · exact hWO.2.1 a haX hr
    · exact hna haX
    · exact hcode_irrefl c hc.2.1 hc.2.2.1 (hlt c hc)
  · rcases (hmem_ext a b).mp hab with ⟨ha, hb, h1⟩
    rcases (hmem_ext b c).mp hbc with ⟨_, hc, h2⟩
    refine (hmem_ext a c).mpr ⟨ha, hc, ?_⟩
    rcases h1 with ⟨haX, hbX, hr1⟩ | ⟨haX, hnb⟩ | ⟨hna, hnb, c₁, ⟨hc₁, hc₁min⟩, hlt1⟩
    · rcases h2 with ⟨_, hcX, hr2⟩ | ⟨_, hnc⟩ | ⟨hnb', _⟩
      · exact Or.inl ⟨haX, hcX, hWO.2.2.1 a b c haX hbX hcX hr1 hr2⟩
      · exact Or.inr (Or.inl ⟨haX, hnc⟩)
      · exact (hnb' hbX).elim
    · rcases h2 with ⟨hbX, _⟩ | ⟨hbX, _⟩ | ⟨_, hnc, _⟩
      · exact (hnb hbX).elim
      · exact (hnb hbX).elim
      · exact Or.inr (Or.inl ⟨haX, hnc⟩)
    · rcases h2 with ⟨hbX, _⟩ | ⟨hbX, _⟩ | ⟨_, hnc, c₂, ⟨hc₂, _⟩, hlt2⟩
      · exact (hnb hbX).elim
      · exact (hnb hbX).elim
      · refine Or.inr (Or.inr ⟨hna, hnc, c₁, ⟨hc₁, hc₁min⟩, fun d hd => ?_⟩)
        exact hcode_trans c₁ c₂ d hc₁.2.1 hc₁.2.2.1 hc₂.2.1 hc₂.2.2.1 hd.2.1 hd.2.2.1
          (hlt1 c₂ hc₂) (hlt2 d hd)
  · by_cases haX : a ∈ₘ X <;> by_cases hbX : b ∈ₘ X
    · rcases hWO.2.2.2.1 a b haX hbX with hlt | rfl | hgt
      · exact Or.inl ((hmem_ext a b).mpr ⟨ha, hb, Or.inl ⟨haX, hbX, hlt⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((hmem_ext b a).mpr ⟨hb, ha, Or.inl ⟨hbX, haX, hgt⟩⟩))
    · exact Or.inl ((hmem_ext a b).mpr ⟨ha, hb, Or.inr (Or.inl ⟨haX, hbX⟩)⟩)
    · exact Or.inr (Or.inr ((hmem_ext b a).mpr ⟨hb, ha, Or.inr (Or.inl ⟨hbX, haX⟩)⟩))
    · obtain ⟨c₁, hc₁, hc₁min⟩ := hmin_code a ha
      obtain ⟨c₂, hc₂, hc₂min⟩ := hmin_code b hb
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hc₁.2.1)
          (isOrdinalM_mem omegaM_isOrdinal hc₂.2.1) with hlt | hkeq | hgt
      · left
        refine (hmem_ext a b).mpr ⟨ha, hb, Or.inr (Or.inr ⟨haX, hbX, c₁, ⟨hc₁, hc₁min⟩,
          fun d hd => ?_⟩)⟩
        rcases hc₂min d hd with rfl | hlt2
        · exact Or.inl hlt
        · exact hcode_trans c₁ c₂ d hc₁.2.1 hc₁.2.2.1 hc₂.2.1 hc₂.2.2.1 hd.2.1
            hd.2.2.1 (Or.inl hlt) hlt2
      · rcases (stageWOSeqM_isWO hWO hc₁.2.1).2.2.2.1 _ _ hc₁.2.2.1 (hkeq ▸ hc₂.2.2.1) with hlt
        | hpeq | hgt
        · left
          refine (hmem_ext a b).mpr ⟨ha, hb, Or.inr (Or.inr ⟨haX, hbX, c₁, ⟨hc₁, hc₁min⟩,
            fun d hd => ?_⟩)⟩
          rcases hc₂min d hd with rfl | hlt2
          · exact Or.inr ⟨hkeq, hlt⟩
          · exact hcode_trans c₁ c₂ d hc₁.2.1 hc₁.2.2.1 hc₂.2.1 hc₂.2.2.1 hd.2.1 hd.2.2.1 (Or.inr
            ⟨hkeq, hlt⟩) hlt2
        · have hsnd : sndM c₁ = sndM c₂ := (opairM_inj hpeq).2
          exact Or.inr (Or.inl (hc₁.2.2.2.symm.trans (hsnd ▸ hc₂.2.2.2)))
        · right; right
          refine (hmem_ext b a).mpr ⟨hb, ha, Or.inr (Or.inr ⟨hbX, haX, c₂, ⟨hc₂, hc₂min⟩,
            fun d hd => ?_⟩)⟩
          rcases hc₁min d hd with rfl | hlt1
          · exact Or.inr ⟨hkeq.symm, hkeq ▸ hgt⟩
          · exact hcode_trans c₂ c₁ d hc₂.2.1 hc₂.2.2.1 hc₁.2.1 hc₁.2.2.1 hd.2.1 hd.2.2.1
              (Or.inr ⟨hkeq.symm, hkeq ▸ hgt⟩) hlt1
      · right; right
        refine (hmem_ext b a).mpr ⟨hb, ha, Or.inr (Or.inr ⟨hbX, haX, c₂, ⟨hc₂, hc₂min⟩,
          fun d hd => ?_⟩)⟩
        rcases hc₁min d hd with rfl | hlt1
        · exact Or.inl hgt
        · exact hcode_trans c₂ c₁ d hc₂.2.1 hc₂.2.2.1 hc₁.2.1 hc₁.2.2.1
            hd.2.1 hd.2.2.1 (Or.inl hgt) hlt1
  · -- Well-foundedness of `extendWOM X R` on any nonempty `S ⊆ₘ defPowM X`!
    by_cases hSX : ∃ x : M, x ∈ₘ (S ∩ₘ X)
    · obtain ⟨m, hmSX, hmin⟩ := hWO.2.2.2.2 (S ∩ₘ X) (fun _ h => (mem_interM.mp h).2) hSX
      obtain ⟨hmS, hmX⟩ := mem_interM.mp hmSX
      refine ⟨m, hmS, fun y hyS => ?_⟩
      by_cases hyX : y ∈ₘ X
      · rcases hmin y (mem_interM.mpr ⟨hyS, hyX⟩) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ((extendWOM_agrees hX hmX hyX).mpr hlt)
      · exact Or.inr (extendWOM_initial_seg hX hmX (hS y hyS) hyX)
    -- `S` is disjoint from `X`: pick least `k ∈ₘ ωₘ` with `∃ R_S, (1, R_S) ∈ stage_k ∧ sliceRelM
    -- X R_S ∈ S`,
    · -- then `stageWOSeqM X R ⬝ₘ k`-least such `(1, R_S)`!
      have hdisj : ∀ y : M, y ∈ₘ S → ¬ (y ∈ₘ X) := fun y hyS hyX => hSX ⟨y, mem_interM.mpr ⟨hyS,
        hyX⟩⟩
      obtain ⟨c₀, hc₀, _⟩ := hmin_code a₀ (hS a₀ ha₀)
      have hPk : Def1 M (fun k => k ∈ₘ omegaM M ∧ ∃ R_S : M, opairM (natToM M 1) R_S ∈ₘ
        (stageSeqM X ⬝ₘ k) ∧
          sliceRelM X R_S ∈ₘ S) := by
        have h3 : Def3 M (fun k R_S T => (stageSeqM X ⬝ₘ k) = T ∧ opairM (natToM M 1) R_S ∈ₘ T) :=
          (Def3.of_def2_02 (DefFn2.fix_left defFn2_appM (stageSeqM X))).and
            (Def3.of_def2_12 (Def2.of_def3_second (natToM M 1) def3_mem_opairM).swap)
        have h2in : Def2 M (fun k R_S => opairM (natToM M 1) R_S ∈ₘ (stageSeqM X ⬝ₘ k)) :=
          (Def2.ex_of_def3 h3).iff_of_equiv fun k R_S =>
            ⟨fun ⟨T, hT, hm⟩ => hT ▸ hm, fun h => ⟨stageSeqM X ⬝ₘ k, rfl, h⟩⟩
        exact (Def1.mem_const (omegaM M)).and
          (Def1.ex_of_def2 (h2in.and (Def2.of_def1_right
            (Def1.comp_fn (DefFn2.fix_left defFn2_sliceRelM X) (Def1.mem_const S)))))
      obtain ⟨k, hk_ord, ⟨hkω, R₁, hR₁k, hR₁S⟩, hk_min⟩ := ord_least hPk
        ⟨fstM c₀, isOrdinalM_mem omegaM_isOrdinal hc₀.2.1, hc₀.2.1, sndM c₀, hc₀.2.2.1,
          hc₀.2.2.2.symm ▸ ha₀⟩
      have hPp : Def1 M (fun p => fstM p = natToM M 1 ∧ sliceRelM X (sndM p) ∈ₘ S) :=
        (Def1.comp_fn defFn1_fstM (Def1.eq_const (natToM M 1))).and
          (Def1.comp_fn (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_sliceRelM X))
            (Def1.mem_const S))
      obtain ⟨p, hp_in, ⟨hp1, hpS⟩, hp_min⟩ := wellOrder_least (stageWOSeqM_isWO hWO hkω) hPp
        ⟨opairM (natToM M 1) R₁, hR₁k, fstM_opairM _ _, by rw [sndM_opairM]; exact hR₁S⟩
      obtain ⟨n_p, R_p, rfl⟩ := isPair_of_mem_relDefM (mem_relDefM_iff.mpr ⟨k, hkω, hp_in⟩)
      rw [fstM_opairM] at hp1; subst hp1; rw [sndM_opairM] at hpS
      set m := sliceRelM X R_p
      set c_m := opairM k R_p
      have hcm_code : CodeOf m c_m := ⟨by simp [c_m], by simp [c_m, hkω], by simp [c_m, hp_in],
        by simp [c_m, m]⟩
      have hcm_min : ∀ c' : M, CodeOf m c' → c' = c_m ∨ CodeLt c_m c' := by
        rintro c' ⟨hc'p, hk', hc', heq'⟩
        rcases ord_trichotomy hk_ord (isOrdinalM_mem omegaM_isOrdinal hk') with hlt | hkeq | hgt
        · exact Or.inr (Or.inl (by simp [c_m, hlt]))
        · rcases hp_min (opairM (natToM M 1) (sndM c')) (hkeq ▸ hc') ⟨fstM_opairM _ _,
          by rw [sndM_opairM, heq']; exact hpS⟩ with hpeq | hplt
          · left; rw [hc'p, ← hkeq, (opairM_inj hpeq).2]
          · exact Or.inr (Or.inr ⟨by simp [c_m, hkeq], by simp [c_m, hplt]⟩)
        · exact (hk_min _ hgt ⟨hk', sndM c', hc', heq'.symm ▸ hpS⟩).elim
      refine ⟨m, hpS, fun y hyS => ?_⟩
      by_cases hym : y = m
      · exact Or.inl hym
      · right
        refine (hmem_ext m y).mpr ⟨hS m hpS, hS y hyS, Or.inr (Or.inr ⟨hdisj m hpS, hdisj y hyS,
          c_m, ⟨hcm_code, hcm_min⟩, fun d hd => ?_⟩)⟩
        rcases ord_trichotomy hk_ord (isOrdinalM_mem omegaM_isOrdinal hd.2.1) with hlt | hkeq | hgt
        · exact Or.inl (by simp [c_m, hlt])
        · rcases hp_min (opairM (natToM M 1) (sndM d)) (hkeq ▸ hd.2.2.1)
            ⟨fstM_opairM _ _, by rw [sndM_opairM, hd.2.2.2]; exact hyS⟩ with hpeq | hplt
          · exfalso
            have hsnd : sndM d = R_p := (opairM_inj hpeq).2
            exact hym (hd.2.2.2.symm.trans (hsnd ▸ rfl))
          · exact Or.inr ⟨by simp [c_m, hkeq], by simp [c_m, hplt]⟩
        · exact (hk_min _ hgt ⟨hd.2.1, sndM d, hd.2.2.1, hd.2.2.2.symm ▸ hyS⟩).elim

end Constructible
end Erdos1127
