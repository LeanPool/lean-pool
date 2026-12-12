/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
/- Upstream file notice: Released under MIT license as described in the file LICENSE. -/
module

public import LeanPool.Erdos1127.Cohen.DeltaSystem
public import LeanPool.Erdos1127.Forcing.Cardinals

/-!
# Cohen Forcing `Add(ω, ω₂)` and `M[G] ⊨ ¬CH`

Inside a countable model `M ⊨ ZFC`, we construct Cohen forcing `cohenPoset M = Add(ω, ω₂)`
consisting of finite partial functions `ω₂ × ω ⇀ 2` ordered by reverse inclusion:

1. `cohenPoset_ccc`: `IsKappaCCM (cohenPoset M) (succCardM (omegaM M))`, proved directly
   from the internal Δ-system lemma (`delta_system_lemma`) and `isFiniteM_powersetM`.
2. `cohen_preserves_omega1_omega2`: `embedG ω₁` and `embedG ω₂` remain cardinals in
   `ForcingExt (cohenPoset M) hG` via `kappaCC_preserves_cardinals_ge`.
3. `cohen_models_not_CH`: `ForcingExt (cohenPoset M) hG ⊨ ∼ chSentence`, by injecting
   `embedG ω₂` into `powersetM (omegaM (ForcingExt ...))` directly from `Gdot`.
4. `not_CH_consistent : Consistent ZFC → Consistent (insert (∼ chSentence) ZFC)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Cohen

open ZFCLanguage Model Forcing Constructible

section CohenPoset

variable {M : Type*} [ZFCLanguage.Structure M] [M ⊨ ZFC]

/-- Single-valuedness of a binary relation `p`: every `a` has at most one `b` with `(a, b) ∈ p`. -/
def IsPartialFuncM (p : M) : Prop :=
  ∀ a b₁ b₂ : M, opairM a b₁ ∈ₘ p → opairM a b₂ ∈ₘ p → b₁ = b₂

lemma def1_isPartialFuncM : Def1 M (IsPartialFuncM (M := M)) := by
  have hm1 : Definable M (k := 4) (fun xs => opairM (xs 1) (xs 2) ∈ₘ xs 0) :=
    Definable.reindex (g := (![0, 1, 2] : Fin 3 → Fin 4)) def3_mem_opairM
  have hm2 : Definable M (k := 4) (fun xs => opairM (xs 1) (xs 3) ∈ₘ xs 0) :=
    Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) def3_mem_opairM
  have heq : Definable M (k := 4) (fun xs => xs 2 = xs 3) :=
    Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.eq
  have h4 : Definable M (k := 4)
      (fun xs => opairM (xs 1) (xs 2) ∈ₘ xs 0 → opairM (xs 1) (xs 3) ∈ₘ xs 0 → xs 2 = xs 3) :=
    hm1.imp (hm2.imp heq)
  have h3 : Definable M (k := 3)
      (fun xs => ∀ b₂ : M, opairM (xs 1) (xs 2) ∈ₘ xs 0 → opairM (xs 1) b₂ ∈ₘ xs 0 → xs 2 = b₂) :=
    (Definable.all h4).iff_of_equiv fun xs => by
      constructor <;> intro h b₂ <;> exact h b₂
  have h2 : Definable M (k := 2)
      (fun xs => ∀ b₁ b₂ : M, opairM (xs 1) b₁ ∈ₘ xs 0 → opairM (xs 1) b₂ ∈ₘ xs 0 → b₁ = b₂) :=
    (Definable.all h3).iff_of_equiv fun xs => by
      constructor <;> intro h b₁ b₂ <;> exact h b₁ b₂
  have h1 : Definable M (k := 1)
      (fun xs => ∀ a b₁ b₂ : M, opairM a b₁ ∈ₘ xs 0 → opairM a b₂ ∈ₘ xs 0 → b₁ = b₂) :=
    (Definable.all h2).iff_of_equiv fun xs => by
      constructor <;> intro h a b₁ b₂ <;> exact h a b₁ b₂
  exact h1

/-- Index set `ω₂ ×ₘ ω` for Cohen forcing `Add(ω, ω₂)`. -/
noncomputable def cohenIdx (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : M :=
  succCardM (succCardM (omegaM M)) ×ₘ omegaM M

/-- Underlying set of conditions of `Add(ω, ω₂)`: finite partial functions `ω₂ × ω ⇀ 2`. -/
noncomputable def cohenP (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : M :=
  sepM (finSubM (cohenIdx M ×ₘ natToM M 2)) def1_isPartialFuncM

lemma mem_cohenP {p : M} :
    p ∈ₘ cohenP M ↔
      p ⊆ₘ (cohenIdx M ×ₘ natToM M 2) ∧ IsFiniteM p ∧ IsPartialFuncM p := by
  rw [cohenP, mem_sepM def1_isPartialFuncM, mem_finSubM]
  tauto

/-- Helper: `Def1` for `sndM x ⊆ₘ fstM x`. -/
lemma def1_snd_sub_fst : Def1 M (fun x => sndM x ⊆ₘ fstM x) := by
  have h2 : Def2 M (fun x a => fstM x = a ∧ sndM x ⊆ₘ a) := by
    have h3 : Def3 M (fun x a b => sndM x = b ∧ b ⊆ₘ a) :=
      (Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 def2_subM.swap)
    have h2b : Def2 M (fun x a => sndM x ⊆ₘ a) :=
      (Def2.ex_of_def3 h3).iff_of_equiv fun x a =>
        ⟨fun ⟨b, hb, hs⟩ => hb ▸ hs, fun hs => ⟨sndM x, rfl, hs⟩⟩
    exact defFn1_fstM.and h2b
  exact (Def1.ex_of_def2 h2).iff_of_equiv fun x =>
    ⟨fun ⟨a, ha, hs⟩ => ha ▸ hs, fun hs => ⟨fstM x, rfl, hs⟩⟩

/-- Cohen forcing poset `Add(ω, ω₂)` inside `M ⊨ ZFC`. -/
noncomputable def cohenPoset (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : ForcingPoset M where
  P := cohenP M
  le := sepM (cohenP M ×ₘ cohenP M) def1_snd_sub_fst
  one := emptyM M
  one_mem := mem_cohenP.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty,
    fun _ _ _ h => (notMem_emptyM _ h).elim⟩
  le_sub := fun x hx => ((mem_sepM def1_snd_sub_fst).mp hx).1
  refl := fun p hp => (mem_sepM def1_snd_sub_fst).mpr
    ⟨opairM_mem_prodM.mpr ⟨hp, hp⟩, by rw [fstM_opairM, sndM_opairM]; exact subM_refl p⟩
  trans := fun p q r hpq hqr => by
    rcases (mem_sepM def1_snd_sub_fst).mp hpq with ⟨hpqP, h1⟩
    rcases (mem_sepM def1_snd_sub_fst).mp hqr with ⟨hqrP, h2⟩
    rw [fstM_opairM, sndM_opairM] at h1 h2
    rcases opairM_mem_prodM.mp hpqP with ⟨hp, _⟩
    rcases opairM_mem_prodM.mp hqrP with ⟨_, hr⟩
    exact (mem_sepM def1_snd_sub_fst).mpr
      ⟨opairM_mem_prodM.mpr ⟨hp, hr⟩, by rw [fstM_opairM, sndM_opairM]; exact subM_trans h2 h1⟩
  le_one := fun p hp => (mem_sepM def1_snd_sub_fst).mpr
    ⟨opairM_mem_prodM.mpr ⟨hp, mem_cohenP.mpr ⟨fun _ h => (notMem_emptyM _ h).elim, isFiniteM_empty,
      fun _ _ _ h => (notMem_emptyM _ h).elim⟩⟩,
     by rw [fstM_opairM, sndM_opairM]; exact fun _ h => (notMem_emptyM _ h).elim⟩

lemma ple_cohen_iff {q p : M} :
    ple (cohenPoset M) q p ↔ q ∈ₘ cohenP M ∧ p ∈ₘ cohenP M ∧ p ⊆ₘ q := by
  rw [ple, cohenPoset, mem_sepM def1_snd_sub_fst, opairM_mem_prodM, fstM_opairM, sndM_opairM]
  tauto

/-- Compatibility in `cohenPoset M` is exact agreement on the overlap of domains. -/
lemma compat_cohen_iff {p q : M} (hp : p ∈ₘ cohenP M) (hq : q ∈ₘ cohenP M) :
    compat (cohenPoset M) p q ↔
      ∀ a b₁ b₂ : M, opairM a b₁ ∈ₘ p → opairM a b₂ ∈ₘ q → b₁ = b₂ := by
  constructor
  · rintro ⟨r, _, hrp, hrq⟩ a b₁ b₂ h1 h2
    rcases ple_cohen_iff.mp hrp with ⟨hrP, _, hpr⟩
    rcases ple_cohen_iff.mp hrq with ⟨_, _, hqr⟩
    exact (mem_cohenP.mp hrP).2.2 a b₁ b₂ (hpr _ h1) (hqr _ h2)
  · intro hagree
    have hpuq : (p ∪ₘ q) ∈ₘ cohenP M := by
      rcases mem_cohenP.mp hp with ⟨hpsub, hpfin, hpfn⟩
      rcases mem_cohenP.mp hq with ⟨hqsub, hqfin, hqfn⟩
      refine mem_cohenP.mpr ⟨fun z hz => ?_, isFiniteM_union hpfin hqfin, fun a b₁ b₂ h1 h2 => ?_⟩
      · rcases mem_unionM.mp hz with h | h
        · exact hpsub z h
        · exact hqsub z h
      · rcases mem_unionM.mp h1 with h1p | h1q <;> rcases mem_unionM.mp h2 with h2p | h2q
        · exact hpfn a b₁ b₂ h1p h2p
        · exact hagree a b₁ b₂ h1p h2q
        · exact (hagree a b₂ b₁ h2p h1q).symm
        · exact hqfn a b₁ b₂ h1q h2q
    exact ⟨p ∪ₘ q, hpuq,
      ple_cohen_iff.mpr ⟨hpuq, hp, fun z hz => mem_unionM.mpr (Or.inl hz)⟩,
      ple_cohen_iff.mpr ⟨hpuq, hq, fun z hz => mem_unionM.mpr (Or.inr hz)⟩⟩

/-- **CCC for Cohen forcing**: `Add(ω, ω₂)` satisfies `IsKappaCCM (cohenPoset M) ω₁`. -/
theorem cohenPoset_ccc : IsKappaCCM (cohenPoset M) (succCardM (omegaM M)) := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal (M := M), subM_refl ω⟩
  have hω₁_spec := succCardM_spec (omegaM_isCardinal (M := M))
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_spec.1, hω₁_spec.1.1.1 ω hω₁_spec.2.2.1⟩
  refine ⟨hω₁_inf, fun A hA => ?_⟩
  -- Need `CardLtM A ω₁`, i.e., `CardLeM A ω`! Suppose for contradiction `CardLeM ω₁ A`!
  by_contra hnotlt
  have hA_unc : CardLeM ω₁ A := by
    have hnot_le : ¬ CardLeM A ω := by
      intro hle
      apply hnotlt
      exact cardM_lt_iff.mp (by
        rw [cardM_eq_self hω₁_spec.1]
        have hsub : cardM A ⊆ₘ ω := by
          change cardM A ⊆ₘ omegaM M
          rw [← cardM_eq_self (omegaM_isCardinal (M := M))]
          exact cardM_le_iff.mpr hle
        rcases (ord_sub_iff (cardM_isCardinal A).1 omegaM_isOrdinal).mp hsub with hlt | hEq
        · exact ord_mem_trans hω₁_spec.1.1 hlt hω₁_spec.2.2.1
        · exact hEq ▸ hω₁_spec.2.2.1)
    exact (omega1_le_iff_not_countable A).mpr hnot_le
  -- Consider the domain family `F := imageM A defFn1_domM`.
  let F := imageM A defFn1_domM
  have hF_fin : ∀ d : M, d ∈ₘ F → IsFiniteM d := fun d hd => by
    rcases (mem_imageM defFn1_domM).mp hd with ⟨p, hpA, rfl⟩
    have hp_fin : IsFiniteM p := (mem_cohenP.mp (hA.1 p hpA)).2.1
    have hdom_eq : domM p = imageM p defFn1_fstM := extM fun a => by
      rw [mem_domM, mem_imageM defFn1_fstM]
      constructor
      · rintro ⟨b, hab⟩; exact ⟨opairM a b, hab, fstM_opairM a b⟩
      · rintro ⟨z, hzp, rfl⟩
        rcases mem_prodM.mp ((mem_cohenP.mp (hA.1 p hpA)).1 z hzp) with ⟨x, _, y, _, rfl⟩
        rw [fstM_opairM]; exact ⟨y, hzp⟩
    rw [hdom_eq]
    have hle : CardLeM (imageM p defFn1_fstM) p := cardLeM_imageM p defFn1_fstM
    have hlt : cardM p ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp hp_fin
    have hsub : cardM (imageM p defFn1_fstM) ⊆ₘ cardM p := cardM_le_iff.mpr hle
    exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
      rcases (ord_sub_iff (cardM_isCardinal _).1 (cardM_isCardinal p).1).mp hsub with h1 | h2
      · exact omegaM_isOrdinal.1 _ hlt _ h1
      · exact h2 ▸ hlt)
  -- Every domain fiber `{p ∈ A | domM p = d}` is finite (subset of `powersetM (d ×ₘ 2)`), hence
  -- countable!
  have hfiber_fin : ∀ d : M, d ∈ₘ F →
      IsFiniteM (sepM A (defFn1_domM.eq_fn (DefFn1.const d))) := fun d hd => by
    have hd_fin : IsFiniteM d := hF_fin d hd
    have h2_fin : IsFiniteM (natToM M 2) := isFiniteM_iff_cardM_mem_omegaM.mpr
      (by rw [cardM_eq_self (isCardinalM_of_mem_omegaM (Model.natToM_mem_omegaM 2))]; exact
        Model.natToM_mem_omegaM 2)
    have hP_fin : IsFiniteM (powersetM (d ×ₘ natToM M 2)) :=
      isFiniteM_powersetM (isFiniteM_prod hd_fin h2_fin)
    refine isFiniteM_of_subM (fun p hp => ?_) hP_fin
    rcases (mem_sepM (defFn1_domM.eq_fn (DefFn1.const d))).mp hp with ⟨hpA, hdom⟩
    refine mem_powersetM.mpr fun z hzp => ?_
    rcases mem_prodM.mp ((mem_cohenP.mp (hA.1 p hpA)).1 z hzp) with ⟨a, _, b, hb, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hdom ▸ mem_domM.mpr ⟨b, hzp⟩, hb⟩
  -- Therefore `F` MUST be uncountable (`CardLeM ω₁ F`)!
  have hF_unc : CardLeM ω₁ F := by
    refine (omega1_le_iff_not_countable F).mpr fun hF_cnt => ?_
    have hfib_def : DefFn1 M (fun d => sepM A (defFn1_domM.eq_fn (DefFn1.const d))) := by
      have h3 : Def3 M (fun d y p => p ∈ₘ y ↔ p ∈ₘ A ∧ domM p = d) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const A)).and (Def3.of_def2_02 defFn1_domM.swap))
      have h2 : Def2 M (fun d y => ∀ p : M, p ∈ₘ y ↔ p ∈ₘ A ∧ domM p = d) := Def2.all_of_def3 h3
      exact h2.iff_of_equiv fun d y => by
        constructor
        · intro hy; apply extM; intro p; rw [mem_sepM (defFn1_domM.eq_fn (DefFn1.const d))]; exact
          (hy p).symm
        · intro hy p; subst hy; exact mem_sepM (defFn1_domM.eq_fn (DefFn1.const d))
    have hU_cnt : CardLeM (sUnionM (imageM F hfib_def)) ω :=
      cardLeM_sUnion hω_inf (cardLeM_trans (cardLeM_imageM F hfib_def) hF_cnt) fun S hS => by
        rcases (mem_imageM hfib_def).mp hS with ⟨d, hd, rfl⟩
        exact cardLeM_omega_of_isFiniteM (hfiber_fin d hd)
    have hA_sub : A ⊆ₘ sUnionM (imageM F hfib_def) := fun p hp =>
      mem_sUnionM.mpr ⟨sepM A (defFn1_domM.eq_fn (DefFn1.const (domM p))),
        (mem_imageM hfib_def).mpr ⟨domM p, (mem_imageM defFn1_domM).mpr ⟨p, hp, rfl⟩, rfl⟩,
        (mem_sepM (defFn1_domM.eq_fn (DefFn1.const (domM p)))).mpr ⟨hp, rfl⟩⟩
    exact (omega1_le_iff_not_countable A).mp hA_unc (cardLeM_trans (cardLeM_of_subM hA_sub) hU_cnt)
  -- Apply the internal Δ-system lemma to `F`!
  obtain ⟨B, r, hB_sub, hB_unc, hB_ds⟩ := delta_system_lemma hF_unc hF_fin
  -- Lift each `d ∈ₘ B` to a single `p_d ∈ₘ A` with `domM p_d = d` using a bijection `e : cardM A
  -- ≃ₘ A`!
  obtain ⟨e, he_bij⟩ := cardM_cardEq A
  set κA := cardM A
  have hκA_ord : IsOrdinalM κA := (cardM_isCardinal A).1
  have hgood_def : Def2 M (fun d β => β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) :=
    (Def2.of_def1_right (Def1.mem_const κA)).and
      (DefFn1.comp (DefFn2.fix_left defFn2_appM e) defFn1_domM).swap
  have hleast_def : Def2 M (fun d β =>
      (β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κA ∧ domM (e ⬝ₘ γ) = d)) :=
    hgood_def.and (Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp (Def3.of_def2_02
      hgood_def.not)))
  have hpick_ex : ∀ d : M, ∃ p : M,
      ((∃ β : M, (β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧
        (∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κA ∧ domM (e ⬝ₘ γ) = d)) ∧ p = (e ⬝ₘ β)) ∨
       ((¬ ∃ β : M, β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ p = emptyM M)) := fun d => by
    by_cases hex : ∃ β : M, β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d
    · obtain ⟨β₀, _, hβ₀_g, hβ₀_m⟩ := ord_least (Def1.of_def2_left d hgood_def)
        (by rcases hex with ⟨β, hβ, hd⟩; exact ⟨β, isOrdinalM_mem hκA_ord hβ, hβ, hd⟩)
      exact ⟨e ⬝ₘ β₀, Or.inl ⟨β₀, hβ₀_g, hβ₀_m, rfl⟩⟩
    · exact ⟨emptyM M, Or.inr ⟨hex, rfl⟩⟩
  let pick : M → M := fun d => Classical.choose (hpick_ex d)
  have hpick_spec := fun d => Classical.choose_spec (hpick_ex d)
  have hpick_def : DefFn1 M pick := by
    have hb1 : Def2 M (fun d p => ∃ β : M,
        ((β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κA ∧ domM (e ⬝ₘ γ) = d)) ∧
        (e ⬝ₘ β) = p) :=
      Def2.ex_of_def3 ((Def3.of_def2_02 hleast_def).and
        (Def3.of_def2_12 (DefFn2.fix_left defFn2_appM e).swap))
    have hb2 : Def2 M (fun d p => (¬ ∃ β : M, β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ p = emptyM M) :=
      (Def2.of_def1_left (Def1.ex_of_def2 hgood_def).not).and
        (Def2.of_def1_right (Def1.eq_const (emptyM M)))
    refine (hb1.or hb2).iff_of_equiv fun d p => ?_
    have huniq : ∀ p₁ p₂ : M,
        ((∃ β : M, ((β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κA ∧ domM (e ⬝ₘ γ) =
          d)) ∧ (e ⬝ₘ β) = p₁) ∨
         ((¬ ∃ β : M, β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ p₁ = emptyM M)) →
        ((∃ β : M, ((β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κA ∧ domM (e ⬝ₘ γ) =
          d)) ∧ (e ⬝ₘ β) = p₂) ∨
         ((¬ ∃ β : M, β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ p₂ = emptyM M)) → p₁ = p₂ := fun p₁ p₂ h1 h2
           => by
      rcases h1 with ⟨β₁, ⟨h1g, h1m⟩, rfl⟩ | ⟨hno, rfl⟩
      · rcases h2 with ⟨β₂, ⟨h2g, h2m⟩, rfl⟩ | ⟨hno, _⟩
        · rcases ord_trichotomy (isOrdinalM_mem hκA_ord h1g.1) (isOrdinalM_mem hκA_ord h2g.1) with
          hlt | heq | hgt
          · exact (h2m β₁ hlt h1g).elim
          · rw [heq]
          · exact (h1m β₂ hgt h2g).elim
        · exact (hno ⟨β₁, h1g⟩).elim
      · rcases h2 with ⟨β₂, ⟨h2g, _⟩, _⟩ | ⟨_, rfl⟩
        · exact (hno ⟨β₂, h2g⟩).elim
        · rfl
    have hsp : (∃ β : M, ((β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κA ∧ domM
      (e ⬝ₘ γ) = d)) ∧ (e ⬝ₘ β) = pick d) ∨
        ((¬ ∃ β : M, β ∈ₘ κA ∧ domM (e ⬝ₘ β) = d) ∧ pick d = emptyM M) := by
      rcases hpick_spec d with ⟨β, hg, hm, heq⟩ | ⟨hno, heq⟩
      · exact Or.inl ⟨β, ⟨hg, hm⟩, heq.symm⟩
      · exact Or.inr ⟨hno, heq⟩
    exact ⟨fun hp => (huniq p (pick d) hp hsp).symm, fun h => h ▸ hsp⟩
  have hpick_prop : ∀ d : M, d ∈ₘ B → pick d ∈ₘ A ∧ domM (pick d) = d := fun d hd => by
    rcases (mem_imageM defFn1_domM).mp (hB_sub d hd) with ⟨p, hpA, hdp⟩
    obtain ⟨β, hβκ, rfl⟩ := he_bij.2 p hpA
    rcases hpick_spec d with ⟨β₀, ⟨hβ₀κ, hdom⟩, _, hEq⟩ | ⟨hno, _⟩
    · change Classical.choose (hpick_ex d) ∈ₘ A ∧ domM (Classical.choose (hpick_ex d)) = d
      rw [hEq]; exact ⟨appM_mem he_bij.1.1 hβ₀κ, hdom⟩
    · exact (hno ⟨β, hβκ, hdp⟩).elim
  -- Restrict each `pick d` (`d ∈ₘ B`) to `r ×ₘ 2`: since `B` is uncountable and `𝒫(r ×ₘ 2)` is
  -- finite,
  -- two distinct `d₁, d₂ ∈ₘ B` have identical restrictions to `r ×ₘ 2`!
  have hr_fin : IsFiniteM r := by
    -- Pick two distinct elements of `B` (exists since `CardLeM ω₁ B`), then `r = d₁ ∩ₘ d₂ ⊆ₘ d₁`!
    have hex2 : ∃ d₁ d₂ : M, d₁ ∈ₘ B ∧ d₂ ∈ₘ B ∧ d₁ ≠ d₂ := by
      obtain ⟨f, hf_inj⟩ := hB_unc
      have h0 : emptyM M ∈ₘ ω₁ := hω₁_inf.2 _ mem_omegaM_zero
      have h1 : succOrdM (emptyM M) ∈ₘ ω₁ := hω₁_inf.2 _ (mem_omegaM_succ mem_omegaM_zero)
      refine ⟨f ⬝ₘ emptyM M, f ⬝ₘ succOrdM (emptyM M), appM_mem hf_inj.1 h0, appM_mem hf_inj.1 h1,
        fun hEq => ?_⟩
      have h01 := hf_inj.2 _ h0 _ h1 hEq
      have hmem : emptyM M ∈ₘ succOrdM (emptyM M) := mem_succOrdM.mpr (Or.inl rfl)
      rw [← h01] at hmem
      exact notMem_emptyM (emptyM M) hmem
    rcases hex2 with ⟨d₁, d₂, hd₁, hd₂, hne⟩
    have hr_sub : r ⊆ₘ d₁ := fun z hz => (mem_interM.mp (hB_ds d₁ d₂ hd₁ hd₂ hne ▸ hz)).1
    exact isFiniteM_of_subM hr_sub (hF_fin d₁ (hB_sub d₁ hd₁))
  have h2_fin : IsFiniteM (natToM M 2) := isFiniteM_iff_cardM_mem_omegaM.mpr
    (by rw [cardM_eq_self (isCardinalM_of_mem_omegaM (Model.natToM_mem_omegaM 2))]; exact
      Model.natToM_mem_omegaM 2)
  have hPr_cnt : CardLeM (powersetM (r ×ₘ natToM M 2)) ω :=
    cardLeM_omega_of_isFiniteM (isFiniteM_powersetM (isFiniteM_prod hr_fin h2_fin))
  let restrictFn : M → M := fun d => pick d ∩ₘ (r ×ₘ natToM M 2)
  have hrest_def : DefFn1 M restrictFn :=
    DefFn1.comp hpick_def (DefFn2.fix_right defFn2_interM (r ×ₘ natToM M 2))
  have hrest_maps : ∀ d : M, d ∈ₘ B → restrictFn d ∈ₘ powersetM (r ×ₘ natToM M 2) := fun d _ =>
    mem_powersetM.mpr fun z hz => (mem_interM.mp hz).2
  let ρ := mkFuncM B hrest_def
  have hρ_fn : IsFuncM ρ B (powersetM (r ×ₘ natToM M 2)) := isFuncM_mkFuncM hrest_def hrest_maps
  have hnot_inj : ¬ (∀ d₁ d₂ : M, d₁ ∈ₘ B → d₂ ∈ₘ B → (ρ ⬝ₘ d₁) = (ρ ⬝ₘ d₂) → d₁ = d₂) := by
    intro hinj
    have hB_le : CardLeM B (powersetM (r ×ₘ natToM M 2)) := ⟨ρ, hρ_fn, fun a ha b hb h => hinj a b
      ha hb h⟩
    exact (omega1_le_iff_not_countable B).mp hB_unc (cardLeM_trans hB_le hPr_cnt)
  push Not at hnot_inj
  obtain ⟨d₁, d₂, hd₁, hd₂, hρeq, hdne⟩ := hnot_inj
  rw [appM_mkFuncM hrest_def hrest_maps hd₁, appM_mkFuncM hrest_def hrest_maps hd₂] at hρeq
  set p₁ := pick d₁
  set p₂ := pick d₂
  have hp₁A : p₁ ∈ₘ A := (hpick_prop d₁ hd₁).1
  have hp₂A : p₂ ∈ₘ A := (hpick_prop d₂ hd₂).1
  have hdom₁ : domM p₁ = d₁ := (hpick_prop d₁ hd₁).2
  have hdom₂ : domM p₂ = d₂ := (hpick_prop d₂ hd₂).2
  have hpne : p₁ ≠ p₂ := fun hEq => hdne (hdom₁ ▸ hdom₂ ▸ congrArg domM hEq)
  -- Show `p₁` and `p₂` are compatible, contradicting that `A` is an antichain!
  have hcompat : compat (cohenPoset M) p₁ p₂ := by
    rw [compat_cohen_iff (hA.1 p₁ hp₁A) (hA.1 p₂ hp₂A)]
    intro a b₁ b₂ h1 h2
    have ha1 : a ∈ₘ d₁ := hdom₁ ▸ mem_domM.mpr ⟨b₁, h1⟩
    have ha2 : a ∈ₘ d₂ := hdom₂ ▸ mem_domM.mpr ⟨b₂, h2⟩
    have har : a ∈ₘ r := hB_ds d₁ d₂ hd₁ hd₂ hdne ▸ mem_interM.mpr ⟨ha1, ha2⟩
    have hb1 : b₁ ∈ₘ natToM M 2 := (opairM_mem_prodM.mp ((mem_cohenP.mp (hA.1 p₁ hp₁A)).1 _ h1)).2
    have h1_in_rest : opairM a b₁ ∈ₘ restrictFn d₁ :=
      mem_interM.mpr ⟨h1, opairM_mem_prodM.mpr ⟨har, hb1⟩⟩
    have h1_in_p2 : opairM a b₁ ∈ₘ p₂ := (mem_interM.mp (hρeq ▸ h1_in_rest)).1
    exact (mem_cohenP.mp (hA.1 p₂ hp₂A)).2.2 a b₁ b₂ h1_in_p2 h2
  exact hA.2 p₁ p₂ hp₁A hp₂A hpne hcompat

end CohenPoset

section CohenModelsNotCH

variable {M : Type*} [ZFCLanguage.Structure M] [M ⊨ ZFC]

/-- Helper: every finite subset of `ω` has an element of `ω` not in it (its strict upper bound). -/
private lemma exists_fresh_in_omegaM {S : M} (hS_sub : S ⊆ₘ omegaM M) (hS_fin : IsFiniteM S) :
    ∃ k : M, k ∈ₘ omegaM M ∧ ¬ (k ∈ₘ S) := by
  have hP : Def1 M (fun n => ∀ A : M, A ⊆ₘ omegaM M → cardM A = n → ∃ k : M, k ∈ₘ omegaM M ∧ ∀ j :
    M, j ∈ₘ A → j ∈ₘ k) := by
    have hbd : Def2 M (fun A k => k ∈ₘ omegaM M ∧ ∀ j : M, j ∈ₘ A → j ∈ₘ k) :=
      (Def2.of_def1_right (Def1.mem_const (omegaM M))).and
        (Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp (Def3.of_def2_12 Def2.mem.swap)))
    have hex1 : Def1 M (fun A => ∃ k : M, k ∈ₘ omegaM M ∧ ∀ j : M, j ∈ₘ A → j ∈ₘ k) :=
      Def1.ex_of_def2 hbd
    exact Def1.all_of_def2
      ((Def2.of_def1_right (Def1.of_def2_right (omegaM M) def2_subM)).imp
        ((defFn1_cardM (M := M)).swap.imp (Def2.of_def1_right hex1)))
  have hbound : ∀ n : M, n ∈ₘ omegaM M → ∀ A : M, A ⊆ₘ omegaM M → cardM A = n →
      ∃ k : M, k ∈ₘ omegaM M ∧ ∀ j : M, j ∈ₘ A → j ∈ₘ k := by
    refine omegaM_ind hP ?_ (fun n hn ih A hA_sub hA_card => ?_)
    · intro A _ hA0
      refine ⟨emptyM M, mem_omegaM_zero, fun j hj => ?_⟩
      obtain ⟨f, hf⟩ := cardM_cardEq A
      rw [hA0] at hf
      obtain ⟨a, ha, _⟩ := hf.2 j hj
      exact (notMem_emptyM a ha).elim
    · obtain ⟨f, hf⟩ := cardM_cardEq A
      rw [hA_card] at hf
      set a := f ⬝ₘ n
      have haA : a ∈ₘ A := appM_mem hf.1.1 (mem_succOrdM.mpr (Or.inl rfl))
      have haω : a ∈ₘ omegaM M := hA_sub a haA
      set A' := A \ₘ singM a
      have hA'_sub : A' ⊆ₘ omegaM M := fun z hz => hA_sub z (mem_sdiffM.mp hz).1
      obtain ⟨k₁, hk₁ω, hk₁⟩ := ih A' hA'_sub (cardM_sdiff_singM hn hA_card haA)
      have ha_ord : IsOrdinalM a := isOrdinalM_mem omegaM_isOrdinal haω
      have hk₁_ord : IsOrdinalM k₁ := isOrdinalM_mem omegaM_isOrdinal hk₁ω
      have hmax_mem : (k₁ ∪ₘ a) ∈ₘ omegaM M := by
        rcases ord_trichotomy hk₁_ord ha_ord with hlt | hEq | hgt
        · have : k₁ ∪ₘ a = a := extM fun z => by
            rw [mem_unionM]; exact ⟨fun h => h.elim (ha_ord.1 k₁ hlt z) id, Or.inr⟩
          rw [this]; exact haω
        · have : k₁ ∪ₘ a = a := extM fun z => by rw [mem_unionM, hEq, or_self]
          rw [this]; exact haω
        · have : k₁ ∪ₘ a = k₁ := extM fun z => by
            rw [mem_unionM]; exact ⟨fun h => h.elim id (hk₁_ord.1 a hgt z), Or.inl⟩
          rw [this]; exact hk₁ω
      refine ⟨succOrdM (k₁ ∪ₘ a), mem_omegaM_succ hmax_mem, fun j hjA => ?_⟩
      by_cases hja : j = a
      · rw [hja]
        rcases ord_trichotomy hk₁_ord ha_ord with hlt | hEq | hgt
        · have : k₁ ∪ₘ a = a := extM fun z => by
            rw [mem_unionM]; exact ⟨fun h => h.elim (ha_ord.1 k₁ hlt z) id, Or.inr⟩
          rw [this]; exact mem_succOrdM.mpr (Or.inl rfl)
        · have : k₁ ∪ₘ a = a := extM fun z => by rw [mem_unionM, hEq, or_self]
          rw [this]; exact mem_succOrdM.mpr (Or.inl rfl)
        · have : k₁ ∪ₘ a = k₁ := extM fun z => by
            rw [mem_unionM]; exact ⟨fun h => h.elim id (hk₁_ord.1 a hgt z), Or.inl⟩
          rw [this]; exact mem_succOrdM.mpr (Or.inr hgt)
      · have hjA' : j ∈ₘ A' := mem_sdiffM.mpr ⟨hjA, fun h => hja (mem_singM.mp h)⟩
        have hjk₁ : j ∈ₘ k₁ := hk₁ j hjA'
        exact mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inl hjk₁)))
  obtain ⟨k, hkω, hk⟩ := hbound (cardM S) (isFiniteM_iff_cardM_mem_omegaM.mp hS_fin) S hS_sub rfl
  exact ⟨k, hkω, fun hkS => mem_irreflM k (hk k hkS)⟩

/-- Helper: extending a Cohen condition by a single pair outside its domain stays in `cohenP M`. -/
private lemma insert_mem_cohenP {p a b : M} (hp : p ∈ₘ cohenP M)
    (ha : a ∈ₘ cohenIdx M) (hb : b ∈ₘ natToM M 2) (hfresh : ¬ (a ∈ₘ domM p)) :
    insertM (opairM a b) p ∈ₘ cohenP M := by
  rcases mem_cohenP.mp hp with ⟨hpsub, hpfin, hpfn⟩
  refine mem_cohenP.mpr ⟨fun z hz => ?_, isFiniteM_insert hpfin, fun x y₁ y₂ h1 h2 => ?_⟩
  · rcases mem_insertM.mp hz with rfl | hzp
    · exact opairM_mem_prodM.mpr ⟨ha, hb⟩
    · exact hpsub z hzp
  · rcases mem_insertM.mp h1 with h1e | h1p <;> rcases mem_insertM.mp h2 with h2e | h2p
    · exact (opairM_inj h1e).2.trans (opairM_inj h2e).2.symm
    · exfalso; rcases opairM_inj h1e with ⟨rfl, _⟩; exact hfresh (mem_domM.mpr ⟨y₂, h2p⟩)
    · exfalso; rcases opairM_inj h2e with ⟨rfl, _⟩; exact hfresh (mem_domM.mpr ⟨y₁, h1p⟩)
    · exact hpfn x y₁ y₂ h1p h2p

/-- Helper: `natToM` commutes with `embedG` for `0, 1`. -/
private lemma embedG_natToM_zero (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G) :
    embedG ℙ hG (natToM M 0) = emptyM (ForcingExt ℙ hG) := embedG_emptyM ℙ hG

private lemma embedG_natToM_one (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G) :
    embedG ℙ hG (natToM M 1) = succOrdM (emptyM (ForcingExt ℙ hG)) := by
  change embedG ℙ hG (succOrdM (emptyM M)) = succOrdM (emptyM (ForcingExt ℙ hG))
  rw [embedG_succOrdM, embedG_emptyM]

/-- **Cohen's Theorem (`M[G] ⊨ ¬CH`)**: for any generic filter `G` over `cohenPoset M`,
`ForcingExt (cohenPoset M) hG` satisfies `∼ chSentence`. -/
theorem cohen_models_not_CH [Countable M] {G : Set M} (hG : IsGenericFilter (cohenPoset M) G) :
    ForcingExt (cohenPoset M) hG ⊨ (∼ chSentence) := by
  let ℙ := cohenPoset M
  let _ : ForcingExt ℙ hG ⊨ ZFC := forcingExt_models_ZFC ℙ hG
  set ω := omegaM M
  set ω₁ := succCardM ω
  set ω₂ := succCardM ω₁
  have hω_card : IsCardinalM ω := omegaM_isCardinal (M := M)
  have hω_inf : IsInfCardinalM ω := ⟨hω_card, subM_refl ω⟩
  have hω₁_spec := succCardM_spec hω_card
  have hω₁_card : IsCardinalM ω₁ := hω₁_spec.1
  have hω₁_inf : IsInfCardinalM ω₁ := ⟨hω₁_card, hω₁_card.1.1 ω hω₁_spec.2.2.1⟩
  have hω₂_spec := succCardM_spec hω₁_card
  have hω₂_card : IsCardinalM ω₂ := hω₂_spec.1
  have hcc : IsKappaCCM ℙ ω₁ := cohenPoset_ccc
  have hω₁_reg : IsRegularCardM ω₁ := succCardM_isRegular hω_inf
  -- 1. Both `embedG ω₁` and `embedG ω₂` remain cardinals in `M[G]`!
  have hω₁G_card : IsCardinalM (embedG ℙ hG ω₁) :=
    kappaCC_preserves_cardinals_ge ℙ hG hcc hω₁_reg hω₁_card (subM_refl ω₁)
  have hω₂G_card : IsCardinalM (embedG ℙ hG ω₂) :=
    kappaCC_preserves_cardinals_ge ℙ hG hcc hω₁_reg hω₂_card (hω₂_card.1.1 ω₁ hω₂_spec.2.2.1)
  set ωG := omegaM (ForcingExt ℙ hG)
  set ω₁G := succCardM ωG
  have hω_eq : embedG ℙ hG ω = ωG := embedG_omegaM ℙ hG
  -- Since `ωG < embedG ω₁ < embedG ω₂` are cardinals in `M[G]`, we have `ω₁G ∈ₘ embedG ω₂`!
  have hω₁G_le : ω₁G ⊆ₘ embedG ℙ hG ω₁ := by
    have hω_lt : ωG ∈ₘ embedG ℙ hG ω₁ := hω_eq ▸ (embedG_mem_iff ℙ hG).mpr hω₁_spec.2.2.1
    rcases ord_trichotomy (succCardM_spec (omegaM_isCardinal (M := ForcingExt ℙ hG))).1.1
      hω₁G_card.1 with h | h | h
    · exact hω₁G_card.1.1 _ h
    · change succCardM (omegaM (ForcingExt ℙ hG)) ⊆ₘ embedG ℙ hG ω₁
      rw [h]; exact subM_refl _
    · exfalso
      have hsub := (succCardM_spec (omegaM_isCardinal (M := ForcingExt ℙ hG))).2.2.2 _ h hω₁G_card
      exact mem_irreflM _ (hsub _ hω_lt)
  have hω₁G_lt_ω₂G : ω₁G ∈ₘ embedG ℙ hG ω₂ := by
    have h12 : embedG ℙ hG ω₁ ∈ₘ embedG ℙ hG ω₂ := (embedG_mem_iff ℙ hG).mpr hω₂_spec.2.2.1
    rcases (ord_sub_iff (succCardM_spec (omegaM_isCardinal (M := ForcingExt ℙ hG))).1.1
      hω₁G_card.1).mp hω₁G_le with hlt | hEq
    · exact ord_mem_trans hω₂G_card.1 hlt h12
    · change succCardM (omegaM (ForcingExt ℙ hG)) ∈ₘ embedG ℙ hG ω₂
      exact hEq ▸ h12
  -- 2. Define the injection `F : embedG ω₂ → powersetM ωG` directly in `M[G]` from `G_ext`!
  let G_ext : ForcingExt ℙ hG := mkExt ℙ hG ⟨Gdot ℙ, isPName_Gdot ℙ⟩
  let oneG : ForcingExt ℙ hG := succOrdM (emptyM (ForcingExt ℙ hG))
  have hpred_def : Def2 (ForcingExt ℙ hG) (fun α k =>
      k ∈ₘ ωG ∧ ∃ p : ForcingExt ℙ hG, p ∈ₘ G_ext ∧ opairM (opairM α k) oneG ∈ₘ p) := by
    have hpair_mem : Def3 (ForcingExt ℙ hG) (fun α k p => p ∈ₘ G_ext ∧ opairM (opairM α k) oneG ∈ₘ
      p) := by
      -- `∃ t, opairM α k = t ∧ opairM t oneG ∈ₘ p`
      have h1 : Definable (ForcingExt ℙ hG) (k := 4) (fun xs => opairM (xs 0) (xs 1) = xs 3) :=
        Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_opairM
      have h2 : Definable (ForcingExt ℙ hG) (k := 4) (fun xs => opairM (xs 3) oneG ∈ₘ xs 2) :=
        Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4))
          (Def2.of_def3_third oneG def3_mem_opairM)
      have h3 : Def3 (ForcingExt ℙ hG) (fun α k p => opairM (opairM α k) oneG ∈ₘ p) :=
        (Definable.ex (h1.and h2)).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨t, ht, hm⟩; exact ht ▸ hm
          · intro hm; exact ⟨opairM (xs 0) (xs 1), rfl, hm⟩
      exact (Def3.of_def1_2 (Def1.mem_const G_ext)).and h3
    exact (Def2.of_def1_right (Def1.mem_const ωG)).and (Def2.ex_of_def3 hpair_mem)
  let realOf : ForcingExt ℙ hG → ForcingExt ℙ hG := fun α => sepM ωG (Def1.of_def2_left α hpred_def)
  have hrealOf_def : DefFn1 (ForcingExt ℙ hG) realOf := by
    have h3 : Def3 (ForcingExt ℙ hG) (fun α y k => k ∈ₘ y ↔
        k ∈ₘ ωG ∧ (k ∈ₘ ωG ∧ ∃ p : ForcingExt ℙ hG, p ∈ₘ G_ext ∧ opairM (opairM α k) oneG ∈ₘ p)) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((Def3.of_def1_2 (Def1.mem_const ωG)).and (Def3.of_def2_02 hpred_def))
    have h2 : Def2 (ForcingExt ℙ hG) (fun α y => ∀ k, k ∈ₘ y ↔
        k ∈ₘ ωG ∧ (k ∈ₘ ωG ∧ ∃ p : ForcingExt ℙ hG, p ∈ₘ G_ext ∧ opairM (opairM α k) oneG ∈ₘ p)) :=
      Def2.all_of_def3 h3
    exact h2.iff_of_equiv fun α y => by
      constructor
      · intro hy; apply extM; intro k
        rw [mem_sepM (Def1.of_def2_left α hpred_def)]
        exact (hy k).symm
      · intro hy k; subst hy
        exact mem_sepM (Def1.of_def2_left α hpred_def)
  have hrealOf_maps : ∀ α : ForcingExt ℙ hG, α ∈ₘ embedG ℙ hG ω₂ → realOf α ∈ₘ powersetM ωG :=
    fun α _ =>
    mem_powersetM.mpr fun k hk => ((mem_sepM (Def1.of_def2_left α hpred_def)).mp hk).1
  let F := mkFuncM (embedG ℙ hG ω₂) hrealOf_def
  have hF_fn : IsFuncM F (embedG ℙ hG ω₂) (powersetM ωG) := isFuncM_mkFuncM hrealOf_def hrealOf_maps
  -- 3. Prove `F` is injective by density of `D_{α,β}` in `cohenPoset M`!
  have hF_inj : IsInjM F (embedG ℙ hG ω₂) (powersetM ωG) := by
    refine ⟨hF_fn, fun α' hα' β' hβ' hFeq => ?_⟩
    rw [appM_mkFuncM hrealOf_def hrealOf_maps hα',
      appM_mkFuncM hrealOf_def hrealOf_maps hβ'] at hFeq
    rcases (mem_embedG_iff ℙ hG α' ω₂).mp hα' with ⟨α, hα, rfl⟩
    rcases (mem_embedG_iff ℙ hG β' ω₂).mp hβ' with ⟨β, hβ, rfl⟩
    by_contra hne'
    have hαβ : α ≠ β := fun h => hne' (h ▸ rfl)
    -- Define the dense set `D := {p ∈ cohenP M | ∃ k ∈ ω, ((α, k), 1) ∈ p ∧ ((β, k), 0) ∈ p}`!
    have hD_def : Def1 M (fun p => ∃ k : M, k ∈ₘ ω ∧
        opairM (opairM α k) (natToM M 1) ∈ₘ p ∧ opairM (opairM β k) (natToM M 0) ∈ₘ p) := by
      have hm1 : Def2 M (fun p k => opairM (opairM α k) (natToM M 1) ∈ₘ p) := by
        have h3 : Def3 M (fun p k t => opairM α k = t ∧ opairM t (natToM M 1) ∈ₘ p) :=
          (Def3.of_def2_12 (DefFn2.fix_left defFn2_opairM α)).and
            (Def3.of_def2_02 (Def2.of_def3_third (natToM M 1) def3_mem_opairM))
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun p k =>
          ⟨fun ⟨t, ht, hm⟩ => ht ▸ hm, fun hm => ⟨opairM α k, rfl, hm⟩⟩
      have hm2 : Def2 M (fun p k => opairM (opairM β k) (natToM M 0) ∈ₘ p) := by
        have h3 : Def3 M (fun p k t => opairM β k = t ∧ opairM t (natToM M 0) ∈ₘ p) :=
          (Def3.of_def2_12 (DefFn2.fix_left defFn2_opairM β)).and
            (Def3.of_def2_02 (Def2.of_def3_third (natToM M 0) def3_mem_opairM))
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun p k =>
          ⟨fun ⟨t, ht, hm⟩ => ht ▸ hm, fun hm => ⟨opairM β k, rfl, hm⟩⟩
      exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const ω)).and (hm1.and hm2))
    let D := sepM (cohenP M) hD_def
    have hD_dense : IsDenseM ℙ D := by
      refine ⟨fun p hp => ((mem_sepM hD_def).mp hp).1, fun p hp => ?_⟩
      -- Extract finite set of `k ∈ ω` occurring in `domM p` (as second component of `domM p`)!
      let S := imageM (domM p) defFn1_sndM
      have hdom_fin : IsFiniteM (domM p) := by
        have hp_fin := (mem_cohenP.mp hp).2.1
        have hdom_eq : domM p = imageM p defFn1_fstM := extM fun a => by
          rw [mem_domM, mem_imageM defFn1_fstM]
          constructor
          · rintro ⟨b, hab⟩; exact ⟨opairM a b, hab, fstM_opairM a b⟩
          · rintro ⟨z, hzp, rfl⟩
            rcases mem_prodM.mp ((mem_cohenP.mp hp).1 z hzp) with ⟨x, _, y, _, rfl⟩
            rw [fstM_opairM]; exact ⟨y, hzp⟩
        rw [hdom_eq]
        have hle : CardLeM (imageM p defFn1_fstM) p := cardLeM_imageM p defFn1_fstM
        have hlt : cardM p ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp hp_fin
        have hsub : cardM (imageM p defFn1_fstM) ⊆ₘ cardM p := cardM_le_iff.mpr hle
        exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
          rcases (ord_sub_iff (cardM_isCardinal _).1 (cardM_isCardinal p).1).mp hsub with h1 | h2
          · exact omegaM_isOrdinal.1 _ hlt _ h1
          · exact h2 ▸ hlt)
      have hS_fin : IsFiniteM S := by
        have hle : CardLeM S (domM p) := cardLeM_imageM (domM p) defFn1_sndM
        have hlt : cardM (domM p) ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp hdom_fin
        have hsub : cardM S ⊆ₘ cardM (domM p) := cardM_le_iff.mpr hle
        exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
          rcases (ord_sub_iff (cardM_isCardinal S).1 (cardM_isCardinal (domM p)).1).mp hsub with
            h1 | h2
          · exact omegaM_isOrdinal.1 _ hlt _ h1
          · exact h2 ▸ hlt)
      have hS_sub : S ⊆ₘ ω := fun k hk => by
        rcases (mem_imageM defFn1_sndM).mp hk with ⟨a, ha, rfl⟩
        rcases mem_domM.mp ha with ⟨b, hab⟩
        rcases opairM_mem_prodM.mp ((mem_cohenP.mp hp).1 _ hab) with ⟨haIdx, _⟩
        rcases mem_prodM.mp haIdx with ⟨γ, _, m, hmω, rfl⟩
        rwa [sndM_opairM]
      obtain ⟨k, hkω, hkfresh⟩ := exists_fresh_in_omegaM hS_sub hS_fin
      have hαk_fresh : ¬ (opairM α k ∈ₘ domM p) := fun h =>
        hkfresh ((mem_imageM defFn1_sndM).mpr ⟨opairM α k, h, sndM_opairM α k⟩)
      have hβk_fresh : ¬ (opairM β k ∈ₘ domM p) := fun h =>
        hkfresh ((mem_imageM defFn1_sndM).mpr ⟨opairM β k, h, sndM_opairM β k⟩)
      have h1_in2 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
      have h0_in2 : natToM M 0 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr
        (Or.inl rfl)))
      let q₁ := insertM (opairM (opairM α k) (natToM M 1)) p
      have hq₁ : q₁ ∈ₘ cohenP M :=
        insert_mem_cohenP hp (opairM_mem_prodM.mpr ⟨hα, hkω⟩) h1_in2 hαk_fresh
      have hβk_fresh1 : ¬ (opairM β k ∈ₘ domM q₁) := fun h => by
        rcases mem_domM.mp h with ⟨b, hb⟩
        rcases mem_insertM.mp hb with hEq | hbp
        · exact hαβ (opairM_inj (opairM_inj hEq).1).1.symm
        · exact hβk_fresh (mem_domM.mpr ⟨b, hbp⟩)
      let q := insertM (opairM (opairM β k) (natToM M 0)) q₁
      have hq : q ∈ₘ cohenP M :=
        insert_mem_cohenP hq₁ (opairM_mem_prodM.mpr ⟨hβ, hkω⟩) h0_in2 hβk_fresh1
      refine ⟨q, (mem_sepM hD_def).mpr ⟨hq, k, hkω,
        mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))),
        mem_insertM.mpr (Or.inl rfl)⟩,
        ple_cohen_iff.mpr ⟨hq, hp, fun z hz => mem_insertM.mpr (Or.inr (mem_insertM.mpr
          (Or.inr hz)))⟩⟩
    obtain ⟨p, hpG, hpD⟩ := hG.generic D hD_dense
    rcases ((mem_sepM hD_def).mp hpD).2 with ⟨k, hkω, hα1, hβ0⟩
    -- Now `embedG k ∈ₘ realOf (embedG α)` yet `embedG k ∉ₘ realOf (embedG β)`!
    have hk_in_α : embedG ℙ hG k ∈ₘ realOf (embedG ℙ hG α) := by
      rw [mem_sepM (Def1.of_def2_left (embedG ℙ hG α) hpred_def)]
      have hkG : embedG ℙ hG k ∈ₘ ωG := hω_eq ▸ (embedG_mem_iff ℙ hG).mpr hkω
      refine ⟨hkG, hkG, embedG ℙ hG p, (mem_Gdot_iff ℙ hG (embedG ℙ hG p)).mpr ⟨p, hpG, rfl⟩, ?_⟩
      have hmem : embedG ℙ hG (opairM (opairM α k) (natToM M 1)) ∈ₘ embedG ℙ hG p :=
        (embedG_mem_iff ℙ hG).mpr hα1
      rwa [embedG_opairM, embedG_opairM, embedG_natToM_one] at hmem
    have hk_in_β : embedG ℙ hG k ∈ₘ realOf (embedG ℙ hG β) := hFeq ▸ hk_in_α
    rcases ((mem_sepM (Def1.of_def2_left (embedG ℙ hG β) hpred_def)).mp hk_in_β).2.2 with ⟨q',
      hq'G, hβ1'⟩
    rcases (mem_Gdot_iff ℙ hG q').mp hq'G with ⟨q, hqG, rfl⟩
    have hβ1 : opairM (opairM β k) (natToM M 1) ∈ₘ q := by
      refine (embedG_mem_iff ℙ hG).mp ?_
      rwa [embedG_opairM, embedG_opairM, embedG_natToM_one]
    -- Since `p, q ∈ G`, they are compatible in `cohenPoset M`, so `0 = 1`, contradiction!
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compat hpG hqG
    have h01 : emptyM M = succOrdM (emptyM M) :=
      (compat_cohen_iff (hG.sub_P p hpG) (hG.sub_P q hqG)).mp ⟨r, hG.sub_P r hrG, hrp, hrq⟩
        (opairM β k) (natToM M 0) (natToM M 1) hβ0 hβ1
    have hmem : emptyM M ∈ₘ succOrdM (emptyM M) := mem_succOrdM.mpr (Or.inl rfl)
    rw [← h01] at hmem
    exact notMem_emptyM (emptyM M) hmem
  -- 4. Conclude `ForcingExt ℙ hG ⊨ ∼ chSentence`!
  rw [Sentence.realize_not]
  intro hCH
  have hCH_eq : CardEqM (powersetM ωG) ω₁G := (models_CH_iff (N := ForcingExt ℙ hG)).mp hCH
  have hle : CardLeM (embedG ℙ hG ω₂) ω₁G :=
    cardLeM_trans ⟨F, hF_inj⟩ (cardLeM_of_cardEqM hCH_eq)
  exact not_cardLeM_of_ord_lt hω₂G_card hω₁G_lt_ω₂G hle

/-- Relative consistency of `ZFC + ¬CH`: `Con(ZFC) → Con(ZFC + ¬chSentence)`. -/
theorem not_CH_consistent : Consistent ZFC → Consistent (insert (∼ chSentence) ZFC) := by
  intro hcon
  obtain ⟨M, _, _, _, hM⟩ := exists_countable_model_of_consistent Set.Subset.rfl hcon
  let ℙ := cohenPoset M
  obtain ⟨G, _, hG⟩ := exists_generic_filter ℙ ℙ.one_mem
  have : Nonempty (ForcingExt ℙ hG) := ⟨embedG ℙ hG (emptyM M)⟩
  have : ForcingExt ℙ hG ⊨ ZFC := forcingExt_models_ZFC ℙ hG
  have : ForcingExt ℙ hG ⊨ insert (∼ chSentence) ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact cohen_models_not_CH hG
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert (∼ chSentence) ZFC) (ForcingExt ℙ hG)

end CohenModelsNotCH

end Cohen
end Erdos1127
