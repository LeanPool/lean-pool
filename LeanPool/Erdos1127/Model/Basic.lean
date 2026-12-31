/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Model.SetOps

/-!
# Ordinals, Transfinite Recursion, and Cardinals in `M ⊨ ZFC`

This module builds the full ordinal and cardinal infrastructure inside an arbitrary model
`(M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC]`:

1. Ordinals (`IsTransitiveM`, `IsOrdinalM`, `succOrdM`, `IsLimitOrdM`), trichotomy,
   well-ordering of definable ordinal classes (`ord_least`), Transfinite Induction (`ord_ind`),
   Transfinite Recursion (`transfinite_rec`), and `ω`-Recursion (`omega_rec`).
2. `ωₘ` (`omegaM`), `natToM : ℕ → M`, finite/infinite sets (`IsFiniteM`, `IsInfiniteM`),
   and `[X]^{<ω}` (`finSubM`).
3. Cardinals (`CardLeM`, `CardEqM`, `CardLtM`, `IsCardinalM`), collapse of subsets of ordinals,
   Hartogs' theorem (`hartogs_exists`), Well-Ordering (`well_order_exists`), `cardM`,
   cardinal successor (`succCardM`), `alephSeqM`, and `alephOmegaM` (`ℵ_ωₘ`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Model

open ZFCLanguage

section OrdPure

variable {M : Type*} [ZFCLanguage.Structure M]

/-- `IsTransitiveM x`: every element of `x` is a subset of `x`. -/
def IsTransitiveM (x : M) : Prop :=
  ∀ y : M, y ∈ₘ x → y ⊆ₘ x

/-- `IsOrdinalM x`: transitive and strictly linearly ordered by `∈ₘ`. -/
def IsOrdinalM (x : M) : Prop :=
  IsTransitiveM x ∧
  (∀ a : M, a ∈ₘ x → ¬ (a ∈ₘ a)) ∧
  (∀ a : M, a ∈ₘ x → ∀ b : M, b ∈ₘ x → ∀ c : M, c ∈ₘ x → a ∈ₘ b → b ∈ₘ c → a ∈ₘ c) ∧
  (∀ a : M, a ∈ₘ x → ∀ b : M, b ∈ₘ x → a ∈ₘ b ∨ a = b ∨ b ∈ₘ a)

lemma realize_isTransitiveF_iff {n : ℕ} (x : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isTransitiveF x).Realize v xs ↔ IsTransitiveM (xs x) := by
  simp [isTransitiveF, IsTransitiveM, SubM]

lemma realize_isOrdinalF_iff {n : ℕ} (x : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isOrdinalF x).Realize v xs ↔ IsOrdinalM (xs x) := by
  simp only [isOrdinalF, BoundedFormula.realize_inf, realize_isTransitiveF_iff, realize_ballF,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    realize_memF, realize_eqF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, IsOrdinalM,
    and_imp, or_assoc, and_assoc]

lemma def1_isOrdinalM : Def1 M (IsOrdinalM (M := M)) :=
  Def1.iff_of_equiv (fun x => by
    have := realize_isOrdinalF_iff (M := M) (n := 1) 0 Empty.elim ![x]
    simpa using this) (Def1.of_formula (isOrdinalF 0))

lemma isOrdinalM_mem {α β : M} (hα : IsOrdinalM α) (hβα : β ∈ₘ α) : IsOrdinalM β := by
  have hβsub : β ⊆ₘ α := hα.1 β hβα
  refine ⟨?_, fun a ha => hα.2.1 a (hβsub a ha),
    fun a ha b hb c hc => hα.2.2.1 a (hβsub a ha) b (hβsub b hb) c (hβsub c hc),
    fun a ha b hb => hα.2.2.2 a (hβsub a ha) b (hβsub b hb)⟩
  intro y hy z hz
  have hyα : y ∈ₘ α := hβsub y hy
  have hzα : z ∈ₘ α := hα.1 y hyα z hz
  exact hα.2.2.1 z hzα y hyα β hβα hz hy

lemma ord_mem_trans {α β γ : M} (hγ : IsOrdinalM γ) (hαβ : α ∈ₘ β) (hβγ : β ∈ₘ γ) :
    α ∈ₘ γ :=
  hγ.1 β hβγ α hαβ

end OrdPure

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-- Ordinal successor `α ∪ₘ {α}ₘ`. -/
noncomputable def succOrdM (α : M) : M := insertM α α

@[simp]
lemma mem_succOrdM {α z : M} : z ∈ₘ succOrdM α ↔ z = α ∨ z ∈ₘ α :=
  mem_insertM

lemma defFn1_succOrdM : DefFn1 M (succOrdM (M := M)) := by
  have h := Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) (defFn2_insertM (M := M))
  exact Definable.iff_of_equiv (fun xs => by simp [succOrdM]) h

lemma isOrdinalM_empty : IsOrdinalM (emptyM M) := by
  refine ⟨fun y hy => (notMem_emptyM y hy).elim, fun a ha => (notMem_emptyM a ha).elim,
    fun a ha => (notMem_emptyM a ha).elim, fun a ha => (notMem_emptyM a ha).elim⟩

lemma isOrdinalM_succ {α : M} (hα : IsOrdinalM α) : IsOrdinalM (succOrdM α) := by
  have htr : IsTransitiveM (succOrdM α) := by
    intro y hy z hz
    rcases mem_succOrdM.mp hy with rfl | hyα
    · exact mem_succOrdM.mpr (Or.inr hz)
    · exact mem_succOrdM.mpr (Or.inr (hα.1 y hyα z hz))
  refine ⟨htr, fun a _ => mem_irreflM a, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc
    rcases mem_succOrdM.mp hc with rfl | hcα
    · rcases mem_succOrdM.mp hb with rfl | hbα
      · exact (mem_irreflM b hbc).elim
      · exact hα.1 b hbα a hab
    · have hbα : b ∈ₘ α := hα.1 c hcα b hbc
      have haα : a ∈ₘ α := hα.1 b hbα a hab
      exact hα.2.2.1 a haα b hbα c hcα hab hbc
  · intro a ha b hb
    rcases mem_succOrdM.mp ha with rfl | haα <;> rcases mem_succOrdM.mp hb with rfl | hbα
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hbα)
    · exact Or.inl haα
    · exact hα.2.2.2 a haα b hbα

/-- Every nonempty definable subclass of ordinals has an `∈ₘ`-least element. -/
theorem ord_least {P : M → Prop} (hP : Def1 M P)
    (hex : ∃ α : M, IsOrdinalM α ∧ P α) :
    ∃ α : M, IsOrdinalM α ∧ P α ∧ ∀ β : M, β ∈ₘ α → ¬ P β := by
  obtain ⟨α₀, hα₀, hPα₀⟩ := hex
  by_cases hmin : ∀ β : M, β ∈ₘ α₀ → ¬ P β
  · exact ⟨α₀, hα₀, hPα₀, hmin⟩
  · push Not at hmin
    let S : M := sepM α₀ hP
    have hSne : ∃ β : M, β ∈ₘ S := by
      obtain ⟨β, hβα, hPβ⟩ := hmin
      exact ⟨β, (mem_sepM hP).mpr ⟨hβα, hPβ⟩⟩
    obtain ⟨β, hβS, hβmin⟩ := regM hSne
    obtain ⟨hβα, hPβ⟩ := (mem_sepM hP).mp hβS
    refine ⟨β, isOrdinalM_mem hα₀ hβα, hPβ, fun γ hγβ hPγ => ?_⟩
    exact hβmin γ hγβ ((mem_sepM hP).mpr ⟨hα₀.1 β hβα γ hγβ, hPγ⟩)

/-- Transfinite induction on ordinals inside `M` for any `Def1 M P` predicate. -/
theorem ord_ind {P : M → Prop} (hP : Def1 M P)
    (hstep : ∀ α : M, IsOrdinalM α → (∀ β : M, β ∈ₘ α → P β) → P α) :
    ∀ α : M, IsOrdinalM α → P α := by
  intro α hα
  by_contra hnot
  obtain ⟨γ, hγ, hnotγ, hmin⟩ := ord_least hP.not ⟨α, hα, hnot⟩
  apply hnotγ
  apply hstep γ hγ
  intro β hβγ
  by_contra hnotβ
  exact hmin β hβγ hnotβ

/-- Proper subset of an ordinal that is itself an ordinal must be an element of it. -/
lemma ord_mem_of_ssub {α β : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β)
    (hsub : α ⊆ₘ β) (hne : α ≠ β) : α ∈ₘ β := by
  have hdiff : ∃ x : M, x ∈ₘ (β \ₘ α) := by
    by_contra h
    push Not at h
    apply hne
    exact subM_antisymm hsub fun z hz => by
      by_contra hza
      exact h z (mem_sdiffM.mpr ⟨hz, hza⟩)
  obtain ⟨γ, hγdiff, hγmin⟩ := regM hdiff
  obtain ⟨hγβ, hγα⟩ := mem_sdiffM.mp hγdiff
  have hαγ : α = γ := by
    apply extM
    intro z
    constructor
    · intro hzα
      have hzβ : z ∈ₘ β := hsub z hzα
      rcases hβ.2.2.2 z hzβ γ hγβ with h | rfl | h
      · exact h
      · exact (hγα hzα).elim
      · exact (hγα (hα.1 z hzα γ h)).elim
    · intro hzγ
      by_contra hza
      exact hγmin z hzγ (mem_sdiffM.mpr ⟨hβ.1 γ hγβ z hzγ, hza⟩)
  rwa [hαγ]

/-- Trichotomy for ordinals inside `M`. -/
theorem ord_trichotomy {α β : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β) :
    α ∈ₘ β ∨ α = β ∨ β ∈ₘ α := by
  let γ : M := α ∩ₘ β
  have hγ_ord : IsOrdinalM γ := by
    refine ⟨fun y hy z hz => ?_, fun a ha => mem_irreflM a,
      fun a ha b hb c hc => hα.2.2.1 a (mem_interM.mp ha).1 b (mem_interM.mp hb).1 c
        (mem_interM.mp hc).1,
      fun a ha b hb => hα.2.2.2 a (mem_interM.mp ha).1 b (mem_interM.mp hb).1⟩
    obtain ⟨hyα, hyβ⟩ := mem_interM.mp hy
    exact mem_interM.mpr ⟨hα.1 y hyα z hz, hβ.1 y hyβ z hz⟩
  have hγα : γ ⊆ₘ α := fun z hz => (mem_interM.mp hz).1
  have hγβ : γ ⊆ₘ β := fun z hz => (mem_interM.mp hz).2
  by_cases h1 : γ = α
  · by_cases h2 : γ = β
    · exact Or.inr (Or.inl (h1.symm.trans h2))
    · exact Or.inl (h1 ▸ ord_mem_of_ssub hγ_ord hβ hγβ h2)
  · by_cases h2 : γ = β
    · exact Or.inr (Or.inr (h2 ▸ ord_mem_of_ssub hγ_ord hα hγα h1))
    · have hmem1 : γ ∈ₘ α := ord_mem_of_ssub hγ_ord hα hγα h1
      have hmem2 : γ ∈ₘ β := ord_mem_of_ssub hγ_ord hβ hγβ h2
      exact (mem_irreflM γ (mem_interM.mpr ⟨hmem1, hmem2⟩)).elim

lemma ord_sub_iff {α β : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β) :
    α ⊆ₘ β ↔ α ∈ₘ β ∨ α = β := by
  constructor
  · intro hsub
    by_cases h : α = β
    · exact Or.inr h
    · exact Or.inl (ord_mem_of_ssub hα hβ hsub h)
  · rintro (h | rfl)
    · exact hβ.1 α h
    · exact subM_refl α

/-- Union of a set of ordinals is an ordinal. -/
lemma isOrdinalM_sUnion {A : M} (hA : ∀ α : M, α ∈ₘ A → IsOrdinalM α) :
    IsOrdinalM (sUnionM A) := by
  have htr : IsTransitiveM (sUnionM A) := by
    intro y hy z hz
    rcases mem_sUnionM.mp hy with ⟨α, hαA, hyα⟩
    exact mem_sUnionM.mpr ⟨α, hαA, (hA α hαA).1 y hyα z hz⟩
  refine ⟨htr, fun a _ => mem_irreflM a, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc
    rcases mem_sUnionM.mp hc with ⟨α, hαA, hcα⟩
    exact (hA α hαA).2.2.1 a ((hA α hαA).1 b ((hA α hαA).1 c hcα b hbc) a hab)
      b ((hA α hαA).1 c hcα b hbc) c hcα hab hbc
  · intro a ha b hb
    rcases mem_sUnionM.mp ha with ⟨α, hαA, haα⟩
    rcases mem_sUnionM.mp hb with ⟨β, hβA, hbβ⟩
    exact ord_trichotomy (isOrdinalM_mem (hA α hαA) haα) (isOrdinalM_mem (hA β hβA) hbβ)

/-- Limit ordinal inside `M`. -/
def IsLimitOrdM (x : M) : Prop :=
  IsOrdinalM x ∧ (∃ a : M, a ∈ₘ x) ∧ ∀ a : M, a ∈ₘ x → ∃ b : M, b ∈ₘ x ∧ a ∈ₘ b

omit hM in
lemma realize_isLimitOrdF_iff {n : ℕ} (x : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isLimitOrdF x).Realize v xs ↔ IsLimitOrdM (xs x) := by
  simp only [isLimitOrdF, BoundedFormula.realize_inf, realize_isOrdinalF_iff,
    BoundedFormula.realize_ex, realize_ballF, realize_bexF, realize_memF,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc, IsLimitOrdM]
  tauto

omit hM in
lemma def1_isLimitOrdM : Def1 M (IsLimitOrdM (M := M)) :=
  Def1.iff_of_equiv (fun x => by
    have := realize_isLimitOrdF_iff (M := M) (n := 1) 0 Empty.elim ![x]
    simpa using this) (Def1.of_formula (isLimitOrdF 0))

lemma ord_succ_le_of_lt {α β : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β) (h : α ∈ₘ β) :
    succOrdM α ⊆ₘ β := by
  intro z hz
  rcases mem_succOrdM.mp hz with rfl | hzα
  · exact h
  · exact hβ.1 α h z hzα

lemma ord_cases {α : M} (hα : IsOrdinalM α) :
    α = emptyM M ∨ (∃ β : M, IsOrdinalM β ∧ α = succOrdM β) ∨ IsLimitOrdM α := by
  by_cases hemp : α = emptyM M
  · exact Or.inl hemp
  · by_cases hlim : ∀ a : M, a ∈ₘ α → ∃ b : M, b ∈ₘ α ∧ a ∈ₘ b
    · exact Or.inr (Or.inr ⟨hα, ne_emptyM_iff.mp hemp, hlim⟩)
    · push Not at hlim
      obtain ⟨β, hβα, hmax⟩ := hlim
      have hβ : IsOrdinalM β := isOrdinalM_mem hα hβα
      refine Or.inr (Or.inl ⟨β, hβ, extM fun z => ?_⟩)
      rw [mem_succOrdM]
      constructor
      · intro hzα
        rcases hα.2.2.2 z hzα β hβα with h | rfl | h
        · exact Or.inr h
        · exact Or.inl rfl
        · exact (hmax z hzα h).elim
      · rintro (rfl | hzβ)
        · exact hβα
        · exact hα.1 β hβα z hzβ

/-! ### 2. Transfinite Recursion Theorem Inside `M` -/

/-- `IsApproxM G α f`: `f` is a partial transfinite recursion approximation with domain `α`
and step `G` (`∀ β ∈ₘ α, f ⬝ₘ β = G (restrictM f β)`). -/
def IsApproxM (G : M → M) (α f : M) : Prop :=
  IsOrdinalM α ∧ IsFuncM f α (ranM f) ∧ ∀ β : M, β ∈ₘ α → (f ⬝ₘ β) = G (restrictM f β)

lemma isApproxM_def2 {G : M → M} (hG : DefFn1 M G) : Def2 M (IsApproxM G) := by
  have h1 : Def2 M (fun α _ => IsOrdinalM α) := Def2.of_def1_left def1_isOrdinalM
  have h2 : Def2 M (fun α f => IsFuncM f α (ranM f)) := by
    apply Def2.iff_of_equiv (R := fun α f => ∃ r, ranM f = r ∧ IsFuncM f α r)
    · intro α f; exact ⟨fun ⟨r, hr, hf⟩ => hr ▸ hf, fun h => ⟨ranM f, rfl, h⟩⟩
    · have ha : Def3 M (fun _ f r => ranM f = r) := Def3.of_def2_12 defFn1_ranM
      have hb : Def3 M (fun α f r => IsFuncM f α r) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) def3_isFuncM)
      exact Def2.ex_of_def3 (ha.and hb)
  have h3 : Def2 M (fun α f => ∀ β, β ∈ₘ α → (f ⬝ₘ β) = G (restrictM f β)) := by
    apply Def2.all_of_def3
    have hmem : Def3 M (fun α _ β => β ∈ₘ α) := Def3.of_def2_02 Def2.mem.swap
    have heq : Def3 M (fun _ f β => (f ⬝ₘ β) = G (restrictM f β)) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          (xs 1 ⬝ₘ xs 2) = xs 3 ∧ restrictM (xs 1) (xs 2) = xs 4 ∧ G (xs 4) = xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 5)) defFn2_appM)).and
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 5)) defFn2_restrictM)).and
         (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![4, 3] : Fin 2 → Fin 5)) hG)))
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∃ r, (xs 1 ⬝ₘ xs 2) = xs 3 ∧ restrictM (xs 1) (xs 2) = r ∧ G r = xs 3) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
      have h3' : Def3 M (fun _ f β =>
          ∃ v, ∃ r, (f ⬝ₘ β) = v ∧ restrictM f β = r ∧ G r = v) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
      exact Def3.iff_of_equiv (fun _ f β =>
        ⟨fun ⟨v, r, hv, hr, hG'⟩ => by rw [hv, ← hG', hr],
         fun h => ⟨f ⬝ₘ β, restrictM f β, rfl, rfl, h.symm⟩⟩) h3'
    exact hmem.imp heq
  exact h1.and (h2.and h3)

lemma isApproxM_agree {G : M → M} {α₁ α₂ f₁ f₂ : M}
    (h₁ : IsApproxM G α₁ f₁) (h₂ : IsApproxM G α₂ f₂) :
    ∀ β : M, β ∈ₘ α₁ → β ∈ₘ α₂ → (f₁ ⬝ₘ β) = (f₂ ⬝ₘ β) := by
  have heq_def : Def1 M (fun β => (f₁ ⬝ₘ β) = (f₂ ⬝ₘ β)) :=
    (Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM f₁).and (DefFn2.fix_left defFn2_appM
      f₂))).iff_of_equiv
      fun β => ⟨fun ⟨y, hy₁, hy₂⟩ => hy₁.trans hy₂.symm, fun h => ⟨f₁ ⬝ₘ β, rfl, h.symm⟩⟩
  have hP : Def1 M (fun β => β ∈ₘ α₁ → β ∈ₘ α₂ → (f₁ ⬝ₘ β) = (f₂ ⬝ₘ β)) :=
    (Def1.mem_const α₁).imp ((Def1.mem_const α₂).imp heq_def)
  intro β hβα₁ hβα₂
  exact ord_ind hP (fun γ hγ ih hγα₁ hγα₂ => by
    rw [h₁.2.2 γ hγα₁, h₂.2.2 γ hγα₂]
    congr 1
    apply func_extM (isFuncM_restrict h₁.2.1 (h₁.1.1 γ hγα₁))
      (isFuncM_restrict h₂.2.1 (h₂.1.1 γ hγα₂))
    intro δ hδγ
    rw [appM_restrict h₁.2.1 (h₁.1.1 γ hγα₁) hδγ, appM_restrict h₂.2.1 (h₂.1.1 γ hγα₂) hδγ]
    exact ih δ hδγ (h₁.1.1 γ hγα₁ δ hδγ) (h₂.1.1 γ hγα₂ δ hδγ)) β (isOrdinalM_mem h₁.1 hβα₁) hβα₁
      hβα₂

lemma isApproxM_unique {G : M → M} {α f₁ f₂ : M}
    (h₁ : IsApproxM G α f₁) (h₂ : IsApproxM G α f₂) : f₁ = f₂ :=
  func_extM h₁.2.1 h₂.2.1 fun β hβ => isApproxM_agree h₁ h₂ β hβ hβ

/-- **Transfinite Recursion Theorem** inside `M ⊨ ZFC`: for every definable step `G : M → M`
and every ordinal `α`, there exists a unique function `f` with domain `α` such that
`∀ β ∈ₘ α, f ⬝ₘ β = G (restrictM f β)`. -/
theorem transfinite_rec {G : M → M} (hG : DefFn1 M G) :
    ∀ α : M, IsOrdinalM α → ∃ f : M, IsApproxM G α f := by
  have hDefEx : Def1 M (fun α => ∃ f : M, IsApproxM G α f) :=
    Def1.ex_of_def2 (isApproxM_def2 hG)
  apply ord_ind hDefEx
  intro α hα ih
  rcases ord_cases hα with rfl | ⟨β, hβ, rfl⟩ | hlim
  · refine ⟨emptyM M, isOrdinalM_empty, ⟨emptyM_sub _, fun a ha => (notMem_emptyM a ha).elim⟩,
      fun b hb => (notMem_emptyM b hb).elim⟩
  · obtain ⟨f, hf⟩ := ih β (mem_succOrdM.mpr (Or.inl rfl))
    let f' : M := insertM (opairM β (G f)) f
    have hf'_fn : IsFuncM f' (succOrdM β) (ranM f') := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases mem_insertM.mp hp with rfl | hpf
        · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl),
            mem_ranM.mpr ⟨β, mem_insertM.mpr (Or.inl rfl)⟩⟩
        · rcases mem_prodM.mp (hf.2.1.1 p hpf) with ⟨a, haβ, b, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr haβ),
            mem_ranM.mpr ⟨a, mem_insertM.mpr (Or.inr hpf)⟩⟩
      · intro a ha
        rcases mem_succOrdM.mp ha with rfl | haβ
        · refine ⟨G f, mem_ranM.mpr ⟨a, mem_insertM.mpr (Or.inl rfl)⟩,
            mem_insertM.mpr (Or.inl rfl), fun b' hb' => ?_⟩
          rcases mem_insertM.mp hb' with heq | hbf
          · exact (opairM_inj heq).2
          · exact (mem_irreflM a (opairM_mem_prodM.mp (hf.2.1.1 _ hbf)).1).elim
        · obtain ⟨b, _, hab, huniq⟩ := hf.2.1.2 a haβ
          refine ⟨b, mem_ranM.mpr ⟨a, mem_insertM.mpr (Or.inr hab)⟩,
            mem_insertM.mpr (Or.inr hab), fun b' hb' => ?_⟩
          rcases mem_insertM.mp hb' with heq | hbf
          · exact (mem_irreflM β ((opairM_inj heq).1 ▸ haβ)).elim
          · exact huniq b' hbf
    have hrest_β : restrictM f' β = f := by
      apply extM
      intro p
      rw [mem_restrictM]
      constructor
      · rintro ⟨hpf', a, haβ, b, rfl⟩
        rcases mem_insertM.mp hpf' with heq | hpf
        · exact (mem_irreflM β ((opairM_inj heq).1 ▸ haβ)).elim
        · exact hpf
      · intro hpf
        rcases mem_prodM.mp (hf.2.1.1 p hpf) with ⟨a, haβ, b, _, rfl⟩
        exact ⟨mem_insertM.mpr (Or.inr hpf), a, haβ, b, rfl⟩
    refine ⟨f', isOrdinalM_succ hβ, hf'_fn, fun γ hγ => ?_⟩
    rcases mem_succOrdM.mp hγ with rfl | hγβ
    · rw [appM_eq_of_mem hf'_fn (mem_insertM.mpr (Or.inl rfl)), hrest_β]
    · have hrest_γ : restrictM f' γ = restrictM f γ := by
        apply extM
        intro p
        simp only [mem_restrictM]
        constructor
        · rintro ⟨hpf', a, haγ, b, rfl⟩
          rcases mem_insertM.mp hpf' with heq | hpf
          · exact (mem_irreflM β ((opairM_inj heq).1 ▸ hβ.1 γ hγβ a haγ)).elim
          · exact ⟨hpf, a, haγ, b, rfl⟩
        · rintro ⟨hpf, a, haγ, b, rfl⟩
          exact ⟨mem_insertM.mpr (Or.inr hpf), a, haγ, b, rfl⟩
      rw [hrest_γ, ← hf.2.2 γ hγβ]
      exact appM_eq_of_mem hf'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hf.2.1 hγβ)))
  · -- Limit ordinal `α`: take `F = ⋃ₘ {f_γ | γ ∈ₘ α}` via Replacement!
    let S : M := repM α (isApproxM_def2 hG) fun γ _ f₁ f₂ h₁ h₂ => isApproxM_unique h₁ h₂
    let F : M := sUnionM S
    have hF_mem : ∀ p : M, p ∈ₘ F ↔ ∃ γ : M, γ ∈ₘ α ∧ ∃ f : M, IsApproxM G γ f ∧ p ∈ₘ f := by
      intro p
      simp only [F, S, mem_sUnionM, mem_repM]
      constructor
      · rintro ⟨f, ⟨γ, hγα, hf⟩, hpf⟩; exact ⟨γ, hγα, f, hf, hpf⟩
      · rintro ⟨γ, hγα, f, hf, hpf⟩; exact ⟨f, ⟨γ, hγα, hf⟩, hpf⟩
    have hF_fn : IsFuncM F α (ranM F) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases (hF_mem p).mp hp with ⟨γ, hγα, f, hf, hpf⟩
        rcases mem_prodM.mp (hf.2.1.1 p hpf) with ⟨a, haγ, b, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hα.1 γ hγα a haγ, mem_ranM.mpr ⟨a, hp⟩⟩
      · intro a haα
        obtain ⟨γ, hγα, haγ⟩ := hlim.2.2 a haα
        obtain ⟨f, hf⟩ := ih γ hγα
        obtain ⟨b, _, hab, _⟩ := hf.2.1.2 a haγ
        have hpair : opairM a b ∈ₘ F := (hF_mem _).mpr ⟨γ, hγα, f, hf, hab⟩
        refine ⟨b, mem_ranM.mpr ⟨a, hpair⟩, hpair, fun b' hb' => ?_⟩
        rcases (hF_mem _).mp hb' with ⟨γ', _, f', hf', hab'⟩
        have haγ' : a ∈ₘ γ' := (opairM_mem_prodM.mp (hf'.2.1.1 _ hab')).1
        have h1 : (f ⬝ₘ a) = b := appM_eq_of_mem hf.2.1 hab
        have h2 : (f' ⬝ₘ a) = b' := appM_eq_of_mem hf'.2.1 hab'
        rw [← h1, ← h2]
        exact (isApproxM_agree hf hf' a haγ haγ').symm
    refine ⟨F, hα, hF_fn, fun β hβα => ?_⟩
    obtain ⟨γ, hγα, hβγ⟩ := hlim.2.2 β hβα
    obtain ⟨f, hf⟩ := ih γ hγα
    have hrest_eq : restrictM F β = restrictM f β := by
      apply extM
      intro p
      simp only [mem_restrictM]
      constructor
      · rintro ⟨hpF, a, haβ, b, rfl⟩
        have haγ : a ∈ₘ γ := hf.1.1 β hβγ a haβ
        rcases (hF_mem _).mp hpF with ⟨γ', _, f', hf', hab'⟩
        have haγ' : a ∈ₘ γ' := (opairM_mem_prodM.mp (hf'.2.1.1 _ hab')).1
        have hbeq : b = (f ⬝ₘ a) := by
          rw [← appM_eq_of_mem hf'.2.1 hab']
          exact isApproxM_agree hf' hf a haγ' haγ
        exact ⟨hbeq ▸ opairM_appM_mem hf.2.1 haγ, a, haβ, b, rfl⟩
      · rintro ⟨hpf, a, haβ, b, rfl⟩
        exact ⟨(hF_mem _).mpr ⟨γ, hγα, f, hf, hpf⟩, a, haβ, b, rfl⟩
    rw [hrest_eq, ← hf.2.2 β hβγ]
    exact appM_eq_of_mem hF_fn ((hF_mem _).mpr ⟨γ, hγα, f, hf, opairM_appM_mem hf.2.1 hβγ⟩)

/-! ### 3. `ωₘ`, Natural Numbers, Finite Sets, and `[X]^{<ω}` -/

/-- Existence of a limit ordinal from `axInf`. -/
lemma omegaM_exists (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] :
    ∃ w : M, IsLimitOrdM w ∧ ∀ u : M, u ∈ₘ w → ¬ IsLimitOrdM u := by
  have hInf : M ⊨ axInf := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axInf, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_ballF, realize_emptyF, realize_isSuccOrdF,
    realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hInf
  obtain ⟨I, ⟨e, he_empty, heI⟩, hI_succ⟩ := hInf
  have he_eq : e = emptyM M := eq_emptyM_iff.mpr he_empty
  subst he_eq
  -- Separate ordinals in `I` that are closed under predecessors/successors? Even simpler:
  -- let `W = {x ∈ₘ I | IsOrdinalM x ∧ ¬ IsLimitOrdM x ∧ ∀ y ∈ₘ x, ¬ IsLimitOrdM y}`!
  let W : M := sepM I (def1_isOrdinalM.and (def1_isLimitOrdM.not.and
    (Def1.all_of_def2 (Def2.mem.swap.imp (Def2.of_def1_right def1_isLimitOrdM.not)))))
  have hW_mem : ∀ x : M, x ∈ₘ W ↔ x ∈ₘ I ∧ IsOrdinalM x ∧ ¬ IsLimitOrdM x ∧
      ∀ y : M, y ∈ₘ x → ¬ IsLimitOrdM y := by
    intro x; simp [W]
  -- Show `W` is a limit ordinal (in fact `W = ωₘ`)!
  have hW_zero : emptyM M ∈ₘ W := by
    rw [hW_mem]
    refine ⟨heI, isOrdinalM_empty, fun h => by
      obtain ⟨a, ha⟩ := h.2.1; exact notMem_emptyM a ha, fun y hy => (notMem_emptyM y hy).elim⟩
  have hW_succ : ∀ x : M, x ∈ₘ W → succOrdM x ∈ₘ W := by
    intro x hxW
    obtain ⟨hxI, hx_ord, hx_nlim, hx_all⟩ := (hW_mem x).mp hxW
    obtain ⟨s, hs_spec, hsI⟩ := hI_succ x hxI
    have hs_eq : s = succOrdM x := extM fun z => by
      rw [hs_spec z, mem_succOrdM, or_comm]
    rw [← hs_eq]
    rw [hW_mem]
    refine ⟨hsI, hs_eq ▸ isOrdinalM_succ hx_ord, ?_, ?_⟩
    · intro hlim
      obtain ⟨b, hb, hxb⟩ := hlim.2.2 x (hs_eq ▸ mem_succOrdM.mpr (Or.inl rfl))
      rcases mem_succOrdM.mp (hs_eq ▸ hb) with rfl | hbx
      · exact mem_irreflM b hxb
      · exact mem_asymmM hbx hxb
    · intro y hy
      rcases mem_succOrdM.mp (hs_eq ▸ hy) with rfl | hyx
      · exact hx_nlim
      · exact hx_all y hyx
  -- Show `W` is transitive: if `x ∈ₘ W` and `y ∈ₘ x`, then `y ∈ₘ W` (by induction on `x`?
  -- Wait: `I` might not contain `y` unless we intersect all inductive subsets of `I`!)
  -- Intersect all inductive subsets of `I`!
  let Ind : M := sepM (powersetM I)
    ((Def1.const_mem (emptyM M)).and
      (Def1.all_of_def2 <| Def2.mem.swap.imp
        (Def2.iff_of_equiv (fun A x => Iff.rfl)
          (Def2.ex_of_def3 <|
            (Def3.of_def2_12 defFn1_succOrdM).and (Def3.of_def2_02 Def2.mem.swap))
          |>.iff_of_equiv fun A x =>
            ⟨fun ⟨s, hs, hsA⟩ => hs ▸ hsA, fun h => ⟨succOrdM x, rfl, h⟩⟩)))
  have hInd_mem : ∀ A : M, A ∈ₘ Ind ↔ A ⊆ₘ I ∧ emptyM M ∈ₘ A ∧
      ∀ x : M, x ∈ₘ A → succOrdM x ∈ₘ A := by
    intro A; simp [Ind]
  have hI_ind : I ∈ₘ Ind := by
    rw [hInd_mem]
    refine ⟨subM_refl I, heI, fun x hx => ?_⟩
    obtain ⟨s, hs, hsI⟩ := hI_succ x hx
    have hs_eq : s = succOrdM x := extM fun z => by rw [hs z, mem_succOrdM, or_comm]
    rwa [← hs_eq]
  let ω₀ : M := sepM I (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const Ind)).imp Def2.mem))
  have hω₀_mem : ∀ x : M, x ∈ₘ ω₀ ↔ ∀ A : M, A ∈ₘ Ind → x ∈ₘ A := by
    intro x
    simp only [ω₀, mem_sepM]
    exact ⟨fun h => h.2, fun h => ⟨h I hI_ind, h⟩⟩
  have hω₀_ind : ω₀ ∈ₘ Ind := by
    rw [hInd_mem]
    refine ⟨sepM_sub _, (hω₀_mem _).mpr fun A hA => ((hInd_mem A).mp hA).2.1,
      fun x hx => (hω₀_mem _).mpr fun A hA => ((hInd_mem A).mp hA).2.2 x ((hω₀_mem x).mp hx A hA)⟩
  let A_ord : M := sepM ω₀ (def1_isOrdinalM.and (def1_isLimitOrdM.not.and
    (Def1.of_def2_right ω₀ def2_subM)))
  have hA_ord_ind : A_ord ∈ₘ Ind := by
    rw [hInd_mem]
    refine ⟨subM_trans (sepM_sub _) (sepM_sub _), ?_, ?_⟩
    · rw [mem_sepM]
      exact ⟨((hInd_mem ω₀).mp hω₀_ind).2.1, isOrdinalM_empty,
        fun h => by obtain ⟨a, ha⟩ := h.2.1; exact notMem_emptyM a ha, emptyM_sub _⟩
    · intro x hx
      obtain ⟨hxω, hx_ord, _, hx_sub⟩ := (mem_sepM _).mp hx
      rw [mem_sepM]
      refine ⟨((hInd_mem ω₀).mp hω₀_ind).2.2 x hxω, isOrdinalM_succ hx_ord, ?_, ?_⟩
      · intro hlim
        obtain ⟨b, hb, hxb⟩ := hlim.2.2 x (mem_succOrdM.mpr (Or.inl rfl))
        rcases mem_succOrdM.mp hb with rfl | hbx
        · exact mem_irreflM b hxb
        · exact mem_asymmM hbx hxb
      · intro z hz
        rcases mem_succOrdM.mp hz with rfl | hzx
        · exact hxω
        · exact hx_sub z hzx
  have hω₀_sub_A : ω₀ ⊆ₘ A_ord := fun x hx => (hω₀_mem x).mp hx A_ord hA_ord_ind
  have hω₀_ord : IsOrdinalM ω₀ := by
    refine ⟨fun y hy => ((mem_sepM _).mp (hω₀_sub_A y hy)).2.2.2,
      fun a _ => mem_irreflM a,
      fun a ha b hb c hc hab hbc => ?_,
      fun a ha b hb => ord_trichotomy
        ((mem_sepM _).mp (hω₀_sub_A a ha)).2.1 ((mem_sepM _).mp (hω₀_sub_A b hb)).2.1⟩
    exact ((mem_sepM _).mp (hω₀_sub_A c hc)).2.1.1 b hbc a hab
  refine ⟨ω₀, ⟨hω₀_ord, ⟨emptyM M, ((hInd_mem ω₀).mp hω₀_ind).2.1⟩,
    fun a ha => ⟨succOrdM a, ((hInd_mem ω₀).mp hω₀_ind).2.2 a ha, mem_succOrdM.mpr (Or.inl rfl)⟩⟩,
    fun u hu => ((mem_sepM _).mp (hω₀_sub_A u hu)).2.2.1⟩

/-- The first infinite ordinal `ωₘ` inside `M`. -/
noncomputable def omegaM (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : M :=
  Classical.choose (omegaM_exists (M := M))

/-- The internal set of natural numbers. -/
scoped notation "ωₘ" => omegaM _

lemma omegaM_isLimitOrd : IsLimitOrdM (omegaM M) :=
  (Classical.choose_spec (omegaM_exists M)).1

lemma omegaM_isOrdinal : IsOrdinalM (omegaM M) :=
  (omegaM_isLimitOrd (M := M)).1

lemma omegaM_minimal {u : M} (hu : u ∈ₘ omegaM M) : ¬ IsLimitOrdM u :=
  (Classical.choose_spec (omegaM_exists M)).2 u hu

lemma realize_isOmegaF_iff {n : ℕ} (w : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isOmegaF w).Realize v xs ↔ xs w = omegaM M := by
  simp only [isOmegaF, BoundedFormula.realize_inf, realize_isLimitOrdF_iff, realize_ballF,
    BoundedFormula.realize_not, z0, Fin.snoc_last]
  constructor
  · rintro ⟨hlim, hmin⟩
    rcases ord_trichotomy hlim.1 omegaM_isOrdinal with hlt | heq | hgt
    · exact (omegaM_minimal hlt hlim).elim
    · exact heq
    · exact (hmin (omegaM M) hgt omegaM_isLimitOrd).elim
  · intro heq
    rw [heq]
    exact ⟨omegaM_isLimitOrd, fun u hu => omegaM_minimal hu⟩

lemma mem_omegaM_zero : emptyM M ∈ₘ omegaM M := by
  rcases ord_trichotomy (isOrdinalM_empty (M := M)) (omegaM_isOrdinal (M := M)) with h | h | h
  · exact h
  · obtain ⟨a, ha⟩ := (omegaM_isLimitOrd (M := M)).2.1
    rw [← h] at ha
    exact (notMem_emptyM a ha).elim
  · exact (notMem_emptyM _ h).elim

lemma mem_omegaM_succ {n : M} (hn : n ∈ₘ omegaM M) : succOrdM n ∈ₘ omegaM M := by
  obtain ⟨b, hb, hnb⟩ := omegaM_isLimitOrd.2.2 n hn
  have hsub : succOrdM n ⊆ₘ b := ord_succ_le_of_lt (isOrdinalM_mem omegaM_isOrdinal hn)
    (isOrdinalM_mem omegaM_isOrdinal hb) hnb
  rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hn))
    (isOrdinalM_mem omegaM_isOrdinal hb)).mp hsub with hlt | rfl
  · exact omegaM_isOrdinal.1 b hb _ hlt
  · exact hb

/-- Internal mathematical induction on `ωₘ` for any `Def1 M P` predicate. -/
theorem omegaM_ind {P : M → Prop} (hP : Def1 M P)
    (h0 : P (emptyM M)) (hsucc : ∀ n : M, n ∈ₘ omegaM M → P n → P (succOrdM n)) :
    ∀ n : M, n ∈ₘ omegaM M → P n := by
  have hQ : Def1 M (fun α => α ∈ₘ omegaM M → P α) := (Def1.mem_const (omegaM M)).imp hP
  intro n hn
  refine ord_ind hQ (fun α hα ih hαω => ?_) n (isOrdinalM_mem omegaM_isOrdinal hn) hn
  rcases ord_cases hα with rfl | ⟨β, _, rfl⟩ | hlim
  · exact h0
  · have hβω : β ∈ₘ omegaM M := omegaM_isOrdinal.1 _ hαω β (mem_succOrdM.mpr (Or.inl rfl))
    exact hsucc β hβω (ih β (mem_succOrdM.mpr (Or.inl rfl)) hβω)
  · exact (omegaM_minimal hαω hlim).elim

/-- Embed meta-level natural numbers into `ωₘ`. -/
noncomputable def natToM (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : ℕ → M
  | 0 => emptyM M
  | k + 1 => succOrdM (natToM M k)

lemma natToM_mem_omegaM (k : ℕ) : natToM M k ∈ₘ omegaM M := by
  induction k with
  | zero => exact mem_omegaM_zero
  | succ k ih => exact mem_omegaM_succ ih

lemma succOrdM_inj {α β : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β)
    (h : succOrdM α = succOrdM β) : α = β := by
  rcases ord_trichotomy hα hβ with hlt | heq | hgt
  · have h1 : β ∈ₘ succOrdM α := h ▸ mem_succOrdM.mpr (Or.inl rfl)
    rcases mem_succOrdM.mp h1 with rfl | h2
    · exact (mem_irreflM β hlt).elim
    · exact (mem_asymmM hlt h2).elim
  · exact heq
  · have h1 : α ∈ₘ succOrdM β := h.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
    rcases mem_succOrdM.mp h1 with rfl | h2
    · exact (mem_irreflM α hgt).elim
    · exact (mem_asymmM hgt h2).elim

lemma domM_eq_of_isFuncM {f X Y : M} (hf : IsFuncM f X Y) : domM f = X := by
  apply extM
  intro a
  rw [mem_domM]
  constructor
  · rintro ⟨b, hab⟩; exact (opairM_mem_prodM.mp (hf.1 _ hab)).1
  · intro ha; exact ⟨f ⬝ₘ a, opairM_appM_mem hf ha⟩

/-- `ω`-Recursion inside `M`: given `x₀ : M` and definable `H : M → M`, there exists a function
`F` with domain `ωₘ` such that `F ⬝ₘ ∅ₘ = x₀` and `∀ n ∈ₘ ωₘ, F ⬝ₘ (succOrdM n) = H (F ⬝ₘ n)`. -/
theorem omega_rec (x₀ : M) {H : M → M} (hH : DefFn1 M H) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧
      (F ⬝ₘ emptyM M) = x₀ ∧
      ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ succOrdM n) = H (F ⬝ₘ n) := by
  classical
  let G : M → M := fun f =>
    if h : ∃ n : M, IsOrdinalM n ∧ domM f = succOrdM n then
      H (f ⬝ₘ Classical.choose h)
    else x₀
  have hG_def : DefFn1 M G := by
    have hdom_succ : Def2 M (fun f n => IsOrdinalM n ∧ domM f = succOrdM n) := by
      have h1 : Def3 M (fun f _ d => domM f = d) := Def3.of_def2_02 defFn1_domM
      have h2 : Def3 M (fun _ n d => succOrdM n = d) := Def3.of_def2_12 defFn1_succOrdM
      have hdeq : Def2 M (fun f n => domM f = succOrdM n) :=
        (Def2.ex_of_def3 (h1.and h2)).iff_of_equiv fun f n =>
          ⟨fun ⟨d, h₁, h₂⟩ => h₁.trans h₂.symm, fun h => ⟨domM f, rfl, h.symm⟩⟩
      exact (Def2.of_def1_right def1_isOrdinalM).and hdeq
    have hex : Def1 M (fun f => ∃ n, IsOrdinalM n ∧ domM f = succOrdM n) :=
      Def1.ex_of_def2 hdom_succ
    have hpos : Def2 M (fun f y => ∃ n, (IsOrdinalM n ∧ domM f = succOrdM n) ∧ H (f ⬝ₘ n) = y) := by
      have hHapp : Def3 M (fun f y n => H (f ⬝ₘ n) = y) := by
        have h4 : Definable M (fun xs : Fin 4 → M => (xs 0 ⬝ₘ xs 2) = xs 3 ∧ H (xs 3) = xs 1) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 4)) defFn2_appM)).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 4)) hH))
        exact Definable.iff_of_equiv (fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, hv, hHv⟩ => by rw [← hv] at hHv; exact hHv,
                 fun h => ⟨xs 0 ⬝ₘ xs 2, rfl, h⟩⟩) (Definable.ex h4)
      exact Def2.ex_of_def3 ((Def3.of_def2_02 hdom_succ).and hHapp)
    apply Def2.iff_of_equiv
      (R := fun f y => (∃ n, (IsOrdinalM n ∧ domM f = succOrdM n) ∧ H (f ⬝ₘ n) = y) ∨
        ((¬ ∃ n, IsOrdinalM n ∧ domM f = succOrdM n) ∧ y = x₀))
    · intro f y
      dsimp only [G]
      split_ifs with h
      · constructor
        · rintro (⟨n, ⟨hn_ord, hdom⟩, hy⟩ | ⟨hnot, _⟩)
          · have hch := Classical.choose_spec h
            have hneq : n = Classical.choose h :=
              succOrdM_inj hn_ord hch.1 (hdom.symm.trans hch.2)
            rw [← hneq, hy]
          · exact (hnot h).elim
        · rintro rfl
          exact Or.inl ⟨Classical.choose h, Classical.choose_spec h, rfl⟩
      · constructor
        · rintro (⟨n, hn, _⟩ | ⟨_, rfl⟩)
          · exact (h ⟨n, hn⟩).elim
          · rfl
        · rintro rfl
          exact Or.inr ⟨h, rfl⟩
    · exact hpos.or ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const x₀)))
  obtain ⟨F, hF⟩ := transfinite_rec hG_def (omegaM M) omegaM_isOrdinal
  refine ⟨F, hF.2.1, ?_, ?_⟩
  · rw [hF.2.2 (emptyM M) mem_omegaM_zero]
    have hdom0 : domM (restrictM F (emptyM M)) = emptyM M :=
      domM_eq_of_isFuncM (isFuncM_restrict hF.2.1 (emptyM_sub _))
    dsimp only [G]
    split_ifs with h
    · rcases h with ⟨n, _, hdom⟩
      rw [hdom0] at hdom
      exact (notMem_emptyM n (hdom.symm ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
    · rfl
  · intro n hn
    have hns : succOrdM n ∈ₘ omegaM M := mem_omegaM_succ hn
    rw [hF.2.2 (succOrdM n) hns]
    have hdoms : domM (restrictM F (succOrdM n)) = succOrdM n :=
      domM_eq_of_isFuncM (isFuncM_restrict hF.2.1 (omegaM_isOrdinal.1 _ hns))
    have hex : ∃ m : M, IsOrdinalM m ∧ domM (restrictM F (succOrdM n)) = succOrdM m :=
      ⟨n, isOrdinalM_mem omegaM_isOrdinal hn, hdoms⟩
    dsimp only [G]
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have hmeq : Classical.choose hex = n :=
      succOrdM_inj hch.1 (isOrdinalM_mem omegaM_isOrdinal hn) (hch.2.symm.trans hdoms)
    rw [hmeq, appM_restrict hF.2.1 (omegaM_isOrdinal.1 _ hns) (mem_succOrdM.mpr (Or.inl rfl))]

/-! ### 4. Cardinality, Finite Sets, Hartogs, Well-Ordering, `ℵ_ωₘ`, and Measurable Cardinals -/

/-- `|X| ≤ |Y|` inside `M`: there exists an injection `f : X → Y`. -/
def CardLeM (X Y : M) : Prop :=
  ∃ f : M, IsInjM f X Y

/-- `|X| = |Y|` inside `M`: there exists a bijection `f : X → Y`. -/
def CardEqM (X Y : M) : Prop :=
  ∃ f : M, IsBijM f X Y

/-- `|X| < |Y|` inside `M`. -/
def CardLtM (X Y : M) : Prop :=
  CardLeM X Y ∧ ¬ CardEqM X Y

lemma realize_cardLeF_iff {n : ℕ} (X Y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (cardLeF X Y).Realize v xs ↔ CardLeM (xs X) (xs Y) := by
  simp [cardLeF, realize_isInjF_iff, CardLeM, z0]

lemma realize_cardEqF_iff {n : ℕ} (X Y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (cardEqF X Y).Realize v xs ↔ CardEqM (xs X) (xs Y) := by
  simp [cardEqF, realize_isBijF_iff, CardEqM, z0]

lemma realize_cardLtF_iff {n : ℕ} (X Y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (cardLtF X Y).Realize v xs ↔ CardLtM (xs X) (xs Y) := by
  simp [cardLtF, realize_cardLeF_iff, realize_cardEqF_iff, CardLtM]

lemma def2_cardLeM : Def2 M (CardLeM (M := M)) :=
  Def2.iff_of_equiv (fun x y => by
    have := realize_cardLeF_iff (M := M) (n := 2) 0 1 Empty.elim ![x, y]
    simpa using this) (Def2.of_formula (cardLeF 0 1))

lemma def2_cardEqM : Def2 M (CardEqM (M := M)) :=
  Def2.iff_of_equiv (fun x y => by
    have := realize_cardEqF_iff (M := M) (n := 2) 0 1 Empty.elim ![x, y]
    simpa using this) (Def2.of_formula (cardEqF 0 1))

lemma def2_cardLtM : Def2 M (CardLtM (M := M)) :=
  def2_cardLeM.and def2_cardEqM.not

lemma cardEqM_refl (X : M) : CardEqM X X := ⟨idFuncM X, isBijM_idFuncM X⟩

lemma cardEqM_symm {X Y : M} (h : CardEqM X Y) : CardEqM Y X := by
  rcases h with ⟨f, hf⟩
  exact ⟨invFuncM f Y, isBijM_invFuncM hf⟩

lemma cardEqM_trans {X Y Z : M} (h₁ : CardEqM X Y) (h₂ : CardEqM Y Z) : CardEqM X Z := by
  rcases h₁ with ⟨f, hf⟩; rcases h₂ with ⟨g, hg⟩
  exact ⟨compM g f X, isBijM_compM hf hg⟩

lemma cardLeM_of_subM {X Y : M} (h : X ⊆ₘ Y) : CardLeM X Y := by
  refine ⟨idFuncM X, isFuncM_mkFuncM Def2.eq fun a ha => h a ha, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
  simp only [idFuncM] at heq
  rwa [appM_mkFuncM Def2.eq (fun a ha => h a ha) ha₁,
       appM_mkFuncM Def2.eq (fun a ha => h a ha) ha₂] at heq

lemma cardLeM_trans {X Y Z : M} (h₁ : CardLeM X Y) (h₂ : CardLeM Y Z) : CardLeM X Z := by
  rcases h₁ with ⟨f, hf⟩; rcases h₂ with ⟨g, hg⟩
  exact ⟨compM g f X, isInjM_compM hf hg⟩

lemma cardLeM_of_cardEqM {X Y : M} (h : CardEqM X Y) : CardLeM X Y := by
  rcases h with ⟨f, hf⟩; exact ⟨f, hf.1⟩

/-- Finite and infinite sets inside `M`. -/
def IsFiniteM (A : M) : Prop :=
  ∃ k : M, k ∈ₘ omegaM M ∧ CardEqM A k

/-- The internal statement that a set is infinite. -/
def IsInfiniteM (Y : M) : Prop :=
  ¬ IsFiniteM Y

lemma realize_isFiniteF_iff {n : ℕ} (A : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isFiniteF A).Realize v xs ↔ IsFiniteM (xs A) := by
  simp [isFiniteF, realize_isOmegaF_iff, realize_cardEqF_iff, IsFiniteM, z0]

lemma realize_isInfiniteF_iff {n : ℕ} (Y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isInfiniteF Y).Realize v xs ↔ IsInfiniteM (xs Y) := by
  simp [isInfiniteF, realize_isFiniteF_iff, IsInfiniteM]

lemma def1_isFiniteM : Def1 M (IsFiniteM (M := M)) :=
  Def1.iff_of_equiv (fun x => by
    have := realize_isFiniteF_iff (M := M) (n := 1) 0 Empty.elim ![x]
    simpa using this) (Def1.of_formula (isFiniteF 0))

/-- The set `[X]^{<ω}` of all finite subsets of `X` inside `M`. -/
noncomputable def finSubM (X : M) : M :=
  sepM (powersetM X) def1_isFiniteM

@[simp]
lemma mem_finSubM {X A : M} : A ∈ₘ finSubM X ↔ A ⊆ₘ X ∧ IsFiniteM A := by
  simp [finSubM]

lemma realize_isFinSubF_iff {n : ℕ} (P X : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isFinSubF P X).Realize v xs ↔ xs P = finSubM (xs X) := by
  simp only [isFinSubF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memF, realize_subF, realize_isFiniteF_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h; exact extM fun A => (h A).trans mem_finSubM.symm
  · intro heq A; rw [heq, mem_finSubM]; rfl

/-- Cardinals (initial ordinals) inside `M`. -/
def IsCardinalM (κ : M) : Prop :=
  IsOrdinalM κ ∧ ∀ α : M, α ∈ₘ κ → ¬ CardEqM α κ

/-- The internal statement that an ordinal is an infinite cardinal. -/
def IsInfCardinalM (κ : M) : Prop :=
  IsCardinalM κ ∧ omegaM M ⊆ₘ κ

/-- The internal successor-cardinal relation. -/
def IsSuccCardM (s κ : M) : Prop :=
  IsCardinalM s ∧ IsCardinalM κ ∧ κ ∈ₘ s ∧ ∀ c : M, c ∈ₘ s → IsCardinalM c → c ⊆ₘ κ

lemma realize_isCardinalF_iff {n : ℕ} (k : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isCardinalF k).Realize v xs ↔ IsCardinalM (xs k) := by
  simp [isCardinalF, realize_isOrdinalF_iff, realize_cardEqF_iff, IsCardinalM, z0]

lemma realize_isInfCardinalF_iff {n : ℕ} (k : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isInfCardinalF k).Realize v xs ↔ IsInfCardinalM (xs k) := by
  simp [isInfCardinalF, realize_isCardinalF_iff, realize_isOmegaF_iff, IsInfCardinalM, SubM, z0]

lemma realize_isSuccCardF_iff {n : ℕ} (s k : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isSuccCardF s k).Realize v xs ↔ IsSuccCardM (xs s) (xs k) := by
  simp only [isSuccCardF, BoundedFormula.realize_inf, realize_isCardinalF_iff, realize_memF,
    realize_ballF, BoundedFormula.realize_imp, realize_subF, z0, Fin.snoc_last, Fin.snoc_castSucc,
    IsSuccCardM, SubM, and_assoc]

lemma def1_isCardinalM : Def1 M (IsCardinalM (M := M)) :=
  Def1.iff_of_equiv (fun x => by
    have := realize_isCardinalF_iff (M := M) (n := 1) 0 Empty.elim ![x]
    simpa using this) (Def1.of_formula (isCardinalF 0))

lemma def2_isSuccCardM : Def2 M (IsSuccCardM (M := M)) :=
  Def2.iff_of_equiv (fun s k => by
    have := realize_isSuccCardF_iff (M := M) (n := 2) 0 1 Empty.elim ![s, k]
    simpa using this) (Def2.of_formula (isSuccCardF 0 1))

/-- Order-isomorphism between two ordinals implies equality (proved by `ord_ind`). -/
lemma ord_eq_of_orderIso {α β f : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β)
    (hf : IsBijM f α β)
    (hord : ∀ x : M, x ∈ₘ α → ∀ y : M, y ∈ₘ α → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y))) :
    α = β := by
  have hP : Def1 M (fun x => x ∈ₘ α → (f ⬝ₘ x) = x) :=
    (Def1.mem_const α).imp (((DefFn2.fix_left defFn2_appM f).and Def2.eq
      |> Def1.ex_of_def2).iff_of_equiv fun x =>
        ⟨fun ⟨y, h₁, h₂⟩ => h₁.trans h₂.symm, fun h => ⟨x, h, rfl⟩⟩)
  have hfix : ∀ x : M, x ∈ₘ α → (f ⬝ₘ x) = x := by
    intro x hx
    refine ord_ind hP (fun γ hγ ih hγα => ?_) x (isOrdinalM_mem hα hx) hx
    apply extM
    intro z
    constructor
    · intro hz
      have hzβ : z ∈ₘ β := hβ.1 _ (appM_mem hf.1.1 hγα) z hz
      obtain ⟨w, hwα, rfl⟩ := hf.2 z hzβ
      have hwγ : w ∈ₘ γ := (hord w hwα γ hγα).mpr hz
      rwa [ih w hwγ (hα.1 γ hγα w hwγ)]
    · intro hzγ
      have hzα : z ∈ₘ α := hα.1 γ hγα z hzγ
      rw [← ih z hzγ hzα]
      exact (hord z hzα γ hγα).mp hzγ
  apply extM
  intro y
  constructor
  · intro hyα
    rw [← hfix y hyα]
    exact appM_mem hf.1.1 hyα
  · intro hyβ
    obtain ⟨x, hxα, rfl⟩ := hf.2 y hyβ
    rwa [hfix x hxα]

private lemma exists_least_outside_range {β S : M} (hβ : IsOrdinalM β) (hS : S ⊆ₘ β)
    (f : M) (hne : ∃ x : M, x ∈ₘ (S \ₘ ranM f)) :
    ∃ x : M, x ∈ₘ (S \ₘ ranM f) ∧ ∀ z : M, z ∈ₘ (S \ₘ ranM f) → z = x ∨ x ∈ₘ z := by
  obtain ⟨x, hx, hxmin⟩ := regM hne
  refine ⟨x, hx, fun z hz => ?_⟩
  have hxβ : x ∈ₘ β := hS x (mem_sdiffM.mp hx).1
  have hzβ : z ∈ₘ β := hS z (mem_sdiffM.mp hz).1
  rcases hβ.2.2.2 x hxβ z hzβ with h | rfl | h
  · exact Or.inr h
  · exact Or.inl rfl
  · exact (hxmin z h hz).elim

/-- Every subset `S ⊆ₘ β` of an ordinal `β` is order-isomorphic to a unique ordinal `γ ⊆ₘ β`. -/
theorem ord_subset_collapse {β S : M} (hβ : IsOrdinalM β) (hS : S ⊆ₘ β) :
    ∃ γ f : M, IsOrdinalM γ ∧ γ ⊆ₘ β ∧ IsBijM f γ S ∧
      ∀ x : M, x ∈ₘ γ → ∀ y : M, y ∈ₘ γ → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y)) := by
  classical
  let G : M → M := fun f =>
    if h : ∃ x : M, x ∈ₘ (S \ₘ ranM f) ∧ ∀ z : M, z ∈ₘ (S \ₘ ranM f) → z = x ∨ x ∈ₘ z then
      Classical.choose h
    else β
  have hG_def : DefFn1 M G := by
    have hmin_rel : Def2 M (fun f x =>
        x ∈ₘ (S \ₘ ranM f) ∧ ∀ z : M, z ∈ₘ (S \ₘ ranM f) → z = x ∨ x ∈ₘ z) := by
      have hdiff : Def2 M (fun f x => x ∈ₘ S ∧ ¬ (x ∈ₘ ranM f)) :=
        (Def2.of_def1_right (Def1.mem_const S)).and
          ((Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_ranM).and (Def3.of_def2_12
            Def2.mem))).iff_of_equiv
            (fun f x => ⟨fun ⟨r, hr, hxr⟩ => hr ▸ hxr, fun h => ⟨ranM f, rfl, h⟩⟩)).not
      have hlt : Def2 M (fun f x => ∀ z, (z ∈ₘ S ∧ ¬ (z ∈ₘ ranM f)) → z = x ∨ x ∈ₘ z) := by
        apply Def2.all_of_def3
        have h1 : Def3 M (fun f _ z => z ∈ₘ S ∧ ¬ (z ∈ₘ ranM f)) := Def3.of_def2_02 hdiff
        have h2 : Def3 M (fun _ x z => z = x ∨ x ∈ₘ z) :=
          (Def3.of_def2_12 Def2.eq.swap).or (Def3.of_def2_12 Def2.mem)
        exact h1.imp h2
      exact (hdiff.and hlt).iff_of_equiv fun f x => by simp [mem_sdiffM]
    have hex : Def1 M (fun f => ∃ x, x ∈ₘ (S \ₘ ranM f) ∧
        ∀ z, z ∈ₘ (S \ₘ ranM f) → z = x ∨ x ∈ₘ z) := Def1.ex_of_def2 hmin_rel
    apply Def2.iff_of_equiv
      (R := fun f y =>
        (y ∈ₘ (S \ₘ ranM f) ∧ ∀ z, z ∈ₘ (S \ₘ ranM f) → z = y ∨ y ∈ₘ z) ∨
        ((¬ ∃ x, x ∈ₘ (S \ₘ ranM f) ∧ ∀ z, z ∈ₘ (S \ₘ ranM f) → z = x ∨ x ∈ₘ z) ∧ y = β))
    · intro f y
      dsimp only [G]
      split_ifs with h
      · constructor
        · rintro (hy | ⟨hnot, _⟩)
          · have hch := Classical.choose_spec h
            rcases hy.2 _ hch.1 with heq | hlt
            · exact heq
            · rcases hch.2 _ hy.1 with heq' | hlt'
              · exact heq'.symm
              · exact (mem_asymmM hlt hlt').elim
          · exact (hnot h).elim
        · rintro rfl; exact Or.inl (Classical.choose_spec h)
      · constructor
        · rintro (hy | ⟨_, rfl⟩)
          · exact (h ⟨y, hy⟩).elim
          · rfl
        · rintro rfl; exact Or.inr ⟨h, rfl⟩
    · exact hmin_rel.or ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const β)))
  obtain ⟨F, hF⟩ := transfinite_rec hG_def (succOrdM β) (isOrdinalM_succ hβ)
  have hmin_of_ne := exists_least_outside_range hβ hS
  have hF_mono : ∀ α : M, α ∈ₘ succOrdM β → (F ⬝ₘ α) ∈ₘ S →
      ∀ δ : M, δ ∈ₘ α → (F ⬝ₘ δ) ∈ₘ (F ⬝ₘ α) := by
    intro α hα hFαS δ hδα
    have hδs : δ ∈ₘ succOrdM β := (isOrdinalM_succ hβ).1 α hα δ hδα
    have hδ_in_ran : (F ⬝ₘ δ) ∈ₘ ranM (restrictM F α) := by
      rw [mem_ranM]
      exact ⟨δ, mem_restrictM.mpr ⟨opairM_appM_mem hF.2.1 hδs, δ, hδα, F ⬝ₘ δ, rfl⟩⟩
    have hFα_not_ran : ¬ ((F ⬝ₘ α) ∈ₘ ranM (restrictM F α)) := by
      rw [hF.2.2 α hα] at hFαS ⊢
      dsimp only [G] at hFαS ⊢
      split_ifs at hFαS ⊢ with h
      · exact (mem_sdiffM.mp (Classical.choose_spec h).1).2
      · exact (mem_irreflM β (hS β hFαS)).elim
    have hFα_not_ranδ : ¬ ((F ⬝ₘ α) ∈ₘ ranM (restrictM F δ)) := by
      intro hmem
      apply hFα_not_ran
      rcases mem_ranM.mp hmem with ⟨u, hu⟩
      rcases mem_restrictM.mp hu with ⟨huF, a, haδ, b, heq⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      exact mem_ranM.mpr ⟨u, mem_restrictM.mpr ⟨huF, u,
        (isOrdinalM_mem (isOrdinalM_succ hβ) hα).1 δ hδα u haδ, F ⬝ₘ α, rfl⟩⟩
    have hFα_sdiff : (F ⬝ₘ α) ∈ₘ (S \ₘ ranM (restrictM F δ)) :=
      mem_sdiffM.mpr ⟨hFαS, hFα_not_ranδ⟩
    have hhex : ∃ x : M, x ∈ₘ (S \ₘ ranM (restrictM F δ)) ∧
        ∀ z : M, z ∈ₘ (S \ₘ ranM (restrictM F δ)) → z = x ∨ x ∈ₘ z :=
      hmin_of_ne _ ⟨F ⬝ₘ α, hFα_sdiff⟩
    rw [hF.2.2 δ hδs]
    dsimp only [G]
    simp only [hhex, ↓reduceDIte]
    rcases (Classical.choose_spec hhex).2 (F ⬝ₘ α) hFα_sdiff with heq | hlt
    · exfalso
      apply hFα_not_ran
      have hch_eq : (F ⬝ₘ δ) = (F ⬝ₘ α) := by
        rw [hF.2.2 δ hδs]; dsimp only [G]; simp only [hhex, ↓reduceDIte]; exact heq.symm
      rwa [← hch_eq]
    · exact hlt
  have hF_ge : ∀ α : M, α ∈ₘ succOrdM β → (F ⬝ₘ α) ∈ₘ S → α ⊆ₘ (F ⬝ₘ α) := by
    have hP : Def1 M (fun α => α ∈ₘ succOrdM β → (F ⬝ₘ α) ∈ₘ S → α ⊆ₘ (F ⬝ₘ α)) :=
      (Def1.mem_const (succOrdM β)).imp
        ((Def1.comp_fn (DefFn2.fix_left defFn2_appM F) (Def1.mem_const S)).imp
          ((Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM F).and def2_subM)).iff_of_equiv
            fun α => ⟨fun ⟨y, hy, hsub⟩ => by dsimp only at hy; rw [hy]; exact hsub,
              fun h => ⟨F ⬝ₘ α, rfl, h⟩⟩))
    intro α hα hFαS
    refine ord_ind hP (fun γ hγ ih hγs hFγS δ hδγ => ?_) α
      (isOrdinalM_mem (isOrdinalM_succ hβ) hα) hα hFαS
    have hδs : δ ∈ₘ succOrdM β := (isOrdinalM_succ hβ).1 γ hγs δ hδγ
    have hFδ_lt : (F ⬝ₘ δ) ∈ₘ (F ⬝ₘ γ) := hF_mono γ hγs hFγS δ hδγ
    have hFδS : (F ⬝ₘ δ) ∈ₘ S := by
      have h2 := hF.2.2 δ hδs
      dsimp only [G] at h2
      split_ifs at h2 with h
      · exact h2 ▸ (mem_sdiffM.mp (Classical.choose_spec h).1).1
      · rw [h2] at hFδ_lt
        exact (mem_asymmM hFδ_lt (hS _ hFγS)).elim
    have hFδ_ord : IsOrdinalM (F ⬝ₘ δ) := isOrdinalM_mem hβ (hS _ hFδS)
    have hδ_le : δ ⊆ₘ (F ⬝ₘ δ) := ih δ hδγ hδs hFδS
    rcases (ord_sub_iff (isOrdinalM_mem hγ hδγ) hFδ_ord).mp hδ_le with hlt | heq
    · exact (isOrdinalM_mem hβ (hS _ hFγS)).1 _ hFδ_lt δ hlt
    · rw [heq]; exact hFδ_lt
  have hFβ : (F ⬝ₘ β) = β := by
    by_contra hne
    have hFβS : (F ⬝ₘ β) ∈ₘ S := by
      have h2 := hF.2.2 β (mem_succOrdM.mpr (Or.inl rfl))
      dsimp only [G] at h2
      split_ifs at h2 with h
      · exact h2 ▸ (mem_sdiffM.mp (Classical.choose_spec h).1).1
      · exact (hne h2).elim
    have hsub : β ⊆ₘ (F ⬝ₘ β) := hF_ge β (mem_succOrdM.mpr (Or.inl rfl)) hFβS
    exact mem_irreflM (F ⬝ₘ β) (hsub _ (hS _ hFβS))
  have hDefEqβ : Def1 M (fun γ => γ ∈ₘ succOrdM β ∧ (F ⬝ₘ γ) = β) :=
    (Def1.mem_const (succOrdM β)).and
      (Def1.comp_fn (DefFn2.fix_left defFn2_appM F) (Def1.eq_const β))
  obtain ⟨γ, hγ_ord, ⟨hγs, hFγ⟩, hγ_min⟩ :=
    ord_least hDefEqβ ⟨β, hβ, mem_succOrdM.mpr (Or.inl rfl), hFβ⟩
  have hγ_sub : γ ⊆ₘ β := by
    rcases mem_succOrdM.mp hγs with rfl | hγβ
    · exact subM_refl γ
    · exact hβ.1 γ hγβ
  have hF_in_S : ∀ α : M, α ∈ₘ γ → (F ⬝ₘ α) ∈ₘ S := by
    intro α hαγ
    have hαs : α ∈ₘ succOrdM β := (isOrdinalM_succ hβ).1 γ hγs α hαγ
    have hne : (F ⬝ₘ α) ≠ β := fun heq => hγ_min α hαγ ⟨hαs, heq⟩
    have h2 := hF.2.2 α hαs
    dsimp only [G] at h2
    split_ifs at h2 with h
    · exact h2 ▸ (mem_sdiffM.mp (Classical.choose_spec h).1).1
    · exact (hne h2).elim
  have hS_ran : ∀ y : M, y ∈ₘ S → ∃ α : M, α ∈ₘ γ ∧ (F ⬝ₘ α) = y := by
    intro y hyS
    have hnot : ¬ (y ∈ₘ (S \ₘ ranM (restrictM F γ))) := by
      intro hmem
      have hhex := hmin_of_ne (restrictM F γ) ⟨y, hmem⟩
      have h2 := hF.2.2 γ hγs
      rw [hFγ] at h2
      dsimp only [G] at h2
      simp only [hhex, ↓reduceDIte] at h2
      have hchS : β ∈ₘ S := h2 ▸ (mem_sdiffM.mp (Classical.choose_spec hhex).1).1
      exact mem_irreflM β (hS β hchS)
    have hy_ran : y ∈ₘ ranM (restrictM F γ) := by
      by_contra hnr
      exact hnot (mem_sdiffM.mpr ⟨hyS, hnr⟩)
    rcases mem_ranM.mp hy_ran with ⟨α, hα⟩
    rcases mem_restrictM.mp hα with ⟨hαF, a, haγ, b, heq⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    exact ⟨α, haγ, appM_eq_of_mem hF.2.1 hαF⟩
  let f : M := restrictM F γ
  have hf_fn : IsFuncM f γ S := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases mem_restrictM.mp hp with ⟨hpF, a, haγ, b, rfl⟩
      have hba : (F ⬝ₘ a) = b := appM_eq_of_mem hF.2.1 hpF
      exact opairM_mem_prodM.mpr ⟨haγ, hba ▸ hF_in_S a haγ⟩
    · intro a haγ
      have has : a ∈ₘ succOrdM β := (isOrdinalM_succ hβ).1 γ hγs a haγ
      refine ⟨F ⬝ₘ a, hF_in_S a haγ,
        mem_restrictM.mpr ⟨opairM_appM_mem hF.2.1 has, a, haγ, F ⬝ₘ a, rfl⟩,
        fun b' hb' => (appM_eq_of_mem hF.2.1 (mem_restrictM.mp hb').1).symm⟩
  have hf_app : ∀ a : M, a ∈ₘ γ → (f ⬝ₘ a) = (F ⬝ₘ a) := fun a ha =>
    appM_restrict hF.2.1 ((isOrdinalM_succ hβ).1 γ hγs) ha
  have hf_ord : ∀ x : M, x ∈ₘ γ → ∀ y : M, y ∈ₘ γ → (x ∈ₘ y ↔ (f ⬝ₘ x) ∈ₘ (f ⬝ₘ y)) := by
    intro x hx y hy
    rw [hf_app x hx, hf_app y hy]
    have hxs : x ∈ₘ succOrdM β := (isOrdinalM_succ hβ).1 γ hγs x hx
    have hys : y ∈ₘ succOrdM β := (isOrdinalM_succ hβ).1 γ hγs y hy
    constructor
    · exact fun hxy => hF_mono y hys (hF_in_S y hy) x hxy
    · intro hlt
      rcases hγ_ord.2.2.2 x hx y hy with h | rfl | h
      · exact h
      · exact (mem_irreflM _ hlt).elim
      · exact (mem_asymmM hlt (hF_mono x hxs (hF_in_S x hx) y h)).elim
  have hf_bij : IsBijM f γ S := by
    refine ⟨⟨hf_fn, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩, fun b hb => ?_⟩
    · rcases hγ_ord.2.2.2 a₁ ha₁ a₂ ha₂ with h | h | h
      · exact (mem_irreflM _ (heq ▸ (hf_ord a₁ ha₁ a₂ ha₂).mp h)).elim
      · exact h
      · exact (mem_irreflM _ (heq ▸ (hf_ord a₂ ha₂ a₁ ha₁).mp h)).elim
    · obtain ⟨α, hαγ, hFα⟩ := hS_ran b hb
      exact ⟨α, hαγ, (hf_app α hαγ).trans hFα⟩
  exact ⟨γ, f, hγ_ord, hγ_sub, hf_bij, hf_ord⟩

/-- **Hartogs' Theorem** inside `M`: for every set `X : M`, there exists an ordinal `H` that does
not inject into `X` (`¬ CardLeM H X`). -/
theorem hartogs_exists (X : M) : ∃ H : M, IsOrdinalM H ∧ ¬ CardLeM H X := by
  -- Parameterize over pairs `p = ⟨A, R⟩ₘ ∈ₘ 𝒫ₘ(X) ×ₘ 𝒫ₘ(X ×ₘ X)`.
  let OrdOf : M → M → Prop := fun p α =>
    IsOrdinalM α ∧ ∃ A R f : M, p = opairM A R ∧ IsBijM f α A ∧
      ∀ a : M, a ∈ₘ α → ∀ b : M, b ∈ₘ α → (a ∈ₘ b ↔ opairM (f ⬝ₘ a) (f ⬝ₘ b) ∈ₘ R)
  have hOrdOf_def : Def2 M OrdOf := by
    -- Build `Def5` for `p = opairM A R ∧ IsBijM f α A ∧ ∀ a ∈ α, ∀ b ∈ α, a ∈ b ↔ ⟨f a, f b⟩ ∈ R`
    have hbij3 : Def3 M (IsBijM (M := M)) :=
      Def3.iff_of_equiv (fun f α A => by
        have := realize_isBijF_iff (M := M) (n := 3) 0 1 2 Empty.elim ![f, α, A]
        simpa using this) (Def3.of_formula (isBijF 0 1 2))
    -- Variables in `Fin 7`: `0:p, 1:α, 2:A, 3:R, 4:f, 5:a, 6:b`
    have hfa_fb : Definable M (fun xs : Fin 7 → M =>
        opairM (xs 4 ⬝ₘ xs 5) (xs 4 ⬝ₘ xs 6) ∈ₘ xs 3) := by
      -- `∃ u v, f ⬝ₘ a = u ∧ f ⬝ₘ b = v ∧ ⟨u, v⟩ ∈ R`
      have h9 : Definable M (fun xs : Fin 9 → M =>
          (xs 4 ⬝ₘ xs 5) = xs 7 ∧ (xs 4 ⬝ₘ xs 6) = xs 8 ∧ opairM (xs 7) (xs 8) ∈ₘ xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![4, 5, 7] : Fin 3 → Fin 9)) defFn2_appM)).and
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![4, 6, 8] : Fin 3 → Fin 9)) defFn2_appM)).and
         (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 7, 8] : Fin 3 → Fin 9)) def3_mem_opairM)))
      have h8 : Definable M (fun xs : Fin 8 → M =>
          ∃ v, (xs 4 ⬝ₘ xs 5) = xs 7 ∧ (xs 4 ⬝ₘ xs 6) = v ∧ opairM (xs 7) v ∈ₘ xs 3) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h9)
      have h7 : Definable M (fun xs : Fin 7 → M =>
          ∃ u v, (xs 4 ⬝ₘ xs 5) = u ∧ (xs 4 ⬝ₘ xs 6) = v ∧ opairM u v ∈ₘ xs 3) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h8)
      exact h7.iff_of_equiv fun xs =>
        ⟨fun ⟨u, v, hu, hv, hmem⟩ => by rw [hu, hv]; exact hmem,
         fun h => ⟨xs 4 ⬝ₘ xs 5, xs 4 ⬝ₘ xs 6, rfl, rfl, h⟩⟩
    have h7_body : Definable M (fun xs : Fin 7 → M =>
        xs 5 ∈ₘ xs 1 → xs 6 ∈ₘ xs 1 → (xs 5 ∈ₘ xs 6 ↔ opairM (xs 4 ⬝ₘ xs 5) (xs 4 ⬝ₘ xs 6) ∈ₘ xs
          3)) :=
      (Definable.mem 5 1).imp ((Definable.mem 6 1).imp ((Definable.mem 5 6).iff hfa_fb))
    have h6_body : Definable M (fun xs : Fin 6 → M =>
        ∀ b, xs 5 ∈ₘ xs 1 → b ∈ₘ xs 1 → (xs 5 ∈ₘ b ↔ opairM (xs 4 ⬝ₘ xs 5) (xs 4 ⬝ₘ b) ∈ₘ xs 3)) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h7_body)
    have h5_ord : Definable M (fun xs : Fin 5 → M =>
        ∀ a b, a ∈ₘ xs 1 → b ∈ₘ xs 1 → (a ∈ₘ b ↔ opairM (xs 4 ⬝ₘ a) (xs 4 ⬝ₘ b) ∈ₘ xs 3)) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h6_body)
    have h5_all : Definable M (fun xs : Fin 5 → M =>
        opairM (xs 2) (xs 3) = xs 0 ∧ IsBijM (xs 4) (xs 1) (xs 2) ∧
        ∀ a b, a ∈ₘ xs 1 → b ∈ₘ xs 1 → (a ∈ₘ b ↔ opairM (xs 4 ⬝ₘ a) (xs 4 ⬝ₘ b) ∈ₘ xs 3)) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 3, 0] : Fin 3 → Fin 5)) defFn2_opairM)).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![4, 1, 2] : Fin 3 → Fin 5)) hbij3)).and h5_ord)
    have h4 : Definable M (fun xs : Fin 4 → M =>
        ∃ f, opairM (xs 2) (xs 3) = xs 0 ∧ IsBijM f (xs 1) (xs 2) ∧
          ∀ a b, a ∈ₘ xs 1 → b ∈ₘ xs 1 → (a ∈ₘ b ↔ opairM (f ⬝ₘ a) (f ⬝ₘ b) ∈ₘ xs 3)) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5_all)
    have h3 : Definable M (fun xs : Fin 3 → M =>
        ∃ R f, opairM (xs 2) R = xs 0 ∧ IsBijM f (xs 1) (xs 2) ∧
          ∀ a b, a ∈ₘ xs 1 → b ∈ₘ xs 1 → (a ∈ₘ b ↔ opairM (f ⬝ₘ a) (f ⬝ₘ b) ∈ₘ R)) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
    have h2 : Def2 M (fun p α =>
        ∃ A R f, opairM A R = p ∧ IsBijM f α A ∧
          ∀ a b, a ∈ₘ α → b ∈ₘ α → (a ∈ₘ b ↔ opairM (f ⬝ₘ a) (f ⬝ₘ b) ∈ₘ R)) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]) (Definable.ex h3)
    exact ((Def2.of_def1_right def1_isOrdinalM).and h2).iff_of_equiv fun p α => by
      simp only [OrdOf]
      refine and_congr_right fun _ => exists_congr fun A => exists_congr fun R =>
        exists_congr fun f => and_congr eq_comm (and_congr_right fun _ => ?_)
      exact ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩
  have hOrdOf_func : ∀ p : M, ∀ α₁ α₂ : M, OrdOf p α₁ → OrdOf p α₂ → α₁ = α₂ := by
    intro p α₁ α₂ ⟨hα₁, A₁, R₁, f₁, hp₁, hf₁, ho₁⟩ ⟨hα₂, A₂, R₂, f₂, hp₂, hf₂, ho₂⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj (hp₁.symm.trans hp₂)
    let g : M := compM (invFuncM f₂ A₁) f₁ α₁
    have hinv : IsBijM (invFuncM f₂ A₁) A₁ α₂ := isBijM_invFuncM hf₂
    have hg_bij : IsBijM g α₁ α₂ := isBijM_compM hf₁ hinv
    have hinv_cancel : ∀ y : M, y ∈ₘ A₁ → (f₂ ⬝ₘ (invFuncM f₂ A₁ ⬝ₘ y)) = y := by
      intro y hy
      obtain ⟨x, hx, hfx⟩ := hf₂.2 y hy
      have hxy : opairM x y ∈ₘ f₂ := hfx ▸ opairM_appM_mem hf₂.1.1 hx
      have hpair : opairM y x ∈ₘ invFuncM f₂ A₁ := by
        simp only [invFuncM, mem_sepM, opairM_mem_prodM, mem_domM]
        exact ⟨⟨hy, y, hxy⟩, y, x, rfl, hxy⟩
      rw [appM_eq_of_mem hinv.1.1 hpair, hfx]
    apply ord_eq_of_orderIso hα₁ hα₂ hg_bij
    intro a ha b hb
    rw [appM_compM hf₁.1.1 hinv.1.1 ha, appM_compM hf₁.1.1 hinv.1.1 hb]
    have hga : (invFuncM f₂ A₁ ⬝ₘ (f₁ ⬝ₘ a)) ∈ₘ α₂ := appM_mem hinv.1.1 (appM_mem hf₁.1.1 ha)
    have hgb : (invFuncM f₂ A₁ ⬝ₘ (f₁ ⬝ₘ b)) ∈ₘ α₂ := appM_mem hinv.1.1 (appM_mem hf₁.1.1 hb)
    rw [ho₁ a ha b hb, ho₂ _ hga _ hgb,
        hinv_cancel _ (appM_mem hf₁.1.1 ha), hinv_cancel _ (appM_mem hf₁.1.1 hb)]
  let W : M := powersetM X ×ₘ powersetM (X ×ₘ X)
  let H : M := repM W hOrdOf_def fun p _ α₁ α₂ h₁ h₂ => hOrdOf_func p α₁ α₂ h₁ h₂
  have hH_mem : ∀ α : M, α ∈ₘ H ↔ ∃ p : M, p ∈ₘ W ∧ OrdOf p α :=
    fun α => mem_repM hOrdOf_def _
  -- Every ordinal `α` with `CardLeM α X` lies in `H`!
  have hH_of_inj : ∀ α : M, IsOrdinalM α → CardLeM α X → α ∈ₘ H := by
    intro α hα ⟨f, hf_inj⟩
    let A : M := ranM f
    have hAX : A ⊆ₘ X := by
      intro y hy
      rcases mem_ranM.mp hy with ⟨a, ha⟩
      exact (opairM_mem_prodM.mp (hf_inj.1.1 _ ha)).2
    have hf_bij : IsBijM f α A := by
      refine ⟨⟨⟨fun p hp => ?_, fun a ha => ?_⟩, hf_inj.2⟩, fun y hy => ?_⟩
      · rcases mem_prodM.mp (hf_inj.1.1 p hp) with ⟨a, ha, b, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩
      · obtain ⟨b, _, hab, huniq⟩ := hf_inj.1.2 a ha
        exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩
      · rcases mem_ranM.mp hy with ⟨a, ha⟩
        exact ⟨a, (opairM_mem_prodM.mp (hf_inj.1.1 _ ha)).1, appM_eq_of_mem hf_inj.1 ha⟩
    let R : M := sepM (X ×ₘ X) (Def1.ex_of_def2 <| Def2.ex_of_def3 <|
      (Def3.of_def1_1 (Def1.mem_const α)).and
      ((Def3.of_def1_2 (Def1.mem_const α)).and
       ((Def3.of_def2_12 Def2.mem).and
        (by
          -- `opairM (f ⬝ₘ a) (f ⬝ₘ b) = q`
          have h5 : Definable M (fun xs : Fin 5 → M =>
              (f ⬝ₘ xs 1) = xs 3 ∧ (f ⬝ₘ xs 2) = xs 4 ∧ opairM (xs 3) (xs 4) = xs 0) :=
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
                f))).and
            ((Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
                f))).and
             (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![3, 4, 0] : Fin 3 → Fin 5)) defFn2_opairM)))
          have h4 : Definable M (fun xs : Fin 4 → M =>
              ∃ v, (f ⬝ₘ xs 1) = xs 3 ∧ (f ⬝ₘ xs 2) = v ∧ opairM (xs 3) v = xs 0) :=
            Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
          have h3 : Def3 M (fun q a b =>
              ∃ u v, (f ⬝ₘ a) = u ∧ (f ⬝ₘ b) = v ∧ opairM u v = q) :=
            Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
          exact h3.iff_of_equiv fun q a b =>
            ⟨fun ⟨u, v, hu, hv, hq⟩ => by rw [hu, hv, hq],
             fun h => ⟨f ⬝ₘ a, f ⬝ₘ b, rfl, rfl, h⟩⟩))))
    have hR_mem : ∀ a : M, a ∈ₘ α → ∀ b : M, b ∈ₘ α → (a ∈ₘ b ↔ opairM (f ⬝ₘ a) (f ⬝ₘ b) ∈ₘ R) := by
      intro a ha b hb
      simp only [R, mem_sepM, opairM_mem_prodM]
      constructor
      · intro hab
        exact ⟨⟨appM_mem hf_inj.1 ha, appM_mem hf_inj.1 hb⟩, a, b, ha, hb, hab, rfl⟩
      · rintro ⟨_, a', b', ha', hb', ha'b', heq⟩
        obtain ⟨h1, h2⟩ := opairM_inj heq
        have heqa : a' = a := hf_inj.2 a' ha' a ha h1
        have heqb : b' = b := hf_inj.2 b' hb' b hb h2
        rwa [← heqa, ← heqb]
    rw [hH_mem]
    exact ⟨opairM A R, opairM_mem_prodM.mpr ⟨mem_powersetM.mpr hAX, mem_powersetM.mpr (sepM_sub _)⟩,
      hα, A, R, f, rfl, hf_bij, hR_mem⟩
  -- `H` is a transitive set of ordinals, hence an ordinal!
  have hH_ord : IsOrdinalM H := by
    have htr : IsTransitiveM H := by
      intro α hαH β hβα
      rcases (hH_mem α).mp hαH with ⟨p, hpW, hα_ord, A, R, f, rfl, hf_bij, _⟩
      have hAX : A ⊆ₘ X := mem_powersetM.mp (opairM_mem_prodM.mp hpW).1
      have hβ_ord : IsOrdinalM β := isOrdinalM_mem hα_ord hβα
      have hβ_inj : CardLeM β X :=
        cardLeM_trans (cardLeM_of_subM (hα_ord.1 β hβα))
          (cardLeM_trans (cardLeM_of_cardEqM ⟨f, hf_bij⟩) (cardLeM_of_subM hAX))
      exact hH_of_inj β hβ_ord hβ_inj
    have hH_ord_mem : ∀ α : M, α ∈ₘ H → IsOrdinalM α := fun α hα =>
      ((hH_mem α).mp hα).choose_spec.2.1
    refine ⟨htr, fun α _ => mem_irreflM α,
      fun α _ β _ γ hγ hαβ hβγ => (hH_ord_mem γ hγ).1 β hβγ α hαβ,
      fun α hα β hβ => ord_trichotomy (hH_ord_mem α hα) (hH_ord_mem β hβ)⟩
  refine ⟨H, hH_ord, fun hle => mem_irreflM H (hH_of_inj H hH_ord hle)⟩

/-- **Well-Ordering Theorem** inside `M ⊨ ZFC`: every set `X : M` is equinumerous to some ordinal.
-/
theorem well_order_exists (X : M) : ∃ α : M, IsOrdinalM α ∧ CardEqM α X := by
  classical
  obtain ⟨H, hH_ord, hH_not⟩ := hartogs_exists X
  let NE : M := sepM (powersetM X) (Def1.ex_of_def2 Def2.mem.swap)
  have hNE : ∀ A : M, A ∈ₘ NE → ∃ x : M, x ∈ₘ A := fun A hA => ((mem_sepM _).mp hA).2
  obtain ⟨ch, hch_fn, hch_mem⟩ := choiceM hNE
  -- Step function `G(f)`: if `X \ₘ ranM f ≠ ∅ₘ`, return `ch ⬝ₘ (X \ₘ ranM f)`; else sentinel `X`.
  let G : M → M := fun f =>
    if ∃ x : M, x ∈ₘ (X \ₘ ranM f) then ch ⬝ₘ (X \ₘ ranM f) else X
  have hG_def : DefFn1 M G := by
    have hdiff_fn : DefFn1 M (fun f => X \ₘ ranM f) :=
      defFn1_ranM.comp (DefFn2.fix_left defFn2_sdiffM X)
    have hch_diff : DefFn1 M (fun f => ch ⬝ₘ (X \ₘ ranM f)) :=
      hdiff_fn.comp (DefFn2.fix_left defFn2_appM ch)
    have hne_def : Def1 M (fun f => ∃ x, x ∈ₘ (X \ₘ ranM f)) :=
      Def1.comp_fn hdiff_fn (Def1.ex_of_def2 Def2.mem.swap)
    apply Def2.iff_of_equiv
      (R := fun f y => ((∃ x, x ∈ₘ (X \ₘ ranM f)) ∧ (ch ⬝ₘ (X \ₘ ranM f)) = y) ∨
        ((¬ ∃ x, x ∈ₘ (X \ₘ ranM f)) ∧ y = X))
    · intro f y
      dsimp only [G]
      split_ifs with h
      · exact ⟨fun h' => h'.elim And.right (fun h'' => (h''.1 h).elim), fun h' => Or.inl ⟨h, h'⟩⟩
      · exact ⟨fun h' => h'.elim (fun h'' => (h h''.1).elim) (fun h'' => h''.2.symm),
               fun h' => Or.inr ⟨h, h'.symm⟩⟩
    · exact ((Def2.of_def1_left hne_def).and hch_diff).or
        ((Def2.of_def1_left hne_def.not).and (Def2.of_def1_right (Def1.eq_const X)))
  obtain ⟨F, hF⟩ := transfinite_rec hG_def H hH_ord
  have hF_hit : ∃ α : M, α ∈ₘ H ∧ (F ⬝ₘ α) = X := by
    by_contra hall
    push Not at hall
    apply hH_not
    have hFX : IsFuncM F H X := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases mem_prodM.mp (hF.2.1.1 p hp) with ⟨α, hαH, y, _, rfl⟩
        have hy : (F ⬝ₘ α) = y := appM_eq_of_mem hF.2.1 hp
        have hstep := hF.2.2 α hαH
        dsimp only [G] at hstep
        split_ifs at hstep with hne
        · have hmemNE : (X \ₘ ranM (restrictM F α)) ∈ₘ NE :=
            (mem_sepM _).mpr ⟨mem_powersetM.mpr (sepM_sub _), hne⟩
          have hyX : y ∈ₘ X := (mem_sdiffM.mp (hy ▸ hstep ▸ hch_mem _ hmemNE)).1
          exact opairM_mem_prodM.mpr ⟨hαH, hyX⟩
        · exact (hall α hαH hstep).elim
      · intro α hαH
        obtain ⟨y, _, hαy, huniq⟩ := hF.2.1.2 α hαH
        have hy : (F ⬝ₘ α) = y := appM_eq_of_mem hF.2.1 hαy
        have hstep := hF.2.2 α hαH
        dsimp only [G] at hstep
        split_ifs at hstep with hne
        · have hmemNE : (X \ₘ ranM (restrictM F α)) ∈ₘ NE :=
            (mem_sepM _).mpr ⟨mem_powersetM.mpr (sepM_sub _), hne⟩
          exact ⟨y, (mem_sdiffM.mp (hy ▸ hstep ▸ hch_mem _ hmemNE)).1, hαy, huniq⟩
        · exact (hall α hαH hstep).elim
    refine ⟨F, hFX, fun α₁ hα₁ α₂ hα₂ heq => ?_⟩
    rcases hH_ord.2.2.2 α₁ hα₁ α₂ hα₂ with hlt | rfl | hgt
    · exfalso
      have hstep := hF.2.2 α₂ hα₂
      dsimp only [G] at hstep
      split_ifs at hstep with hne
      · have hmemNE : (X \ₘ ranM (restrictM F α₂)) ∈ₘ NE :=
          (mem_sepM _).mpr ⟨mem_powersetM.mpr (sepM_sub _), hne⟩
        have hnot := (mem_sdiffM.mp (hstep ▸ hch_mem _ hmemNE)).2
        apply hnot
        rw [mem_ranM]
        exact ⟨α₁, mem_restrictM.mpr ⟨heq ▸ opairM_appM_mem hF.2.1 hα₁, α₁, hlt, F ⬝ₘ α₂, rfl⟩⟩
      · exact hall α₂ hα₂ hstep
    · rfl
    · exfalso
      have hstep := hF.2.2 α₁ hα₁
      dsimp only [G] at hstep
      split_ifs at hstep with hne
      · have hmemNE : (X \ₘ ranM (restrictM F α₁)) ∈ₘ NE :=
          (mem_sepM _).mpr ⟨mem_powersetM.mpr (sepM_sub _), hne⟩
        have hnot := (mem_sdiffM.mp (hstep ▸ hch_mem _ hmemNE)).2
        apply hnot
        rw [mem_ranM]
        exact ⟨α₂, mem_restrictM.mpr ⟨heq.symm ▸ opairM_appM_mem hF.2.1 hα₂, α₂, hgt, F ⬝ₘ α₁, rfl⟩⟩
      · exact hall α₁ hα₁ hstep
  have hDefHit : Def1 M (fun α => α ∈ₘ H ∧ (F ⬝ₘ α) = X) :=
    (Def1.mem_const H).and (Def1.comp_fn (DefFn2.fix_left defFn2_appM F) (Def1.eq_const X))
  obtain ⟨α₀, hα₀_ord, ⟨hα₀H, hFα₀⟩, hα₀_min⟩ :=
    ord_least hDefHit (by obtain ⟨α, hαH, hFα⟩ := hF_hit; exact ⟨α, isOrdinalM_mem hH_ord hαH,
      hαH, hFα⟩)
  let f : M := restrictM F α₀
  have hF_in_X : ∀ β : M, β ∈ₘ α₀ → (F ⬝ₘ β) ∈ₘ X := by
    intro β hβα
    have hβH : β ∈ₘ H := hH_ord.1 α₀ hα₀H β hβα
    have hne : (F ⬝ₘ β) ≠ X := fun heq => hα₀_min β hβα ⟨hβH, heq⟩
    have hstep := hF.2.2 β hβH
    dsimp only [G] at hstep
    split_ifs at hstep with h
    · have hmemNE : (X \ₘ ranM (restrictM F β)) ∈ₘ NE :=
        (mem_sepM _).mpr ⟨mem_powersetM.mpr (sepM_sub _), h⟩
      exact (mem_sdiffM.mp (hstep ▸ hch_mem _ hmemNE)).1
    · exact (hne hstep).elim
  have hf_fn : IsFuncM f α₀ X := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases mem_restrictM.mp hp with ⟨hpF, β, hβα, y, rfl⟩
      have hy : (F ⬝ₘ β) = y := appM_eq_of_mem hF.2.1 hpF
      exact opairM_mem_prodM.mpr ⟨hβα, hy ▸ hF_in_X β hβα⟩
    · intro β hβα
      have hβH : β ∈ₘ H := hH_ord.1 α₀ hα₀H β hβα
      refine ⟨F ⬝ₘ β, hF_in_X β hβα,
        mem_restrictM.mpr ⟨opairM_appM_mem hF.2.1 hβH, β, hβα, F ⬝ₘ β, rfl⟩,
        fun b' hb' => (appM_eq_of_mem hF.2.1 (mem_restrictM.mp hb').1).symm⟩
  have hf_app : ∀ β : M, β ∈ₘ α₀ → (f ⬝ₘ β) = (F ⬝ₘ β) :=
    fun β hβ => appM_restrict hF.2.1 (hH_ord.1 α₀ hα₀H) hβ
  have hf_inj : IsInjM f α₀ X := by
    refine ⟨hf_fn, fun β₁ hβ₁ β₂ hβ₂ heq => ?_⟩
    rw [hf_app β₁ hβ₁, hf_app β₂ hβ₂] at heq
    rcases hα₀_ord.2.2.2 β₁ hβ₁ β₂ hβ₂ with hlt | rfl | hgt
    · exfalso
      have hβ₂H : β₂ ∈ₘ H := hH_ord.1 α₀ hα₀H β₂ hβ₂
      have hstep := hF.2.2 β₂ hβ₂H
      dsimp only [G] at hstep
      split_ifs at hstep with hne
      · have hmemNE : (X \ₘ ranM (restrictM F β₂)) ∈ₘ NE :=
          (mem_sepM _).mpr ⟨mem_powersetM.mpr (sepM_sub _), hne⟩
        have hnot := (mem_sdiffM.mp (hstep ▸ hch_mem _ hmemNE)).2
        apply hnot
        rw [mem_ranM]
        exact ⟨β₁, mem_restrictM.mpr ⟨heq ▸ opairM_appM_mem hF.2.1 (hH_ord.1 α₀ hα₀H β₁ hβ₁),
          β₁, hlt, F ⬝ₘ β₂, rfl⟩⟩
      · exact hα₀_min β₂ hβ₂ ⟨hβ₂H, hstep⟩
    · rfl
    · exfalso
      have hβ₁H : β₁ ∈ₘ H := hH_ord.1 α₀ hα₀H β₁ hβ₁
      have hstep := hF.2.2 β₁ hβ₁H
      dsimp only [G] at hstep
      split_ifs at hstep with hne
      · have hmemNE : (X \ₘ ranM (restrictM F β₁)) ∈ₘ NE :=
          (mem_sepM _).mpr ⟨mem_powersetM.mpr (sepM_sub _), hne⟩
        have hnot := (mem_sdiffM.mp (hstep ▸ hch_mem _ hmemNE)).2
        apply hnot
        rw [mem_ranM]
        exact ⟨β₂, mem_restrictM.mpr ⟨heq.symm ▸ opairM_appM_mem hF.2.1 (hH_ord.1 α₀ hα₀H β₂ hβ₂),
          β₂, hgt, F ⬝ₘ β₁, rfl⟩⟩
      · exact hα₀_min β₁ hβ₁ ⟨hβ₁H, hstep⟩
  have hf_surj : ∀ y : M, y ∈ₘ X → ∃ β : M, β ∈ₘ α₀ ∧ (f ⬝ₘ β) = y := by
    intro y hyX
    have hnot_diff : ¬ (y ∈ₘ (X \ₘ ranM f)) := by
      intro hy_diff
      have hstep := hF.2.2 α₀ hα₀H
      rw [hFα₀] at hstep
      dsimp only [G] at hstep
      have hne : ∃ x : M, x ∈ₘ (X \ₘ ranM f) := ⟨y, hy_diff⟩
      change X = (if ∃ x : M, x ∈ₘ (X \ₘ ranM f) then ch ⬝ₘ (X \ₘ ranM f) else X) at hstep
      rw [ite_eq_left_iff.mpr fun h => (h hne).elim] at hstep
      have hmemNE : (X \ₘ ranM f) ∈ₘ NE :=
        (mem_sepM _).mpr ⟨mem_powersetM.mpr (sepM_sub _), hne⟩
      have hXX : X ∈ₘ X := by
        conv_lhs => rw [hstep]
        exact (mem_sdiffM.mp (hch_mem _ hmemNE)).1
      exact mem_irreflM X hXX
    have hy_ran : y ∈ₘ ranM f := by
      by_contra hnr
      exact hnot_diff (mem_sdiffM.mpr ⟨hyX, hnr⟩)
    rcases mem_ranM.mp hy_ran with ⟨β, hβ⟩
    have hβα : β ∈ₘ α₀ := (opairM_mem_prodM.mp (hf_fn.1 _ hβ)).1
    exact ⟨β, hβα, appM_eq_of_mem hf_fn hβ⟩
  exact ⟨α₀, hα₀_ord, f, hf_inj, hf_surj⟩

/-- Every set `X : M` has a unique cardinal `cardM X` (the least ordinal equinumerous to `X`). -/
lemma cardM_exists (X : M) : ∃ κ : M, IsCardinalM κ ∧ CardEqM κ X := by
  obtain ⟨α₀, hα₀, hα₀_eq⟩ := well_order_exists X
  obtain ⟨κ, hκ_ord, hκ_eq, hκ_min⟩ :=
    ord_least (Def1.of_def2_right X def2_cardEqM) ⟨α₀, hα₀, hα₀_eq⟩
  refine ⟨κ, ⟨hκ_ord, fun β hβ hβκ => hκ_min β hβ (cardEqM_trans hβκ hκ_eq)⟩, hκ_eq⟩

/-- The least internal ordinal equinumerous with a set. -/
noncomputable def cardM (X : M) : M :=
  Classical.choose (cardM_exists X)

lemma cardM_isCardinal (X : M) : IsCardinalM (cardM X) :=
  (Classical.choose_spec (cardM_exists X)).1

lemma cardM_cardEq (X : M) : CardEqM (cardM X) X :=
  (Classical.choose_spec (cardM_exists X)).2

/-- No cardinal injects into a strictly smaller ordinal. -/
lemma not_cardLeM_of_ord_lt {κ α : M} (hκ : IsCardinalM κ) (hακ : α ∈ₘ κ) :
    ¬ CardLeM κ α := by
  rintro ⟨f, hf_inj⟩
  have hα_ord : IsOrdinalM α := isOrdinalM_mem hκ.1 hακ
  let S : M := ranM f
  have hSα : S ⊆ₘ α := by
    intro y hy
    rcases mem_ranM.mp hy with ⟨x, hx⟩
    exact (opairM_mem_prodM.mp (hf_inj.1.1 _ hx)).2
  obtain ⟨γ, g, hγ_ord, hγα, hg_bij, _⟩ := ord_subset_collapse hα_ord hSα
  have hf_bij : IsBijM f κ S := by
    refine ⟨⟨⟨fun p hp => ?_, fun a ha => ?_⟩, hf_inj.2⟩, fun y hy => ?_⟩
    · rcases mem_prodM.mp (hf_inj.1.1 p hp) with ⟨a, ha, b, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩
    · obtain ⟨b, _, hab, huniq⟩ := hf_inj.1.2 a ha
      exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩
    · rcases mem_ranM.mp hy with ⟨a, ha⟩
      exact ⟨a, (opairM_mem_prodM.mp (hf_inj.1.1 _ ha)).1, appM_eq_of_mem hf_inj.1 ha⟩
  have hγκ_eq : CardEqM γ κ := cardEqM_trans ⟨g, hg_bij⟩ (cardEqM_symm ⟨f, hf_bij⟩)
  have hγκ : γ ∈ₘ κ := by
    rcases (ord_sub_iff hγ_ord hα_ord).mp hγα with h | rfl
    · exact ord_mem_trans hκ.1 h hακ
    · exact hακ
  exact hκ.2 γ hγκ hγκ_eq

/-- For cardinals `κ₁, κ₂`, `CardLeM κ₁ κ₂ ↔ κ₁ ⊆ₘ κ₂`, `CardEqM κ₁ κ₂ ↔ κ₁ = κ₂`,
and `CardLtM κ₁ κ₂ ↔ κ₁ ∈ₘ κ₂`. -/
lemma cardLeM_iff_subM {κ₁ κ₂ : M} (h₁ : IsCardinalM κ₁) (h₂ : IsCardinalM κ₂) :
    CardLeM κ₁ κ₂ ↔ κ₁ ⊆ₘ κ₂ := by
  constructor
  · intro hle
    rcases ord_trichotomy h₁.1 h₂.1 with hlt | rfl | hgt
    · exact h₂.1.1 κ₁ hlt
    · exact subM_refl κ₁
    · exact (not_cardLeM_of_ord_lt h₁ hgt hle).elim
  · exact cardLeM_of_subM

lemma cardEqM_iff_eq {κ₁ κ₂ : M} (h₁ : IsCardinalM κ₁) (h₂ : IsCardinalM κ₂) :
    CardEqM κ₁ κ₂ ↔ κ₁ = κ₂ := by
  constructor
  · intro heq
    exact subM_antisymm
      ((cardLeM_iff_subM h₁ h₂).mp (cardLeM_of_cardEqM heq))
      ((cardLeM_iff_subM h₂ h₁).mp (cardLeM_of_cardEqM (cardEqM_symm heq)))
  · rintro rfl; exact cardEqM_refl κ₁

lemma cardLtM_iff_mem {κ₁ κ₂ : M} (h₁ : IsCardinalM κ₁) (h₂ : IsCardinalM κ₂) :
    CardLtM κ₁ κ₂ ↔ κ₁ ∈ₘ κ₂ := by
  rw [CardLtM, cardLeM_iff_subM h₁ h₂, cardEqM_iff_eq h₁ h₂, ord_sub_iff h₁.1 h₂.1]
  constructor
  · rintro ⟨hlt | rfl, hne⟩
    · exact hlt
    · exact (hne rfl).elim
  · intro hlt
    exact ⟨Or.inl hlt, fun heq => mem_irreflM κ₁ (heq ▸ hlt)⟩

/-- Cardinal successor `κ⁺ₘ` exists for every cardinal `κ` (via Hartogs + `ord_least`). -/
lemma succCardM_exists {κ : M} (hκ : IsCardinalM κ) : ∃ s : M, IsSuccCardM s κ := by
  obtain ⟨H, hH_ord, hH_not⟩ := hartogs_exists κ
  have hκ_lt_H : κ ∈ₘ H := by
    rcases ord_trichotomy hκ.1 hH_ord with hlt | rfl | hgt
    · exact hlt
    · exact (hH_not (cardLeM_of_subM (subM_refl κ))).elim
    · exact (hH_not (cardLeM_of_subM (hκ.1.1 H hgt))).elim
  have hH_card_gt : κ ∈ₘ cardM H := by
    rcases ord_trichotomy hκ.1 (cardM_isCardinal H).1 with hlt | heq | hgt
    · exact hlt
    · exact (hH_not (cardLeM_of_cardEqM (cardEqM_trans (cardEqM_symm (cardM_cardEq H))
        (heq ▸ cardEqM_refl κ)))).elim
    · exact (hH_not (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq H)))
        (cardLeM_of_subM (hκ.1.1 _ hgt)))).elim
  have hDef : Def1 M (fun c => IsCardinalM c ∧ κ ∈ₘ c) :=
    def1_isCardinalM.and (Def1.const_mem κ)
  obtain ⟨s, _, ⟨hs_card, hκs⟩, hs_min⟩ :=
    ord_least hDef ⟨cardM H, (cardM_isCardinal H).1, cardM_isCardinal H, hH_card_gt⟩
  refine ⟨s, hs_card, hκ, hκs, fun c hcs hc_card => ?_⟩
  rcases ord_trichotomy hc_card.1 hκ.1 with hlt | rfl | hgt
  · exact hκ.1.1 c hlt
  · exact subM_refl c
  · exact (hs_min c hcs ⟨hc_card, hgt⟩).elim

lemma succCardM_unique {κ s₁ s₂ : M} (h₁ : IsSuccCardM s₁ κ) (h₂ : IsSuccCardM s₂ κ) :
    s₁ = s₂ := by
  rcases ord_trichotomy h₁.1.1 h₂.1.1 with hlt | heq | hgt
  · exact (mem_irreflM κ (h₂.2.2.2 s₁ hlt h₁.1 κ h₁.2.2.1)).elim
  · exact heq
  · exact (mem_irreflM κ (h₁.2.2.2 s₂ hgt h₂.1 κ h₂.2.2.1)).elim

open scoped Classical in
/-- Cardinal successor operation `succCardM κ` inside `M`. -/
noncomputable def succCardM (κ : M) : M :=
  if h : ∃ s : M, IsSuccCardM s κ then Classical.choose h else emptyM M

lemma succCardM_spec {κ : M} (hκ : IsCardinalM κ) : IsSuccCardM (succCardM κ) κ := by
  classical
  have hex : ∃ s : M, IsSuccCardM s κ := succCardM_exists hκ
  dsimp only [succCardM]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma defFn1_succCardM : DefFn1 M (succCardM (M := M)) := by
  classical
  have hex : Def1 M (fun κ => ∃ s, IsSuccCardM s κ) := Def1.ex_of_def2 def2_isSuccCardM.swap
  apply Def2.iff_of_equiv
    (R := fun κ s => IsSuccCardM s κ ∨ ((¬ ∃ s', IsSuccCardM s' κ) ∧ s = emptyM M))
  · intro κ s
    dsimp only [succCardM]
    split_ifs with h
    · constructor
      · rintro (hs | ⟨hnot, _⟩)
        · exact succCardM_unique (Classical.choose_spec h) hs
        · exact (hnot h).elim
      · rintro rfl; exact Or.inl (Classical.choose_spec h)
    · constructor
      · rintro (hs | ⟨_, rfl⟩)
        · exact (h ⟨s, hs⟩).elim
        · rfl
      · rintro rfl; exact Or.inr ⟨h, rfl⟩
  · exact def2_isSuccCardM.swap.or
      ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const (emptyM M))))

/-- `ωₘ` is a cardinal (no `n ∈ₘ ωₘ` is equinumerous to `ωₘ`). -/
lemma omegaM_isCardinal : IsCardinalM (omegaM M) := by
  classical
  refine ⟨omegaM_isOrdinal, ?_⟩
  have hP : Def1 M (fun n => ∀ m : M, m ∈ₘ omegaM M → m ∈ₘ n → ¬ CardEqM n m) :=
    Def1.all_of_def2 <| (Def2.of_def1_right (Def1.mem_const (omegaM M))).imp
      (Def2.mem.swap.imp def2_cardEqM.not)
  have hpigeon : ∀ n : M, n ∈ₘ omegaM M → ∀ m : M, m ∈ₘ omegaM M → m ∈ₘ n → ¬ CardEqM n m := by
    apply omegaM_ind hP
    · intro m _ hm; exact (notMem_emptyM m hm).elim
    · intro n hn ih m hm hmn ⟨f, hf_bij⟩
      rcases ord_cases (isOrdinalM_mem omegaM_isOrdinal hm) with rfl | ⟨m', _, rfl⟩ | hlim
      · exact notMem_emptyM _ (appM_mem hf_bij.1.1 (mem_succOrdM.mpr (Or.inl rfl)))
      · have hm'ω : m' ∈ₘ omegaM M :=
          omegaM_isOrdinal.1 _ hm m' (mem_succOrdM.mpr (Or.inl rfl))
        have hm'n : m' ∈ₘ n := by
          rcases mem_succOrdM.mp hmn with heq | hlt
          · rw [← heq]; exact mem_succOrdM.mpr (Or.inl rfl)
          · exact (isOrdinalM_mem omegaM_isOrdinal hn).1 _ hlt m' (mem_succOrdM.mpr (Or.inl rfl))
        obtain ⟨a₀, ha₀, hfa₀⟩ := hf_bij.2 m' (mem_succOrdM.mpr (Or.inl rfl))
        let y₀ : M := f ⬝ₘ n
        let g : M → M := fun x => if x = a₀ then y₀ else f ⬝ₘ x
        have hg_def : DefFn1 M g := by
          apply Def2.iff_of_equiv
            (R := fun x z => (x = a₀ ∧ z = y₀) ∨ (x ≠ a₀ ∧ (f ⬝ₘ x) = z))
          · intro x z
            dsimp only [g]
            split_ifs with h
            · exact ⟨fun h' => h'.elim (fun h'' => h''.2.symm) (fun h'' => (h''.1 h).elim),
                     fun h' => Or.inl ⟨h, h'.symm⟩⟩
            · exact ⟨fun h' => h'.elim (fun h'' => (h h''.1).elim) And.right,
                     fun h' => Or.inr ⟨h, h'⟩⟩
          · exact ((Def2.of_def1_left (Def1.eq_const a₀)).and (Def2.of_def1_right (Def1.eq_const
            y₀))).or
              ((Def2.of_def1_left (Def1.eq_const a₀).not).and (DefFn2.fix_left defFn2_appM f))
        have hg_mem : ∀ x : M, x ∈ₘ n → g x ∈ₘ m' := by
          intro x hxn
          have hxs : x ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inr hxn)
          dsimp only [g]
          split_ifs with h
          · subst h
            have hne : y₀ ≠ m' := by
              intro hy
              have hxn' : x = n := hf_bij.1.2 x hxs n (mem_succOrdM.mpr (Or.inl rfl))
                (hfa₀.trans hy.symm)
              exact mem_irreflM n (hxn' ▸ hxn)
            have hy_mem : y₀ ∈ₘ succOrdM m' := appM_mem hf_bij.1.1 (mem_succOrdM.mpr (Or.inl rfl))
            rcases mem_succOrdM.mp hy_mem with rfl | hlt
            · exact (hne rfl).elim
            · exact hlt
          · have hfx_mem : (f ⬝ₘ x) ∈ₘ succOrdM m' := appM_mem hf_bij.1.1 hxs
            rcases mem_succOrdM.mp hfx_mem with heq | hlt
            · exact (h (hf_bij.1.2 x hxs a₀ ha₀ (heq.trans hfa₀.symm))).elim
            · exact hlt
        let gM : M := mkFuncM n hg_def
        have hgM_fn : IsFuncM gM n m' := isFuncM_mkFuncM hg_def hg_mem
        have hgM_bij : IsBijM gM n m' := by
          refine ⟨⟨hgM_fn, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩, fun y hy => ?_⟩
          · rw [appM_mkFuncM hg_def hg_mem hx₁, appM_mkFuncM hg_def hg_mem hx₂] at heq
            dsimp only [g] at heq
            split_ifs at heq with h1 h2
            · exact h1.trans h2.symm
            · have : n = x₂ := hf_bij.1.2 n (mem_succOrdM.mpr (Or.inl rfl)) x₂
                (mem_succOrdM.mpr (Or.inr hx₂)) heq
              exact (mem_irreflM n (this ▸ hx₂)).elim
            · have : x₁ = n := hf_bij.1.2 x₁ (mem_succOrdM.mpr (Or.inr hx₁)) n
                (mem_succOrdM.mpr (Or.inl rfl)) heq
              exact (mem_irreflM n (this ▸ hx₁)).elim
            · exact hf_bij.1.2 x₁ (mem_succOrdM.mpr (Or.inr hx₁)) x₂
                (mem_succOrdM.mpr (Or.inr hx₂)) heq
          · obtain ⟨x, hxs, hfx⟩ := hf_bij.2 y (mem_succOrdM.mpr (Or.inr hy))
            rcases mem_succOrdM.mp hxs with heq_xn | hxn
            · have ha₀n : a₀ ∈ₘ n := by
                rcases mem_succOrdM.mp ha₀ with heq_an | h
                · have hy_eq : m' = y := hfa₀.symm.trans ((congrArg (appM f) (heq_an.trans
                  heq_xn.symm)).trans hfx)
                  exact (mem_irreflM y (hy_eq ▸ hy)).elim
                · exact h
              refine ⟨a₀, ha₀n, ?_⟩
              rw [appM_mkFuncM hg_def hg_mem ha₀n]
              simp [g, y₀, ← heq_xn, hfx]
            · have hxa₀ : x ≠ a₀ := by
                intro h
                have hy_eq : y = m' := hfx.symm.trans ((congrArg (appM f) h).trans hfa₀)
                exact mem_irreflM m' (hy_eq ▸ hy)
              refine ⟨x, hxn, ?_⟩
              rw [appM_mkFuncM hg_def hg_mem hxn]
              simp [g, hxa₀, hfx]
        exact ih m' hm'ω hm'n ⟨gM, hgM_bij⟩
      · exact (omegaM_minimal hm hlim).elim
  intro n hn ⟨f, hf_bij⟩
  have hns : succOrdM n ∈ₘ omegaM M := mem_omegaM_succ hn
  -- Restrict `invFuncM f (omegaM M)` to `succOrdM n` → injection `succOrdM n ↪ n`!
  have hinv := isBijM_invFuncM hf_bij
  have hle : CardLeM (succOrdM n) n :=
    cardLeM_trans (cardLeM_of_subM (omegaM_isOrdinal.1 _ hns)) (cardLeM_of_cardEqM ⟨_, hinv⟩)
  -- Since `succOrdM n` injects into `n`, collapse its image `S ⊆ₘ n` to get `γ ⊆ₘ n` with
  -- `CardEqM (succOrdM n) γ`!
  rcases hle with ⟨g, hg_inj⟩
  have hS_sub : ranM g ⊆ₘ n := fun y hy => by
    rcases mem_ranM.mp hy with ⟨x, hx⟩; exact (opairM_mem_prodM.mp (hg_inj.1.1 _ hx)).2
  obtain ⟨γ, h_iso, hγ_ord, hγn, hh_bij, _⟩ :=
    ord_subset_collapse (isOrdinalM_mem omegaM_isOrdinal hn) hS_sub
  have hγω : γ ∈ₘ omegaM M := by
    rcases (ord_sub_iff hγ_ord (isOrdinalM_mem omegaM_isOrdinal hn)).mp hγn with h | rfl
    · exact ord_mem_trans omegaM_isOrdinal h hn
    · exact hn
  have hγ_lt : γ ∈ₘ succOrdM n := by
    rcases (ord_sub_iff hγ_ord (isOrdinalM_mem omegaM_isOrdinal hn)).mp hγn with h | rfl
    · exact mem_succOrdM.mpr (Or.inr h)
    · exact mem_succOrdM.mpr (Or.inl rfl)
  have hg_bij : IsBijM g (succOrdM n) (ranM g) := by
    refine ⟨⟨⟨fun p hp => ?_, fun a ha => ?_⟩, hg_inj.2⟩, fun y hy => ?_⟩
    · rcases mem_prodM.mp (hg_inj.1.1 p hp) with ⟨a, ha, b, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩
    · obtain ⟨b, _, hab, huniq⟩ := hg_inj.1.2 a ha
      exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩
    · rcases mem_ranM.mp hy with ⟨a, ha⟩
      exact ⟨a, (opairM_mem_prodM.mp (hg_inj.1.1 _ ha)).1, appM_eq_of_mem hg_inj.1 ha⟩
  exact hpigeon (succOrdM n) hns γ hγω hγ_lt
    (cardEqM_trans ⟨g, hg_bij⟩ (cardEqM_symm ⟨h_iso, hh_bij⟩))

/-- The `ωₘ`-sequence `n ↦ ℵ_n` inside `M`, constructed by `omega_rec`. -/
lemma alephSeqM_exists (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] :
    ∃ seq : M, IsFuncM seq (omegaM M) (ranM seq) ∧
      (seq ⬝ₘ emptyM M) = omegaM M ∧
      ∀ n : M, n ∈ₘ omegaM M → (seq ⬝ₘ succOrdM n) = succCardM (seq ⬝ₘ n) :=
  omega_rec (omegaM M) defFn1_succCardM

/-- The internal enumeration of infinite initial ordinals below a given index. -/
noncomputable def alephSeqM (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : M :=
  Classical.choose (alephSeqM_exists M)

lemma alephSeqM_isFunc : IsFuncM (alephSeqM M) (omegaM M) (ranM (alephSeqM M)) :=
  (Classical.choose_spec (alephSeqM_exists M)).1

lemma alephSeqM_zero : (alephSeqM M ⬝ₘ emptyM M) = omegaM M :=
  (Classical.choose_spec (alephSeqM_exists M)).2.1

lemma alephSeqM_succ {n : M} (hn : n ∈ₘ omegaM M) :
    (alephSeqM M ⬝ₘ succOrdM n) = succCardM (alephSeqM M ⬝ₘ n) :=
  (Classical.choose_spec (alephSeqM_exists M)).2.2 n hn

lemma alephSeqM_isCardinal {n : M} (hn : n ∈ₘ omegaM M) :
    IsCardinalM (alephSeqM M ⬝ₘ n) := by
  have hP : Def1 M (fun n => IsCardinalM (alephSeqM M ⬝ₘ n)) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_appM (alephSeqM M)) def1_isCardinalM
  refine omegaM_ind hP ?_ ?_ n hn
  · rw [alephSeqM_zero]; exact omegaM_isCardinal
  · intro m hm ih
    rw [alephSeqM_succ hm]
    exact (succCardM_spec ih).1

/-- `ℵ_ωₘ = ⋃ₘ ranM (alephSeqM M)` inside `M`. -/
noncomputable def alephOmegaM (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : M :=
  sUnionM (ranM (alephSeqM M))

lemma mem_alephOmegaM_iff {x : M} :
    x ∈ₘ alephOmegaM M ↔ ∃ n : M, n ∈ₘ omegaM M ∧ x ∈ₘ (alephSeqM M ⬝ₘ n) := by
  simp only [alephOmegaM, mem_sUnionM, mem_ranM]
  constructor
  · rintro ⟨c, ⟨n, hnc⟩, hxc⟩
    have hn : n ∈ₘ omegaM M := (opairM_mem_prodM.mp (alephSeqM_isFunc.1 _ hnc)).1
    have hc : (alephSeqM M ⬝ₘ n) = c := appM_eq_of_mem alephSeqM_isFunc hnc
    exact ⟨n, hn, hc.symm ▸ hxc⟩
  · rintro ⟨n, hn, hxn⟩
    exact ⟨alephSeqM M ⬝ₘ n, ⟨n, opairM_appM_mem alephSeqM_isFunc hn⟩, hxn⟩

lemma alephSeqM_mem_alephOmegaM {n : M} (hn : n ∈ₘ omegaM M) :
    (alephSeqM M ⬝ₘ n) ∈ₘ alephOmegaM M := by
  rw [mem_alephOmegaM_iff]
  refine ⟨succOrdM n, mem_omegaM_succ hn, ?_⟩
  rw [alephSeqM_succ hn]
  exact (succCardM_spec (alephSeqM_isCardinal (M := M) hn)).2.2.1

lemma alephOmegaM_isOrdinal : IsOrdinalM (alephOmegaM M) := by
  apply isOrdinalM_sUnion
  intro c hc
  rcases mem_ranM.mp hc with ⟨n, hnc⟩
  have hn : n ∈ₘ omegaM M := (opairM_mem_prodM.mp (alephSeqM_isFunc.1 _ hnc)).1
  have hce : (alephSeqM M ⬝ₘ n) = c := appM_eq_of_mem alephSeqM_isFunc hnc
  exact hce ▸ (alephSeqM_isCardinal hn).1


end Model
end Erdos1127
