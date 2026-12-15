/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Model.Definable

/-!
# Internal Set Operations, Ordered Pairs, Relations, and Functions in `M ⊨ ZFC`

This module develops basic ZFC set theory inside an arbitrary first-order model
`(M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC]`:

1. Extensionality, empty set, unordered pairs, singletons, unions, intersections,
   set differences, power sets, Separation (`sepM`), Replacement (`repM`), Direct Image (`imageM`),
   Foundation (`regM`), and Choice (`choiceM`).
2. Kuratowski ordered pairs (`opairM`), Cartesian products (`prodM`), relations, domains, ranges,
   functions (`IsFuncM`, `appM`, `funsM`, `restrictM`, `compM`), injections (`IsInjM`),
   and bijections (`IsBijM`).
3. Full `Def1`/`Def2`/`Def3`/`DefFn1`/`DefFn2` definability lemmas for every operation so
   subsequent modules can invoke `sepM`/`repM` effortlessly.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Model

open ZFCLanguage

/-! ### 1. Core Set Operations and Extensionality -/

section Sub

variable {M : Type*} [ZFCLanguage.Structure M]

/-- Subset relation inside `M`. -/
def SubM (x y : M) : Prop :=
  ∀ z : M, z ∈ₘ x → z ∈ₘ y

/-- The subset relation in the model. -/
scoped infix:50 " ⊆ₘ " => SubM

lemma subM_refl (x : M) : x ⊆ₘ x := fun _ h => h

lemma subM_trans {x y z : M} (hxy : x ⊆ₘ y) (hyz : y ⊆ₘ z) : x ⊆ₘ z :=
  fun w hw => hyz w (hxy w hw)

lemma def2_subM : Def2 M (SubM (M := M)) :=
  Def2.iff_of_equiv (fun x y => by simp [SubM]) (Def2.of_formula (subF 0 1))

end Sub

section ZFCBasic

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-- Extensionality inside `M`. -/
theorem extM {x y : M} (h : ∀ z : M, z ∈ₘ x ↔ z ∈ₘ y) : x = y := by
  have hExt : M ⊨ axExt := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axExt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_subF, realize_eqF,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc] at hExt
  exact hExt x y ⟨fun z hz => (h z).mp hz, fun z hz => (h z).mpr hz⟩

lemma subM_antisymm {x y : M} (h₁ : x ⊆ₘ y) (h₂ : y ⊆ₘ x) : x = y :=
  extM fun z => ⟨h₁ z, h₂ z⟩

/-- Foundation (Regularity) inside `M`. -/
theorem regM {x : M} (hne : ∃ y : M, y ∈ₘ x) :
    ∃ y : M, y ∈ₘ x ∧ ∀ z : M, z ∈ₘ y → ¬ (z ∈ₘ x) := by
  have hReg : M ⊨ axReg := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_bexF,
    BoundedFormula.realize_not, realize_memF, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc] at hReg
  exact hReg x hne

lemma emptyM_exists (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] :
    ∃ e : M, ∀ a : M, ¬ (a ∈ₘ e) := by
  have hE : M ⊨ axEmpty := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axEmpty, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_emptyF, z0, Fin.snoc_last] at hE
  exact hE

/-- The empty set `∅ₘ` inside `M`. -/
noncomputable def emptyM (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : M :=
  Classical.choose (emptyM_exists M)

/-- The empty set in the model. -/
scoped notation "∅ₘ" => emptyM _

@[simp]
lemma notMem_emptyM (x : M) : ¬ (x ∈ₘ (emptyM M)) :=
  Classical.choose_spec (emptyM_exists M) x

lemma emptyM_sub (x : M) : emptyM M ⊆ₘ x := fun z hz => (notMem_emptyM z hz).elim

lemma eq_emptyM_iff {x : M} : x = emptyM M ↔ ∀ z : M, ¬ (z ∈ₘ x) := by
  constructor
  · rintro rfl; exact notMem_emptyM
  · intro h; exact extM fun z => ⟨fun hz => (h z hz).elim, fun hz => (notMem_emptyM z hz).elim⟩

lemma ne_emptyM_iff {x : M} : x ≠ emptyM M ↔ ∃ z : M, z ∈ₘ x := by
  rw [ne_eq, eq_emptyM_iff]; push Not; rfl

lemma pairM_exists (a b : M) : ∃ p : M, ∀ z : M, z ∈ₘ p ↔ z = a ∨ z = b := by
  have hPair : M ⊨ axPair := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axPair, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_pairF, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc] at hPair
  exact hPair a b

/-- Unordered pair `{a, b}ₘ` inside `M`. -/
noncomputable def pairM (a b : M) : M :=
  Classical.choose (pairM_exists a b)

@[simp]
lemma mem_pairM {a b z : M} : z ∈ₘ pairM a b ↔ z = a ∨ z = b :=
  Classical.choose_spec (pairM_exists a b) z

lemma defFn2_pairM : DefFn2 M (pairM (M := M)) := by
  apply Def3.iff_of_equiv (R := fun a b p => ∀ z, z ∈ₘ p ↔ z = a ∨ z = b)
  · intro a b p
    exact ⟨fun h => extM fun z => mem_pairM.trans (h z).symm,
           fun h z => h ▸ mem_pairM⟩
  · exact Def3.iff_of_equiv (fun a b p => by simp) (Def3.of_formula (pairF 2 0 1))

/-- Singleton `{a}ₘ` inside `M`. -/
noncomputable def singM (a : M) : M := pairM a a

@[simp]
lemma mem_singM {a z : M} : z ∈ₘ singM a ↔ z = a := by
  simp [singM]

lemma singM_inj {a b : M} (h : singM a = singM b) : a = b := by
  have ha : a ∈ₘ singM b := h ▸ mem_singM.mpr rfl
  exact mem_singM.mp ha

lemma defFn1_singM : DefFn1 M (singM (M := M)) := by
  apply Def2.iff_of_equiv (R := fun a s => ∀ z, z ∈ₘ s ↔ z = a)
  · intro a s
    exact ⟨fun h => extM fun z => mem_singM.trans (h z).symm,
           fun h z => h ▸ mem_singM⟩
  · exact Def2.iff_of_equiv (fun a s => by simp) (Def2.of_formula (singF 1 0))

lemma mem_irreflM (x : M) : ¬ (x ∈ₘ x) := by
  intro hxx
  obtain ⟨y, hys, hy_disj⟩ := regM (x := singM x) ⟨x, mem_singM.mpr rfl⟩
  have hyx : y = x := mem_singM.mp hys
  subst hyx
  exact hy_disj y hxx hys

lemma mem_asymmM {x y : M} (hxy : x ∈ₘ y) : ¬ (y ∈ₘ x) := by
  intro hyx
  obtain ⟨z, hzp, hz_disj⟩ := regM (x := pairM x y) ⟨x, mem_pairM.mpr (Or.inl rfl)⟩
  rcases mem_pairM.mp hzp with rfl | rfl
  · exact hz_disj y hyx (mem_pairM.mpr (Or.inr rfl))
  · exact hz_disj x hxy (mem_pairM.mpr (Or.inl rfl))

lemma sUnionM_exists (x : M) : ∃ u : M, ∀ z : M, z ∈ₘ u ↔ ∃ y : M, y ∈ₘ x ∧ z ∈ₘ y := by
  have hUn : M ⊨ axUnion := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axUnion, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_memF, realize_bexF,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hUn
  exact hUn x

/-- Union `⋃ₘ x` inside `M`. -/
noncomputable def sUnionM (x : M) : M :=
  Classical.choose (sUnionM_exists x)

@[simp]
lemma mem_sUnionM {x z : M} : z ∈ₘ sUnionM x ↔ ∃ y : M, y ∈ₘ x ∧ z ∈ₘ y :=
  Classical.choose_spec (sUnionM_exists x) z

lemma defFn1_sUnionM : DefFn1 M (sUnionM (M := M)) := by
  apply Def2.iff_of_equiv (R := fun x u => ∀ z, z ∈ₘ u ↔ ∃ y, y ∈ₘ x ∧ z ∈ₘ y)
  · intro x u
    exact ⟨fun h => extM fun z => mem_sUnionM.trans (h z).symm,
           fun h z => h ▸ mem_sUnionM⟩
  · apply Def2.all_of_def3
    have hl : Def3 M (fun _ u z => z ∈ₘ u) := Def3.of_def2_12 Def2.mem.swap
    have hr : Def3 M (fun x _ z => ∃ y, y ∈ₘ x ∧ z ∈ₘ y) := by
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 ∧ xs 2 ∈ₘ xs 3) :=
        (Definable.mem 3 0).and (Definable.mem 2 3)
      exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
    exact hl.iff hr

/-- Binary union `x ∪ₘ y` inside `M`. -/
noncomputable def unionM (x y : M) : M := sUnionM (pairM x y)

/-- The binary union in the model. -/
scoped infixl:65 " ∪ₘ " => unionM

@[simp]
lemma mem_unionM {x y z : M} : z ∈ₘ (x ∪ₘ y) ↔ z ∈ₘ x ∨ z ∈ₘ y := by
  simp only [unionM, mem_sUnionM, mem_pairM]
  constructor
  · rintro ⟨w, rfl | rfl, hz⟩ <;> [exact Or.inl hz; exact Or.inr hz]
  · rintro (hz | hz)
    · exact ⟨x, Or.inl rfl, hz⟩
    · exact ⟨y, Or.inr rfl, hz⟩

lemma defFn2_unionM : DefFn2 M (unionM (M := M)) := by
  apply Def3.iff_of_equiv (R := fun x y u => ∀ z, z ∈ₘ u ↔ z ∈ₘ x ∨ z ∈ₘ y)
  · intro x y u
    exact ⟨fun h => extM fun z => mem_unionM.trans (h z).symm,
           fun h z => h ▸ mem_unionM⟩
  · have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ xs 0 ∨ xs 3 ∈ₘ xs 1) :=
      (Definable.mem 3 2).iff ((Definable.mem 3 0).or (Definable.mem 3 1))
    exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h4)

/-- Insertion `insertM a x = {a}ₘ ∪ₘ x` inside `M`. -/
noncomputable def insertM (a x : M) : M := singM a ∪ₘ x

@[simp]
lemma mem_insertM {a x z : M} : z ∈ₘ insertM a x ↔ z = a ∨ z ∈ₘ x := by
  simp [insertM]

lemma defFn2_insertM : DefFn2 M (insertM (M := M)) := by
  apply Def3.iff_of_equiv (R := fun a x u => ∀ z, z ∈ₘ u ↔ z = a ∨ z ∈ₘ x)
  · intro a x u
    exact ⟨fun h => extM fun z => mem_insertM.trans (h z).symm,
           fun h z => h ▸ mem_insertM⟩
  · have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ xs 3 = xs 0 ∨ xs 3 ∈ₘ xs 1) :=
      (Definable.mem 3 2).iff ((Definable.eq 3 0).or (Definable.mem 3 1))
    exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h4)

lemma powersetM_exists (x : M) : ∃ p : M, ∀ y : M, y ∈ₘ p ↔ y ⊆ₘ x := by
  have hPow : M ⊨ axPower := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axPower, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_memF, realize_subF,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hPow
  exact hPow x

/-- Power set `𝒫ₘ x` inside `M`. -/
noncomputable def powersetM (x : M) : M :=
  Classical.choose (powersetM_exists x)

@[simp]
lemma mem_powersetM {x y : M} : y ∈ₘ powersetM x ↔ y ⊆ₘ x :=
  Classical.choose_spec (powersetM_exists x) y

lemma defFn1_powersetM : DefFn1 M (powersetM (M := M)) := by
  apply Def2.iff_of_equiv (R := fun x p => ∀ y, y ∈ₘ p ↔ y ⊆ₘ x)
  · intro x p
    exact ⟨fun h => extM fun y => mem_powersetM.trans (h y).symm,
           fun h y => h ▸ mem_powersetM⟩
  · apply Def2.all_of_def3
    exact (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 def2_subM.swap)

/-- Separation `{x ∈ₘ A | P x}` inside `M` given `hP : Def1 M P`. -/
noncomputable def sepM (A : M) {P : M → Prop} (hP : Def1 M P) : M :=
  Classical.choose (sep_exists hP A)

@[simp]
lemma mem_sepM {A : M} {P : M → Prop} (hP : Def1 M P) {x : M} :
    x ∈ₘ sepM A hP ↔ x ∈ₘ A ∧ P x :=
  Classical.choose_spec (sep_exists hP A) x

lemma sepM_sub {A : M} {P : M → Prop} (hP : Def1 M P) : sepM A hP ⊆ₘ A :=
  fun _ hx => (mem_sepM hP).mp hx |>.1

/-- Replacement `{y | ∃ x ∈ₘ A, R x y}` inside `M` given functional `hR : Def2 M R`. -/
noncomputable def repM (A : M) {R : M → M → Prop} (hR : Def2 M R)
    (hfunc : ∀ x : M, x ∈ₘ A → ∀ y₁ y₂ : M, R x y₁ → R x y₂ → y₁ = y₂) : M :=
  Classical.choose (rep_exists hR A hfunc)

@[simp]
lemma mem_repM {A : M} {R : M → M → Prop} (hR : Def2 M R)
    (hfunc : ∀ x : M, x ∈ₘ A → ∀ y₁ y₂ : M, R x y₁ → R x y₂ → y₁ = y₂) {y : M} :
    y ∈ₘ repM A hR hfunc ↔ ∃ x : M, x ∈ₘ A ∧ R x y :=
  Classical.choose_spec (rep_exists hR A hfunc) y

/-- Direct image `{f x | x ∈ₘ A}` inside `M` given `hf : DefFn1 M f`. -/
noncomputable def imageM (A : M) {f : M → M} (hf : DefFn1 M f) : M :=
  Classical.choose (image_exists hf A)

@[simp]
lemma mem_imageM {A : M} {f : M → M} (hf : DefFn1 M f) {y : M} :
    y ∈ₘ imageM A hf ↔ ∃ x : M, x ∈ₘ A ∧ f x = y :=
  Classical.choose_spec (image_exists hf A) y

/-- Binary intersection `x ∩ₘ y` inside `M`. -/
noncomputable def interM (x y : M) : M :=
  sepM x (Def1.mem_const y)

/-- The binary intersection in the model. -/
scoped infixl:70 " ∩ₘ " => interM

@[simp]
lemma mem_interM {x y z : M} : z ∈ₘ (x ∩ₘ y) ↔ z ∈ₘ x ∧ z ∈ₘ y :=
  mem_sepM (Def1.mem_const y)

/-- Set difference `x \ₘ y` inside `M`. -/
noncomputable def sdiffM (x y : M) : M :=
  sepM x (Def1.mem_const y).not

/-- The set difference in the model. -/
scoped infixl:65 " \\ₘ " => sdiffM

@[simp]
lemma mem_sdiffM {x y z : M} : z ∈ₘ (x \ₘ y) ↔ z ∈ₘ x ∧ ¬ (z ∈ₘ y) :=
  mem_sepM (Def1.mem_const y).not

lemma defFn2_interM : DefFn2 M (interM (M := M)) := by
  apply Def3.iff_of_equiv (R := fun x y u => ∀ z, z ∈ₘ u ↔ z ∈ₘ x ∧ z ∈ₘ y)
  · intro x y u
    exact ⟨fun h => extM fun z => mem_interM.trans (h z).symm, fun h z => h ▸ mem_interM⟩
  · have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ xs 0 ∧ xs 3 ∈ₘ xs 1) :=
      (Definable.mem 3 2).iff ((Definable.mem 3 0).and (Definable.mem 3 1))
    exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h4)

lemma defFn2_sdiffM : DefFn2 M (sdiffM (M := M)) := by
  apply Def3.iff_of_equiv (R := fun x y u => ∀ z, z ∈ₘ u ↔ z ∈ₘ x ∧ ¬ (z ∈ₘ y))
  · intro x y u
    exact ⟨fun h => extM fun z => mem_sdiffM.trans (h z).symm, fun h z => h ▸ mem_sdiffM⟩
  · have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ xs 0 ∧ ¬ (xs 3 ∈ₘ xs 1)) :=
      (Definable.mem 3 2).iff ((Definable.mem 3 0).and (Definable.mem 3 1).not)
    exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h4)

/-! ### 2. Kuratowski Ordered Pairs, Products, Relations, and Functions -/

/-- Kuratowski ordered pair `⟨a, b⟩ₘ = {{a}ₘ, {a, b}ₘ}ₘ` inside `M`. -/
noncomputable def opairM (a b : M) : M :=
  pairM (singM a) (pairM a b)

lemma opairM_inj {a₁ b₁ a₂ b₂ : M} (h : opairM a₁ b₁ = opairM a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hs1 : singM a₁ ∈ₘ opairM a₂ b₂ := h ▸ mem_pairM.mpr (Or.inl rfl)
  have hp1 : pairM a₁ b₁ ∈ₘ opairM a₂ b₂ := h ▸ mem_pairM.mpr (Or.inr rfl)
  have hp2 : pairM a₂ b₂ ∈ₘ opairM a₁ b₁ := h.symm ▸ mem_pairM.mpr (Or.inr rfl)
  have ha : a₁ = a₂ := by
    rcases mem_pairM.mp hs1 with h1 | h1
    · exact singM_inj h1
    · have : a₂ ∈ₘ singM a₁ := h1 ▸ mem_pairM.mpr (Or.inl rfl)
      exact (mem_singM.mp this).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases mem_pairM.mp hp1 with h1 | h1
  · have hb1 : b₁ = a₁ := mem_singM.mp (h1 ▸ mem_pairM.mpr (Or.inr rfl))
    subst hb1
    rcases mem_pairM.mp hp2 with h2 | h2
    · exact (mem_singM.mp (h2 ▸ mem_pairM.mpr (Or.inr rfl))).symm
    · have : b₂ ∈ₘ pairM b₁ b₁ := h2 ▸ mem_pairM.mpr (Or.inr rfl)
      rcases mem_pairM.mp this with rfl | rfl <;> rfl
  · have : b₁ ∈ₘ pairM a₁ b₂ := h1 ▸ mem_pairM.mpr (Or.inr rfl)
    rcases mem_pairM.mp this with rfl | h2
    · have : b₂ ∈ₘ pairM b₁ b₁ := h1.symm ▸ mem_pairM.mpr (Or.inr rfl)
      rcases mem_pairM.mp this with rfl | rfl <;> rfl
    · exact h2

lemma realize_opairF_iff {n : ℕ} (p a b : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (opairF p a b).Realize v xs ↔ xs p = opairM (xs a) (xs b) := by
  rw [realize_opairF]
  constructor
  · rintro ⟨s₁, s₂, h₁, h₂, h₃⟩
    have hs₁ : s₁ = singM (xs a) := extM fun z => (h₁ z).trans mem_singM.symm
    have hs₂ : s₂ = pairM (xs a) (xs b) := extM fun z => (h₂ z).trans mem_pairM.symm
    subst hs₁ hs₂
    exact extM fun z => (h₃ z).trans mem_pairM.symm
  · rintro heq
    refine ⟨singM (xs a), pairM (xs a) (xs b), fun _ => mem_singM, fun _ => mem_pairM,
      fun _ => heq ▸ mem_pairM⟩

lemma realize_memOpairF_iff {n : ℕ} (r a b : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (memOpairF r a b).Realize v xs ↔ opairM (xs a) (xs b) ∈ₘ xs r := by
  simp only [memOpairF, realize_bexF, realize_opairF_iff, z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro h; exact ⟨opairM (xs a) (xs b), h, rfl⟩

lemma defFn2_opairM : DefFn2 M (opairM (M := M)) :=
  Def3.iff_of_equiv (fun a b p => by
    have := realize_opairF_iff (M := M) (n := 3) 2 0 1 Empty.elim ![a, b, p]
    simpa [eq_comm] using this) (Def3.of_formula (opairF 2 0 1))

lemma def3_mem_opairM : Def3 M (fun r a b => opairM a b ∈ₘ r) :=
  Def3.iff_of_equiv (fun r a b => by
    have := realize_memOpairF_iff (M := M) (n := 3) 0 1 2 Empty.elim ![r, a, b]
    simpa using this) (Def3.of_formula (memOpairF 0 1 2))

lemma def1_prodM_pred (A B : M) :
    Def1 M (fun p => ∃ a : M, ∃ b : M, a ∈ₘ A ∧ b ∈ₘ B ∧ opairM a b = p) := by
  have hop : Def3 M (fun p a b => opairM a b = p) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM)
  exact Def1.ex_of_def2 <| Def2.ex_of_def3 <|
    (Def3.of_def1_1 (Def1.mem_const A)).and
      ((Def3.of_def1_2 (Def1.mem_const B)).and hop)

/-- Cartesian product `A ×ₘ B` inside `M` (as a subset of `𝒫ₘ (𝒫ₘ (A ∪ₘ B))`). -/
noncomputable def prodM (A B : M) : M :=
  sepM (powersetM (powersetM (A ∪ₘ B))) (def1_prodM_pred A B)

/-- The Cartesian product in the model. -/
scoped infixr:70 " ×ₘ " => prodM

@[simp]
lemma mem_prodM {A B p : M} :
    p ∈ₘ (A ×ₘ B) ↔ ∃ a : M, a ∈ₘ A ∧ ∃ b : M, b ∈ₘ B ∧ p = opairM a b := by
  simp only [prodM, mem_sepM, mem_powersetM]
  constructor
  · rintro ⟨_, a, b, ha, hb, heq⟩
    exact ⟨a, ha, b, hb, heq.symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨?_, a, b, ha, hb, rfl⟩
    intro s hs
    rw [mem_powersetM]
    rcases mem_pairM.mp hs with rfl | rfl
    · intro z hz
      rw [mem_singM.mp hz]
      exact mem_unionM.mpr (Or.inl ha)
    · intro z hz
      rcases mem_pairM.mp hz with rfl | rfl
      · exact mem_unionM.mpr (Or.inl ha)
      · exact mem_unionM.mpr (Or.inr hb)

lemma opairM_mem_prodM {A B a b : M} : opairM a b ∈ₘ (A ×ₘ B) ↔ a ∈ₘ A ∧ b ∈ₘ B := by
  rw [mem_prodM]
  constructor
  · rintro ⟨a', ha', b', hb', heq⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma def1_domM_pred (r : M) : Def1 M (fun a => ∃ b : M, opairM a b ∈ₘ r) := by
  have h3 : Def3 M (fun a b r' => opairM a b ∈ₘ r') :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)
  exact Def1.ex_of_def2 (Def2.of_def3_third r h3)

/-- Domain of a relation `r`: `{a ∈ₘ ⋃ₘ (⋃ₘ r) | ∃ b, ⟨a, b⟩ₘ ∈ₘ r}`. -/
noncomputable def domM (r : M) : M :=
  sepM (sUnionM (sUnionM r)) (def1_domM_pred r)

@[simp]
lemma mem_domM {r a : M} : a ∈ₘ domM r ↔ ∃ b : M, opairM a b ∈ₘ r := by
  simp only [domM, mem_sepM, mem_sUnionM]
  constructor
  · exact fun h => h.2
  · rintro ⟨b, hb⟩
    refine ⟨⟨singM a, ⟨opairM a b, hb, mem_pairM.mpr (Or.inl rfl)⟩, mem_singM.mpr rfl⟩, b, hb⟩

lemma def1_ranM_pred (r : M) : Def1 M (fun b => ∃ a : M, opairM a b ∈ₘ r) := by
  have h3 : Def3 M (fun b a r' => opairM a b ∈ₘ r') :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 1, 0] : Fin 3 → Fin 3)) def3_mem_opairM)
  exact Def1.ex_of_def2 (Def2.of_def3_third r h3)

/-- Range of a relation `r`: `{b ∈ₘ ⋃ₘ (⋃ₘ r) | ∃ a, ⟨a, b⟩ₘ ∈ₘ r}`. -/
noncomputable def ranM (r : M) : M :=
  sepM (sUnionM (sUnionM r)) (def1_ranM_pred r)

@[simp]
lemma mem_ranM {r b : M} : b ∈ₘ ranM r ↔ ∃ a : M, opairM a b ∈ₘ r := by
  simp only [ranM, mem_sepM, mem_sUnionM]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, ha⟩
    refine ⟨⟨pairM a b, ⟨opairM a b, ha, mem_pairM.mpr (Or.inr rfl)⟩, mem_pairM.mpr (Or.inr rfl)⟩,
      a, ha⟩

lemma defFn1_domM : DefFn1 M (domM (M := M)) := by
  apply Def2.iff_of_equiv (R := fun r d => ∀ a, a ∈ₘ d ↔ ∃ b, opairM a b ∈ₘ r)
  · intro r d
    exact ⟨fun h => extM fun a => mem_domM.trans (h a).symm, fun h a => h ▸ mem_domM⟩
  · apply Def2.all_of_def3
    have hl : Def3 M (fun _ d a => a ∈ₘ d) := Def3.of_def2_12 Def2.mem.swap
    have hr : Def3 M (fun r _ a => ∃ b, opairM a b ∈ₘ r) := by
      have h4 : Definable M (fun xs : Fin 4 → M => opairM (xs 2) (xs 3) ∈ₘ xs 0) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 4)) def3_mem_opairM)
      exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
    exact hl.iff hr

lemma defFn1_ranM : DefFn1 M (ranM (M := M)) := by
  apply Def2.iff_of_equiv (R := fun r d => ∀ b, b ∈ₘ d ↔ ∃ a, opairM a b ∈ₘ r)
  · intro r d
    exact ⟨fun h => extM fun b => mem_ranM.trans (h b).symm, fun h b => h ▸ mem_ranM⟩
  · apply Def2.all_of_def3
    have hl : Def3 M (fun _ d b => b ∈ₘ d) := Def3.of_def2_12 Def2.mem.swap
    have hr : Def3 M (fun r _ b => ∃ a, opairM a b ∈ₘ r) := by
      have h4 : Definable M (fun xs : Fin 4 → M => opairM (xs 3) (xs 2) ∈ₘ xs 0) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) def3_mem_opairM)
      exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
    exact hl.iff hr

/-- `IsFuncM f X Y`: `f` is a function from `X` to `Y` inside `M`. -/
def IsFuncM (f X Y : M) : Prop :=
  (f ⊆ₘ (X ×ₘ Y)) ∧
  ∀ a : M, a ∈ₘ X → ∃ b : M, b ∈ₘ Y ∧ opairM a b ∈ₘ f ∧
    ∀ b' : M, opairM a b' ∈ₘ f → b' = b

lemma realize_isFuncF_iff {n : ℕ} (f X Y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isFuncF f X Y).Realize v xs ↔ IsFuncM (xs f) (xs X) (xs Y) := by
  simp only [isFuncF, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_opairF_iff,
    realize_memOpairF_iff, realize_eqF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc,
    IsFuncM, SubM, mem_prodM]

lemma def3_isFuncM : Def3 M (IsFuncM (M := M)) :=
  Def3.iff_of_equiv (fun f X Y => by
    have := realize_isFuncF_iff (M := M) (n := 3) 0 1 2 Empty.elim ![f, X, Y]
    simpa using this) (Def3.of_formula (isFuncF 0 1 2))

open scoped Classical in
/-- Function application `f ⬝ₘ a` inside `M` (returns `∅ₘ` if not uniquely defined). -/
noncomputable def appM (f a : M) : M :=
  if h : ∃ b : M, opairM a b ∈ₘ f ∧ ∀ b' : M, opairM a b' ∈ₘ f → b' = b then
    Classical.choose h
  else emptyM M

/-- The value of an internal function at an argument. -/
scoped infixl:80 " ⬝ₘ " => appM

lemma appM_eq_of_mem {f X Y a b : M} (hf : IsFuncM f X Y) (hab : opairM a b ∈ₘ f) :
    (f ⬝ₘ a) = b := by
  classical
  have ha : a ∈ₘ X := (opairM_mem_prodM.mp (hf.1 _ hab)).1
  obtain ⟨b₀, _, hb₀, huniq⟩ := hf.2 a ha
  have hb_eq : b = b₀ := huniq b hab
  subst hb_eq
  have hex : ∃ y : M, opairM a y ∈ₘ f ∧ ∀ y' : M, opairM a y' ∈ₘ f → y' = y :=
    ⟨b, hb₀, huniq⟩
  dsimp only [appM]
  simp only [hex, ↓reduceDIte]
  exact huniq _ (Classical.choose_spec hex).1

lemma opairM_appM_mem {f X Y a : M} (hf : IsFuncM f X Y) (ha : a ∈ₘ X) :
    opairM a (f ⬝ₘ a) ∈ₘ f := by
  obtain ⟨b, _, hab, _⟩ := hf.2 a ha
  rwa [appM_eq_of_mem hf hab]

lemma appM_mem {f X Y a : M} (hf : IsFuncM f X Y) (ha : a ∈ₘ X) :
    (f ⬝ₘ a) ∈ₘ Y :=
  (opairM_mem_prodM.mp (hf.1 _ (opairM_appM_mem hf ha))).2

lemma mem_func_iff {f X Y a b : M} (hf : IsFuncM f X Y) (ha : a ∈ₘ X) :
    opairM a b ∈ₘ f ↔ (f ⬝ₘ a) = b :=
  ⟨appM_eq_of_mem hf, fun h => h ▸ opairM_appM_mem hf ha⟩

lemma func_extM {f g X Y₁ Y₂ : M} (hf : IsFuncM f X Y₁) (hg : IsFuncM g X Y₂)
    (h : ∀ a : M, a ∈ₘ X → (f ⬝ₘ a) = (g ⬝ₘ a)) : f = g := by
  apply extM
  intro p
  constructor
  · intro hpf
    rcases mem_prodM.mp (hf.1 p hpf) with ⟨a, ha, b, _, rfl⟩
    have hb : (f ⬝ₘ a) = b := appM_eq_of_mem hf hpf
    rw [← hb, h a ha]
    exact opairM_appM_mem hg ha
  · intro hpg
    rcases mem_prodM.mp (hg.1 p hpg) with ⟨a, ha, b, _, rfl⟩
    have hb : (g ⬝ₘ a) = b := appM_eq_of_mem hg hpg
    rw [← hb, ← h a ha]
    exact opairM_appM_mem hf ha

lemma defFn2_appM : DefFn2 M (appM (M := M)) := by
  classical
  have huniq : Def3 M (fun f a b => opairM a b ∈ₘ f ∧ ∀ b', opairM a b' ∈ₘ f → b' = b) := by
    have h1 : Def3 M (fun f a b => opairM a b ∈ₘ f) := def3_mem_opairM
    have h2 : Def3 M (fun f a b => ∀ b', opairM a b' ∈ₘ f → b' = b) := by
      have h4 : Definable M (fun xs : Fin 4 → M => opairM (xs 1) (xs 3) ∈ₘ xs 0 → xs 3 = xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) def3_mem_opairM)).imp
          (Definable.eq 3 2)
      exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h4)
    exact h1.and h2
  have hex : Def2 M (fun f a => ∃ b, opairM a b ∈ₘ f ∧ ∀ b', opairM a b' ∈ₘ f → b' = b) :=
    Def2.ex_of_def3 huniq
  apply Def3.iff_of_equiv
    (R := fun f a y =>
      (opairM a y ∈ₘ f ∧ ∀ b', opairM a b' ∈ₘ f → b' = y) ∨
      ((¬ ∃ b, opairM a b ∈ₘ f ∧ ∀ b', opairM a b' ∈ₘ f → b' = b) ∧ y = emptyM M))
  · intro f a y
    dsimp only [appM]
    split_ifs with h
    · constructor
      · rintro (hy | ⟨hnot, _⟩)
        · exact hy.2 _ (Classical.choose_spec h).1
        · exact (hnot h).elim
      · rintro rfl
        exact Or.inl (Classical.choose_spec h)
    · constructor
      · rintro (hy | ⟨_, rfl⟩)
        · exact (h ⟨y, hy⟩).elim
        · rfl
      · rintro rfl
        exact Or.inr ⟨h, rfl⟩
  · exact huniq.or ((Def3.of_def2_01 hex.not).and (Def3.of_def1_2 (Def1.eq_const (emptyM M))))

lemma def1_funsM_pred (X Y : M) : Def1 M (fun f => IsFuncM f X Y) := by
  have h3 : Def3 M (fun f Y' X' => IsFuncM f X' Y') :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) def3_isFuncM)
  exact Def1.of_def2_right Y (Def2.of_def3_third X h3)

/-- Function space `funsM X Y` = `{f ∈ₘ 𝒫ₘ (X ×ₘ Y) | IsFuncM f X Y}` inside `M`. -/
noncomputable def funsM (X Y : M) : M :=
  sepM (powersetM (X ×ₘ Y)) (def1_funsM_pred X Y)

@[simp]
lemma mem_funsM {X Y f : M} : f ∈ₘ funsM X Y ↔ IsFuncM f X Y := by
  simp only [funsM, mem_sepM, mem_powersetM]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma def1_restrictM_pred (A : M) :
    Def1 M (fun p => ∃ a : M, ∃ b : M, a ∈ₘ A ∧ opairM a b = p) := by
  have hop : Def3 M (fun p a b => opairM a b = p) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM)
  exact Def1.ex_of_def2 <| Def2.ex_of_def3 <|
    (Def3.of_def1_1 (Def1.mem_const A)).and hop

/-- Restriction of a function/relation `f` to domain `A`. -/
noncomputable def restrictM (f A : M) : M :=
  sepM f (def1_restrictM_pred A)

@[simp]
lemma mem_restrictM {f A p : M} :
    p ∈ₘ restrictM f A ↔ p ∈ₘ f ∧ ∃ a : M, a ∈ₘ A ∧ ∃ b : M, p = opairM a b := by
  simp only [restrictM, mem_sepM]
  constructor
  · rintro ⟨hpf, a, b, ha, heq⟩; exact ⟨hpf, a, ha, b, heq.symm⟩
  · rintro ⟨hpf, a, ha, b, rfl⟩; exact ⟨hpf, a, b, ha, rfl⟩

lemma isFuncM_restrict {f X Y A : M} (hf : IsFuncM f X Y) (hAX : A ⊆ₘ X) :
    IsFuncM (restrictM f A) A Y := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases mem_restrictM.mp hp with ⟨hpf, a, ha, b, rfl⟩
    exact opairM_mem_prodM.mpr ⟨ha, (opairM_mem_prodM.mp (hf.1 _ hpf)).2⟩
  · intro a ha
    obtain ⟨b, hbY, hab, huniq⟩ := hf.2 a (hAX a ha)
    refine ⟨b, hbY, mem_restrictM.mpr ⟨hab, a, ha, b, rfl⟩, fun b' hb' =>
      huniq b' (mem_restrictM.mp hb').1⟩

lemma appM_restrict {f X Y A a : M} (hf : IsFuncM f X Y) (hAX : A ⊆ₘ X) (ha : a ∈ₘ A) :
    (restrictM f A ⬝ₘ a) = (f ⬝ₘ a) := by
  apply appM_eq_of_mem (isFuncM_restrict hf hAX)
  exact mem_restrictM.mpr ⟨opairM_appM_mem hf (hAX a ha), a, ha, f ⬝ₘ a, rfl⟩

lemma defFn2_restrictM : DefFn2 M (restrictM (M := M)) := by
  apply Def3.iff_of_equiv
    (R := fun f A r => ∀ p, p ∈ₘ r ↔ p ∈ₘ f ∧ ∃ a, a ∈ₘ A ∧ ∃ b, opairM a b = p)
  · intro f A r
    constructor
    · intro h
      apply extM
      intro p
      rw [mem_restrictM, h p]
      exact and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ =>
        exists_congr fun b => eq_comm
    · intro h p
      rw [← h, mem_restrictM]
      exact and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ =>
        exists_congr fun b => eq_comm
  · have h6 : Definable M (fun xs : Fin 6 → M => opairM (xs 4) (xs 5) = xs 3) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![4, 5, 3] : Fin 3 → Fin 6)) defFn2_opairM)
    have h5_ex : Definable M (fun xs : Fin 5 → M => ∃ b, opairM (xs 4) b = xs 3) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h6)
    have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ xs 1 ∧ ∃ b, opairM (xs 4) b = xs 3) :=
      (Definable.mem 4 1).and h5_ex
    have h4_ex : Definable M (fun xs : Fin 4 → M => ∃ a, a ∈ₘ xs 1 ∧ ∃ b, opairM a b = xs 3) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ xs 3 ∈ₘ xs 0 ∧ ∃ a, a ∈ₘ xs 1 ∧ ∃ b, opairM a b = xs 3) :=
      (Definable.mem 3 2).iff ((Definable.mem 3 0).and h4_ex)
    exact Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h4)

/-- Build a function inside `M` on domain `X` from any definable operation `g : M → M`. -/
noncomputable def mkFuncM (X : M) {g : M → M} (hg : DefFn1 M g) : M :=
  imageM X (f := fun a => opairM a (g a)) (by
    apply Def2.iff_of_equiv (R := fun a p => ∃ b, g a = b ∧ opairM a b = p)
    · intro a p; exact ⟨fun ⟨b, hb, hp⟩ => by dsimp only; rw [hb, hp], fun h => ⟨g a, rfl, h⟩⟩
    · have h1 : Def3 M (fun a _ b => g a = b) := Def3.of_def2_02 hg
      have h2 : Def3 M (fun a p b => opairM a b = p) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_opairM)
      exact Def2.ex_of_def3 (h1.and h2))

@[simp]
lemma mem_mkFuncM {X : M} {g : M → M} (hg : DefFn1 M g) {p : M} :
    p ∈ₘ mkFuncM X hg ↔ ∃ a : M, a ∈ₘ X ∧ opairM a (g a) = p :=
  mem_imageM _

lemma isFuncM_mkFuncM {X Y : M} {g : M → M} (hg : DefFn1 M g)
    (hY : ∀ a : M, a ∈ₘ X → g a ∈ₘ Y) : IsFuncM (mkFuncM X hg) X Y := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases (mem_mkFuncM hg).mp hp with ⟨a, ha, rfl⟩
    exact opairM_mem_prodM.mpr ⟨ha, hY a ha⟩
  · intro a ha
    refine ⟨g a, hY a ha, (mem_mkFuncM hg).mpr ⟨a, ha, rfl⟩, ?_⟩
    intro b' hb'
    rcases (mem_mkFuncM hg).mp hb' with ⟨a', _, heq⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq
    rfl

lemma appM_mkFuncM {X Y : M} {g : M → M} (hg : DefFn1 M g)
    (hY : ∀ a : M, a ∈ₘ X → g a ∈ₘ Y) {a : M} (ha : a ∈ₘ X) :
    (mkFuncM X hg ⬝ₘ a) = g a :=
  appM_eq_of_mem (isFuncM_mkFuncM hg hY) ((mem_mkFuncM hg).mpr ⟨a, ha, rfl⟩)

/-- `IsInjM f X Y`: `f` is an injection from `X` to `Y` inside `M`. -/
def IsInjM (f X Y : M) : Prop :=
  IsFuncM f X Y ∧ ∀ a₁ : M, a₁ ∈ₘ X → ∀ a₂ : M, a₂ ∈ₘ X → (f ⬝ₘ a₁) = (f ⬝ₘ a₂) → a₁ = a₂

/-- `IsBijM f X Y`: `f` is a bijection from `X` to `Y` inside `M`. -/
def IsBijM (f X Y : M) : Prop :=
  IsInjM f X Y ∧ ∀ b : M, b ∈ₘ Y → ∃ a : M, a ∈ₘ X ∧ (f ⬝ₘ a) = b

lemma realize_isInjF_iff {n : ℕ} (f X Y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isInjF f X Y).Realize v xs ↔ IsInjM (xs f) (xs X) (xs Y) := by
  simp only [isInjF, BoundedFormula.realize_inf, realize_isFuncF_iff, realize_ballF,
    BoundedFormula.realize_imp, realize_memOpairF_iff, realize_eqF, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc, IsInjM]
  constructor
  · rintro ⟨hf, hinj⟩
    refine ⟨hf, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
    have h₁ : opairM a₁ (xs f ⬝ₘ a₁) ∈ₘ xs f := opairM_appM_mem hf ha₁
    have h₂ : opairM a₂ (xs f ⬝ₘ a₁) ∈ₘ xs f := heq ▸ opairM_appM_mem hf ha₂
    exact hinj a₁ ha₁ a₂ ha₂ (xs f ⬝ₘ a₁) (appM_mem hf ha₁) ⟨h₁, h₂⟩
  · rintro ⟨hf, hinj⟩
    refine ⟨hf, fun a₁ ha₁ a₂ ha₂ y _ ⟨h₁, h₂⟩ => ?_⟩
    exact hinj a₁ ha₁ a₂ ha₂ ((appM_eq_of_mem hf h₁).trans (appM_eq_of_mem hf h₂).symm)

lemma realize_isBijF_iff {n : ℕ} (f X Y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (isBijF f X Y).Realize v xs ↔ IsBijM (xs f) (xs X) (xs Y) := by
  simp only [isBijF, BoundedFormula.realize_inf, realize_isInjF_iff, realize_ballF,
    realize_bexF, realize_memOpairF_iff, z0, z1, Fin.snoc_last, Fin.snoc_castSucc, IsBijM]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨hinj, fun b hb => ?_⟩
    obtain ⟨a, ha, hab⟩ := hsurj b hb
    exact ⟨a, ha, appM_eq_of_mem hinj.1 hab⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨hinj, fun b hb => ?_⟩
    obtain ⟨a, ha, hab⟩ := hsurj b hb
    exact ⟨a, ha, hab ▸ opairM_appM_mem hinj.1 ha⟩

/-- Axiom of Choice inside `M`: every family `F` of nonempty sets admits a choice function `f`
with domain `F` and `f ⬝ₘ A ∈ₘ A` for every `A ∈ₘ F`. -/
theorem choiceM {F : M} (hF : ∀ A : M, A ∈ₘ F → ∃ x : M, x ∈ₘ A) :
    ∃ f : M, IsFuncM f F (sUnionM F) ∧ ∀ A : M, A ∈ₘ F → (f ⬝ₘ A) ∈ₘ A := by
  have hAC : M ⊨ axChoice := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_ballF, realize_bexF, realize_opairF_iff, realize_memOpairF_iff,
    realize_memF, realize_eqF, z0, z1, z2, z3, Fin.snoc_last, Fin.snoc_castSucc] at hAC
  obtain ⟨f, ⟨htot, hsub⟩, huniq⟩ := hAC F hF
  have hfn : IsFuncM f F (sUnionM F) := by
    refine ⟨?_, ?_⟩
    · intro p hpf
      obtain ⟨A, hAF, y, hyA, rfl⟩ := hsub p hpf
      exact opairM_mem_prodM.mpr ⟨hAF, mem_sUnionM.mpr ⟨A, hAF, hyA⟩⟩
    · intro A hAF
      obtain ⟨y, hyA, hAy⟩ := htot A hAF
      exact ⟨y, mem_sUnionM.mpr ⟨A, hAF, hyA⟩, hAy, fun y' hy' => huniq A hAF y' y ⟨hy', hAy⟩⟩
  refine ⟨f, hfn, fun A hAF => ?_⟩
  obtain ⟨y, hyA, hAy⟩ := htot A hAF
  rwa [appM_eq_of_mem hfn hAy]

/-- Identity function on `X` inside `M`. -/
noncomputable def idFuncM (X : M) : M :=
  mkFuncM X (g := id) Def2.eq

lemma isBijM_idFuncM (X : M) : IsBijM (idFuncM X) X X := by
  have hfn : IsFuncM (idFuncM X) X X := isFuncM_mkFuncM Def2.eq fun _ h => h
  refine ⟨⟨hfn, fun a₁ ha₁ a₂ ha₂ h => ?_⟩, fun b hb => ⟨b, hb, ?_⟩⟩
  · simp only [idFuncM] at h
    rwa [appM_mkFuncM Def2.eq (fun _ h => h) ha₁, appM_mkFuncM Def2.eq (fun _ h => h) ha₂] at h
  · exact appM_mkFuncM Def2.eq (fun _ h => h) hb

/-- Composition of two functions `g : Y → Z` and `f : X → Y` inside `M`. -/
noncomputable def compM (g f X : M) : M :=
  mkFuncM X (g := fun a => g ⬝ₘ (f ⬝ₘ a))
    ((DefFn2.fix_left defFn2_appM f).comp (DefFn2.fix_left defFn2_appM g))

lemma isFuncM_compM {f g X Y Z : M} (hf : IsFuncM f X Y) (hg : IsFuncM g Y Z) :
    IsFuncM (compM g f X) X Z :=
  isFuncM_mkFuncM _ fun _ ha => appM_mem hg (appM_mem hf ha)

lemma appM_compM {f g X Y Z a : M} (hf : IsFuncM f X Y) (hg : IsFuncM g Y Z) (ha : a ∈ₘ X) :
    (compM g f X ⬝ₘ a) = (g ⬝ₘ (f ⬝ₘ a)) :=
  appM_mkFuncM _ (fun _ hx => appM_mem hg (appM_mem hf hx)) ha

lemma isInjM_compM {f g X Y Z : M} (hf : IsInjM f X Y) (hg : IsInjM g Y Z) :
    IsInjM (compM g f X) X Z := by
  refine ⟨isFuncM_compM hf.1 hg.1, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
  rw [appM_compM hf.1 hg.1 ha₁, appM_compM hf.1 hg.1 ha₂] at heq
  exact hf.2 a₁ ha₁ a₂ ha₂ (hg.2 _ (appM_mem hf.1 ha₁) _ (appM_mem hf.1 ha₂) heq)

lemma isBijM_compM {f g X Y Z : M} (hf : IsBijM f X Y) (hg : IsBijM g Y Z) :
    IsBijM (compM g f X) X Z := by
  refine ⟨isInjM_compM hf.1 hg.1, fun c hc => ?_⟩
  obtain ⟨b, hb, hgb⟩ := hg.2 c hc
  obtain ⟨a, ha, hfa⟩ := hf.2 b hb
  exact ⟨a, ha, by rw [appM_compM hf.1.1 hg.1.1 ha, hfa, hgb]⟩

lemma def1_invFuncM_pred (f : M) :
    Def1 M (fun p => ∃ y : M, ∃ x : M, opairM y x = p ∧ opairM x y ∈ₘ f) := by
  have hop : Def3 M (fun p y x => opairM y x = p) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM)
  have hmem : Def3 M (fun _ y x => opairM x y ∈ₘ f) := by
    have h3 : Def3 M (fun y x f' => opairM x y ∈ₘ f') :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 1, 0] : Fin 3 → Fin 3)) def3_mem_opairM)
    exact Def3.of_def2_12 (Def2.of_def3_third f h3)
  exact Def1.ex_of_def2 <| Def2.ex_of_def3 (hop.and hmem)

/-- Inverse relation of a bijection `f : X → Y` inside `M`. -/
noncomputable def invFuncM (f Y : M) : M :=
  sepM (Y ×ₘ domM f) (def1_invFuncM_pred f)

lemma isBijM_invFuncM {f X Y : M} (hf : IsBijM f X Y) : IsBijM (invFuncM f Y) Y X := by
  have hmem : ∀ p : M, p ∈ₘ invFuncM f Y ↔ ∃ y : M, y ∈ₘ Y ∧ ∃ x : M, x ∈ₘ X ∧
      p = opairM y x ∧ (f ⬝ₘ x) = y := by
    intro p
    simp only [invFuncM, mem_sepM, mem_prodM, mem_domM]
    constructor
    · rintro ⟨⟨y, hy, x, ⟨_, _⟩, rfl⟩, y', x', heq, hmem'⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      have hxX : x' ∈ₘ X := (opairM_mem_prodM.mp (hf.1.1.1 _ hmem')).1
      exact ⟨y', hy, x', hxX, rfl, appM_eq_of_mem hf.1.1 hmem'⟩
    · rintro ⟨y, hy, x, hx, rfl, hfx⟩
      have hpair : opairM x y ∈ₘ f := hfx ▸ opairM_appM_mem hf.1.1 hx
      exact ⟨⟨y, hy, x, ⟨y, hpair⟩, rfl⟩, y, x, rfl, hpair⟩
  have hfn : IsFuncM (invFuncM f Y) Y X := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases (hmem p).mp hp with ⟨y, hy, x, hx, rfl, _⟩
      exact opairM_mem_prodM.mpr ⟨hy, hx⟩
    · intro y hy
      obtain ⟨x, hx, hfx⟩ := hf.2 y hy
      refine ⟨x, hx, (hmem _).mpr ⟨y, hy, x, hx, rfl, hfx⟩, ?_⟩
      intro x' hx'
      rcases (hmem _).mp hx' with ⟨_, _, _, hx'', heq, hfx'⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      exact hf.1.2 x' hx'' x hx (hfx'.trans hfx.symm)
  refine ⟨⟨hfn, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x₁, hx₁, hfx₁⟩ := hf.2 y₁ hy₁
    obtain ⟨x₂, hx₂, hfx₂⟩ := hf.2 y₂ hy₂
    have hi₁ : (invFuncM f Y ⬝ₘ y₁) = x₁ :=
      appM_eq_of_mem hfn ((hmem _).mpr ⟨y₁, hy₁, x₁, hx₁, rfl, hfx₁⟩)
    have hi₂ : (invFuncM f Y ⬝ₘ y₂) = x₂ :=
      appM_eq_of_mem hfn ((hmem _).mpr ⟨y₂, hy₂, x₂, hx₂, rfl, hfx₂⟩)
    have hx_eq : x₁ = x₂ := hi₁.symm.trans (heq.trans hi₂)
    rw [← hfx₁, ← hfx₂, hx_eq]
  · refine ⟨f ⬝ₘ x, appM_mem hf.1.1 hx, ?_⟩
    exact appM_eq_of_mem hfn ((hmem _).mpr ⟨f ⬝ₘ x, appM_mem hf.1.1 hx, x, hx, rfl, rfl⟩)

end ZFCBasic

end Model
end Erdos1127
