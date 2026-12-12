/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Model.CardinalArith

/-!
# Internal Projections, `ωₘ` Arithmetic, Finite-Set Helpers, and Skolem Hulls in `M ⊨ ZFC`

For an arbitrary first-order model `M ⊨ ZFC`, this module formalizes:

1. **Utility combinators & projections**: `isFuncM_ext`, `fstM` / `sndM`, `defFn2_funsM`,
   `funcImgM`, `cardM_eq_self`, `omegaM_mem_isCardinal`, and `alephOmegaM_isInfCardinal`.
2. **Internal arithmetic on `ωₘ` & finite-set helpers**: `addM`, `doubleM`, `triM`,
   `cantorM` (with injectivity), `exists_surj_of_cardLeM`, `isFiniteM_sUnion_fin`,
   `exists_bound_of_fin_sub_omegaM`, `cardEqM_union_disjoint_fin`, and `ordMinM`.
3. **Skolem-hull metatheory & tuple helpers inside `M`**: `IsOpsClosedM`, `defFn1_hullM`,
   `hullM_finite_support`, `cardLeM_funsM_fin`, `cardLeM_hullM`, and `mkPairTupleM`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127

namespace Model

open ZFCLanguage

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-! ### 0. Small Utility Combinators & Projections -/

lemma isFuncM_ext {f g X Y₁ Y₂ : M} (hf : IsFuncM f X Y₁) (hg : IsFuncM g X Y₂)
    (hpt : ∀ a : M, a ∈ₘ X → (f ⬝ₘ a) = (g ⬝ₘ a)) : f = g := by
  apply extM; intro p
  constructor
  · intro hp
    rcases mem_prodM.mp (hf.1 p hp) with ⟨a, ha, b, _, rfl⟩
    have hb : (f ⬝ₘ a) = b := appM_eq_of_mem hf hp
    rw [← hb, hpt a ha]
    exact opairM_appM_mem hg ha
  · intro hp
    rcases mem_prodM.mp (hg.1 p hp) with ⟨a, ha, b, _, rfl⟩
    have hb : (g ⬝ₘ a) = b := appM_eq_of_mem hg hp
    rw [← hb, ← hpt a ha]
    exact opairM_appM_mem hf ha

lemma appM_invFuncM_left {f X Y a : M} (hf : IsBijM f X Y) (ha : a ∈ₘ X) :
    (invFuncM f Y ⬝ₘ (f ⬝ₘ a)) = a := by
  have hinv := isBijM_invFuncM hf
  have hp : opairM (f ⬝ₘ a) a ∈ₘ invFuncM f Y := by
    refine (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨appM_mem hf.1.1 ha,
      mem_domM.mpr ⟨f ⬝ₘ a, opairM_appM_mem hf.1.1 ha⟩⟩, f ⬝ₘ a, a, rfl, opairM_appM_mem hf.1.1 ha⟩
  exact appM_eq_of_mem hinv.1.1 hp

lemma appM_invFuncM_right {f X Y b : M} (hf : IsBijM f X Y) (hb : b ∈ₘ Y) :
    (f ⬝ₘ (invFuncM f Y ⬝ₘ b)) = b := by
  obtain ⟨a, ha, hfa⟩ := hf.2 b hb
  rw [← hfa, appM_invFuncM_left hf ha]

omit hM in
lemma Def2.of_def3_second (c : M) {R : M → M → M → Prop} (hR : Def3 M R) :
    Def2 M (fun x z => R x c z) := by
  have h3 : Def3 M (fun x z y => R x y z) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) hR)
  exact Def2.of_def3_third c h3

omit hM in
lemma DefFn1.const (c : M) : DefFn1 M (fun _ : M => c) :=
  (Def2.of_def1_right (Def1.eq_const c)).iff_of_equiv fun _ _ => eq_comm

omit hM in
lemma DefFn1.comp2 {f g : M → M} {h : M → M → M}
    (hf : DefFn1 M f) (hg : DefFn1 M g) (hh : DefFn2 M h) :
    DefFn1 M (fun x => h (f x) (g x)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => f (xs 0) = xs 2 ∧ g (xs 0) = xs 3 ∧ h (xs 2) (xs 3)
    = xs 1) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hf)).and
    ((Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hg)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) hh)))
  have h3 : Def3 M (fun x y a => ∃ b, f x = a ∧ g x = b ∧ h a b = y) :=
    (Definable.ex h4).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      rfl
  exact (Def2.ex_of_def3 h3).iff_of_equiv fun x y =>
    ⟨fun ⟨a, b, ha, hb, hh'⟩ => by rw [← ha, ← hb] at hh'; exact hh',
     fun heq => ⟨f x, g x, rfl, rfl, heq⟩⟩

omit hM in
lemma DefFn2.diag_fn {h : M → M → M} (hh : DefFn2 M h) : DefFn1 M (fun x => h x x) :=
  Definable.iff_of_equiv (fun xs => by simp)
    (Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) hh)

omit hM in
lemma DefFn1.eq_self {f : M → M} (hf : DefFn1 M f) : Def1 M (fun x => f x = x) :=
  Definable.iff_of_equiv (fun xs => by simp)
    (Definable.reindex (g := (![0, 0] : Fin 2 → Fin 1)) hf)

omit hM in
lemma DefFn1.eq_fn {f g : M → M} (hf : DefFn1 M f) (hg : DefFn1 M g) :
    Def1 M (fun x => f x = g x) :=
  (Def1.ex_of_def2 (hf.and hg)).iff_of_equiv fun x =>
    ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨g x, h, rfl⟩⟩

/-- First projection of a Kuratowski ordered pair (`emptyM M` if not a pair). -/
noncomputable def fstM (p : M) : M :=
  open Classical in
  if h : ∃ a b : M, p = opairM a b then Classical.choose h else emptyM M

/-- Second projection of a Kuratowski ordered pair (`emptyM M` if not a pair). -/
noncomputable def sndM (p : M) : M :=
  open Classical in
  if h : ∃ b a : M, p = opairM a b then Classical.choose h else emptyM M

@[simp]
lemma fstM_opairM (a b : M) : fstM (opairM a b) = a := by
  dsimp only [fstM]
  have h : ∃ a' b' : M, opairM a b = opairM a' b' := ⟨a, b, rfl⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨b', hb'⟩ := Classical.choose_spec h
  exact (opairM_inj hb').1.symm

@[simp]
lemma sndM_opairM (a b : M) : sndM (opairM a b) = b := by
  dsimp only [sndM]
  have h : ∃ b' a' : M, opairM a b = opairM a' b' := ⟨b, a, rfl⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨a', ha'⟩ := Classical.choose_spec h
  exact (opairM_inj ha').2.symm

lemma defFn1_fstM : DefFn1 M (fstM (M := M)) := by
  have hrel : Def2 M (fun p a => ∃ b : M, opairM a b = p) :=
    Def2.ex_of_def3 (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM))
  have hex : Def1 M (fun p => ∃ a : M, ∃ b : M, opairM a b = p) := Def1.ex_of_def2 hrel
  refine (hrel.or ((Def2.of_def1_left hex.not).and
    (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun p a => ?_
  dsimp only [fstM]
  by_cases h : ∃ a' b' : M, p = opairM a' b'
  · simp only [h, ↓reduceDIte]
    obtain ⟨b₀, hb₀⟩ := Classical.choose_spec h
    constructor
    · rintro (⟨b, hba⟩ | ⟨hnot, _⟩)
      · exact (opairM_inj (hb₀.symm.trans hba.symm)).1
      · exact (hnot ⟨Classical.choose h, b₀, hb₀.symm⟩).elim
    · rintro rfl; exact Or.inl ⟨b₀, hb₀.symm⟩
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (⟨b, hba⟩ | ⟨_, ha0⟩)
      · exact (h ⟨a, b, hba.symm⟩).elim
      · exact ha0.symm
    · rintro rfl; exact Or.inr ⟨fun ⟨a', b', hab⟩ => h ⟨a', b', hab.symm⟩, rfl⟩

lemma defFn1_sndM : DefFn1 M (sndM (M := M)) := by
  have hrel : Def2 M (fun p b => ∃ a : M, opairM a b = p) :=
    Def2.ex_of_def3 (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 1, 0] : Fin 3 → Fin 3)) defFn2_opairM))
  have hex : Def1 M (fun p => ∃ b : M, ∃ a : M, opairM a b = p) := Def1.ex_of_def2 hrel
  refine (hrel.or ((Def2.of_def1_left hex.not).and
    (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun p b => ?_
  dsimp only [sndM]
  by_cases h : ∃ b' a' : M, p = opairM a' b'
  · simp only [h, ↓reduceDIte]
    obtain ⟨a₀, ha₀⟩ := Classical.choose_spec h
    constructor
    · rintro (⟨a, hab⟩ | ⟨hnot, _⟩)
      · exact (opairM_inj (ha₀.symm.trans hab.symm)).2
      · exact (hnot ⟨Classical.choose h, a₀, ha₀.symm⟩).elim
    · rintro rfl; exact Or.inl ⟨a₀, ha₀.symm⟩
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (⟨a, hab⟩ | ⟨_, hb0⟩)
      · exact (h ⟨b, a, hab.symm⟩).elim
      · exact hb0.symm
    · rintro rfl; exact Or.inr ⟨fun ⟨b', a', hab⟩ => h ⟨b', a', hab.symm⟩, rfl⟩

lemma defFn2_funsM : DefFn2 M (funsM (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ IsFuncM (xs 3) (xs 0) (xs 1)) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).iff
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 0, 1] : Fin 3 → Fin 4)) def3_isFuncM))
  exact (Definable.all h4).iff_of_equiv fun xs => by
    exact ⟨fun h => extM fun f => mem_funsM.trans (h f).symm,
           fun h f => by change f ∈ₘ xs 2 ↔ IsFuncM f (xs 0) (xs 1); rw [← h]; exact mem_funsM⟩

/-- Direct image `funcImgM f A = {f ⬝ₘ a | a ∈ₘ A}` of a set `A` under an internal function `f`. -/
noncomputable def funcImgM (f A : M) : M :=
  imageM A (DefFn2.fix_left defFn2_appM f)

@[simp]
lemma mem_funcImgM {f A y : M} :
    y ∈ₘ funcImgM f A ↔ ∃ a : M, a ∈ₘ A ∧ (f ⬝ₘ a) = y :=
  mem_imageM _

lemma defFn2_funcImgM : DefFn2 M (funcImgM (M := M)) := by
  have h5 : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 1 ∧ (ys 0 ⬝ₘ ys 4) = ys 3) :=
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem)).and
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := (![0, 4, 3] : Fin 3 → Fin 5)) defFn2_appM))
  have h4_rhs : Definable M (fun xs : Fin 4 → M => ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = xs 3) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 2 ↔ ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) =
    xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).iff h4_rhs
  exact (Definable.all h4).iff_of_equiv fun xs => by
    exact ⟨fun h => extM fun y => mem_funcImgM.trans (h y).symm,
           fun h y => by change y ∈ₘ xs 2 ↔ ∃ a, a ∈ₘ xs 1 ∧ (xs 0 ⬝ₘ a) = y; rw [← h]; exact
             mem_funcImgM⟩

lemma zero_mem_of_ne_empty {α : M} (hα : IsOrdinalM α) (hne : α ≠ emptyM M) :
    emptyM M ∈ₘ α := by
  rcases ord_trichotomy isOrdinalM_empty hα with h | h | h
  · exact h
  · exact (hne h.symm).elim
  · exact (notMem_emptyM _ h).elim

lemma cardM_eq_self {κ : M} (hκ : IsCardinalM κ) : cardM κ = κ := by
  have h1 : CardEqM (cardM κ) κ := cardM_cardEq κ
  rcases ord_trichotomy (cardM_isCardinal κ).1 hκ.1 with hlt | heq | hgt
  · exact (hκ.2 (cardM κ) hlt h1).elim
  · exact heq
  · exact ((cardM_isCardinal κ).2 κ hgt (cardEqM_symm h1)).elim

lemma omegaM_mem_isCardinal {n : M} (hn : n ∈ₘ omegaM M) : IsCardinalM n := by
  classical
  have hP : Def1 M (fun k => IsCardinalM k) := def1_isCardinalM
  refine omegaM_ind hP ⟨isOrdinalM_empty, fun β hβ _ => (notMem_emptyM β hβ).elim⟩
    (fun k hk ih => ⟨isOrdinalM_succ ih.1, fun β hβ hbij => ?_⟩) n hn
  have hle : CardLeM (succOrdM k) k := by
    have hβk : β ⊆ₘ k := by
      rcases mem_succOrdM.mp hβ with hβeq | hβk
      · rw [hβeq]; exact subM_refl k
      · exact ih.1.1 β hβk
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hbij)) (cardLeM_of_subM hβk)
  obtain ⟨f, hf⟩ := hle
  -- `k` is a cardinal, and if `k = ∅ₘ` then `succOrdM ∅ₘ` has `∅ₘ` mapping into `∅ₘ`, impossible.
  rcases ord_cases ih.1 with hk0 | ⟨m, hm_ord, hkm⟩ | hlim
  · exact notMem_emptyM _ (hk0 ▸ appM_mem hf.1 (mem_succOrdM.mpr (Or.inl rfl)))
  -- Swap `f ⬝ₘ k` with `m` inside `k = succOrdM m` to obtain an injection `k → m`, contradicting
  -- `ih`!
  · set y := f ⬝ₘ k
    have hyk : y ∈ₘ k := appM_mem hf.1 (mem_succOrdM.mpr (Or.inl rfl))
    have hmk : m ∈ₘ k := hkm ▸ mem_succOrdM.mpr (Or.inl rfl)
    let g : M → M := fun x => if (f ⬝ₘ x) = m then y else f ⬝ₘ x
    have hg_def : DefFn1 M g := by
      have h1 : Def2 M (fun x z => (f ⬝ₘ x) = m ∧ z = y) :=
        (Def2.of_def1_left (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const m))).and
          (Def2.of_def1_right (Def1.eq_const y))
      have h2 : Def2 M (fun x z => ¬ ((f ⬝ₘ x) = m) ∧ (f ⬝ₘ x) = z) :=
        (Def2.of_def1_left (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const m)).not).and
          (DefFn2.fix_left defFn2_appM f)
      refine (h1.or h2).iff_of_equiv fun x z => ?_
      dsimp only [g]
      by_cases hx : (f ⬝ₘ x) = m <;> simp [hx, eq_comm]
    have hg_mem : ∀ x : M, x ∈ₘ k → g x ∈ₘ m := by
      intro x hxk
      dsimp only [g]
      have hxk' : x ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hxk)
      have hfx_ne_y : (f ⬝ₘ x) ≠ y := fun h =>
        mem_irreflM k (hf.2 x hxk' k (mem_succOrdM.mpr (Or.inl rfl)) h ▸ hxk)
      split_ifs with hfxm
      · have hym : y ≠ m := fun h => hfx_ne_y (hfxm.trans h.symm)
        rcases mem_succOrdM.mp (hkm ▸ hyk) with heq | hlt
        · exact (hym heq).elim
        · exact hlt
      · rcases mem_succOrdM.mp (hkm ▸ appM_mem hf.1 hxk') with heq | hlt
        · exact (hfxm heq).elim
        · exact hlt
    have hg_inj : CardLeM k m := by
      refine ⟨mkFuncM k hg_def, isFuncM_mkFuncM hg_def hg_mem, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩
      rw [appM_mkFuncM hg_def hg_mem hx₁, appM_mkFuncM hg_def hg_mem hx₂] at heq
      have hx₁' : x₁ ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hx₁)
      have hx₂' : x₂ ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hx₂)
      dsimp only [g] at heq
      by_cases h1 : (f ⬝ₘ x₁) = m <;> by_cases h2 : (f ⬝ₘ x₂) = m <;> simp only [h1, h2,
        ↓reduceIte] at heq
      · exact hf.2 x₁ hx₁' x₂ hx₂' (h1.trans h2.symm)
      · exact (mem_irreflM k (hf.2 x₂ hx₂' k (mem_succOrdM.mpr (Or.inl rfl)) heq.symm ▸ hx₂)).elim
      · exact (mem_irreflM k (hf.2 x₁ hx₁' k (mem_succOrdM.mpr (Or.inl rfl)) heq ▸ hx₁)).elim
      · exact hf.2 x₁ hx₁' x₂ hx₂' heq
    exact not_cardLeM_of_ord_lt ih hmk hg_inj
  · exact (omegaM_minimal hk hlim).elim

lemma alephOmegaM_isInfCardinal : IsInfCardinalM (alephOmegaM M) := by
  refine ⟨⟨alephOmegaM_isOrdinal, fun β hβ hbij => ?_⟩, ?_⟩
  · rcases mem_alephOmegaM_iff.mp hβ with ⟨n, hn, hβn⟩
    have hcard_n : IsCardinalM (alephSeqM M ⬝ₘ n) := alephSeqM_isCardinal hn
    have hle1 : CardLeM (alephOmegaM M) β := cardLeM_of_cardEqM (cardEqM_symm hbij)
    have hle2 : CardLeM (alephSeqM M ⬝ₘ n) (alephOmegaM M) :=
      cardLeM_of_subM (alephOmegaM_isOrdinal.1 _ (alephSeqM_mem_alephOmegaM hn))
    exact not_cardLeM_of_ord_lt hcard_n hβn (cardLeM_trans hle2 hle1)
  · exact alephOmegaM_isOrdinal.1 (omegaM M) (alephSeqM_zero (M := M) ▸ alephSeqM_mem_alephOmegaM
    mem_omegaM_zero)

/-! ### 1. Internal `ωₘ` Arithmetic & Finite-Set Helpers -/

/-- For each `a : M`, the internal function `n ↦ a + n` on `ωₘ`. -/
lemma addFuncM_exists (a : M) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧
      (F ⬝ₘ emptyM M) = a ∧
      ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ succOrdM n) = succOrdM (F ⬝ₘ n) :=
  omega_rec a defFn1_succOrdM

/-- The internal graph of addition on the natural numbers. -/
noncomputable def addFuncM (a : M) : M :=
  Classical.choose (addFuncM_exists a)

lemma addFuncM_isFunc (a : M) : IsFuncM (addFuncM a) (omegaM M) (ranM (addFuncM a)) :=
  (Classical.choose_spec (addFuncM_exists a)).1

lemma addFuncM_zero (a : M) : (addFuncM a ⬝ₘ emptyM M) = a :=
  (Classical.choose_spec (addFuncM_exists a)).2.1

lemma addFuncM_succ (a : M) {n : M} (hn : n ∈ₘ omegaM M) :
    (addFuncM a ⬝ₘ succOrdM n) = succOrdM (addFuncM a ⬝ₘ n) :=
  (Classical.choose_spec (addFuncM_exists a)).2.2 n hn

lemma addFuncM_unique {a F : M}
    (hF : IsFuncM F (omegaM M) (ranM F))
    (h0 : (F ⬝ₘ emptyM M) = a)
    (hs : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ succOrdM n) = succOrdM (F ⬝ₘ n)) :
    F = addFuncM a := by
  have hP : Def1 M (fun n => (F ⬝ₘ n) = (addFuncM a ⬝ₘ n)) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_appM F) (DefFn2.fix_left defFn2_appM (addFuncM a))
  have hpt : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) = (addFuncM a ⬝ₘ n) := by
    refine omegaM_ind hP ?_ (fun n hn ih => ?_)
    · rw [h0, addFuncM_zero]
    · rw [hs n hn, addFuncM_succ a hn, ih]
  exact isFuncM_ext hF (addFuncM_isFunc a) hpt

/-- Internal addition `addM a b` for `b ∈ₘ ωₘ`. -/
noncomputable def addM (a b : M) : M :=
  addFuncM a ⬝ₘ b

lemma addM_zero (a : M) : addM a (emptyM M) = a := addFuncM_zero a

lemma addM_succ (a : M) {n : M} (hn : n ∈ₘ omegaM M) :
    addM a (succOrdM n) = succOrdM (addM a n) := addFuncM_succ a hn

lemma defFn1_addFuncM : DefFn1 M (addFuncM (M := M)) := by
  have h1 : Def1 M (fun F => IsFuncM F (omegaM M) (ranM F)) :=
    (Def1.ex_of_def2 (defFn1_ranM.and
      (Def2.of_def3_second (omegaM M) def3_isFuncM))).iff_of_equiv fun F =>
      ⟨fun ⟨R, hR, hf⟩ => hR ▸ hf, fun h => ⟨ranM F, rfl, h⟩⟩
  have h2 : Def2 M (fun a F => (F ⬝ₘ emptyM M) = a) :=
    (Def2.of_def3_second (emptyM M) defFn2_appM).swap
  have h3 : Def1 M (fun F => ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ succOrdM n) = succOrdM (F ⬝ₘ n)) := by
    apply Def1.all_of_def2
    have hLHS : DefFn2 M (fun F n => F ⬝ₘ succOrdM n) := by
      have h4 : Definable M (fun xs : Fin 4 → M => succOrdM (xs 1) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) =
        xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_succOrdM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) defFn2_appM))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨s, hs, ha⟩ => hs ▸ ha, fun h => ⟨succOrdM (xs 1), rfl, h⟩⟩
    have hRHS : DefFn2 M (fun F n => succOrdM (F ⬝ₘ n)) := by
      have h4 : Definable M (fun xs : Fin 4 → M => (xs 0 ⬝ₘ xs 1) = xs 3 ∧ succOrdM (xs 3) =
        xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_appM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) defFn1_succOrdM))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, hv, hs⟩ => hv ▸ hs, fun h => ⟨xs 0 ⬝ₘ xs 1, rfl, h⟩⟩
    have heq : Def2 M (fun F n => (F ⬝ₘ succOrdM n) = succOrdM (F ⬝ₘ n)) :=
      (Def2.ex_of_def3 (hLHS.and hRHS)).iff_of_equiv fun F n =>
        ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨succOrdM (F ⬝ₘ n), h, rfl⟩⟩
    exact (Def2.of_def1_right (Def1.mem_const (omegaM M))).imp heq
  refine ((Def2.of_def1_right h1).and (h2.and (Def2.of_def1_right h3))).iff_of_equiv fun a F => ?_
  exact ⟨fun ⟨hF, h0, hs⟩ => (addFuncM_unique hF h0 hs).symm,
         fun h => h ▸ ⟨addFuncM_isFunc a, addFuncM_zero a, fun _ hn => addFuncM_succ a hn⟩⟩

lemma defFn2_addM : DefFn2 M (addM (M := M)) := by
  have h4 : Definable M (fun xs : Fin 4 → M => addFuncM (xs 0) = xs 3 ∧ (xs 3 ⬝ₘ xs 1) = xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_addFuncM)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 1, 2] : Fin 3 → Fin 4)) defFn2_appM))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨F, hF, ha⟩ => by rw [← hF] at ha; exact ha, fun h => ⟨addFuncM (xs 0), rfl, h⟩⟩

lemma addM_mem_omegaM {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    addM a b ∈ₘ omegaM M := by
  have hP : Def1 M (fun n => addM a n ∈ₘ omegaM M) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_addM a) (Def1.mem_const (omegaM M))
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) b hb
  · rwa [addM_zero]
  · rw [addM_succ a hn]; exact mem_omegaM_succ ih

lemma addM_zero_left {b : M} (hb : b ∈ₘ omegaM M) : addM (emptyM M) b = b := by
  have hP : Def1 M (fun n => addM (emptyM M) n = n) :=
    (DefFn2.fix_left defFn2_addM (emptyM M)).eq_self
  refine omegaM_ind hP (addM_zero _) (fun n hn ih => ?_) b hb
  rw [addM_succ _ hn, ih]

lemma addM_succ_left {a b : M} (hb : b ∈ₘ omegaM M) :
    addM (succOrdM a) b = succOrdM (addM a b) := by
  have hP : Def1 M (fun n => addM (succOrdM a) n = succOrdM (addM a n)) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_addM (succOrdM a))
      (DefFn1.comp (DefFn2.fix_left defFn2_addM a) defFn1_succOrdM)
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) b hb
  · rw [addM_zero, addM_zero]
  · rw [addM_succ _ hn, addM_succ _ hn, ih]

lemma addM_comm {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    addM a b = addM b a := by
  have hP : Def1 M (fun n => addM a n = addM n a) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_addM a) (DefFn2.fix_right defFn2_addM a)
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) b hb
  · rw [addM_zero, addM_zero_left ha]
  · rw [addM_succ a hn, addM_succ_left ha, ih]

lemma addM_assoc {a b c : M} (hb : b ∈ₘ omegaM M) (hc : c ∈ₘ omegaM M) :
    addM (addM a b) c = addM a (addM b c) := by
  have hP : Def1 M (fun n => addM (addM a b) n = addM a (addM b n)) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_addM (addM a b))
      (DefFn1.comp (DefFn2.fix_left defFn2_addM b) (DefFn2.fix_left defFn2_addM a))
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) c hc
  · rw [addM_zero, addM_zero]
  · rw [addM_succ _ hn, addM_succ b hn, addM_succ a (addM_mem_omegaM hb hn), ih]

lemma addM_le_right {a b : M} (_ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    a ⊆ₘ addM a b := by
  have hP : Def1 M (fun n => a ⊆ₘ addM a n) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_addM a) (Def1.of_def2_left a def2_subM)
  refine omegaM_ind hP ?_ (fun n hn ih => ?_) b hb
  · rw [addM_zero]; exact subM_refl a
  · rw [addM_succ a hn]; exact subM_trans ih (fun _ hz => mem_succOrdM.mpr (Or.inr hz))

lemma addM_le_left {a b : M} (ha : a ∈ₘ omegaM M) (hb : b ∈ₘ omegaM M) :
    b ⊆ₘ addM a b := by
  rw [addM_comm ha hb]; exact addM_le_right hb ha

lemma addM_lt_addM_left {a b₁ b₂ : M} (_ha : a ∈ₘ omegaM M)
    (_hb₁ : b₁ ∈ₘ omegaM M) (hb₂ : b₂ ∈ₘ omegaM M) (hlt : b₁ ∈ₘ b₂) :
    addM a b₁ ∈ₘ addM a b₂ := by
  have hP : Def1 M (fun n => b₁ ∈ₘ n → addM a b₁ ∈ₘ addM a n) :=
    (Def1.of_def2_left b₁ Def2.mem).imp
      (Def1.comp_fn (DefFn2.fix_left defFn2_addM a) (Def1.of_def2_left (addM a b₁) Def2.mem))
  refine omegaM_ind hP (fun h0 => (notMem_emptyM _ h0).elim) (fun n hn ih hlt' => ?_) b₂ hb₂ hlt
  rw [addM_succ a hn, mem_succOrdM]
  rcases mem_succOrdM.mp hlt' with rfl | hlt''
  · exact Or.inl rfl
  · exact Or.inr (ih hlt'')

lemma addM_cancel_left {a b₁ b₂ : M} (ha : a ∈ₘ omegaM M)
    (hb₁ : b₁ ∈ₘ omegaM M) (hb₂ : b₂ ∈ₘ omegaM M) (heq : addM a b₁ = addM a b₂) :
    b₁ = b₂ := by
  rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hb₁)
    (isOrdinalM_mem omegaM_isOrdinal hb₂) with hlt | rfl | hgt
  · exact (mem_irreflM _ (heq ▸ addM_lt_addM_left ha hb₁ hb₂ hlt)).elim
  · rfl
  · exact (mem_irreflM _ (heq.symm ▸ addM_lt_addM_left ha hb₂ hb₁ hgt)).elim

lemma addM_cancel_right {a₁ a₂ b : M} (ha₁ : a₁ ∈ₘ omegaM M) (ha₂ : a₂ ∈ₘ omegaM M)
    (hb : b ∈ₘ omegaM M) (heq : addM a₁ b = addM a₂ b) :
    a₁ = a₂ := by
  rw [addM_comm ha₁ hb, addM_comm ha₂ hb] at heq
  exact addM_cancel_left hb ha₁ ha₂ heq

/-- Internal doubling `doubleM n = n + n` on `ωₘ`. -/
noncomputable def doubleM (n : M) : M := addM n n

lemma doubleM_zero : doubleM (emptyM M) = emptyM M := addM_zero _

lemma doubleM_succ {n : M} (hn : n ∈ₘ omegaM M) :
    doubleM (succOrdM n) = succOrdM (succOrdM (doubleM n)) := by
  rw [doubleM, addM_succ _ hn, addM_succ_left hn, doubleM]

lemma doubleM_mem_omegaM {n : M} (hn : n ∈ₘ omegaM M) : doubleM n ∈ₘ omegaM M :=
  addM_mem_omegaM hn hn

lemma defFn1_doubleM : DefFn1 M (doubleM (M := M)) :=
  DefFn2.diag_fn (h := addM) defFn2_addM

lemma two_succ_le_next {i j : M} (_hi : i ∈ₘ omegaM M) (hj : j ∈ₘ omegaM M) (hij : i ∈ₘ j) :
    succOrdM (succOrdM (doubleM i)) ⊆ₘ succOrdM (doubleM j) := by
  have hP : Def1 M (fun n => i ∈ₘ n → succOrdM (succOrdM (doubleM i)) ⊆ₘ succOrdM (doubleM n)) :=
    (Def1.of_def2_left i Def2.mem).imp
      (Def1.comp_fn (DefFn1.comp defFn1_doubleM defFn1_succOrdM)
        (Def1.of_def2_left (succOrdM (succOrdM (doubleM i))) def2_subM))
  refine omegaM_ind hP (fun h0 => (notMem_emptyM _ h0).elim) (fun n hn ih hlt => ?_) j hj hij
  rw [doubleM_succ hn]
  rcases mem_succOrdM.mp hlt with rfl | hin
  · exact fun _ hz => mem_succOrdM.mpr (Or.inr hz)
  · exact subM_trans (ih hin) (fun _ hz => mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inr hz))))

/-- Internal triangular numbers `triM n = 0 + 1 + ... + n` on `ωₘ`. -/
lemma triFuncM_exists :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧
      (F ⬝ₘ emptyM M) = opairM (emptyM M) (emptyM M) ∧
      ∀ n : M, n ∈ₘ omegaM M →
        (F ⬝ₘ succOrdM n) = opairM (succOrdM (fstM (F ⬝ₘ n)))
          (addM (sndM (F ⬝ₘ n)) (succOrdM (fstM (F ⬝ₘ n)))) := by
  let step : M → M := fun p => opairM (succOrdM (fstM p)) (addM (sndM p) (succOrdM (fstM p)))
  have hstep : DefFn1 M step := by
    have hf1 : DefFn1 M (fun p => succOrdM (fstM p)) := DefFn1.comp defFn1_fstM defFn1_succOrdM
    have hf2 : DefFn1 M (fun p => addM (sndM p) (succOrdM (fstM p))) :=
      DefFn1.comp2 defFn1_sndM hf1 defFn2_addM
    exact DefFn1.comp2 hf1 hf2 defFn2_opairM
  exact omega_rec (opairM (emptyM M) (emptyM M)) hstep

/-- The triangular number of an internal natural number. -/
noncomputable def triM (n : M) : M :=
  sndM (Classical.choose (triFuncM_exists (M := M)) ⬝ₘ n)

lemma triM_fst {n : M} (hn : n ∈ₘ omegaM M) :
    fstM (Classical.choose (triFuncM_exists (M := M)) ⬝ₘ n) = n := by
  set F := Classical.choose (triFuncM_exists (M := M))
  have hspec := Classical.choose_spec (triFuncM_exists (M := M))
  have hP : Def1 M (fun k => fstM (F ⬝ₘ k) = k) :=
    (DefFn1.comp (DefFn2.fix_left defFn2_appM F) defFn1_fstM).eq_self
  refine omegaM_ind hP ?_ (fun k hk ih => ?_) n hn
  · rw [hspec.2.1, fstM_opairM]
  · rw [hspec.2.2 k hk, fstM_opairM, ih]

lemma triM_zero : triM (emptyM M) = emptyM M := by
  have hspec := Classical.choose_spec (triFuncM_exists (M := M))
  rw [triM, hspec.2.1, sndM_opairM]

lemma triM_succ {n : M} (hn : n ∈ₘ omegaM M) :
    triM (succOrdM n) = addM (triM n) (succOrdM n) := by
  have hspec := Classical.choose_spec (triFuncM_exists (M := M))
  rw [triM, hspec.2.2 n hn, sndM_opairM, triM_fst hn, triM]

lemma defFn1_triM : DefFn1 M (triM (M := M)) :=
  DefFn1.comp (f := fun n => Classical.choose (triFuncM_exists (M := M)) ⬝ₘ n)
    (DefFn2.fix_left defFn2_appM (Classical.choose (triFuncM_exists (M := M)))) defFn1_sndM

lemma triM_mem_omegaM {n : M} (hn : n ∈ₘ omegaM M) : triM n ∈ₘ omegaM M := by
  have hP : Def1 M (fun k => triM k ∈ₘ omegaM M) :=
    Def1.comp_fn defFn1_triM (Def1.mem_const (omegaM M))
  refine omegaM_ind hP ?_ (fun k hk ih => ?_) n hn
  · rw [triM_zero]; exact mem_omegaM_zero
  · rw [triM_succ hk]; exact addM_mem_omegaM ih (mem_omegaM_succ hk)

lemma triM_mono {m n : M} (hm : m ∈ₘ omegaM M) (hn : n ∈ₘ omegaM M) (hmn : m ⊆ₘ n) :
    triM m ⊆ₘ triM n := by
  have hP : Def1 M (fun k => m ⊆ₘ k → triM m ⊆ₘ triM k) :=
    (Def1.of_def2_left m def2_subM).imp
      (Def1.comp_fn defFn1_triM (Def1.of_def2_left (triM m) def2_subM))
  refine omegaM_ind hP (fun h0 => ?_) (fun k hk ih hsub => ?_) n hn hmn
  · have hm0 : m = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM z (h0 z hz)
    rw [hm0]; exact subM_refl _
  · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm)
      (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hk))).mp hsub with hlt | rfl
    · rw [triM_succ hk]
      have hmk : m ⊆ₘ k := by
        rcases mem_succOrdM.mp hlt with rfl | hmk
        · exact subM_refl m
        · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 m hmk
      exact subM_trans (ih hmk) (addM_le_right (triM_mem_omegaM hk) (mem_omegaM_succ hk))
    · exact subM_refl _

/-- Internal Cantor pairing `cantorM i k = k + triM (i + k)` on `ωₘ ×ₘ ωₘ`. -/
noncomputable def cantorM (i k : M) : M :=
  addM k (triM (addM i k))

lemma defFn2_cantorM : DefFn2 M (cantorM (M := M)) := by
  have h1 : DefFn2 M (fun i k => triM (addM i k)) := by
    have h4 : Definable M (fun xs : Fin 4 → M => addM (xs 0) (xs 1) = xs 3 ∧ triM (xs 3) = xs 2) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_addM)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) defFn1_triM))
    exact (Definable.ex h4).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨s, hs, ht⟩ => by rw [← hs] at ht; exact ht, fun h => ⟨addM (xs 0) (xs 1), rfl, h⟩⟩
  have h4 : Definable M (fun xs : Fin 4 → M => triM (addM (xs 0) (xs 1)) = xs 3 ∧ addM (xs 1)
    (xs 3) = xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) h1)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 3, 2] : Fin 3 → Fin 4)) defFn2_addM))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨t, ht, ha⟩ => by rw [← ht] at ha; exact ha,
           fun h => ⟨triM (addM (xs 0) (xs 1)), rfl, h⟩⟩

lemma cantorM_mem_omegaM {i k : M} (hi : i ∈ₘ omegaM M) (hk : k ∈ₘ omegaM M) :
    cantorM i k ∈ₘ omegaM M :=
  addM_mem_omegaM hk (triM_mem_omegaM (addM_mem_omegaM hi hk))

lemma cantorM_inj {i₁ k₁ i₂ k₂ : M} (hi₁ : i₁ ∈ₘ omegaM M) (hk₁ : k₁ ∈ₘ omegaM M)
    (hi₂ : i₂ ∈ₘ omegaM M) (hk₂ : k₂ ∈ₘ omegaM M)
    (heq : cantorM i₁ k₁ = cantorM i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  set s₁ := addM i₁ k₁
  set s₂ := addM i₂ k₂
  have hs₁ : s₁ ∈ₘ omegaM M := addM_mem_omegaM hi₁ hk₁
  have hs₂ : s₂ ∈ₘ omegaM M := addM_mem_omegaM hi₂ hk₂
  have hle_lt : ∀ a b : M, a ∈ₘ omegaM M → b ∈ₘ omegaM M →
      addM b (triM (addM a b)) ∈ₘ triM (succOrdM (addM a b)) := by
    intro a b ha hb
    set s := addM a b
    have hs : s ∈ₘ omegaM M := addM_mem_omegaM ha hb
    rw [addM_comm hb (triM_mem_omegaM hs), triM_succ hs]
    have hlt : b ∈ₘ succOrdM s := by
      rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hb)
        (isOrdinalM_mem omegaM_isOrdinal hs)).mp (addM_le_left ha hb) with h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
    exact addM_lt_addM_left (triM_mem_omegaM hs) hb (mem_omegaM_succ hs) hlt
  have hs_eq : s₁ = s₂ := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hs₁)
      (isOrdinalM_mem omegaM_isOrdinal hs₂) with hlt | heqs | hgt
    · exfalso
      have hsucc_le : succOrdM s₁ ⊆ₘ s₂ := by
        intro z hz
        rcases mem_succOrdM.mp hz with rfl | hzs
        · exact hlt
        · exact (isOrdinalM_mem omegaM_isOrdinal hs₂).1 s₁ hlt z hzs
      have h1 : cantorM i₁ k₁ ∈ₘ triM (succOrdM s₁) := hle_lt i₁ k₁ hi₁ hk₁
      have h2 : triM (succOrdM s₁) ⊆ₘ triM s₂ := triM_mono (mem_omegaM_succ hs₁) hs₂ hsucc_le
      have h3 : triM s₂ ⊆ₘ cantorM i₂ k₂ := addM_le_left hk₂ (triM_mem_omegaM hs₂)
      exact mem_irreflM _ (heq ▸ h3 _ (h2 _ h1))
    · exact heqs
    · exfalso
      have hsucc_le : succOrdM s₂ ⊆ₘ s₁ := by
        intro z hz
        rcases mem_succOrdM.mp hz with rfl | hzs
        · exact hgt
        · exact (isOrdinalM_mem omegaM_isOrdinal hs₁).1 s₂ hgt z hzs
      have h1 : cantorM i₂ k₂ ∈ₘ triM (succOrdM s₂) := hle_lt i₂ k₂ hi₂ hk₂
      have h2 : triM (succOrdM s₂) ⊆ₘ triM s₁ := triM_mono (mem_omegaM_succ hs₂) hs₁ hsucc_le
      have h3 : triM s₁ ⊆ₘ cantorM i₁ k₁ := addM_le_left hk₁ (triM_mem_omegaM hs₁)
      exact mem_irreflM _ (heq.symm ▸ h3 _ (h2 _ h1))
  have hk_eq : k₁ = k₂ := by
    have h' : addM k₁ (triM s₁) = addM k₂ (triM s₁) := by
      dsimp only [cantorM] at heq
      rw [show addM i₂ k₂ = s₁ from hs_eq.symm] at heq
      exact heq
    exact addM_cancel_right hk₁ hk₂ (triM_mem_omegaM hs₁) h'
  have hi_eq : i₁ = i₂ := by
    dsimp only [s₁, s₂] at hs_eq
    rw [hk_eq] at hs_eq
    exact addM_cancel_right hi₁ hi₂ hk₂ hs_eq
  exact ⟨hi_eq, hk_eq⟩

/-- Every nonempty set `Y` with `CardLeM Y X` admits a surjection `f : X → Y`. -/
lemma exists_surj_of_cardLeM {X Y : M} (hYX : CardLeM Y X) (hne : ∃ y : M, y ∈ₘ Y) :
    ∃ f : M, IsFuncM f X Y ∧ ∀ y : M, y ∈ₘ Y → ∃ x : M, x ∈ₘ X ∧ (f ⬝ₘ x) = y := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨g, hg⟩ := hYX
  let F : M → M := fun x =>
    if h : ∃ y : M, y ∈ₘ Y ∧ (g ⬝ₘ y) = x then Classical.choose h else y₀
  have hrel : Def2 M (fun x y => y ∈ₘ Y ∧ (g ⬝ₘ y) = x) :=
    (Def2.of_def1_right (Def1.mem_const Y)).and (DefFn2.fix_left defFn2_appM g).swap
  have hF_def : DefFn1 M F := by
    have hex : Def1 M (fun x => ∃ y : M, y ∈ₘ Y ∧ (g ⬝ₘ y) = x) := Def1.ex_of_def2 hrel
    refine (hrel.or ((Def2.of_def1_left hex.not).and
      (Def2.of_def1_right (Def1.eq_const y₀)))).iff_of_equiv fun x z => ?_
    dsimp only [F]
    by_cases h : ∃ y, y ∈ₘ Y ∧ (g ⬝ₘ y) = x
    · simp only [h, ↓reduceDIte]
      have hch := Classical.choose_spec h
      constructor
      · rintro (⟨hzY, hgz⟩ | ⟨hnot, _⟩)
        · exact hg.2 _ hch.1 _ hzY (hch.2.trans hgz.symm)
        · exact (hnot trivial).elim
      · rintro rfl; exact Or.inl hch
    · simp only [h, ↓reduceDIte]
      constructor
      · rintro (⟨hzY, hgz⟩ | ⟨_, hzy⟩)
        · exact (h ⟨z, hzY, hgz⟩).elim
        · exact hzy.symm
      · rintro rfl; exact Or.inr ⟨not_false, rfl⟩
  have hF_mem : ∀ x : M, x ∈ₘ X → F x ∈ₘ Y := by
    intro x _
    dsimp only [F]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hy₀
  refine ⟨mkFuncM X hF_def, isFuncM_mkFuncM hF_def hF_mem, fun y hy => ?_⟩
  refine ⟨g ⬝ₘ y, appM_mem hg.1 hy, ?_⟩
  rw [appM_mkFuncM hF_def hF_mem (appM_mem hg.1 hy)]
  dsimp only [F]
  have hex : ∃ y', y' ∈ₘ Y ∧ (g ⬝ₘ y') = (g ⬝ₘ y) := ⟨y, hy, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hg.2 _ (Classical.choose_spec hex).1 _ hy (Classical.choose_spec hex).2

/-- The union of a finite family of finite sets is finite. -/
lemma isFiniteM_sUnion_fin {I : M} (hI : IsFiniteM I) (hmem : ∀ A : M, A ∈ₘ I → IsFiniteM A) :
    IsFiniteM (sUnionM I) := by
  obtain ⟨n, hn, hbij⟩ := hI
  obtain ⟨f, hf⟩ := cardEqM_symm hbij
  have hP : Def1 M (fun k => ∀ g : M, IsFuncM g k I → IsFiniteM (sUnionM (ranM g))) := by
    apply Def1.all_of_def2
    have h1 : Def2 M (fun k g => IsFuncM g k I) :=
      Def2.of_def3_third I
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) def3_isFuncM))
    have h2 : Def1 M (fun g => IsFiniteM (sUnionM (ranM g))) :=
      Def1.comp_fn (DefFn1.comp defFn1_ranM defFn1_sUnionM) def1_isFiniteM
    exact h1.imp (Def2.of_def1_right h2)
  have hfin : IsFiniteM (sUnionM (ranM f)) := by
    refine omegaM_ind hP (fun g hg0 => ?_) (fun k hk ih g hg' => ?_) n hn f hf.1.1
    · have hrg : sUnionM (ranM g) = emptyM M := by
        apply eq_emptyM_iff.mpr; intro x hx
        rcases mem_sUnionM.mp hx with ⟨A, hA, _⟩
        rcases mem_ranM.mp hA with ⟨a, ha⟩
        exact notMem_emptyM a (opairM_mem_prodM.mp (hg0.1 _ ha)).1
      rw [hrg]; exact isFiniteM_empty
    · have hrest : IsFuncM (restrictM g k) k I :=
        isFuncM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz))
      have hsub_eq : sUnionM (ranM g) = sUnionM (ranM (restrictM g k)) ∪ₘ (g ⬝ₘ k) := by
        apply extM; intro x
        rw [mem_sUnionM, mem_unionM, mem_sUnionM]
        constructor
        · rintro ⟨A, hA, hxA⟩
          rcases mem_ranM.mp hA with ⟨a, ha⟩
          have ha_s : a ∈ₘ succOrdM k := (opairM_mem_prodM.mp (hg'.1 _ ha)).1
          have hga : (g ⬝ₘ a) = A := appM_eq_of_mem hg' ha
          rcases mem_succOrdM.mp ha_s with rfl | hak
          · exact Or.inr (hga.symm ▸ hxA)
          · refine Or.inl ⟨A, mem_ranM.mpr ⟨a, ?_⟩, hxA⟩
            rw [← hga, ← appM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hak]
            exact opairM_appM_mem hrest hak
        · rintro (⟨A, hA, hxA⟩ | hxk)
          · rcases mem_ranM.mp hA with ⟨a, ha⟩
            have hak : a ∈ₘ k := (opairM_mem_prodM.mp (hrest.1 _ ha)).1
            have hga : (restrictM g k ⬝ₘ a) = A := appM_eq_of_mem hrest ha
            rw [appM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hak] at hga
            exact ⟨A, mem_ranM.mpr ⟨a, hga ▸ opairM_appM_mem hg' (mem_succOrdM.mpr (Or.inr hak))⟩,
              hxA⟩
          · exact ⟨g ⬝ₘ k, mem_ranM.mpr ⟨k, opairM_appM_mem hg' (mem_succOrdM.mpr (Or.inl rfl))⟩,
            hxk⟩
      rw [hsub_eq]
      exact isFiniteM_union (ih _ hrest) (hmem _ (appM_mem hg' (mem_succOrdM.mpr (Or.inl rfl))))
  have hran : ranM f = I := by
    apply extM; intro A
    constructor
    · intro hA
      rcases mem_ranM.mp hA with ⟨a, ha⟩
      exact (opairM_mem_prodM.mp (hf.1.1.1 _ ha)).2
    · intro hA
      obtain ⟨a, ha, hfa⟩ := hf.2 A hA
      exact mem_ranM.mpr ⟨a, hfa ▸ opairM_appM_mem hf.1.1 ha⟩
  rwa [hran] at hfin

/-- Every finite subset of `ωₘ` has a strict upper bound in `ωₘ`. -/
lemma exists_bound_of_fin_sub_omegaM {A : M} (hA : A ∈ₘ finSubM (omegaM M)) :
    ∃ N : M, N ∈ₘ omegaM M ∧ ∀ a : M, a ∈ₘ A → a ∈ₘ N := by
  have hAsub : A ⊆ₘ omegaM M := (mem_finSubM.mp hA).1
  have hAfin : IsFiniteM A := (mem_finSubM.mp hA).2
  obtain ⟨k, hk, hbij⟩ := hAfin
  obtain ⟨f, hf⟩ := cardEqM_symm hbij
  have hP : Def1 M (fun n => ∀ g : M, IsFuncM g n (omegaM M) →
      ∃ N : M, N ∈ₘ omegaM M ∧ ∀ a : M, a ∈ₘ n → (g ⬝ₘ a) ∈ₘ N) := by
    apply Def1.all_of_def2
    have h1 : Def2 M (fun n g => IsFuncM g n (omegaM M)) :=
      Def2.of_def3_third (omegaM M)
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) def3_isFuncM))
    have h2 : Def2 M (fun n g => ∃ N, N ∈ₘ omegaM M ∧ ∀ a, a ∈ₘ n → (g ⬝ₘ a) ∈ₘ N) := by
      apply Def2.ex_of_def3
      refine (Def3.of_def1_2 (Def1.mem_const (omegaM M))).and ?_
      have h4_1 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem)
      have h4_2 : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 3) ∈ₘ xs 2) := by
        have h5 : Definable M (fun ys : Fin 5 → M => (ys 1 ⬝ₘ ys 3) = ys 4 ∧ ys 4 ∈ₘ ys 2) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![1, 3, 4] : Fin 3 → Fin 5)) defFn2_appM)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 2] : Fin 2 → Fin 5)) Def2.mem))
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 1 ⬝ₘ xs 3, rfl, h⟩⟩
      exact (Definable.all (h4_1.imp h4_2)).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact h1.imp h2
  have hf_om : IsFuncM f k (omegaM M) :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (hf.1.1.1 p hp) with ⟨a, ha, b, hb, rfl⟩
      exact opairM_mem_prodM.mpr ⟨ha, hAsub b hb⟩,
     fun a ha => by
      obtain ⟨b, hb, hab, huniq⟩ := hf.1.1.2 a ha
      exact ⟨b, hAsub b hb, hab, huniq⟩⟩
  obtain ⟨N, hN, hbd⟩ := omegaM_ind hP
    (fun _ _ => ⟨emptyM M, mem_omegaM_zero, fun a ha => (notMem_emptyM a ha).elim⟩)
    (fun m _hm ih g hg' => by
      obtain ⟨N₁, hN₁, hbd₁⟩ := ih (restrictM g m)
        (isFuncM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz)))
      have hgm : (g ⬝ₘ m) ∈ₘ omegaM M := appM_mem hg' (mem_succOrdM.mpr (Or.inl rfl))
      set N₂ := succOrdM (N₁ ∪ₘ (g ⬝ₘ m))
      have hN₂ : N₂ ∈ₘ omegaM M := by
        rcases ord_union_eq_max (isOrdinalM_mem omegaM_isOrdinal hN₁)
          (isOrdinalM_mem omegaM_isOrdinal hgm) with heq | heq
        · change succOrdM (N₁ ∪ₘ (g ⬝ₘ m)) ∈ₘ omegaM M
          rw [heq]; exact mem_omegaM_succ hN₁
        · change succOrdM (N₁ ∪ₘ (g ⬝ₘ m)) ∈ₘ omegaM M
          rw [heq]; exact mem_omegaM_succ hgm
      refine ⟨N₂, hN₂, fun a ha => ?_⟩
      rcases mem_succOrdM.mp ha with h_eq | ham
      · rw [h_eq]
        rcases ord_union_eq_max (isOrdinalM_mem omegaM_isOrdinal hN₁)
          (isOrdinalM_mem omegaM_isOrdinal hgm) with heq | heq
        · change (g ⬝ₘ m) ∈ₘ succOrdM (N₁ ∪ₘ (g ⬝ₘ m))
          rw [heq, mem_succOrdM]
          have hsub : (g ⬝ₘ m) ⊆ₘ N₁ := fun z hz => heq ▸ mem_unionM.mpr (Or.inr hz)
          rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hgm)
            (isOrdinalM_mem omegaM_isOrdinal hN₁)).mp hsub with hlt | heq'
          · exact Or.inr hlt
          · exact Or.inl heq'
        · change (g ⬝ₘ m) ∈ₘ succOrdM (N₁ ∪ₘ (g ⬝ₘ m))
          rw [heq]; exact mem_succOrdM.mpr (Or.inl rfl)
      · have hga : (g ⬝ₘ a) ∈ₘ N₁ := by
          rw [← appM_restrict hg' (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) ham]
          exact hbd₁ a ham
        exact mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inl hga)))) k hk f hf_om
  refine ⟨N, hN, fun a ha => ?_⟩
  obtain ⟨j, hj, hfj⟩ := hf.2 a ha
  exact hfj ▸ hbd j hj

/-- Disjoint union of finite sets of sizes `k, m ∈ₘ ωₘ` has size `addM k m`. -/
lemma cardEqM_union_disjoint_fin {A B k m : M} (hk : k ∈ₘ omegaM M) (hm : m ∈ₘ omegaM M)
    (hA : CardEqM A k) (hB : CardEqM B m) (hdisj : ∀ x : M, x ∈ₘ A → ¬ (x ∈ₘ B)) :
    CardEqM (A ∪ₘ B) (addM k m) := by
  classical
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  let h : M → M := fun x => if x ∈ₘ A then f ⬝ₘ x else addM k (g ⬝ₘ x)
  have hh_def : DefFn1 M h := by
    have h1 : Def2 M (fun x y => x ∈ₘ A ∧ (f ⬝ₘ x) = y) :=
      (Def2.of_def1_left (Def1.mem_const A)).and (DefFn2.fix_left defFn2_appM f)
    have h2 : Def2 M (fun x y => ¬ (x ∈ₘ A) ∧ addM k (g ⬝ₘ x) = y) :=
      (Def2.of_def1_left (Def1.mem_const A).not).and
        (DefFn1.comp (DefFn2.fix_left defFn2_appM g) (DefFn2.fix_left defFn2_addM k))
    refine (h1.or h2).iff_of_equiv fun x y => ?_
    dsimp only [h]
    by_cases hx : x ∈ₘ A <;> simp [hx]
  have hh_mem : ∀ x : M, x ∈ₘ (A ∪ₘ B) → h x ∈ₘ addM k m := by
    intro x hx
    dsimp only [h]
    split_ifs with hxA
    · exact addM_le_right hk hm _ (appM_mem hf.1.1 hxA)
    · have hxB : x ∈ₘ B := (mem_unionM.mp hx).resolve_left hxA
      have hgx : (g ⬝ₘ x) ∈ₘ m := appM_mem hg.1.1 hxB
      exact addM_lt_addM_left hk (omegaM_isOrdinal.1 m hm _ hgx) hm hgx
  refine ⟨mkFuncM (A ∪ₘ B) hh_def, ⟨isFuncM_mkFuncM hh_def hh_mem, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩,
    fun y hy => ?_⟩
  · rw [appM_mkFuncM hh_def hh_mem hx₁, appM_mkFuncM hh_def hh_mem hx₂] at heq
    dsimp only [h] at heq
    by_cases h1 : x₁ ∈ₘ A <;> by_cases h2 : x₂ ∈ₘ A <;> simp only [h1, h2, ↓reduceIte] at heq
    · exact hf.1.2 _ h1 _ h2 heq
    · exfalso
      have hx₂B : x₂ ∈ₘ B := (mem_unionM.mp hx₂).resolve_left h2
      have hlt1 : (f ⬝ₘ x₁) ∈ₘ k := appM_mem hf.1.1 h1
      have hle2 : k ⊆ₘ addM k (g ⬝ₘ x₂) :=
        addM_le_right hk (omegaM_isOrdinal.1 m hm _ (appM_mem hg.1.1 hx₂B))
      have hbad : (f ⬝ₘ x₁) ∈ₘ (f ⬝ₘ x₁) := by
        conv_rhs => rw [heq]
        exact hle2 _ hlt1
      exact mem_irreflM _ hbad
    · exfalso
      have hx₁B : x₁ ∈ₘ B := (mem_unionM.mp hx₁).resolve_left h1
      have hlt2 : (f ⬝ₘ x₂) ∈ₘ k := appM_mem hf.1.1 h2
      have hle1 : k ⊆ₘ addM k (g ⬝ₘ x₁) :=
        addM_le_right hk (omegaM_isOrdinal.1 m hm _ (appM_mem hg.1.1 hx₁B))
      have hbad : (f ⬝ₘ x₂) ∈ₘ (f ⬝ₘ x₂) := by
        conv_rhs => rw [← heq]
        exact hle1 _ hlt2
      exact mem_irreflM _ hbad
    · have hx₁B : x₁ ∈ₘ B := (mem_unionM.mp hx₁).resolve_left h1
      have hx₂B : x₂ ∈ₘ B := (mem_unionM.mp hx₂).resolve_left h2
      have hg1 : (g ⬝ₘ x₁) ∈ₘ omegaM M := omegaM_isOrdinal.1 m hm _ (appM_mem hg.1.1 hx₁B)
      have hg2 : (g ⬝ₘ x₂) ∈ₘ omegaM M := omegaM_isOrdinal.1 m hm _ (appM_mem hg.1.1 hx₂B)
      exact hg.1.2 _ hx₁B _ hx₂B (addM_cancel_left hk hg1 hg2 heq)
  · rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 _ (addM_mem_omegaM
    hk hm) y hy))
      (isOrdinalM_mem omegaM_isOrdinal hk) with hlt | rfl | hgt
    · obtain ⟨x, hxA, hfx⟩ := hf.2 y hlt
      refine ⟨x, mem_unionM.mpr (Or.inl hxA), ?_⟩
      rw [appM_mkFuncM hh_def hh_mem (mem_unionM.mpr (Or.inl hxA))]
      simp [h, hxA, hfx]
    · have hm_ne : emptyM M ∈ₘ m := by
        rcases ord_cases (isOrdinalM_mem omegaM_isOrdinal hm) with hm0 | ⟨m', hm', rfl⟩ | hlim
        · rw [hm0, addM_zero] at hy; exact (mem_irreflM _ hy).elim
        · exact zero_mem_of_ne_empty (isOrdinalM_succ hm') (fun h0 =>
            notMem_emptyM m' (h0 ▸ mem_succOrdM.mpr (Or.inl rfl)))
        · exact (omegaM_minimal hm hlim).elim
      obtain ⟨x, hxB, hgx⟩ := hg.2 (emptyM M) hm_ne
      refine ⟨x, mem_unionM.mpr (Or.inr hxB), ?_⟩
      rw [appM_mkFuncM hh_def hh_mem (mem_unionM.mpr (Or.inr hxB))]
      have hxA : ¬ (x ∈ₘ A) := fun hA => hdisj x hA hxB
      simp [h, hxA, hgx, addM_zero]
    · have hex_j : ∃ j : M, j ∈ₘ m ∧ addM k j = y := by
        have hP : Def1 M (fun n => ∀ z : M, k ∈ₘ z → z ∈ₘ addM k n → ∃ j : M, j ∈ₘ n ∧ addM k j =
          z) := by
          apply Def1.all_of_def2
          have h1 : Def2 M (fun n z => k ∈ₘ z ∧ z ∈ₘ addM k n) :=
            (Def2.of_def1_right (Def1.of_def2_left k Def2.mem)).and
              ((Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_addM k)).and
                (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun n z =>
                ⟨fun ⟨a, ha, hza⟩ => by dsimp only at ha; rwa [ha], fun hz => ⟨addM k n, rfl, hz⟩⟩)
          have h2 : Def2 M (fun n z => ∃ j, j ∈ₘ n ∧ addM k j = z) :=
            Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and
              (Def3.of_def2_12 (DefFn2.fix_left defFn2_addM k).swap))
          exact (h1.imp h2).iff_of_equiv fun _ _ => and_imp
        refine omegaM_ind hP (fun z hkz hz0 => ?_) (fun n hn ih z hkz hz' => ?_) m hm y hgt hy
        · rw [addM_zero] at hz0; exact (mem_asymmM hkz hz0).elim
        · rw [addM_succ k hn, mem_succOrdM] at hz'
          rcases hz' with rfl | hzn
          · exact ⟨n, mem_succOrdM.mpr (Or.inl rfl), rfl⟩
          · obtain ⟨j, hjn, hjz⟩ := ih z hkz hzn
            exact ⟨j, mem_succOrdM.mpr (Or.inr hjn), hjz⟩
      obtain ⟨j, hjm, hkj⟩ := hex_j
      obtain ⟨x, hxB, hgx⟩ := hg.2 j hjm
      refine ⟨x, mem_unionM.mpr (Or.inr hxB), ?_⟩
      rw [appM_mkFuncM hh_def hh_mem (mem_unionM.mpr (Or.inr hxB))]
      have hxA : ¬ (x ∈ₘ A) := fun hA => hdisj x hA hxB
      simp [h, hxA, hgx, hkj]

/-- Canonical `∈ₘ`-least ordinal `α` satisfying `R x α` (or `emptyM M` if none exists). -/
noncomputable def ordMinM (R : M → M → Prop) (hR : Def2 M R) (x : M) : M :=
  open Classical in
  if h : ∃ α : M, IsOrdinalM α ∧ R x α then
    Classical.choose (ord_least (Def1.of_def2_left x hR) h)
  else emptyM M

lemma ordMinM_spec {R : M → M → Prop} (hR : Def2 M R) {x : M}
    (h : ∃ α : M, IsOrdinalM α ∧ R x α) :
    IsOrdinalM (ordMinM R hR x) ∧ R x (ordMinM R hR x) ∧
      ∀ β : M, β ∈ₘ ordMinM R hR x → ¬ R x β := by
  dsimp only [ordMinM]
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (ord_least (Def1.of_def2_left x hR) h)

lemma defFn1_ordMinM {R : M → M → Prop} (hR : Def2 M R) :
    DefFn1 M (ordMinM R hR) := by
  have hmin : Def2 M (fun x y => IsOrdinalM y ∧ R x y ∧ ∀ β : M, β ∈ₘ y → ¬ R x β) := by
    have hno : Def2 M (fun x y => ∀ β : M, β ∈ₘ y → ¬ R x β) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp (Def3.of_def2_02 hR).not)
    exact (Def2.of_def1_right def1_isOrdinalM).and (hR.and hno)
  have hex : Def1 M (fun x => ∃ α : M, IsOrdinalM α ∧ R x α) :=
    Def1.ex_of_def2 ((Def2.of_def1_right def1_isOrdinalM).and hR)
  refine (hmin.or ((Def2.of_def1_left hex.not).and
    (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun x y => ?_
  dsimp only [ordMinM]
  by_cases h : ∃ α : M, IsOrdinalM α ∧ R x α
  · simp only [h, ↓reduceDIte]
    have hch := Classical.choose_spec (ord_least (Def1.of_def2_left x hR) h)
    constructor
    · rintro (⟨hy_ord, hRxy, hy_min⟩ | ⟨hnot, _⟩)
      · rcases ord_trichotomy hch.1 hy_ord with hlt | heq | hgt
        · exact (hy_min _ hlt hch.2.1).elim
        · exact heq
        · exact (hch.2.2 _ hgt hRxy).elim
      · exact (hnot trivial).elim
    · rintro rfl; exact Or.inl hch
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (⟨hy_ord, hRxy, _⟩ | ⟨_, hy0⟩)
      · exact (h ⟨y, hy_ord, hRxy⟩).elim
      · exact hy0.symm
    · rintro rfl; exact Or.inr ⟨not_false, rfl⟩

/-! ### 2. Skolem-Hull Definability, Finite Support & Cardinality Bound -/

/-- Internal predicate asserting that `C` is closed under every finitary operation `f ∈ₘ Ops`. -/
def IsOpsClosedM (Ops C : M) : Prop :=
  ∀ f n t : M, f ∈ₘ Ops → n ∈ₘ omegaM M → IsFuncM t n C → t ∈ₘ domM f → (f ⬝ₘ t) ∈ₘ C

lemma def1_isOpsClosedM (Ops : M) : Def1 M (fun C => IsOpsClosedM Ops C) := by
  have hdom : Def2 M (fun f t => t ∈ₘ domM f) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_domM).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
      fun f t => ⟨fun ⟨d, hd, htd⟩ => hd ▸ htd, fun h => ⟨domM f, rfl, h⟩⟩
  have h4_hyp : Definable M (fun xs : Fin 4 → M =>
      xs 1 ∈ₘ Ops ∧ xs 2 ∈ₘ omegaM M ∧ IsFuncM (xs 3) (xs 2) (xs 0) ∧ xs 3 ∈ₘ domM (xs 1)) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (Def1.mem_const Ops))).and
    ((Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM M)))).and
    ((Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2, 0] : Fin 3 → Fin 4)) def3_isFuncM)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) hdom))))
  have h4_concl : Definable M (fun xs : Fin 4 → M => (xs 1 ⬝ₘ xs 3) ∈ₘ xs 0) := by
    have h5 : Definable M (fun ys : Fin 5 → M => (ys 1 ⬝ₘ ys 3) = ys 4 ∧ ys 4 ∈ₘ ys 0) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![1, 3, 4] : Fin 3 → Fin 5)) defFn2_appM)).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5)) Def2.mem))
    exact (Definable.ex h5).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨v, hv, hm⟩ => hv ▸ hm, fun h => ⟨xs 1 ⬝ₘ xs 3, rfl, h⟩⟩
  have h3 : Definable M (fun xs : Fin 3 → M =>
      ∀ t, xs 1 ∈ₘ Ops → xs 2 ∈ₘ omegaM M → IsFuncM t (xs 2) (xs 0) → t ∈ₘ domM (xs 1) →
        (xs 1 ⬝ₘ t) ∈ₘ xs 0) :=
    (Definable.all (h4_hyp.imp h4_concl)).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun h t h1 h2 h3 h4 => h t ⟨h1, h2, h3, h4⟩,
             fun h t ⟨h1, h2, h3, h4⟩ => h t h1 h2 h3 h4⟩
  have h2 : Def2 M (fun C f => ∀ n t, f ∈ₘ Ops → n ∈ₘ omegaM M → IsFuncM t n C → t ∈ₘ domM f →
      (f ⬝ₘ t) ∈ₘ C) :=
    (Definable.all h3).iff_of_equiv fun xs => by simp [Fin.snoc]
  exact (Def1.all_of_def2 h2).iff_of_equiv fun C => Iff.rfl

lemma mem_hullM_iff_forall_closed {U Ops A y : M} (hOps : IsAlgOpsM U Ops) :
    y ∈ₘ hullM U Ops A ↔
      ∀ C : M, C ∈ₘ powersetM U → (A ∩ₘ U) ⊆ₘ C → IsOpsClosedM Ops C → y ∈ₘ C := by
  constructor
  · intro hy C _ hAC hC
    exact hullM_minimal hAC hC y hy
  · intro hall
    exact hall (hullM U Ops A) (mem_powersetM.mpr hullM_sub_U) subM_hullM
      (fun _ _ _ hf hn ht htdom => hullM_closed hOps hf hn ht htdom)

lemma defFn1_hullM {U Ops : M} (hOps : IsAlgOpsM U Ops) :
    DefFn1 M (fun A => hullM U Ops A) := by
  have hAU : Def2 M (fun A C => (A ∩ₘ U) ⊆ₘ C) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_right defFn2_interM U)).and
      (Def3.of_def2_12 def2_subM.swap))).iff_of_equiv fun A C =>
      ⟨fun ⟨I, hI, hIC⟩ => by dsimp only at hI; rwa [hI], fun h => ⟨A ∩ₘ U, rfl, h⟩⟩
  have h3_hyp : Def3 M (fun A _ C => C ∈ₘ powersetM U ∧ (A ∩ₘ U) ⊆ₘ C ∧ IsOpsClosedM Ops C) :=
    (Def3.of_def1_2 (Def1.mem_const (powersetM U))).and
      ((Def3.of_def2_02 hAU).and (Def3.of_def1_2 (def1_isOpsClosedM Ops)))
  have hmem : Def2 M (fun A y => y ∈ₘ hullM U Ops A) :=
    (Def2.all_of_def3 (h3_hyp.imp (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun A y =>
      ⟨fun h => (mem_hullM_iff_forall_closed hOps).mpr fun C h1 h2 h3 => h C ⟨h1, h2, h3⟩,
       fun h C ⟨h1, h2, h3⟩ => (mem_hullM_iff_forall_closed hOps).mp h C h1 h2 h3⟩
  have h3_ext : Def3 M (fun A H y => y ∈ₘ H ↔ y ∈ₘ hullM U Ops A) :=
    (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 hmem)
  exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun A H =>
    ⟨fun h => (extM h).symm, fun h y => by rw [h]⟩

/-- Finite-support property of `hullM`: every element of `hullM U Ops A` lies in `hullM U Ops B`
for some finite subset `B ⊆ₘ A ∩ₘ U`. -/
theorem hullM_finite_support {U Ops A y : M} (hOps : IsAlgOpsM U Ops)
    (hy : y ∈ₘ hullM U Ops A) :
    ∃ B : M, B ∈ₘ finSubM (A ∩ₘ U) ∧ y ∈ₘ hullM U Ops B := by
  have hmemH : Def2 M (fun x B => x ∈ₘ hullM U Ops B) :=
    (Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_hullM hOps)).and
      (Def3.of_def2_02 Def2.mem))).iff_of_equiv fun x B =>
      ⟨fun ⟨H, hH, hxH⟩ => by dsimp only at hH; rwa [hH], fun h => ⟨hullM U Ops B, rfl, h⟩⟩
  have hdefC : Def1 M (fun x => ∃ B : M, B ∈ₘ finSubM (A ∩ₘ U) ∧ x ∈ₘ hullM U Ops B) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (finSubM (A ∩ₘ U)))).and hmemH)
  set C := sepM U hdefC
  have hAC : (A ∩ₘ U) ⊆ₘ C := by
    intro a ha
    refine (mem_sepM hdefC).mpr ⟨(mem_interM.mp ha).2, singM a, ?_, ?_⟩
    · refine mem_finSubM.mpr ⟨fun z hz => (mem_singM.mp hz) ▸ ha, ?_⟩
      have hsing_eq : singM a = insertM a (emptyM M) := extM fun z => by
        rw [mem_singM, mem_insertM]; exact ⟨Or.inl, fun h => h.elim id (fun h0 => (notMem_emptyM _
          h0).elim)⟩
      rw [hsing_eq]; exact isFiniteM_insert isFiniteM_empty
    · exact subM_hullM a (mem_interM.mpr ⟨mem_singM.mpr rfl, (mem_interM.mp ha).2⟩)
  have hC_closed : IsOpsClosedM Ops C := by
    intro f n t hf hn ht htdom
    let wit : M → M := fun j =>
      sepM (finSubM (A ∩ₘ U))
        (Def1.comp_fn (defFn1_hullM hOps) (Def1.of_def2_left (t ⬝ₘ j) Def2.mem))
    have hwit_mem : ∀ j B : M, B ∈ₘ wit j ↔ B ∈ₘ finSubM (A ∩ₘ U) ∧ (t ⬝ₘ j) ∈ₘ hullM U Ops B :=
      fun j B => mem_sepM _
    have hwit_def : DefFn1 M wit := by
      have htH : Def2 M (fun j H => (t ⬝ₘ j) ∈ₘ H) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM t)).and
          (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv fun j H =>
          ⟨fun ⟨v, hv, hvm⟩ => by dsimp only at hv; rwa [hv], fun h => ⟨t ⬝ₘ j, rfl, h⟩⟩
      have h2_in : Def2 M (fun j B => B ∈ₘ finSubM (A ∩ₘ U) ∧ (t ⬝ₘ j) ∈ₘ hullM U Ops B) :=
        (Def2.of_def1_right (Def1.mem_const (finSubM (A ∩ₘ U)))).and
        ((Def2.ex_of_def3 ((Def3.of_def2_02 htH).and
          (Def3.of_def2_12 (defFn1_hullM hOps)))).iff_of_equiv fun j B =>
          ⟨fun ⟨H, h1, h2⟩ => by dsimp only at h2; rwa [h2], fun h => ⟨hullM U Ops B, h, rfl⟩⟩)
      have h3_ext : Def3 M (fun j W B => B ∈ₘ W ↔ B ∈ₘ finSubM (A ∩ₘ U) ∧ (t ⬝ₘ j) ∈ₘ hullM U Ops
        B) :=
        (Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 h2_in)
      exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun j W =>
        ⟨fun h => extM fun B => (hwit_mem j B).trans (h B).symm,
         fun h B => by rw [← h]; exact hwit_mem j B⟩
    set Fam := imageM n hwit_def
    have hFam_ne : ∀ W : M, W ∈ₘ Fam → ∃ B : M, B ∈ₘ W := by
      intro W hW
      rcases (mem_imageM hwit_def).mp hW with ⟨j, hj, rfl⟩
      obtain ⟨_, B, hBfin, htB⟩ := (mem_sepM hdefC).mp (appM_mem ht hj)
      exact ⟨B, (hwit_mem j B).mpr ⟨hBfin, htB⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
    have hpick_def : DefFn1 M (fun j => ch ⬝ₘ wit j) :=
      DefFn1.comp hwit_def (DefFn2.fix_left defFn2_appM ch)
    set I := imageM n hpick_def
    have hI_fin : IsFiniteM I := by
      have hsurj_fn : IsFuncM (mkFuncM n hpick_def) n I :=
        isFuncM_mkFuncM hpick_def fun j hj => (mem_imageM hpick_def).mpr ⟨j, hj, rfl⟩
      have hsurj : ∀ B : M, B ∈ₘ I → ∃ j : M, j ∈ₘ n ∧ (mkFuncM n hpick_def ⬝ₘ j) = B := by
        intro B hB
        rcases (mem_imageM hpick_def).mp hB with ⟨j, hj, rfl⟩
        exact ⟨j, hj, appM_mkFuncM hpick_def (fun j' hj' => (mem_imageM hpick_def).mpr ⟨j', hj',
          rfl⟩) hj⟩
      have hle : CardLeM I n := cardLeM_of_surj hsurj_fn hsurj
      have hcard_le : cardM I ⊆ₘ n := by
        rw [← cardM_eq_self (omegaM_mem_isCardinal hn)]; exact cardM_le_iff.mpr hle
      refine isFiniteM_iff_cardM_mem_omegaM.mpr ?_
      rcases (ord_sub_iff (cardM_isCardinal I).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp
        hcard_le with hlt | heq
      · exact omegaM_isOrdinal.1 n hn _ hlt
      · exact heq ▸ hn
    have hI_mem : ∀ B : M, B ∈ₘ I → B ∈ₘ finSubM (A ∩ₘ U) := by
      intro B hB
      rcases (mem_imageM hpick_def).mp hB with ⟨j, hj, rfl⟩
      have hwj : wit j ∈ₘ Fam := (mem_imageM hwit_def).mpr ⟨j, hj, rfl⟩
      exact ((hwit_mem j _).mp (hch_mem _ hwj)).1
    set B := sUnionM I
    have hB_fin : B ∈ₘ finSubM (A ∩ₘ U) := by
      refine mem_finSubM.mpr ⟨fun z hz => ?_, isFiniteM_sUnion_fin hI_fin fun B' hB' =>
        (mem_finSubM.mp (hI_mem B' hB')).2⟩
      rcases mem_sUnionM.mp hz with ⟨B', hB', hzB'⟩
      exact (mem_finSubM.mp (hI_mem B' hB')).1 z hzB'
    have ht_in_hullB : IsFuncM t n (hullM U Ops B) := by
      have hpt : ∀ j : M, j ∈ₘ n → (t ⬝ₘ j) ∈ₘ hullM U Ops B := by
        intro j hj
        have hwj : wit j ∈ₘ Fam := (mem_imageM hwit_def).mpr ⟨j, hj, rfl⟩
        have hch_in : (ch ⬝ₘ wit j) ∈ₘ wit j := hch_mem _ hwj
        have ht_in : (t ⬝ₘ j) ∈ₘ hullM U Ops (ch ⬝ₘ wit j) := ((hwit_mem j _).mp hch_in).2
        have hsub : (ch ⬝ₘ wit j) ⊆ₘ B := fun z hz =>
          mem_sUnionM.mpr ⟨ch ⬝ₘ wit j, (mem_imageM hpick_def).mpr ⟨j, hj, rfl⟩, hz⟩
        exact hullM_mono hsub _ ht_in
      refine ⟨fun p hp => ?_, fun j hj => ?_⟩
      · rcases mem_prodM.mp (ht.1 p hp) with ⟨j, hj, v, _, rfl⟩
        have hv : (t ⬝ₘ j) = v := appM_eq_of_mem ht hp
        exact opairM_mem_prodM.mpr ⟨hj, hv ▸ hpt j hj⟩
      · obtain ⟨v, _, hjv, huniq⟩ := ht.2 j hj
        have hv : (t ⬝ₘ j) = v := appM_eq_of_mem ht hjv
        exact ⟨v, hv ▸ hpt j hj, hjv, huniq⟩
    have hft : (f ⬝ₘ t) ∈ₘ hullM U Ops B := hullM_closed hOps hf hn ht_in_hullB htdom
    exact (mem_sepM hdefC).mpr ⟨hullM_sub_U _ hft, B, hB_fin, hft⟩
  exact ((mem_sepM hdefC).mp (hullM_minimal hAC hC_closed y hy)).2

/-- Cardinality bound on finite tuples: if `IsInfCardinalM μ` and `CardLeM X μ`, then
`CardLeM (funsM n X) μ` for every `n ∈ₘ ωₘ`. -/
lemma cardLeM_funsM_fin {μ X n : M} (hμ : IsInfCardinalM μ) (hX : CardLeM X μ)
    (hn : n ∈ₘ omegaM M) : CardLeM (funsM n X) μ := by
  have hP : Def1 M (fun k => CardLeM (funsM k X) μ) :=
    Def1.comp_fn (DefFn2.fix_right defFn2_funsM X) (Def1.of_def2_right μ def2_cardLeM)
  refine omegaM_ind hP ?_ (fun k hk ih => ?_) n hn
  · have hsub : funsM (emptyM M) X ⊆ₘ singM (emptyM M) := by
      intro f hf
      have hfn : IsFuncM f (emptyM M) X := mem_funsM.mp hf
      refine mem_singM.mpr (eq_emptyM_iff.mpr fun p hp => ?_)
      rcases mem_prodM.mp (hfn.1 p hp) with ⟨a, ha, _, _, _⟩
      exact notMem_emptyM a ha
    have h1 : CardLeM (singM (emptyM M)) μ := by
      have h0 : emptyM M ∈ₘ μ := zero_mem_of_ne_empty hμ.1.1 (fun h0 =>
        notMem_emptyM (emptyM M) (h0 ▸ hμ.2 (emptyM M) mem_omegaM_zero))
      refine ⟨mkFuncM (singM (emptyM M)) (DefFn1.const (emptyM M)),
        isFuncM_mkFuncM _ fun _ _ => h0, fun x₁ hx₁ x₂ hx₂ _ => ?_⟩
      rw [mem_singM.mp hx₁, mem_singM.mp hx₂]
    exact cardLeM_trans (cardLeM_of_subM hsub) h1
  · let split : M → M := fun t => opairM (restrictM t k) (t ⬝ₘ k)
    have hsplit_def : DefFn1 M split :=
      DefFn1.comp2 (DefFn2.fix_right defFn2_restrictM k) (DefFn2.fix_right defFn2_appM k)
        defFn2_opairM
    have hsplit_mem : ∀ t : M, t ∈ₘ funsM (succOrdM k) X → split t ∈ₘ (funsM k X ×ₘ X) := by
      intro t ht
      have ht_fn : IsFuncM t (succOrdM k) X := mem_funsM.mp ht
      exact opairM_mem_prodM.mpr
        ⟨mem_funsM.mpr (isFuncM_restrict ht_fn (fun _ hz => mem_succOrdM.mpr (Or.inr hz))),
         appM_mem ht_fn (mem_succOrdM.mpr (Or.inl rfl))⟩
    have hinj : CardLeM (funsM (succOrdM k) X) (funsM k X ×ₘ X) := by
      refine ⟨mkFuncM (funsM (succOrdM k) X) hsplit_def,
        isFuncM_mkFuncM hsplit_def hsplit_mem, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
      rw [appM_mkFuncM hsplit_def hsplit_mem ht₁, appM_mkFuncM hsplit_def hsplit_mem ht₂] at heq
      obtain ⟨hrest, hval⟩ := opairM_inj heq
      have ht₁_fn : IsFuncM t₁ (succOrdM k) X := mem_funsM.mp ht₁
      have ht₂_fn : IsFuncM t₂ (succOrdM k) X := mem_funsM.mp ht₂
      refine isFuncM_ext ht₁_fn ht₂_fn fun a ha => ?_
      rcases mem_succOrdM.mp ha with rfl | hak
      · exact hval
      · rw [← appM_restrict ht₁_fn (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hak,
            ← appM_restrict ht₂_fn (fun _ hz => mem_succOrdM.mpr (Or.inr hz)) hak, hrest]
    exact cardLeM_trans hinj (cardLeM_prod hμ ih hX)

/-- Cardinality bound on Skolem hulls: if `IsInfCardinalM μ`, `IsAlgOpsM U Ops`,
`CardLeM Ops μ`, and `CardLeM A μ`, then `CardLeM (hullM U Ops A) μ`. -/
theorem cardLeM_hullM {μ U Ops A : M} (hμ : IsInfCardinalM μ) (hOps : IsAlgOpsM U Ops)
    (hOps_le : CardLeM Ops μ) (hA_le : CardLeM A μ) :
    CardLeM (hullM U Ops A) μ := by
  set F := Classical.choose (hullSeqM_exists U Ops A)
  have hspec := Classical.choose_spec (hullSeqM_exists U Ops A)
  have hP : Def1 M (fun n => CardLeM (F ⬝ₘ n) μ) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_appM F) (Def1.of_def2_right μ def2_cardLeM)
  have hstage : ∀ n : M, n ∈ₘ omegaM M → CardLeM (F ⬝ₘ n) μ := by
    refine omegaM_ind hP ?_ (fun n hn ih => ?_)
    · rw [hspec.2.1]
      exact cardLeM_trans (cardLeM_of_subM fun _ h => (mem_interM.mp h).1) hA_le
    · rw [hspec.2.2 n hn]
      set H := F ⬝ₘ n
      have hfuns_def : DefFn1 M (fun k => funsM k H) := DefFn2.fix_right defFn2_funsM H
      set FamT := imageM (omegaM M) hfuns_def
      set T := sUnionM FamT
      have hFamT_le : CardLeM FamT μ := by
        have hsurj_fn : IsFuncM (mkFuncM (omegaM M) hfuns_def) (omegaM M) FamT :=
          isFuncM_mkFuncM hfuns_def fun k hk => (mem_imageM hfuns_def).mpr ⟨k, hk, rfl⟩
        have hle_om : CardLeM FamT (omegaM M) :=
          cardLeM_of_surj hsurj_fn fun S hS => by
            rcases (mem_imageM hfuns_def).mp hS with ⟨k, hk, rfl⟩
            exact ⟨k, hk, appM_mkFuncM hfuns_def (fun k' hk' => (mem_imageM hfuns_def).mpr ⟨k',
              hk', rfl⟩) hk⟩
        exact cardLeM_trans hle_om (cardLeM_of_subM hμ.2)
      have hT_le : CardLeM T μ := by
        refine cardLeM_sUnion hμ hFamT_le fun S hS => ?_
        rcases (mem_imageM hfuns_def).mp hS with ⟨k, hk, rfl⟩
        exact cardLeM_funsM_fin hμ ih hk
      have hPT_le : CardLeM (Ops ×ₘ T) μ := cardLeM_prod hμ hOps_le hT_le
      have hdom_def : Def1 M (fun p => sndM p ∈ₘ domM (fstM p)) := by
        have h3 : Def3 M (fun p d s => domM (fstM p) = d ∧ sndM p = s ∧ s ∈ₘ d) :=
          (Def3.of_def2_01 (DefFn1.comp defFn1_fstM defFn1_domM)).and
          ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 Def2.mem.swap))
        exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun p =>
          ⟨fun ⟨d, s, hd, hs, hsd⟩ => by rw [← hd, ← hs] at hsd; exact hsd,
           fun h => ⟨domM (fstM p), sndM p, rfl, rfl, h⟩⟩
      set Dom := sepM (Ops ×ₘ T) hdom_def
      have hDom_le : CardLeM Dom μ :=
        cardLeM_trans (cardLeM_of_subM fun _ h => ((mem_sepM hdom_def).mp h).1) hPT_le
      let evalPair : M → M := fun p => fstM p ⬝ₘ sndM p
      have heval_def : DefFn1 M evalPair := DefFn1.comp2 defFn1_fstM defFn1_sndM defFn2_appM
      set Img := imageM Dom heval_def
      have hImg_le : CardLeM Img μ := by
        have hsurj_fn : IsFuncM (mkFuncM Dom heval_def) Dom Img :=
          isFuncM_mkFuncM heval_def fun p hp => (mem_imageM heval_def).mpr ⟨p, hp, rfl⟩
        have hle_Dom : CardLeM Img Dom :=
          cardLeM_of_surj hsurj_fn fun y hy => by
            rcases (mem_imageM heval_def).mp hy with ⟨p, hp, rfl⟩
            exact ⟨p, hp, appM_mkFuncM heval_def (fun p' hp' => (mem_imageM heval_def).mpr ⟨p',
              hp', rfl⟩) hp⟩
        exact cardLeM_trans hle_Dom hDom_le
      have hstep_sub : algStepM U Ops H ⊆ₘ (H ∪ₘ Img) := by
        intro y hy
        rw [mem_algStepM hOps] at hy
        rw [mem_unionM]
        rcases hy with hyH | ⟨f, hf, k, hk, t, htH, htdom, rfl⟩
        · exact Or.inl hyH
        · right
          refine (mem_imageM heval_def).mpr ⟨opairM f t, ?_, by simp [evalPair]⟩
          refine (mem_sepM hdom_def).mpr ⟨opairM_mem_prodM.mpr ⟨hf, ?_⟩, ?_⟩
          · exact mem_sUnionM.mpr ⟨funsM k H, (mem_imageM hfuns_def).mpr ⟨k, hk, rfl⟩,
            mem_funsM.mpr htH⟩
          · simp only [fstM_opairM, sndM_opairM]; exact htdom
      exact cardLeM_trans (cardLeM_of_subM hstep_sub) (cardLeM_union hμ ih hImg_le)
  have hran_le : CardLeM (ranM F) μ := by
    have hle_om : CardLeM (ranM F) (omegaM M) :=
      cardLeM_of_surj hspec.1 fun S hS => by
        rcases mem_ranM.mp hS with ⟨n, hn⟩
        exact ⟨n, (opairM_mem_prodM.mp (hspec.1.1 _ hn)).1, appM_eq_of_mem hspec.1 hn⟩
    exact cardLeM_trans hle_om (cardLeM_of_subM hμ.2)
  refine cardLeM_sUnion hμ hran_le fun S hS => ?_
  rcases mem_ranM.mp hS with ⟨n, hn⟩
  have hnω : n ∈ₘ omegaM M := (opairM_mem_prodM.mp (hspec.1.1 _ hn)).1
  have hFn : (F ⬝ₘ n) = S := appM_eq_of_mem hspec.1 hn
  exact hFn ▸ hstage n hnω

lemma cardM_sub_ord {α : M} (hα : IsOrdinalM α) : cardM α ⊆ₘ α := by
  rcases ord_trichotomy (cardM_isCardinal α).1 hα with hlt | heq | hgt
  · exact hα.1 _ hlt
  · rw [heq]; exact subM_refl α
  · exact (not_cardLeM_of_ord_lt (cardM_isCardinal α) hgt (cardLeM_of_cardEqM (cardM_cardEq
    α))).elim

/-- Helper: `2`-tuple function `mkPairTupleM a b : funsM (natToM M 2) U`. -/
noncomputable def mkPairTupleM (a b : M) : M :=
  pairM (opairM (emptyM M) a) (opairM (natToM M 1) b)

lemma isFuncM_mkPairTupleM {U a b : M} (ha : a ∈ₘ U) (hb : b ∈ₘ U) :
    IsFuncM (mkPairTupleM a b) (natToM M 2) U := by
  have h0in1 : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl)
  have h1ne0 : natToM M 1 ≠ emptyM M := fun h0 => notMem_emptyM (emptyM M) (h0 ▸ h0in1)
  have h0in2 : emptyM M ∈ₘ natToM M 2 :=
    mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl)))
  have h1in2 : natToM M 1 ∈ₘ natToM M 2 := mem_succOrdM.mpr (Or.inl rfl)
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · rcases mem_pairM.mp hp with rfl | rfl
    · exact opairM_mem_prodM.mpr ⟨h0in2, ha⟩
    · exact opairM_mem_prodM.mpr ⟨h1in2, hb⟩
  · rcases mem_succOrdM.mp hj with rfl | hj1
    · refine ⟨b, hb, mem_pairM.mpr (Or.inr rfl), fun y hy => ?_⟩
      rcases mem_pairM.mp hy with h | h
      · exact (h1ne0 (opairM_inj h).1).elim
      · exact (opairM_inj h).2
    · rcases mem_succOrdM.mp hj1 with rfl | hj0
      · refine ⟨a, ha, mem_pairM.mpr (Or.inl rfl), fun y hy => ?_⟩
        rcases mem_pairM.mp hy with h | h
        · exact (opairM_inj h).2
        · exact (h1ne0 (opairM_inj h).1.symm).elim
      · exact (notMem_emptyM j hj0).elim

lemma appM_mkPairTupleM_zero {U a b : M} (ha : a ∈ₘ U) (hb : b ∈ₘ U) :
    (mkPairTupleM a b ⬝ₘ emptyM M) = a :=
  appM_eq_of_mem (isFuncM_mkPairTupleM ha hb) (mem_pairM.mpr (Or.inl rfl))

lemma appM_mkPairTupleM_one {U a b : M} (ha : a ∈ₘ U) (hb : b ∈ₘ U) :
    (mkPairTupleM a b ⬝ₘ natToM M 1) = b :=
  appM_eq_of_mem (isFuncM_mkPairTupleM ha hb) (mem_pairM.mpr (Or.inr rfl))

end Model
end Erdos1127
