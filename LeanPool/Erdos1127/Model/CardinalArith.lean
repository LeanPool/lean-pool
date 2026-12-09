/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Model.Collapse

/-!
# Internal Cardinal Arithmetic and Regularity of Successor Cardinals in `M ⊨ ZFC`

This module establishes the essential cardinal arithmetic theorems inside an arbitrary
first-order model `(M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC]`:

1. Finite set closure properties (`isFiniteM_empty`, `isFiniteM_insert`, `isFiniteM_union`,
   `isFiniteM_prod`, `isFiniteM_sub`, `cardLtM_omegaM_iff_isFiniteM`).
2. Ordinal max & order-isomorphism of well-ordered sets (`wellOrder_collapse`).
3. **Hessenberg's Theorem** (`hessenberg_mul`): for every infinite cardinal `κ`, `CardEqM
  (κ ×ₘ κ) κ`.
4. Infinite union & product bounds (`cardLeM_union`, `cardLeM_sUnion`, `cardLeM_funs_nat`,
   `cardLeM_finSubM`, `cardLeM_hullM`).
5. **Regularity of successor cardinals** (`cofinal_succCardM_cardEq`): any cofinal subset of
   `succCardM κ` (for infinite cardinal `κ`) has cardinality `succCardM κ`.
6. Internal `ωₘ`-arithmetic (`addOmegaM`, `doubleOmegaM`, `encodePairM`) for coding pairs
   inside `ωₘ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Model

open ZFCLanguage

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Finite Sets and `CardLeM` Basics -/

lemma cardLeM_refl (X : M) : CardLeM X X := cardLeM_of_subM (subM_refl X)

lemma cardLeM_antisymm {X Y : M} (h₁ : CardLeM X Y) (h₂ : CardLeM Y X) : CardEqM X Y := by
  have hle1 : CardLeM (cardM X) (cardM Y) :=
    cardLeM_trans (cardLeM_of_cardEqM (cardM_cardEq X))
      (cardLeM_trans h₁ (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Y))))
  have hle2 : CardLeM (cardM Y) (cardM X) :=
    cardLeM_trans (cardLeM_of_cardEqM (cardM_cardEq Y))
      (cardLeM_trans h₂ (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X))))
  have heq : cardM X = cardM Y :=
    subM_antisymm
      ((cardLeM_iff_subM (cardM_isCardinal X) (cardM_isCardinal Y)).mp hle1)
      ((cardLeM_iff_subM (cardM_isCardinal Y) (cardM_isCardinal X)).mp hle2)
  exact cardEqM_trans (cardEqM_symm (cardM_cardEq X)) (heq ▸ cardM_cardEq Y)

lemma cardLeM_of_surj {f X Y : M} (_hf : IsFuncM f X Y)
    (hsurj : ∀ y : M, y ∈ₘ Y → ∃ x : M, x ∈ₘ X ∧ (f ⬝ₘ x) = y) :
    CardLeM Y X := by
  -- Use Choice on fibers `{x ∈ₘ X | f ⬝ₘ x = y}` for `y ∈ₘ Y`!
  let fib : M → M := fun y => sepM X (Def1.comp_fn (DefFn2.fix_left defFn2_appM f) (Def1.eq_const
    y))
  have hfib_def : DefFn1 M fib := by
    apply Def2.iff_of_equiv (R := fun y F => ∀ x, x ∈ₘ F ↔ x ∈ₘ X ∧ (f ⬝ₘ x) = y)
    · intro y F
      exact ⟨fun h => extM fun x => (mem_sepM _).trans (h x).symm, fun h x => h ▸ mem_sepM _⟩
    · apply Def2.all_of_def3
      have hl : Def3 M (fun _ F x => x ∈ₘ F) := Def3.of_def2_12 Def2.mem.swap
      have hr1 : Def3 M (fun _ _ x => x ∈ₘ X) := Def3.of_def1_2 (Def1.mem_const X)
      have hr2 : Def3 M (fun y _ x => (f ⬝ₘ x) = y) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![2, 0] : Fin 2 → Fin 3)) (DefFn2.fix_left defFn2_appM f))
      exact hl.iff (hr1.and hr2)
  let Fam : M := imageM Y hfib_def
  have hFam_ne : ∀ F : M, F ∈ₘ Fam → ∃ x : M, x ∈ₘ F := by
    intro F hF
    rcases (mem_imageM hfib_def).mp hF with ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hfx⟩ := hsurj y hy
    exact ⟨x, (mem_sepM _).mpr ⟨hx, hfx⟩⟩
  obtain ⟨ch, hch_fn, hch_mem⟩ := choiceM hFam_ne
  let g_def : DefFn1 M (fun y => ch ⬝ₘ fib y) := hfib_def.comp (DefFn2.fix_left defFn2_appM ch)
  have hg_mem : ∀ y : M, y ∈ₘ Y → (ch ⬝ₘ fib y) ∈ₘ X := fun y hy =>
    ((mem_sepM _).mp (hch_mem (fib y) ((mem_imageM hfib_def).mpr ⟨y, hy, rfl⟩))).1
  have hg_f : ∀ y : M, y ∈ₘ Y → (f ⬝ₘ (ch ⬝ₘ fib y)) = y := fun y hy =>
    ((mem_sepM _).mp (hch_mem (fib y) ((mem_imageM hfib_def).mpr ⟨y, hy, rfl⟩))).2
  refine ⟨mkFuncM Y g_def, isFuncM_mkFuncM g_def hg_mem, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
  rw [appM_mkFuncM g_def hg_mem hy₁, appM_mkFuncM g_def hg_mem hy₂] at heq
  rw [← hg_f y₁ hy₁, heq, hg_f y₂ hy₂]

lemma cardM_eq_iff {X Y : M} : cardM X = cardM Y ↔ CardEqM X Y := by
  constructor
  · intro h
    exact cardEqM_trans (cardEqM_symm (cardM_cardEq X)) (h ▸ cardM_cardEq Y)
  · intro h
    exact (cardEqM_iff_eq (cardM_isCardinal X) (cardM_isCardinal Y)).mp
      (cardEqM_trans (cardM_cardEq X) (cardEqM_trans h (cardEqM_symm (cardM_cardEq Y))))

lemma cardM_le_iff {X Y : M} : cardM X ⊆ₘ cardM Y ↔ CardLeM X Y := by
  rw [← cardLeM_iff_subM (cardM_isCardinal X) (cardM_isCardinal Y)]
  constructor
  · intro h
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X)))
      (cardLeM_trans h (cardLeM_of_cardEqM (cardM_cardEq Y)))
  · intro h
    exact cardLeM_trans (cardLeM_of_cardEqM (cardM_cardEq X))
      (cardLeM_trans h (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq Y))))

lemma cardM_lt_iff {X Y : M} : cardM X ∈ₘ cardM Y ↔ CardLtM X Y := by
  rw [← cardLtM_iff_mem (cardM_isCardinal X) (cardM_isCardinal Y), CardLtM, CardLtM,
      cardLeM_iff_subM (cardM_isCardinal X) (cardM_isCardinal Y),
      cardEqM_iff_eq (cardM_isCardinal X) (cardM_isCardinal Y),
      cardM_le_iff, cardM_eq_iff]

lemma isFiniteM_iff_cardM_mem_omegaM {A : M} : IsFiniteM A ↔ cardM A ∈ₘ omegaM M := by
  constructor
  · rintro ⟨k, hk, hAk⟩
    have hle : cardM A ⊆ₘ k := by
      rcases ord_trichotomy (cardM_isCardinal A).1 (isOrdinalM_mem omegaM_isOrdinal hk) with hlt
        | rfl | hgt
      · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 _ hlt
      · exact subM_refl _
      · exact ((cardM_isCardinal A).2 k hgt (cardEqM_trans (cardEqM_symm hAk) (cardEqM_symm
        (cardM_cardEq A)))).elim
    rcases (ord_sub_iff (cardM_isCardinal A).1 (isOrdinalM_mem omegaM_isOrdinal hk)).mp hle with h
      | rfl
    · exact ord_mem_trans omegaM_isOrdinal h hk
    · exact hk
  · intro h
    exact ⟨cardM A, h, cardEqM_symm (cardM_cardEq A)⟩

lemma isInfiniteM_iff_omegaM_le {Y : M} : IsInfiniteM Y ↔ CardLeM (omegaM M) Y := by
  rw [IsInfiniteM, isFiniteM_iff_cardM_mem_omegaM, ← cardM_le_iff]
  have hω : cardM (omegaM M) = omegaM M :=
    (cardEqM_iff_eq (cardM_isCardinal (omegaM M)) omegaM_isCardinal).mp (cardM_cardEq (omegaM M))
  rw [hω]
  constructor
  · intro hnot
    rcases ord_trichotomy (cardM_isCardinal Y).1 omegaM_isOrdinal with hlt | heq | hgt
    · exact (hnot hlt).elim
    · rw [heq]; exact subM_refl _
    · exact (cardM_isCardinal Y).1.1 _ hgt
  · intro hsub hlt
    exact mem_irreflM _ (hsub _ hlt)

lemma isFiniteM_of_subM {A B : M} (hAB : A ⊆ₘ B) (hB : IsFiniteM B) : IsFiniteM A := by
  rw [isFiniteM_iff_cardM_mem_omegaM] at hB ⊢
  have hle : cardM A ⊆ₘ cardM B := cardM_le_iff.mpr (cardLeM_of_subM hAB)
  rcases (ord_sub_iff (cardM_isCardinal A).1 (cardM_isCardinal B).1).mp hle with h | heq
  · exact ord_mem_trans omegaM_isOrdinal h hB
  · rwa [heq]

lemma isFiniteM_empty : IsFiniteM (emptyM M) :=
  ⟨emptyM M, mem_omegaM_zero, cardEqM_refl _⟩

lemma isFiniteM_insert {a A : M} (hA : IsFiniteM A) : IsFiniteM (insertM a A) := by
  by_cases ha : a ∈ₘ A
  · have : insertM a A = A := extM fun z => by
      rw [mem_insertM]; exact ⟨fun h => h.elim (fun r => r ▸ ha) id, Or.inr⟩
    rwa [this]
  · rcases hA with ⟨k, hk, f, hf_bij⟩
    refine ⟨succOrdM k, mem_omegaM_succ hk, ?_⟩
    let f' : M := insertM (opairM a k) f
    have hf'_fn : IsFuncM f' (insertM a A) (succOrdM k) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases mem_insertM.mp hp with rfl | hpf
        · exact opairM_mem_prodM.mpr ⟨mem_insertM.mpr (Or.inl rfl), mem_succOrdM.mpr (Or.inl rfl)⟩
        · rcases mem_prodM.mp (hf_bij.1.1.1 p hpf) with ⟨x, hxA, y, hyk, rfl⟩
          exact opairM_mem_prodM.mpr ⟨mem_insertM.mpr (Or.inr hxA), mem_succOrdM.mpr (Or.inr hyk)⟩
      · intro x hx
        rcases mem_insertM.mp hx with rfl | hxA
        · refine ⟨k, mem_succOrdM.mpr (Or.inl rfl), mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
          rcases mem_insertM.mp hy with heq | hfy
          · exact (opairM_inj heq).2
          · exact (ha (opairM_mem_prodM.mp (hf_bij.1.1.1 _ hfy)).1).elim
        · obtain ⟨y, hyk, hxy, huniq⟩ := hf_bij.1.1.2 x hxA
          refine ⟨y, mem_succOrdM.mpr (Or.inr hyk), mem_insertM.mpr (Or.inr hxy), fun y' hy' => ?_⟩
          rcases mem_insertM.mp hy' with heq | hfy'
          · exact (ha ((opairM_inj heq).1 ▸ hxA)).elim
          · exact huniq y' hfy'
    have hf'_a : (f' ⬝ₘ a) = k := appM_eq_of_mem hf'_fn (mem_insertM.mpr (Or.inl rfl))
    have hf'_old : ∀ x : M, x ∈ₘ A → (f' ⬝ₘ x) = (f ⬝ₘ x) := fun x hxA =>
      appM_eq_of_mem hf'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hf_bij.1.1 hxA)))
    refine ⟨f', ⟨hf'_fn, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩, fun y hy => ?_⟩
    · rcases mem_insertM.mp hx₁ with h1 | hx₁A <;> rcases mem_insertM.mp hx₂ with h2 | hx₂A
      · exact h1.trans h2.symm
      · rw [h1, hf'_a, hf'_old x₂ hx₂A] at heq
        have hk : k ∈ₘ k := by
          conv_lhs => rw [heq]
          exact appM_mem hf_bij.1.1 hx₂A
        exact (mem_irreflM k hk).elim
      · rw [h2, hf'_a, hf'_old x₁ hx₁A] at heq
        have hk : k ∈ₘ k := by
          conv_lhs => rw [← heq]
          exact appM_mem hf_bij.1.1 hx₁A
        exact (mem_irreflM k hk).elim
      · rw [hf'_old x₁ hx₁A, hf'_old x₂ hx₂A] at heq
        exact hf_bij.1.2 x₁ hx₁A x₂ hx₂A heq
    · rcases mem_succOrdM.mp hy with rfl | hyk
      · exact ⟨a, mem_insertM.mpr (Or.inl rfl), hf'_a⟩
      · obtain ⟨x, hxA, hfx⟩ := hf_bij.2 y hyk
        exact ⟨x, mem_insertM.mpr (Or.inr hxA), (hf'_old x hxA).trans hfx⟩

lemma isFiniteM_union {A B : M} (hA : IsFiniteM A) (hB : IsFiniteM B) : IsFiniteM (A ∪ₘ B) := by
  -- Induction on `n ∈ₘ ωₘ` with `CardEqM B n`!
  rcases hB with ⟨n, hn, f, hf⟩
  have hP : Def1 M (fun k => ∀ B' : M, CardEqM B' k → IsFiniteM (A ∪ₘ B')) := by
    apply Def1.all_of_def2
    have h1 : Def2 M (fun k B' => CardEqM B' k) := def2_cardEqM.swap
    have h2 : Def2 M (fun _ B' => IsFiniteM (A ∪ₘ B')) :=
      Def2.of_def1_right (Def1.comp_fn (DefFn2.fix_left defFn2_unionM A) def1_isFiniteM)
    exact h1.imp h2
  refine omegaM_ind hP (fun B' hB0 => ?_) (fun k hk ih B' hBs => ?_) n hn B ⟨f, hf⟩
  · have hBe : B' = emptyM M := eq_emptyM_iff.mpr fun z hz => by
      rcases hB0 with ⟨g, hg⟩; exact notMem_emptyM _ (appM_mem hg.1.1 hz)
    have hu : A ∪ₘ B' = A := extM fun z => by rw [mem_unionM, hBe]; simp
    rwa [hu]
  · rcases hBs with ⟨g, hg⟩
    obtain ⟨b, hbB', hgb⟩ := hg.2 k (mem_succOrdM.mpr (Or.inl rfl))
    let B₀ : M := B' \ₘ singM b
    have hB₀_eq : CardEqM B₀ k := by
      refine ⟨restrictM g B₀, ⟨⟨fun p hp => ?_, fun x hx => ?_⟩, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩,
        fun y hy => ?_⟩
      · rcases mem_restrictM.mp hp with ⟨hpg, x, hx₀, y, rfl⟩
        have hxb : x ≠ b := fun h => (mem_sdiffM.mp hx₀).2 (mem_singM.mpr h)
        have hgy : (g ⬝ₘ x) = y := appM_eq_of_mem hg.1.1 hpg
        have hyk : y ∈ₘ k := by
          rcases mem_succOrdM.mp (opairM_mem_prodM.mp (hg.1.1.1 _ hpg)).2 with rfl | hlt
          · exact (hxb (hg.1.2 x (mem_sdiffM.mp hx₀).1 b hbB' (hgy.trans hgb.symm))).elim
          · exact hlt
        exact opairM_mem_prodM.mpr ⟨hx₀, hyk⟩
      · have hxB' : x ∈ₘ B' := (mem_sdiffM.mp hx).1
        have hxb : x ≠ b := fun h => (mem_sdiffM.mp hx).2 (mem_singM.mpr h)
        obtain ⟨y, hy, hxy, huniq⟩ := hg.1.1.2 x hxB'
        have hyk : y ∈ₘ k := by
          rcases mem_succOrdM.mp hy with rfl | hlt
          · exact (hxb (hg.1.2 x hxB' b hbB' ((appM_eq_of_mem hg.1.1 hxy).trans hgb.symm))).elim
          · exact hlt
        exact ⟨y, hyk, mem_restrictM.mpr ⟨hxy, x, hx, y, rfl⟩,
          fun y' hy' => huniq y' (mem_restrictM.mp hy').1⟩
      · have hB₀_sub : B₀ ⊆ₘ B' := sepM_sub _
        rw [appM_restrict hg.1.1 hB₀_sub hx₁, appM_restrict hg.1.1 hB₀_sub hx₂] at heq
        exact hg.1.2 x₁ (mem_sdiffM.mp hx₁).1 x₂ (mem_sdiffM.mp hx₂).1 heq
      · have hB₀_sub : B₀ ⊆ₘ B' := sepM_sub _
        obtain ⟨x, hxB', hgx⟩ := hg.2 y (mem_succOrdM.mpr (Or.inr hy))
        have hxb : x ≠ b := fun h => by
          have hky : k = y := hgb.symm.trans ((congrArg (appM g) h.symm).trans hgx)
          exact mem_irreflM k (hky ▸ hy)
        have hx₀ : x ∈ₘ B₀ := mem_sdiffM.mpr ⟨hxB', fun h => hxb (mem_singM.mp h)⟩
        exact ⟨x, hx₀, (appM_restrict hg.1.1 hB₀_sub hx₀).trans hgx⟩
    have hAB' : A ∪ₘ B' = insertM b (A ∪ₘ B₀) := by
      apply extM
      intro z
      simp only [mem_unionM, mem_insertM, B₀, mem_sdiffM, mem_singM]
      by_cases hzb : z = b
      · subst hzb; simp [hbB']
      · simp [hzb]
    rw [hAB']
    exact isFiniteM_insert (ih B₀ hB₀_eq)

lemma isFiniteM_prod {A B : M} (hA : IsFiniteM A) (hB : IsFiniteM B) : IsFiniteM (A ×ₘ B) := by
  rcases hA with ⟨n, hn, f, hf⟩
  have hP : Def1 M (fun k => ∀ A' : M, CardEqM A' k → IsFiniteM (A' ×ₘ B)) := by
    apply Def1.all_of_def2
    have h1 : Def2 M (fun k A' => CardEqM A' k) := def2_cardEqM.swap
    have hprod_def : DefFn1 M (fun A' => A' ×ₘ B) := by
      apply Def2.iff_of_equiv (R := fun A' P => ∀ p, p ∈ₘ P ↔ ∃ a b, a ∈ₘ A' ∧ b ∈ₘ B ∧ opairM a b
        = p)
      · intro A' P
        constructor
        · intro h
          apply extM; intro p; rw [mem_prodM, h p]
          exact exists_congr fun a => ⟨fun ⟨b, ha, hb, heq⟩ => ⟨ha, b, hb, heq.symm⟩,
            fun ⟨ha, b, hb, heq⟩ => ⟨b, ha, hb, heq.symm⟩⟩
        · intro h p; rw [← h, mem_prodM]
          exact exists_congr fun a => ⟨fun ⟨ha, b, hb, heq⟩ => ⟨b, ha, hb, heq.symm⟩,
            fun ⟨b, ha, hb, heq⟩ => ⟨ha, b, hb, heq.symm⟩⟩
      · apply Def2.all_of_def3
        have hl : Def3 M (fun _ P p => p ∈ₘ P) := Def3.of_def2_12 Def2.mem.swap
        have h5 : Definable M (fun xs : Fin 5 → M =>
            xs 3 ∈ₘ xs 0 ∧ xs 4 ∈ₘ B ∧ opairM (xs 3) (xs 4) = xs 2) :=
          (Definable.mem 3 0).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![4] : Fin 1 → Fin 5)) (Def1.mem_const B))).and
           (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3, 4, 2] : Fin 3 → Fin 5)) defFn2_opairM)))
        have h4 : Definable M (fun xs : Fin 4 → M =>
            ∃ b, xs 3 ∈ₘ xs 0 ∧ b ∈ₘ B ∧ opairM (xs 3) b = xs 2) :=
          Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
        have hr : Def3 M (fun A' _ p => ∃ a b, a ∈ₘ A' ∧ b ∈ₘ B ∧ opairM a b = p) :=
          Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
        exact hl.iff hr
    have h2 : Def2 M (fun _ A' => IsFiniteM (A' ×ₘ B)) :=
      Def2.of_def1_right (Def1.comp_fn hprod_def def1_isFiniteM)
    exact h1.imp h2
  refine omegaM_ind hP (fun A' hA0 => ?_) (fun k hk ih A' hAs => ?_) n hn A ⟨f, hf⟩
  · have hAe : A' = emptyM M := eq_emptyM_iff.mpr fun z hz => by
      rcases hA0 with ⟨g, hg⟩; exact notMem_emptyM _ (appM_mem hg.1.1 hz)
    have hpe : A' ×ₘ B = emptyM M := eq_emptyM_iff.mpr fun p hp => by
      rcases mem_prodM.mp hp with ⟨a, ha, _⟩; rw [hAe] at ha; exact notMem_emptyM a ha
    rw [hpe]; exact isFiniteM_empty
  · rcases hAs with ⟨g, hg⟩
    obtain ⟨a, haA', hga⟩ := hg.2 k (mem_succOrdM.mpr (Or.inl rfl))
    let A₀ : M := A' \ₘ singM a
    have hA₀_eq : CardEqM A₀ k := by
      refine ⟨restrictM g A₀, ⟨⟨fun p hp => ?_, fun x hx => ?_⟩, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩,
        fun y hy => ?_⟩
      · rcases mem_restrictM.mp hp with ⟨hpg, x, hx₀, y, rfl⟩
        have hxa : x ≠ a := fun h => (mem_sdiffM.mp hx₀).2 (mem_singM.mpr h)
        have hgy : (g ⬝ₘ x) = y := appM_eq_of_mem hg.1.1 hpg
        have hyk : y ∈ₘ k := by
          rcases mem_succOrdM.mp (opairM_mem_prodM.mp (hg.1.1.1 _ hpg)).2 with rfl | hlt
          · exact (hxa (hg.1.2 x (mem_sdiffM.mp hx₀).1 a haA' (hgy.trans hga.symm))).elim
          · exact hlt
        exact opairM_mem_prodM.mpr ⟨hx₀, hyk⟩
      · have hxA' : x ∈ₘ A' := (mem_sdiffM.mp hx).1
        have hxa : x ≠ a := fun h => (mem_sdiffM.mp hx).2 (mem_singM.mpr h)
        obtain ⟨y, hy, hxy, huniq⟩ := hg.1.1.2 x hxA'
        have hyk : y ∈ₘ k := by
          rcases mem_succOrdM.mp hy with rfl | hlt
          · exact (hxa (hg.1.2 x hxA' a haA' ((appM_eq_of_mem hg.1.1 hxy).trans hga.symm))).elim
          · exact hlt
        exact ⟨y, hyk, mem_restrictM.mpr ⟨hxy, x, hx, y, rfl⟩,
          fun y' hy' => huniq y' (mem_restrictM.mp hy').1⟩
      · have hA₀_sub : A₀ ⊆ₘ A' := sepM_sub _
        rw [appM_restrict hg.1.1 hA₀_sub hx₁, appM_restrict hg.1.1 hA₀_sub hx₂] at heq
        exact hg.1.2 x₁ (mem_sdiffM.mp hx₁).1 x₂ (mem_sdiffM.mp hx₂).1 heq
      · have hA₀_sub : A₀ ⊆ₘ A' := sepM_sub _
        obtain ⟨x, hxA', hgx⟩ := hg.2 y (mem_succOrdM.mpr (Or.inr hy))
        have hxa : x ≠ a := fun h => by
          have hky : k = y := hga.symm.trans ((congrArg (appM g) h.symm).trans hgx)
          exact mem_irreflM k (hky ▸ hy)
        have hx₀ : x ∈ₘ A₀ := mem_sdiffM.mpr ⟨hxA', fun h => hxa (mem_singM.mp h)⟩
        exact ⟨x, hx₀, (appM_restrict hg.1.1 hA₀_sub hx₀).trans hgx⟩
    have hslice : IsFiniteM (singM a ×ₘ B) := by
      rcases hB with ⟨m, hm, hb_f, hb_bij⟩
      refine ⟨m, hm, ?_⟩
      -- Map `⟨a, b⟩ₘ ↦ hb_f ⬝ₘ b`
      let mapB : M := mkFuncM B (g := fun b => opairM a b) (DefFn2.fix_left defFn2_opairM a)
      have hmapB_bij : IsBijM mapB B (singM a ×ₘ B) := by
        have hmem : ∀ b : M, b ∈ₘ B → opairM a b ∈ₘ (singM a ×ₘ B) :=
          fun b hb => opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl, hb⟩
        refine ⟨⟨isFuncM_mkFuncM _ hmem, fun b₁ hb₁ b₂ hb₂ heq => ?_⟩, fun p hp => ?_⟩
        · rw [appM_mkFuncM _ hmem hb₁, appM_mkFuncM _ hmem hb₂] at heq
          exact (opairM_inj heq).2
        · rcases mem_prodM.mp hp with ⟨a', ha', b, hb, rfl⟩
          rw [mem_singM.mp ha']
          exact ⟨b, hb, appM_mkFuncM _ hmem hb⟩
      exact cardEqM_trans (cardEqM_symm ⟨mapB, hmapB_bij⟩) ⟨hb_f, hb_bij⟩
    have hsplit : (A' ×ₘ B) = (singM a ×ₘ B) ∪ₘ (A₀ ×ₘ B) := by
      apply extM
      intro p
      simp only [mem_unionM, mem_prodM, mem_singM, A₀, mem_sdiffM]
      constructor
      · rintro ⟨x, hxA', b, hb, rfl⟩
        by_cases hxa : x = a
        · exact Or.inl ⟨a, rfl, b, hb, hxa ▸ rfl⟩
        · exact Or.inr ⟨x, ⟨hxA', hxa⟩, b, hb, rfl⟩
      · rintro (⟨x, rfl, b, hb, rfl⟩ | ⟨x, ⟨hxA', _⟩, b, hb, rfl⟩)
        · exact ⟨x, haA', b, hb, rfl⟩
        · exact ⟨x, hxA', b, hb, rfl⟩
    rw [hsplit]
    exact isFiniteM_union hslice (ih A₀ hA₀_eq)

lemma cardEqM_prod_congr {A₁ A₂ B₁ B₂ : M} (hA : CardEqM A₁ A₂) (hB : CardEqM B₁ B₂) :
    CardEqM (A₁ ×ₘ B₁) (A₂ ×ₘ B₂) := by
  rcases hA with ⟨f, hf⟩
  rcases hB with ⟨g, hg⟩
  -- Build the graph `h = {⟨⟨a, b⟩ₘ, ⟨f ⬝ₘ a, g ⬝ₘ b⟩ₘ⟩ₘ | a ∈ₘ A₁, b ∈ₘ B₁}` via `sepM`!
  have hpred : Def1 M (fun q => ∃ a b : M, a ∈ₘ A₁ ∧ b ∈ₘ B₁ ∧
      opairM (opairM a b) (opairM (f ⬝ₘ a) (g ⬝ₘ b)) = q) := by
    have hop_q : Def3 M (fun q a b => opairM (opairM a b) (opairM (f ⬝ₘ a) (g ⬝ₘ b)) = q) := by
      -- Build in small 1-quantifier steps:
      have h4_fg : Definable M (fun xs : Fin 4 → M => opairM (xs 1) (xs 2) = xs 3) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) defFn2_opairM)
      -- First `Def3 M (fun a b fg => opairM (f ⬝ₘ a) (g ⬝ₘ b) = fg)`
      have hfg3 : Def3 M (fun a b fg => opairM (f ⬝ₘ a) (g ⬝ₘ b) = fg) := by
        have h5 : Definable M (fun xs : Fin 5 → M =>
            (f ⬝ₘ xs 0) = xs 3 ∧ (g ⬝ₘ xs 1) = xs 4 ∧ opairM (xs 3) (xs 4) = xs 2) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
              f))).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
              g))).and
           (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![3, 4, 2] : Fin 3 → Fin 5)) defFn2_opairM)))
        have h4 : Definable M (fun xs : Fin 4 → M =>
            ∃ gb, (f ⬝ₘ xs 0) = xs 3 ∧ (g ⬝ₘ xs 1) = gb ∧ opairM (xs 3) gb = xs 2) :=
          Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
        have h3 : Def3 M (fun a b fg => ∃ fa gb, (f ⬝ₘ a) = fa ∧ (g ⬝ₘ b) = gb ∧ opairM fa gb =
          fg) :=
          Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
        exact h3.iff_of_equiv fun a b fg =>
          ⟨fun ⟨fa, gb, hfa, hgb, h⟩ => by rw [hfa, hgb, h],
           fun h => ⟨f ⬝ₘ a, g ⬝ₘ b, rfl, rfl, h⟩⟩
      -- Now `Def3 M (fun q a b => ∃ ab fg, opairM a b = ab ∧ opairM (f ⬝ₘ a) (g ⬝ₘ b) = fg ∧
      -- opairM ab fg = q)`
      have h5' : Definable M (fun xs : Fin 5 → M =>
          opairM (xs 1) (xs 2) = xs 3 ∧ opairM (f ⬝ₘ xs 1) (g ⬝ₘ xs 2) = xs 4 ∧ opairM (xs 3)
            (xs 4) = xs 0) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 5)) defFn2_opairM)).and
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 5)) hfg3)).and
         (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 4, 0] : Fin 3 → Fin 5)) defFn2_opairM)))
      have h4' : Definable M (fun xs : Fin 4 → M =>
          ∃ fg, opairM (xs 1) (xs 2) = xs 3 ∧ opairM (f ⬝ₘ xs 1) (g ⬝ₘ xs 2) = fg ∧ opairM
            (xs 3) fg = xs 0) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5')
      have h3' : Def3 M (fun q a b =>
          ∃ ab fg, opairM a b = ab ∧ opairM (f ⬝ₘ a) (g ⬝ₘ b) = fg ∧ opairM ab fg = q) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4')
      exact h3'.iff_of_equiv fun q a b =>
        ⟨fun ⟨ab, fg, hab, hfg, hq⟩ => by rw [hab, hfg, hq],
         fun h => ⟨opairM a b, opairM (f ⬝ₘ a) (g ⬝ₘ b), rfl, rfl, h⟩⟩
    exact Def1.ex_of_def2 <| Def2.ex_of_def3 <|
      (Def3.of_def1_1 (Def1.mem_const A₁)).and ((Def3.of_def1_2 (Def1.mem_const B₁)).and hop_q)
  let h : M := sepM ((A₁ ×ₘ B₁) ×ₘ (A₂ ×ₘ B₂)) hpred
  have hh_mem : ∀ q : M, q ∈ₘ h ↔ ∃ a b : M, a ∈ₘ A₁ ∧ b ∈ₘ B₁ ∧
      opairM (opairM a b) (opairM (f ⬝ₘ a) (g ⬝ₘ b)) = q := by
    intro q
    simp only [h, mem_sepM]
    constructor
    · exact fun x => x.2
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨ha, hb⟩,
        opairM_mem_prodM.mpr ⟨appM_mem hf.1.1 ha, appM_mem hg.1.1 hb⟩⟩, a, b, ha, hb, rfl⟩
  have hh_fn : IsFuncM h (A₁ ×ₘ B₁) (A₂ ×ₘ B₂) := by
    refine ⟨sepM_sub _, fun p hp => ?_⟩
    rcases mem_prodM.mp hp with ⟨a, ha, b, hb, rfl⟩
    refine ⟨opairM (f ⬝ₘ a) (g ⬝ₘ b), opairM_mem_prodM.mpr ⟨appM_mem hf.1.1 ha, appM_mem hg.1.1 hb⟩,
      (hh_mem _).mpr ⟨a, b, ha, hb, rfl⟩, fun y hy => ?_⟩
    rcases (hh_mem _).mp hy with ⟨a', b', _, _, heq⟩
    obtain ⟨h1, h2⟩ := opairM_inj heq
    obtain ⟨rfl, rfl⟩ := opairM_inj h1
    exact h2.symm
  refine ⟨h, ⟨hh_fn, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩, fun q hq => ?_⟩
  · rcases mem_prodM.mp hp₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases mem_prodM.mp hp₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    rw [appM_eq_of_mem hh_fn ((hh_mem _).mpr ⟨a₁, b₁, ha₁, hb₁, rfl⟩),
        appM_eq_of_mem hh_fn ((hh_mem _).mpr ⟨a₂, b₂, ha₂, hb₂, rfl⟩)] at heq
    obtain ⟨hf_eq, hg_eq⟩ := opairM_inj heq
    rw [hf.1.2 a₁ ha₁ a₂ ha₂ hf_eq, hg.1.2 b₁ hb₁ b₂ hb₂ hg_eq]
  · rcases mem_prodM.mp hq with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    obtain ⟨a₁, ha₁, hfa⟩ := hf.2 a₂ ha₂
    obtain ⟨b₁, hb₁, hgb⟩ := hg.2 b₂ hb₂
    refine ⟨opairM a₁ b₁, opairM_mem_prodM.mpr ⟨ha₁, hb₁⟩, ?_⟩
    rw [appM_eq_of_mem hh_fn ((hh_mem _).mpr ⟨a₁, b₁, ha₁, hb₁, rfl⟩), hfa, hgb]

/-! ### 2. Hessenberg's Theorem: `κ ×ₘ κ ≃ₘ κ` for Every Infinite Cardinal `κ` -/

/-- The canonical Gödel–Hessenberg strict well-order on `α ×ₘ α` for an ordinal `α`:
`(a₁, b₁) <_H (a₂, b₂)` iff `max(a₁, b₁) < max(a₂, b₂)` or equal max with lexicographic order. -/
def HessLtM (p q : M) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : M, p = opairM a₁ b₁ ∧ q = opairM a₂ b₂ ∧
    ((a₁ ∪ₘ b₁) ∈ₘ (a₂ ∪ₘ b₂) ∨
     ((a₁ ∪ₘ b₁) = (a₂ ∪ₘ b₂) ∧ (a₁ ∈ₘ a₂ ∨ (a₁ = a₂ ∧ b₁ ∈ₘ b₂))))

lemma ord_union_eq_max {a b : M} (ha : IsOrdinalM a) (hb : IsOrdinalM b) :
    (a ∪ₘ b) = a ∨ (a ∪ₘ b) = b := by
  rcases ord_trichotomy ha hb with hlt | rfl | hgt
  · right; exact extM fun z => by
      rw [mem_unionM]; exact ⟨fun h => h.elim (hb.1 a hlt z) id, Or.inr⟩
  · left; exact extM fun z => by rw [mem_unionM, or_self]
  · left; exact extM fun z => by
      rw [mem_unionM]; exact ⟨fun h => h.elim id (ha.1 b hgt z), Or.inl⟩

lemma ord_union_isOrdinal {a b : M} (ha : IsOrdinalM a) (hb : IsOrdinalM b) :
    IsOrdinalM (a ∪ₘ b) := by
  rcases ord_union_eq_max ha hb with h | h <;> rwa [h]

lemma def2_hessLtM : Def2 M (HessLtM (M := M)) := by
  -- Variables in `Fin 6`: `0:p, 1:q, 2:a₁, 3:b₁, 4:a₂, 5:b₂`
  have hu_lt : Definable M (fun xs : Fin 6 → M => (xs 2 ∪ₘ xs 3) ∈ₘ (xs 4 ∪ₘ xs 5)) := by
    have h8 : Definable M (fun xs : Fin 8 → M =>
        (xs 2 ∪ₘ xs 3) = xs 6 ∧ (xs 4 ∪ₘ xs 5) = xs 7 ∧ xs 6 ∈ₘ xs 7) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 3, 6] : Fin 3 → Fin 8)) defFn2_unionM)).and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![4, 5, 7] : Fin 3 → Fin 8)) defFn2_unionM)).and
       (Definable.mem 6 7))
    have h7 : Definable M (fun xs : Fin 7 → M =>
        ∃ v, (xs 2 ∪ₘ xs 3) = xs 6 ∧ (xs 4 ∪ₘ xs 5) = v ∧ xs 6 ∈ₘ v) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h8)
    have h6' : Definable M (fun xs : Fin 6 → M =>
        ∃ u v, (xs 2 ∪ₘ xs 3) = u ∧ (xs 4 ∪ₘ xs 5) = v ∧ u ∈ₘ v) :=
      Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h7)
    exact h6'.iff_of_equiv fun xs =>
      ⟨fun ⟨u, v, hu, hv, hlt⟩ => by rw [hu, hv]; exact hlt,
       fun h => ⟨xs 2 ∪ₘ xs 3, xs 4 ∪ₘ xs 5, rfl, rfl, h⟩⟩
  have hu_eq : Definable M (fun xs : Fin 6 → M => (xs 2 ∪ₘ xs 3) = (xs 4 ∪ₘ xs 5)) := by
    have h7 : Definable M (fun xs : Fin 7 → M => (xs 2 ∪ₘ xs 3) = xs 6 ∧ (xs 4 ∪ₘ xs 5) = xs 6) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 3, 6] : Fin 3 → Fin 7)) defFn2_unionM)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![4, 5, 6] : Fin 3 → Fin 7)) defFn2_unionM))
    exact (Definable.ex h7).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨u, h₁, h₂⟩ => h₁.trans h₂.symm, fun h => ⟨xs 2 ∪ₘ xs 3, rfl, h.symm⟩⟩
  have h6 : Definable M (fun xs : Fin 6 → M =>
      opairM (xs 2) (xs 3) = xs 0 ∧ opairM (xs 4) (xs 5) = xs 1 ∧
      ((xs 2 ∪ₘ xs 3) ∈ₘ (xs 4 ∪ₘ xs 5) ∨
       ((xs 2 ∪ₘ xs 3) = (xs 4 ∪ₘ xs 5) ∧ (xs 2 ∈ₘ xs 4 ∨ (xs 2 = xs 4 ∧ xs 3 ∈ₘ xs 5))))) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 3, 0] : Fin 3 → Fin 6)) defFn2_opairM)).and
    ((Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![4, 5, 1] : Fin 3 → Fin 6)) defFn2_opairM)).and
     (hu_lt.or (hu_eq.and ((Definable.mem 2 4).or ((Definable.eq 2 4).and (Definable.mem 3 5))))))
  have h5 : Definable M (fun xs : Fin 5 → M =>
      ∃ b₂, opairM (xs 2) (xs 3) = xs 0 ∧ opairM (xs 4) b₂ = xs 1 ∧
      ((xs 2 ∪ₘ xs 3) ∈ₘ (xs 4 ∪ₘ b₂) ∨
       ((xs 2 ∪ₘ xs 3) = (xs 4 ∪ₘ b₂) ∧ (xs 2 ∈ₘ xs 4 ∨ (xs 2 = xs 4 ∧ xs 3 ∈ₘ b₂))))) :=
    Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h6)
  have h4 : Definable M (fun xs : Fin 4 → M =>
      ∃ a₂ b₂, opairM (xs 2) (xs 3) = xs 0 ∧ opairM a₂ b₂ = xs 1 ∧
      ((xs 2 ∪ₘ xs 3) ∈ₘ (a₂ ∪ₘ b₂) ∨
       ((xs 2 ∪ₘ xs 3) = (a₂ ∪ₘ b₂) ∧ (xs 2 ∈ₘ a₂ ∨ (xs 2 = a₂ ∧ xs 3 ∈ₘ b₂))))) :=
    Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
  have h3 : Definable M (fun xs : Fin 3 → M =>
      ∃ b₁ a₂ b₂, opairM (xs 2) b₁ = xs 0 ∧ opairM a₂ b₂ = xs 1 ∧
      ((xs 2 ∪ₘ b₁) ∈ₘ (a₂ ∪ₘ b₂) ∨
       ((xs 2 ∪ₘ b₁) = (a₂ ∪ₘ b₂) ∧ (xs 2 ∈ₘ a₂ ∨ (xs 2 = a₂ ∧ b₁ ∈ₘ b₂))))) :=
    Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
  have h2 : Def2 M (fun p q =>
      ∃ a₁ b₁ a₂ b₂, opairM a₁ b₁ = p ∧ opairM a₂ b₂ = q ∧
      ((a₁ ∪ₘ b₁) ∈ₘ (a₂ ∪ₘ b₂) ∨
       ((a₁ ∪ₘ b₁) = (a₂ ∪ₘ b₂) ∧ (a₁ ∈ₘ a₂ ∨ (a₁ = a₂ ∧ b₁ ∈ₘ b₂))))) :=
    Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]) (Definable.ex h3)
  exact h2.iff_of_equiv fun p q => by
    simp only [HessLtM]
    exact exists_congr fun a₁ => exists_congr fun b₁ => exists_congr fun a₂ => exists_congr
      fun b₂ =>
      and_congr eq_comm (and_congr eq_comm Iff.rfl)

/-- Shifting the naturals absorbs the extra point in the successor of an infinite ordinal. -/
private theorem cardEqM_succ_of_omega_sub (m : M) (hm_inf : omegaM M ⊆ₘ m) :
    CardEqM m (succOrdM m) := by
  classical
  let sh : M → M := fun x =>
    if x = emptyM M then m
    else if h : ∃ k : M, k ∈ₘ omegaM M ∧ x = succOrdM k then Classical.choose h
    else x
  have hsh_def : DefFn1 M sh := by
    have hs_rel : Def2 M (fun x k => k ∈ₘ omegaM M ∧ x = succOrdM k) :=
      (Def2.of_def1_right (Def1.mem_const (omegaM M))).and
        (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)
    have hs_ex : Def1 M (fun x => ∃ k, k ∈ₘ omegaM M ∧ x = succOrdM k) :=
      Def1.ex_of_def2 hs_rel
    apply Def2.iff_of_equiv
      (R := fun x y => (x = emptyM M ∧ y = m) ∨
        (x ≠ emptyM M ∧ y ∈ₘ omegaM M ∧ x = succOrdM y) ∨
        (x ≠ emptyM M ∧ (¬ ∃ k, k ∈ₘ omegaM M ∧ x = succOrdM k) ∧ y = x))
    · intro x y
      dsimp only [sh]
      split_ifs with h1 h2
      · constructor
        · rintro (⟨_, hy⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
          · exact hy.symm
          · exact (hne h1).elim
          · exact (hne h1).elim
        · rintro rfl; exact Or.inl ⟨h1, rfl⟩
      · constructor
        · rintro (⟨hx0, _⟩ | ⟨_, hyω, hxy⟩ | ⟨_, hnot, _⟩)
          · exact (h1 hx0).elim
          · have hch := Classical.choose_spec h2
            exact succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal hch.1)
              (isOrdinalM_mem omegaM_isOrdinal hyω) (hch.2.symm.trans hxy)
          · exact (hnot h2).elim
        · rintro rfl
          have hch := Classical.choose_spec h2
          exact Or.inr (Or.inl ⟨h1, hch.1, hch.2⟩)
      · constructor
        · rintro (⟨hx0, _⟩ | ⟨_, hyω, hxy⟩ | ⟨_, _, hyx⟩)
          · exact (h1 hx0).elim
          · exact (h2 ⟨y, hyω, hxy⟩).elim
          · exact hyx.symm
        · rintro rfl; exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)
    · exact ((Def2.of_def1_left (Def1.eq_const (emptyM M))).and (Def2.of_def1_right
      (Def1.eq_const m))).or
        (((Def2.of_def1_left (Def1.eq_const (emptyM M)).not).and hs_rel).or
         ((Def2.of_def1_left (Def1.eq_const (emptyM M)).not).and
           ((Def2.of_def1_left hs_ex.not).and Def2.eq.swap)))
  have hsh_mem : ∀ x : M, x ∈ₘ m → sh x ∈ₘ succOrdM m := by
    intro x hxm
    dsimp only [sh]
    split_ifs with h1 h2
    · exact mem_succOrdM.mpr (Or.inl rfl)
    · exact mem_succOrdM.mpr (Or.inr (hm_inf _ (Classical.choose_spec h2).1))
    · exact mem_succOrdM.mpr (Or.inr hxm)
  have hsh_bij : IsBijM (mkFuncM m hsh_def) m (succOrdM m) := by
    refine ⟨⟨isFuncM_mkFuncM hsh_def hsh_mem, fun x₁ hx₁ x₂ hx₂ heq' => ?_⟩, fun y hy => ?_⟩
    · rw [appM_mkFuncM hsh_def hsh_mem hx₁, appM_mkFuncM hsh_def hsh_mem hx₂] at heq'
      dsimp only [sh] at heq'
      by_cases h1 : x₁ = emptyM M <;> by_cases h2 : x₂ = emptyM M
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte] at heq'
        split_ifs at heq' with h3
        · have hbad : m ∈ₘ m := by
            conv_lhs => rw [heq']
            exact hm_inf _ (Classical.choose_spec h3).1
          exact (mem_irreflM m hbad).elim
        · have hbad : m ∈ₘ m := by
            conv_lhs => rw [heq']
            exact hx₂
          exact (mem_irreflM m hbad).elim
      · simp only [h1, h2, ↓reduceIte] at heq'
        split_ifs at heq' with h3
        · have hbad : m ∈ₘ m := by
            conv_lhs => rw [← heq']
            exact hm_inf _ (Classical.choose_spec h3).1
          exact (mem_irreflM m hbad).elim
        · have hbad : m ∈ₘ m := by
            conv_lhs => rw [← heq']
            exact hx₁
          exact (mem_irreflM m hbad).elim
      · simp only [h1, h2, ↓reduceIte] at heq'
        by_cases h3 : ∃ k, k ∈ₘ omegaM M ∧ x₁ = succOrdM k <;>
        by_cases h4 : ∃ k, k ∈ₘ omegaM M ∧ x₂ = succOrdM k <;>
        simp only [h3, h4, ↓reduceDIte] at heq'
        · rw [(Classical.choose_spec h3).2, (Classical.choose_spec h4).2, heq']
        · exfalso
          have hx₂ω : x₂ ∈ₘ omegaM M := heq' ▸ (Classical.choose_spec h3).1
          rcases ord_cases (isOrdinalM_mem omegaM_isOrdinal hx₂ω) with h0 | ⟨k, _,
            hk⟩ | hlim
          · exact h2 h0
          · exact h4 ⟨k, omegaM_isOrdinal.1 _ hx₂ω k (hk ▸ mem_succOrdM.mpr (Or.inl rfl)),
            hk⟩
          · exact omegaM_minimal hx₂ω hlim
        · exfalso
          have hx₁ω : x₁ ∈ₘ omegaM M := heq'.symm ▸ (Classical.choose_spec h4).1
          rcases ord_cases (isOrdinalM_mem omegaM_isOrdinal hx₁ω) with h0 | ⟨k, _,
            hk⟩ | hlim
          · exact h1 h0
          · exact h3 ⟨k, omegaM_isOrdinal.1 _ hx₁ω k (hk ▸ mem_succOrdM.mpr (Or.inl rfl)),
            hk⟩
          · exact omegaM_minimal hx₁ω hlim
        · exact heq'
    · rcases mem_succOrdM.mp hy with rfl | hym
      · refine ⟨emptyM M, hm_inf _ mem_omegaM_zero, ?_⟩
        rw [appM_mkFuncM hsh_def hsh_mem (hm_inf _ mem_omegaM_zero)]
        simp [sh]
      · by_cases hyω : y ∈ₘ omegaM M
        · have hys : succOrdM y ∈ₘ m := hm_inf _ (mem_omegaM_succ hyω)
          refine ⟨succOrdM y, hys, ?_⟩
          rw [appM_mkFuncM hsh_def hsh_mem hys]
          have hne0 : succOrdM y ≠ emptyM M := ne_emptyM_iff.mpr ⟨y, mem_succOrdM.mpr
            (Or.inl rfl)⟩
          have hex : ∃ k : M, k ∈ₘ omegaM M ∧ succOrdM y = succOrdM k := ⟨y, hyω, rfl⟩
          dsimp only [sh]
          simp only [hne0, ↓reduceIte, hex, ↓reduceDIte]
          exact succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal (Classical.choose_spec hex).1)
            (isOrdinalM_mem omegaM_isOrdinal hyω) (Classical.choose_spec hex).2.symm
        · refine ⟨y, hym, ?_⟩
          rw [appM_mkFuncM hsh_def hsh_mem hym]
          have hne0 : y ≠ emptyM M := fun h => hyω (h ▸ mem_omegaM_zero)
          have hnot : ¬ ∃ k : M, k ∈ₘ omegaM M ∧ y = succOrdM k := by
            rintro ⟨k, hk, rfl⟩; exact hyω (mem_omegaM_succ hk)
          dsimp only [sh]
          simp [hne0, hnot]
  exact ⟨mkFuncM m hsh_def, hsh_bij⟩

private theorem hessenberg_predicate_def :
    Def1 M (fun κ => IsInfCardinalM κ → CardEqM (κ ×ₘ κ) κ) := by
  have hinf : Def1 M (IsInfCardinalM (M := M)) :=
    Def1.iff_of_equiv (fun x => by
      have := realize_isInfCardinalF_iff (M := M) (n := 1) 0 Empty.elim ![x]
      simpa using this) (Def1.of_formula (isInfCardinalF 0))
  have hsq : DefFn1 M (fun κ => κ ×ₘ κ) := by
    apply Def2.iff_of_equiv (R := fun κ P => ∀ p, p ∈ₘ P ↔ ∃ a b, a ∈ₘ κ ∧ b ∈ₘ κ ∧ opairM a b =
      p)
    · intro κ P
      constructor
      · intro h
        apply extM; intro p; rw [mem_prodM, h p]
        exact exists_congr fun a => ⟨fun ⟨b, ha, hb, heq⟩ => ⟨ha, b, hb, heq.symm⟩,
          fun ⟨ha, b, hb, heq⟩ => ⟨b, ha, hb, heq.symm⟩⟩
      · intro h p; rw [← h, mem_prodM]
        exact exists_congr fun a => ⟨fun ⟨ha, b, hb, heq⟩ => ⟨b, ha, hb, heq.symm⟩,
          fun ⟨b, ha, hb, heq⟩ => ⟨ha, b, hb, heq.symm⟩⟩
    · apply Def2.all_of_def3
      have hl : Def3 M (fun _ P p => p ∈ₘ P) := Def3.of_def2_12 Def2.mem.swap
      have h5 : Definable M (fun xs : Fin 5 → M =>
          xs 3 ∈ₘ xs 0 ∧ xs 4 ∈ₘ xs 0 ∧ opairM (xs 3) (xs 4) = xs 2) :=
        (Definable.mem 3 0).and
        ((Definable.mem 4 0).and
         (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 4, 2] : Fin 3 → Fin 5)) defFn2_opairM)))
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∃ b, xs 3 ∈ₘ xs 0 ∧ b ∈ₘ xs 0 ∧ opairM (xs 3) b = xs 2) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
      have hr : Def3 M (fun κ _ p => ∃ a b, a ∈ₘ κ ∧ b ∈ₘ κ ∧ opairM a b = p) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
      exact hl.iff hr
  have hceq : Def1 M (fun κ => CardEqM (κ ×ₘ κ) κ) :=
    (Def1.ex_of_def2 (hsq.and def2_cardEqM.swap)).iff_of_equiv fun κ =>
      ⟨fun ⟨P, hP, hEq⟩ => by dsimp only at hP; rw [hP]; exact hEq, fun h => ⟨κ ×ₘ κ, rfl, h⟩⟩
  exact hinf.imp hceq

private theorem hessenberg_least {κ' : M} (hκ' : IsOrdinalM κ') :
    ∀ S : M, S ⊆ₘ (κ' ×ₘ κ') → (∃ p : M, p ∈ₘ S) →
      ∃ p : M, p ∈ₘ S ∧ ∀ q : M, q ∈ₘ S → q = p ∨ HessLtM p q := by
  intro S hS hSne
  have hm_ex : ∃ m : M, IsOrdinalM m ∧ ∃ a b : M, opairM a b ∈ₘ S ∧ (a ∪ₘ b) = m := by
    obtain ⟨p, hpS⟩ := hSne
    rcases mem_prodM.mp (hS p hpS) with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a ∪ₘ b, ord_union_isOrdinal (isOrdinalM_mem hκ' ha) (isOrdinalM_mem hκ' hb), a, b,
      hpS, rfl⟩
  have hm_def : Def1 M (fun m => ∃ a b : M, opairM a b ∈ₘ S ∧ (a ∪ₘ b) = m) := by
    have h3 : Def3 M (fun m a b => opairM a b ∈ₘ S ∧ (a ∪ₘ b) = m) :=
      (Def3.of_def2_12 (Def2.of_def3_third S
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)))).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_unionM))
    exact Def1.ex_of_def2 (Def2.ex_of_def3 h3)
  obtain ⟨m, hm_ord, ⟨a₀, b₀, hp₀, hm₀⟩, hm_min⟩ := ord_least hm_def hm_ex
  have ha_def : Def1 M (fun a => ∃ b : M, opairM a b ∈ₘ S ∧ (a ∪ₘ b) = m) :=
    Def1.ex_of_def2 ((Def2.of_def3_third S
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM))).and
      (Def2.of_def3_third m defFn2_unionM))
  have ha₀_ord : IsOrdinalM a₀ := isOrdinalM_mem hκ' (opairM_mem_prodM.mp (hS _ hp₀)).1
  obtain ⟨a, ha_ord, ⟨b₁, hp₁, hm₁⟩, ha_min⟩ := ord_least ha_def ⟨a₀, ha₀_ord, b₀, hp₀, hm₀⟩
  have hmemS3 : Def3 M (fun a b S' => opairM a b ∈ₘ S') :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)
  have hb_def : Def1 M (fun b => opairM a b ∈ₘ S ∧ (a ∪ₘ b) = m) :=
    (Def1.of_def2_left a (Def2.of_def3_third S hmemS3)).and
    (Def1.of_def2_left a (Def2.of_def3_third m defFn2_unionM))
  have hb₁_ord : IsOrdinalM b₁ := isOrdinalM_mem hκ' (opairM_mem_prodM.mp (hS _ hp₁)).2
  obtain ⟨b, hb_ord, ⟨hp, hmb⟩, hb_min⟩ := ord_least hb_def ⟨b₁, hb₁_ord, hp₁, hm₁⟩
  refine ⟨opairM a b, hp, fun q hqS => ?_⟩
  rcases mem_prodM.mp (hS q hqS) with ⟨a', ha', b', hb', rfl⟩
  have ha'_ord : IsOrdinalM a' := isOrdinalM_mem hκ' ha'
  have hb'_ord : IsOrdinalM b' := isOrdinalM_mem hκ' hb'
  have hm'_ord : IsOrdinalM (a' ∪ₘ b') := ord_union_isOrdinal ha'_ord hb'_ord
  rcases ord_trichotomy hm_ord hm'_ord with hlt | heq | hgt
  · exact Or.inr ⟨a, b, a', b', rfl, rfl, Or.inl (hmb.symm ▸ hlt)⟩
  · rcases ord_trichotomy ha_ord ha'_ord with halt | rfl | hagt
    · exact Or.inr ⟨a, b, a', b', rfl, rfl, Or.inr ⟨hmb.trans heq, Or.inl halt⟩⟩
    · rcases ord_trichotomy hb_ord hb'_ord with hblt | rfl | hbgt
      · exact Or.inr ⟨a, b, a, b', rfl, rfl, Or.inr ⟨hmb.trans heq, Or.inr ⟨rfl, hblt⟩⟩⟩
      · exact Or.inl rfl
      · exact (hb_min b' hbgt ⟨hqS, heq.symm⟩).elim
    · exact (ha_min a' hagt ⟨b', hqS, heq.symm⟩).elim
  · exact (hm_min (a' ∪ₘ b') hgt ⟨a', b', hqS, rfl⟩).elim

open scoped Classical in
private noncomputable def hessenbergNext (star f : M) : M :=
    if h : ∃ p : M, p ∈ₘ (star \ₘ ranM f) ∧ ∀ q : M, q ∈ₘ (star \ₘ ranM f) → q = p ∨
      HessLtM p q then
      Classical.choose h
    else star

private theorem hessenbergNext_def (star : M) : DefFn1 M (hessenbergNext star) := by
  classical
  have hdiff : Def2 M (fun f p => p ∈ₘ star ∧ ¬ (p ∈ₘ ranM f)) :=
    (Def2.of_def1_right (Def1.mem_const star)).and
      ((Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_ranM).and (Def3.of_def2_12
        Def2.mem))).iff_of_equiv
        fun f p => ⟨fun ⟨r, hr, hpr⟩ => hr ▸ hpr, fun h => ⟨ranM f, rfl, h⟩⟩).not
  have hmin_rel : Def2 M (fun f p => p ∈ₘ (star \ₘ ranM f) ∧
      ∀ q : M, q ∈ₘ (star \ₘ ranM f) → q = p ∨ HessLtM p q) := by
    have hall : Def2 M (fun f p => ∀ q, (q ∈ₘ star ∧ ¬ (q ∈ₘ ranM f)) → q = p ∨ HessLtM p q) := by
      apply Def2.all_of_def3
      exact (Def3.of_def2_02 hdiff).imp ((Def3.of_def2_12 Def2.eq.swap).or (Def3.of_def2_12
        def2_hessLtM))
    exact (hdiff.and hall).iff_of_equiv fun f p => by simp [mem_sdiffM]
  have hex : Def1 M (fun f => ∃ p, p ∈ₘ (star \ₘ ranM f) ∧
      ∀ q, q ∈ₘ (star \ₘ ranM f) → q = p ∨ HessLtM p q) := Def1.ex_of_def2 hmin_rel
  have hhess_asymm : ∀ p q : M, HessLtM p q → ¬ HessLtM q p := by
    rintro p q ⟨a₁, b₁, a₂, b₂, rfl, rfl, h1⟩ ⟨a₂', b₂', a₁', b₁', heq1, heq2, h2⟩
    obtain ⟨rfl, rfl⟩ := opairM_inj heq1
    obtain ⟨rfl, rfl⟩ := opairM_inj heq2
    rcases h1 with hlt1 | ⟨heq1, ha1 | ⟨rfl, hb1⟩⟩
    · rcases h2 with hlt2 | ⟨heq2, _⟩
      · exact mem_asymmM hlt1 hlt2
      · exact mem_irreflM _ (heq2 ▸ hlt1)
    · rcases h2 with hlt2 | ⟨_, ha2 | ⟨rfl, _⟩⟩
      · exact mem_irreflM _ (heq1 ▸ hlt2)
      · exact mem_asymmM ha1 ha2
      · exact mem_irreflM _ ha1
    · rcases h2 with hlt2 | ⟨_, ha2 | ⟨_, hb2⟩⟩
      · exact mem_irreflM _ (heq1 ▸ hlt2)
      · exact mem_irreflM _ ha2
      · exact mem_asymmM hb1 hb2
  apply Def2.iff_of_equiv
    (R := fun f y => (y ∈ₘ (star \ₘ ranM f) ∧ ∀ q, q ∈ₘ (star \ₘ ranM f) → q = y ∨ HessLtM y q) ∨
      ((¬ ∃ p, p ∈ₘ (star \ₘ ranM f) ∧ ∀ q, q ∈ₘ (star \ₘ ranM f) → q = p ∨ HessLtM p q) ∧ y =
        star))
  · intro f y
    dsimp only [hessenbergNext]
    split_ifs with h
    · constructor
      · rintro (hy | ⟨hnot, _⟩)
        · have hch := Classical.choose_spec h
          rcases hy.2 _ hch.1 with heq | hlt
          · exact heq
          · rcases hch.2 _ hy.1 with heq' | hlt'
            · exact heq'.symm
            · exact (hhess_asymm _ _ hlt hlt').elim
        · exact (hnot h).elim
      · rintro rfl; exact Or.inl (Classical.choose_spec h)
    · constructor
      · rintro (hy | ⟨_, rfl⟩)
        · exact (h ⟨y, hy⟩).elim
        · rfl
      · rintro rfl; exact Or.inr ⟨h, rfl⟩
  · exact hmin_rel.or ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const star)))

private theorem cardM_square_lt_of_hessenberg_below {κ' γ : M}
    (hκ' : IsOrdinalM κ') (hκ'_inf : IsInfCardinalM κ')
    (ih : ∀ μ : M, μ ∈ₘ κ' → IsInfCardinalM μ → CardEqM (μ ×ₘ μ) μ)
    (hγ_ord : IsOrdinalM γ) (hγ_lt_k : γ ∈ₘ κ') : cardM (γ ×ₘ γ) ∈ₘ κ' := by
  by_cases hγfin : IsFiniteM γ
  · have hfin : IsFiniteM (γ ×ₘ γ) := isFiniteM_prod hγfin hγfin
    have hlt_ω : cardM (γ ×ₘ γ) ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hfin
    exact hκ'_inf.2 _ hlt_ω
  · have hμ_inf : IsInfCardinalM (cardM γ) :=
      ⟨cardM_isCardinal γ, by
        have hle := isInfiniteM_iff_omegaM_le.mp hγfin
        have hω : cardM (omegaM M) = omegaM M :=
          (cardEqM_iff_eq (cardM_isCardinal (omegaM M)) omegaM_isCardinal).mp (cardM_cardEq
            (omegaM M))
        rw [← hω]
        exact cardM_le_iff.mpr hle⟩
    have hμ_lt_k : cardM γ ∈ₘ κ' := by
      have hle : cardM γ ⊆ₘ γ := by
        rcases ord_trichotomy (cardM_isCardinal γ).1 hγ_ord with hlt | heq | hgt
        · exact hγ_ord.1 _ hlt
        · rw [heq]; exact subM_refl _
        · exact ((cardM_isCardinal γ).2 γ hgt (cardEqM_symm (cardM_cardEq γ))).elim
      rcases (ord_sub_iff (cardM_isCardinal γ).1 hγ_ord).mp hle with h | heq
      · exact ord_mem_trans hκ' h hγ_lt_k
      · rw [heq]; exact hγ_lt_k
    have hsq_eq : CardEqM (cardM γ ×ₘ cardM γ) (cardM γ) := ih (cardM γ) hμ_lt_k hμ_inf
    have hprod_eq : CardEqM (γ ×ₘ γ) (cardM γ ×ₘ cardM γ) :=
      cardEqM_prod_congr (cardEqM_symm (cardM_cardEq γ)) (cardEqM_symm (cardM_cardEq γ))
    have hceq : CardEqM (γ ×ₘ γ) (cardM γ) := cardEqM_trans hprod_eq hsq_eq
    have hc_eq : cardM (γ ×ₘ γ) = cardM γ :=
      (cardEqM_iff_eq (cardM_isCardinal _) (cardM_isCardinal γ)).mp
        (cardEqM_trans (cardM_cardEq _) hceq)
    rwa [hc_eq]

/-- **Hessenberg's Theorem** inside `M ⊨ ZFC`: for every infinite cardinal `κ`, `CardEqM
  (κ ×ₘ κ) κ`. -/
theorem hessenberg_mul : ∀ κ : M, IsInfCardinalM κ → CardEqM (κ ×ₘ κ) κ := by
  -- Prove by `ord_ind` on ordinals `κ`: `IsInfCardinalM κ → CardEqM (κ ×ₘ κ) κ`!
  have hDefP := hessenberg_predicate_def (M := M)
  intro κ hκ
  refine ord_ind hDefP (fun κ' hκ' ih hκ'_inf => ?_) κ hκ.1.1 hκ
  -- Every nonempty subset `S ⊆ₘ κ' ×ₘ κ'` has a unique `HessLtM`-least element!
  have hhess_min := hessenberg_least hκ'
  classical
  let star : M := κ' ×ₘ κ'
  have hstar_not : ¬ (star ∈ₘ (κ' ×ₘ κ')) := mem_irreflM star
  let G := hessenbergNext star
  have hG_def : DefFn1 M G := hessenbergNext_def star
  obtain ⟨F, hF⟩ := transfinite_rec hG_def κ' hκ'
  have hF_in_star_of_lt : ∀ α : M, α ∈ₘ κ' → (F ⬝ₘ α) ∈ₘ star →
      ∀ δ : M, δ ∈ₘ α → (F ⬝ₘ δ) ∈ₘ star ∧ HessLtM (F ⬝ₘ δ) (F ⬝ₘ α) := by
    intro α hαk hFα δ hδα
    have hδk : δ ∈ₘ κ' := hκ'.1 α hαk δ hδα
    have hFα_not_ran : ¬ ((F ⬝ₘ α) ∈ₘ ranM (restrictM F α)) := by
      have h2 := hF.2.2 α hαk
      dsimp only [G, hessenbergNext] at h2
      split_ifs at h2 with h
      · exact h2 ▸ (mem_sdiffM.mp (Classical.choose_spec h).1).2
      · exact (hstar_not (h2 ▸ hFα)).elim
    have hFα_not_ranδ : ¬ ((F ⬝ₘ α) ∈ₘ ranM (restrictM F δ)) := by
      intro hmem
      apply hFα_not_ran
      rcases mem_ranM.mp hmem with ⟨u, hu⟩
      rcases mem_restrictM.mp hu with ⟨huF, a, haδ, b, heq⟩
      obtain ⟨rfl, rfl⟩ := opairM_inj heq
      exact mem_ranM.mpr ⟨u, mem_restrictM.mpr ⟨huF, u,
        (isOrdinalM_mem hκ' hαk).1 δ hδα u haδ, F ⬝ₘ α, rfl⟩⟩
    have hFα_sdiff : (F ⬝ₘ α) ∈ₘ (star \ₘ ranM (restrictM F δ)) :=
      mem_sdiffM.mpr ⟨hFα, hFα_not_ranδ⟩
    have hhex := hhess_min (star \ₘ ranM (restrictM F δ)) (sepM_sub _) ⟨F ⬝ₘ α, hFα_sdiff⟩
    have hFδ_eq : (F ⬝ₘ δ) = Classical.choose hhex := by
      rw [hF.2.2 δ hδk]; dsimp only [G, hessenbergNext]; simp only [hhex, ↓reduceDIte]
    refine ⟨hFδ_eq ▸ (mem_sdiffM.mp (Classical.choose_spec hhex).1).1, ?_⟩
    rcases (Classical.choose_spec hhex).2 (F ⬝ₘ α) hFα_sdiff with heq | hlt
    · exfalso
      apply hFα_not_ran
      rw [← hFδ_eq] at heq
      rw [heq]
      exact mem_ranM.mpr ⟨δ, mem_restrictM.mpr ⟨opairM_appM_mem hF.2.1 hδk, δ, hδα, F ⬝ₘ δ, rfl⟩⟩
    · rwa [hFδ_eq]
  have hstar_sub_ran : star ⊆ₘ ranM F := by
    by_contra hnot
    have hne : ∃ p : M, p ∈ₘ (star \ₘ ranM F) := by
      by_contra h
      push Not at h
      apply hnot
      intro p hp
      by_contra hnr
      exact h p (mem_sdiffM.mpr ⟨hp, hnr⟩)
    obtain ⟨p₀, hp₀_diff, hp₀_min⟩ := hhess_min (star \ₘ ranM F) (sepM_sub _) hne
    obtain ⟨hp₀_star, hp₀_not_ran⟩ := mem_sdiffM.mp hp₀_diff
    rcases mem_prodM.mp hp₀_star with ⟨a₀, ha₀, b₀, hb₀, rfl⟩
    let γ : M := succOrdM (a₀ ∪ₘ b₀)
    have hγ_ord : IsOrdinalM γ := isOrdinalM_succ (ord_union_isOrdinal (isOrdinalM_mem hκ' ha₀)
      (isOrdinalM_mem hκ' hb₀))
    have hγ_lt_k : γ ∈ₘ κ' := by
      have hm_lt : (a₀ ∪ₘ b₀) ∈ₘ κ' := by
        rcases ord_union_eq_max (isOrdinalM_mem hκ' ha₀) (isOrdinalM_mem hκ' hb₀) with h | h <;>
          rw [h]
        · exact ha₀
        · exact hb₀
      have hsub : γ ⊆ₘ κ' := ord_succ_le_of_lt (ord_union_isOrdinal (isOrdinalM_mem hκ' ha₀)
        (isOrdinalM_mem hκ' hb₀)) hκ' hm_lt
      rcases (ord_sub_iff hγ_ord hκ').mp hsub with hlt | heq
      · exact hlt
      · have hcard_eq : CardEqM (a₀ ∪ₘ b₀) κ' := by
          have hm_inf : omegaM M ⊆ₘ (a₀ ∪ₘ b₀) := by
            intro n hn
            have hns : succOrdM n ∈ₘ κ' := hκ'_inf.2 _ (mem_omegaM_succ hn)
            rw [← heq] at hns
            rcases mem_succOrdM.mp hns with heq' | hlt'
            · rw [← heq']; exact mem_succOrdM.mpr (Or.inl rfl)
            · exact (ord_union_isOrdinal (isOrdinalM_mem hκ' ha₀)
                (isOrdinalM_mem hκ' hb₀)).1 _ hlt' n (mem_succOrdM.mpr (Or.inl rfl))
          exact heq ▸ cardEqM_succ_of_omega_sub (a₀ ∪ₘ b₀) hm_inf
        exact (hκ'_inf.1.2 (a₀ ∪ₘ b₀) hm_lt hcard_eq).elim
    have hF_in_γγ : ∀ α : M, α ∈ₘ κ' → (F ⬝ₘ α) ∈ₘ (γ ×ₘ γ) := by
      intro α hαk
      have hp₀_sdiff : opairM a₀ b₀ ∈ₘ (star \ₘ ranM (restrictM F α)) := by
        refine mem_sdiffM.mpr ⟨hp₀_star, fun hmem => hp₀_not_ran ?_⟩
        rcases mem_ranM.mp hmem with ⟨u, hu⟩
        exact mem_ranM.mpr ⟨u, (mem_restrictM.mp hu).1⟩
      have hhex := hhess_min (star \ₘ ranM (restrictM F α)) (sepM_sub _) ⟨opairM a₀ b₀, hp₀_sdiff⟩
      have hFα_eq : (F ⬝ₘ α) = Classical.choose hhex := by
        rw [hF.2.2 α hαk]; dsimp only [G, hessenbergNext]; simp only [hhex, ↓reduceDIte]
      have hFα_star : (F ⬝ₘ α) ∈ₘ star := hFα_eq ▸ (mem_sdiffM.mp (Classical.choose_spec hhex).1).1
      rcases (Classical.choose_spec hhex).2 (opairM a₀ b₀) hp₀_sdiff with heq | hlt
      · exfalso
        apply hp₀_not_ran
        rw [← hFα_eq] at heq
        rw [heq]
        exact mem_ranM.mpr ⟨α, opairM_appM_mem hF.2.1 hαk⟩
      · rw [← hFα_eq] at hlt
        rcases hlt with ⟨a, b, a', b', hFab, hp0eq, hord⟩
        obtain ⟨rfl, rfl⟩ := opairM_inj hp0eq
        rw [hFab, opairM_mem_prodM]
        have hm_le : (a ∪ₘ b) ⊆ₘ (a₀ ∪ₘ b₀) := by
          rcases hord with hlt' | ⟨heq', _⟩
          · exact (ord_union_isOrdinal (isOrdinalM_mem hκ' ha₀) (isOrdinalM_mem hκ' hb₀)).1 _ hlt'
          · rw [heq']; exact subM_refl _
        have ha_ord : IsOrdinalM a := isOrdinalM_mem hκ' (opairM_mem_prodM.mp (hFab ▸ hFα_star)).1
        have hb_ord : IsOrdinalM b := isOrdinalM_mem hκ' (opairM_mem_prodM.mp (hFab ▸ hFα_star)).2
        have ha_sub : a ⊆ₘ (a₀ ∪ₘ b₀) := subM_trans (fun z hz => mem_unionM.mpr (Or.inl hz)) hm_le
        have hb_sub : b ⊆ₘ (a₀ ∪ₘ b₀) := subM_trans (fun z hz => mem_unionM.mpr (Or.inr hz)) hm_le
        constructor
        · rcases (ord_sub_iff ha_ord (ord_union_isOrdinal (isOrdinalM_mem hκ' ha₀) (isOrdinalM_mem
          hκ' hb₀))).mp ha_sub with h | h
          · exact mem_succOrdM.mpr (Or.inr h)
          · rw [h]; exact mem_succOrdM.mpr (Or.inl rfl)
        · rcases (ord_sub_iff hb_ord (ord_union_isOrdinal (isOrdinalM_mem hκ' ha₀) (isOrdinalM_mem
          hκ' hb₀))).mp hb_sub with h | h
          · exact mem_succOrdM.mpr (Or.inr h)
          · rw [h]; exact mem_succOrdM.mpr (Or.inl rfl)
    have hF_inj : CardLeM κ' (γ ×ₘ γ) := by
      have hF_fn : IsFuncM F κ' (γ ×ₘ γ) := by
        refine ⟨fun p hp => ?_, fun α hα => ?_⟩
        · rcases mem_prodM.mp (hF.2.1.1 p hp) with ⟨α, hα, y, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hα, appM_eq_of_mem hF.2.1 hp ▸ hF_in_γγ α hα⟩
        · obtain ⟨y, _, hαy, huniq⟩ := hF.2.1.2 α hα
          exact ⟨y, appM_eq_of_mem hF.2.1 hαy ▸ hF_in_γγ α hα, hαy, huniq⟩
      refine ⟨F, hF_fn, fun α₁ hα₁ α₂ hα₂ heq => ?_⟩
      rcases hκ'.2.2.2 α₁ hα₁ α₂ hα₂ with hlt | rfl | hgt
      · have hFα₂ : (F ⬝ₘ α₂) ∈ₘ star := by
          rcases mem_prodM.mp (hF_in_γγ α₂ hα₂) with ⟨a, ha, b, hb, h⟩
          rw [h, opairM_mem_prodM]
          exact ⟨hκ'.1 γ hγ_lt_k a ha, hκ'.1 γ hγ_lt_k b hb⟩
        have hlt' := (hF_in_star_of_lt α₂ hα₂ hFα₂ α₁ hlt).2
        rw [heq] at hlt'
        rcases hlt' with ⟨a₁, b₁, a₂, b₂, h1, h2, hord⟩
        obtain ⟨rfl, rfl⟩ := opairM_inj (h1.symm.trans h2)
        rcases hord with h | ⟨_, h | ⟨_, h⟩⟩ <;> exact (mem_irreflM _ h).elim
      · rfl
      · have hFα₁ : (F ⬝ₘ α₁) ∈ₘ star := by
          rcases mem_prodM.mp (hF_in_γγ α₁ hα₁) with ⟨a, ha, b, hb, h⟩
          rw [h, opairM_mem_prodM]
          exact ⟨hκ'.1 γ hγ_lt_k a ha, hκ'.1 γ hγ_lt_k b hb⟩
        have hlt' := (hF_in_star_of_lt α₁ hα₁ hFα₁ α₂ hgt).2
        rw [← heq] at hlt'
        rcases hlt' with ⟨a₁, b₁, a₂, b₂, h1, h2, hord⟩
        obtain ⟨rfl, rfl⟩ := opairM_inj (h1.symm.trans h2)
        rcases hord with h | ⟨_, h | ⟨_, h⟩⟩ <;> exact (mem_irreflM _ h).elim
    have hγγ_lt_k := cardM_square_lt_of_hessenberg_below hκ' hκ'_inf ih hγ_ord hγ_lt_k
    exact not_cardLeM_of_ord_lt hκ'_inf.1 hγγ_lt_k
      (cardLeM_trans hF_inj (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))))
  apply cardLeM_antisymm
  · let D : M := sepM κ' (Def1.comp_fn (DefFn2.fix_left defFn2_appM F) (Def1.mem_const star))
    have hD_sub : D ⊆ₘ κ' := sepM_sub _
    have hFD_fn : IsFuncM (restrictM F D) D star := by
      refine ⟨fun p hp => ?_, fun α hα => ?_⟩
      · rcases mem_restrictM.mp hp with ⟨hpF, α, hαD, y, rfl⟩
        have hy : (F ⬝ₘ α) = y := appM_eq_of_mem hF.2.1 hpF
        exact opairM_mem_prodM.mpr ⟨hαD, hy ▸ ((mem_sepM _).mp hαD).2⟩
      · have hαk : α ∈ₘ κ' := hD_sub α hα
        obtain ⟨y, _, hαy, huniq⟩ := hF.2.1.2 α hαk
        have hy : (F ⬝ₘ α) = y := appM_eq_of_mem hF.2.1 hαy
        exact ⟨y, hy ▸ ((mem_sepM _).mp hα).2, mem_restrictM.mpr ⟨hαy, α, hα, y, rfl⟩,
          fun y' hy' => huniq y' (mem_restrictM.mp hy').1⟩
    have hFD_surj : ∀ p : M, p ∈ₘ star → ∃ α : M, α ∈ₘ D ∧ (restrictM F D ⬝ₘ α) = p := by
      intro p hp
      rcases mem_ranM.mp (hstar_sub_ran p hp) with ⟨α, hα⟩
      have hαk : α ∈ₘ κ' := (opairM_mem_prodM.mp (hF.2.1.1 _ hα)).1
      have hFα : (F ⬝ₘ α) = p := appM_eq_of_mem hF.2.1 hα
      have hαD : α ∈ₘ D := (mem_sepM _).mpr ⟨hαk, hFα.symm ▸ hp⟩
      exact ⟨α, hαD, (appM_restrict hF.2.1 hD_sub hαD).trans hFα⟩
    exact cardLeM_trans (cardLeM_of_surj hFD_fn hFD_surj) (cardLeM_of_subM hD_sub)
  · have hzero : emptyM M ∈ₘ κ' := hκ'_inf.2 _ mem_omegaM_zero
    have hg_def : DefFn1 M (fun α => opairM α (emptyM M)) := DefFn2.fix_right defFn2_opairM
      (emptyM M)
    have hg_mem : ∀ α : M, α ∈ₘ κ' → opairM α (emptyM M) ∈ₘ star :=
      fun α hα => opairM_mem_prodM.mpr ⟨hα, hzero⟩
    refine ⟨mkFuncM κ' hg_def, isFuncM_mkFuncM hg_def hg_mem, fun α₁ hα₁ α₂ hα₂ heq => ?_⟩
    rw [appM_mkFuncM hg_def hg_mem hα₁, appM_mkFuncM hg_def hg_mem hα₂] at heq
    exact (opairM_inj heq).1

/-! ### 3. Corollaries of Hessenberg: Unions, `funsM`, `finSubM`, and Regularity of `κ⁺ₘ` -/

/-- If `κ` is an infinite cardinal and `|X| ≤ κ`, `|Y| ≤ κ`, then `|X ×ₘ Y| ≤ κ`. -/
lemma cardLeM_prod {κ X Y : M} (hκ : IsInfCardinalM κ) (hX : CardLeM X κ) (hY : CardLeM Y κ) :
    CardLeM (X ×ₘ Y) κ := by
  have h1 : CardLeM (X ×ₘ Y) (cardM X ×ₘ cardM Y) :=
    cardLeM_of_cardEqM (cardEqM_prod_congr (cardEqM_symm (cardM_cardEq X)) (cardEqM_symm
      (cardM_cardEq Y)))
  have h2 : (cardM X ×ₘ cardM Y) ⊆ₘ (κ ×ₘ κ) := by
    have hXsub : cardM X ⊆ₘ κ := (cardLeM_iff_subM (cardM_isCardinal X) hκ.1).mp
      (cardLeM_trans (cardLeM_of_cardEqM (cardM_cardEq X)) hX)
    have hYsub : cardM Y ⊆ₘ κ := (cardLeM_iff_subM (cardM_isCardinal Y) hκ.1).mp
      (cardLeM_trans (cardLeM_of_cardEqM (cardM_cardEq Y)) hY)
    intro p hp
    rcases mem_prodM.mp hp with ⟨a, ha, b, hb, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hXsub a ha, hYsub b hb⟩
  exact cardLeM_trans h1 (cardLeM_trans (cardLeM_of_subM h2) (cardLeM_of_cardEqM (hessenberg_mul κ
    hκ)))

/-- If `κ` is an infinite cardinal, `|I| ≤ κ`, and every `A ∈ₘ I` has `|A| ≤ κ`, then `|⋃ₘ I| ≤
  κ`. -/
theorem cardLeM_sUnion {κ I : M} (hκ : IsInfCardinalM κ) (hI : CardLeM I κ)
    (hA : ∀ A : M, A ∈ₘ I → CardLeM A κ) : CardLeM (sUnionM I) κ := by
  -- For each `A ∈ₘ I`, pick a surjection `κ → A` (when `A ≠ ∅ₘ`), or use Choice on `{f ∈ funsM κ
  -- A | surj}`!
  let NE : M := sepM I (Def1.ex_of_def2 Def2.mem.swap)
  have hsurj_exists : ∀ A : M, A ∈ₘ NE → ∃ f : M, IsFuncM f κ A ∧ ∀ y : M, y ∈ₘ A → ∃ α : M,
    α ∈ₘ κ ∧ (f ⬝ₘ α) = y := by
    intro A hANE
    obtain ⟨hAI, y₀, hy₀⟩ := (mem_sepM _).mp hANE
    obtain ⟨g, hg_inj⟩ := hA A hAI
    classical
    let s : M → M := fun α => if h : ∃ y : M, y ∈ₘ A ∧ (g ⬝ₘ y) = α then Classical.choose h else y₀
    have hs_def : DefFn1 M s := by
      have hrel : Def2 M (fun α y => y ∈ₘ A ∧ (g ⬝ₘ y) = α) :=
        (Def2.of_def1_right (Def1.mem_const A)).and (DefFn2.fix_left defFn2_appM g).swap
      have hex : Def1 M (fun α => ∃ y, y ∈ₘ A ∧ (g ⬝ₘ y) = α) := Def1.ex_of_def2 hrel
      apply Def2.iff_of_equiv
        (R := fun α y => (y ∈ₘ A ∧ (g ⬝ₘ y) = α) ∨ ((¬ ∃ y', y' ∈ₘ A ∧ (g ⬝ₘ y') = α) ∧ y = y₀))
      · intro α y
        dsimp only [s]
        split_ifs with h
        · constructor
          · rintro (⟨hyA, hgy⟩ | ⟨hnot, _⟩)
            · have hch := Classical.choose_spec h
              exact hg_inj.2 _ hch.1 y hyA (hch.2.trans hgy.symm)
            · exact (hnot h).elim
          · rintro rfl; exact Or.inl (Classical.choose_spec h)
        · constructor
          · rintro (hy | ⟨_, rfl⟩)
            · exact (h ⟨y, hy⟩).elim
            · rfl
          · rintro rfl; exact Or.inr ⟨h, rfl⟩
      · exact hrel.or ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const y₀)))
    have hs_mem : ∀ α : M, α ∈ₘ κ → s α ∈ₘ A := by
      intro α _
      dsimp only [s]
      split_ifs with h
      · exact (Classical.choose_spec h).1
      · exact hy₀
    refine ⟨mkFuncM κ hs_def, isFuncM_mkFuncM hs_def hs_mem, fun y hyA => ?_⟩
    refine ⟨g ⬝ₘ y, appM_mem hg_inj.1 hyA, ?_⟩
    rw [appM_mkFuncM hs_def hs_mem (appM_mem hg_inj.1 hyA)]
    have hex : ∃ y' : M, y' ∈ₘ A ∧ (g ⬝ₘ y') = (g ⬝ₘ y) := ⟨y, hyA, rfl⟩
    dsimp only [s]
    simp only [hex, ↓reduceDIte]
    exact hg_inj.2 _ (Classical.choose_spec hex).1 y hyA (Classical.choose_spec hex).2
  -- Define `Surj(A) = {f ∈ funsM κ A | f surjective}` and apply Choice!
  let surjSet : M → M := fun A =>
    sepM (funsM κ A) (Def1.all_of_def2 <| (Def2.of_def1_right (Def1.mem_const A)).imp <|
      Def2.ex_of_def3 <| (Def3.of_def1_2 (Def1.mem_const κ)).and
        (by
          have h3 : Def3 M (fun f y α => (f ⬝ₘ α) = y) :=
            Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_appM)
          exact h3))
  have hsurj_def : DefFn1 M surjSet := by
    have hmem : ∀ A f : M, f ∈ₘ surjSet A ↔ IsFuncM f κ A ∧ ∀ y : M, y ∈ₘ A → ∃ α : M, α ∈ₘ κ ∧
      (f ⬝ₘ α) = y := by
      intro A f; simp [surjSet]
    apply Def2.iff_of_equiv (R := fun A S => ∀ f, f ∈ₘ S ↔
        IsFuncM f κ A ∧ ∀ y : M, y ∈ₘ A → ∃ α : M, α ∈ₘ κ ∧ (f ⬝ₘ α) = y)
    · intro A S
      exact ⟨fun h => extM fun f => (hmem A f).trans (h f).symm, fun h f => h ▸ hmem A f⟩
    · apply Def2.all_of_def3
      have hl : Def3 M (fun _ S f => f ∈ₘ S) := Def3.of_def2_12 Def2.mem.swap
      have hfn3 : Def3 M (fun A f κ' => IsFuncM f κ' A) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) def3_isFuncM)
      have hfn : Def3 M (fun A _ f => IsFuncM f κ A) :=
        Def3.of_def2_02 (Def2.of_def3_third κ hfn3)
      -- Variables in `Fin 5`: `0:A, 1:S, 2:f, 3:y, 4:α`
      have h5 : Definable M (fun xs : Fin 5 → M => xs 4 ∈ₘ κ ∧ (xs 2 ⬝ₘ xs 4) = xs 3) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![4] : Fin 1 → Fin 5)) (Def1.mem_const κ))).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![2, 4, 3] : Fin 3 → Fin 5)) defFn2_appM))
      have h4_ex : Definable M (fun xs : Fin 4 → M => ∃ α, α ∈ₘ κ ∧ (xs 2 ⬝ₘ α) = xs 3) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 → ∃ α, α ∈ₘ κ ∧ (xs 2 ⬝ₘ α) =
        xs 3) :=
        (Definable.mem 3 0).imp h4_ex
      have hsurj3 : Def3 M (fun A _ f => ∀ y, y ∈ₘ A → ∃ α, α ∈ₘ κ ∧ (f ⬝ₘ α) = y) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.all h4)
      exact hl.iff (hfn.and hsurj3)
  let Fam : M := imageM NE hsurj_def
  have hFam_ne : ∀ S : M, S ∈ₘ Fam → ∃ f : M, f ∈ₘ S := by
    intro S hS
    rcases (mem_imageM hsurj_def).mp hS with ⟨A, hANE, rfl⟩
    obtain ⟨f, hf, hsurj⟩ := hsurj_exists A hANE
    exact ⟨f, (mem_sepM _).mpr ⟨mem_funsM.mpr hf, hsurj⟩⟩
  obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
  -- Build the graph `Φ ⊆ₘ (NE ×ₘ κ) ×ₘ sUnionM I` via `sepM`!
  have hΦ_pred : Def1 M (fun q => ∃ A α : M, A ∈ₘ NE ∧ α ∈ₘ κ ∧
      opairM (opairM A α) ((ch ⬝ₘ surjSet A) ⬝ₘ α) = q) := by
    have hch_surj : DefFn1 M (fun A => ch ⬝ₘ surjSet A) :=
      hsurj_def.comp (DefFn2.fix_left defFn2_appM ch)
    have hval3 : Def3 M (fun A α y => ((ch ⬝ₘ surjSet A) ⬝ₘ α) = y) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (ch ⬝ₘ surjSet (xs 0)) = xs 3 ∧ (xs 3 ⬝ₘ xs 1) = xs 2) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hch_surj)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 1, 2] : Fin 3 → Fin 4)) defFn2_appM))
      have h3 : Def3 M (fun A α y => ∃ f, (ch ⬝ₘ surjSet A) = f ∧ (f ⬝ₘ α) = y) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
      exact h3.iff_of_equiv fun A α y =>
        ⟨fun ⟨f, hf, hy⟩ => by rw [hf, hy], fun h => ⟨ch ⬝ₘ surjSet A, rfl, h⟩⟩
    have hop_q : Def3 M (fun q A α => opairM (opairM A α) ((ch ⬝ₘ surjSet A) ⬝ₘ α) = q) := by
      have h5 : Definable M (fun xs : Fin 5 → M =>
          opairM (xs 1) (xs 2) = xs 3 ∧ ((ch ⬝ₘ surjSet (xs 1)) ⬝ₘ xs 2) = xs 4 ∧ opairM (xs 3)
            (xs 4) = xs 0) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 5)) defFn2_opairM)).and
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 5)) hval3)).and
         (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 4, 0] : Fin 3 → Fin 5)) defFn2_opairM)))
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∃ y, opairM (xs 1) (xs 2) = xs 3 ∧ ((ch ⬝ₘ surjSet (xs 1)) ⬝ₘ xs 2) = y ∧ opairM
            (xs 3) y = xs 0) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h5)
      have h3 : Def3 M (fun q A α =>
          ∃ p y, opairM A α = p ∧ ((ch ⬝ₘ surjSet A) ⬝ₘ α) = y ∧ opairM p y = q) :=
        Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
      exact h3.iff_of_equiv fun q A α =>
        ⟨fun ⟨p, y, hp, hy, hq⟩ => by rw [hp, hy, hq],
         fun h => ⟨opairM A α, (ch ⬝ₘ surjSet A) ⬝ₘ α, rfl, rfl, h⟩⟩
    exact Def1.ex_of_def2 <| Def2.ex_of_def3 <|
      (Def3.of_def1_1 (Def1.mem_const NE)).and ((Def3.of_def1_2 (Def1.mem_const κ)).and hop_q)
  let Φ : M := sepM ((NE ×ₘ κ) ×ₘ sUnionM I) hΦ_pred
  have hΦ_mem : ∀ q : M, q ∈ₘ Φ ↔ ∃ A α : M, A ∈ₘ NE ∧ α ∈ₘ κ ∧
      opairM (opairM A α) ((ch ⬝ₘ surjSet A) ⬝ₘ α) = q := by
    intro q
    simp only [Φ, mem_sepM]
    constructor
    · exact fun x => x.2
    · rintro ⟨A, α, hANE, hακ, rfl⟩
      have hch_in : (ch ⬝ₘ surjSet A) ∈ₘ surjSet A :=
        hch_mem _ ((mem_imageM hsurj_def).mpr ⟨A, hANE, rfl⟩)
      have hfn : IsFuncM (ch ⬝ₘ surjSet A) κ A := mem_funsM.mp ((mem_sepM _).mp hch_in).1
      have hvalA : ((ch ⬝ₘ surjSet A) ⬝ₘ α) ∈ₘ A := appM_mem hfn hακ
      exact ⟨opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hANE, hακ⟩,
        mem_sUnionM.mpr ⟨A, ((mem_sepM _).mp hANE).1, hvalA⟩⟩, A, α, hANE, hακ, rfl⟩
  have hΦ_fn : IsFuncM Φ (NE ×ₘ κ) (sUnionM I) := by
    refine ⟨sepM_sub _, fun p hp => ?_⟩
    rcases mem_prodM.mp hp with ⟨A, hANE, α, hακ, rfl⟩
    have hch_in : (ch ⬝ₘ surjSet A) ∈ₘ surjSet A :=
      hch_mem _ ((mem_imageM hsurj_def).mpr ⟨A, hANE, rfl⟩)
    have hfn : IsFuncM (ch ⬝ₘ surjSet A) κ A := mem_funsM.mp ((mem_sepM _).mp hch_in).1
    refine ⟨(ch ⬝ₘ surjSet A) ⬝ₘ α, mem_sUnionM.mpr ⟨A, ((mem_sepM _).mp hANE).1, appM_mem hfn hακ⟩,
      (hΦ_mem _).mpr ⟨A, α, hANE, hακ, rfl⟩, fun y hy => ?_⟩
    rcases (hΦ_mem _).mp hy with ⟨A', α', _, _, heq⟩
    obtain ⟨h1, h2⟩ := opairM_inj heq
    obtain ⟨rfl, rfl⟩ := opairM_inj h1
    exact h2.symm
  have hΦ_surj : ∀ y : M, y ∈ₘ sUnionM I → ∃ p : M, p ∈ₘ (NE ×ₘ κ) ∧ (Φ ⬝ₘ p) = y := by
    intro y hy
    rcases mem_sUnionM.mp hy with ⟨A, hAI, hyA⟩
    have hANE : A ∈ₘ NE := (mem_sepM _).mpr ⟨hAI, y, hyA⟩
    have hch_in : (ch ⬝ₘ surjSet A) ∈ₘ surjSet A :=
      hch_mem _ ((mem_imageM hsurj_def).mpr ⟨A, hANE, rfl⟩)
    obtain ⟨α, hακ, hval⟩ := ((mem_sepM _).mp hch_in).2 y hyA
    exact ⟨opairM A α, opairM_mem_prodM.mpr ⟨hANE, hακ⟩,
      (appM_eq_of_mem hΦ_fn ((hΦ_mem _).mpr ⟨A, α, hANE, hακ, rfl⟩)).trans hval⟩
  exact cardLeM_trans (cardLeM_of_surj hΦ_fn hΦ_surj)
    (cardLeM_prod hκ (cardLeM_trans (cardLeM_of_subM (sepM_sub _)) hI) (cardLeM_refl κ))

/-- Binary union preserves `≤ κ` for any infinite cardinal `κ`. -/
lemma cardLeM_union {κ X Y : M} (hκ : IsInfCardinalM κ) (hX : CardLeM X κ) (hY : CardLeM Y κ) :
    CardLeM (X ∪ₘ Y) κ := by
  have hpair_le : CardLeM (pairM X Y) κ := by
    have hpeq : pairM X Y = insertM X (insertM Y (emptyM M)) := extM fun z => by simp
    have hfin : IsFiniteM (pairM X Y) := hpeq ▸ isFiniteM_insert (isFiniteM_insert isFiniteM_empty)
    have hlt_ω : cardM (pairM X Y) ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hfin
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
      (cardLeM_of_subM (hκ.1.1.1 _ (hκ.2 _ hlt_ω)))
  exact cardLeM_sUnion hκ hpair_le fun A hA => by
    rcases mem_pairM.mp hA with rfl | rfl <;> assumption

/-- **Regularity of Successor Cardinals** inside `M ⊨ ZFC`: if `κ` is an infinite cardinal and
`S ⊆ₘ succCardM κ` is cofinal in `succCardM κ`, then `CardEqM S (succCardM κ)`. -/
theorem cofinal_succCardM_cardEq {κ S : M} (hκ : IsInfCardinalM κ)
    (hS_sub : S ⊆ₘ succCardM κ)
    (hS_cof : ∀ α : M, α ∈ₘ succCardM κ → ∃ β : M, β ∈ₘ S ∧ α ⊆ₘ β) :
    CardEqM S (succCardM κ) := by
  have hs := succCardM_spec hκ.1
  apply cardLeM_antisymm (cardLeM_of_subM hS_sub)
  by_contra hnot
  have hS_lt : cardM S ∈ₘ succCardM κ := by
    rcases ord_trichotomy (cardM_isCardinal S).1 hs.1.1 with hlt | heq | hgt
    · exact hlt
    · exact (hnot (cardLeM_of_cardEqM (heq ▸ cardM_cardEq S))).elim
    · exact (hnot (cardLeM_trans (cardLeM_of_subM ((cardM_isCardinal S).1.1 _ hgt))
        (cardLeM_of_cardEqM (cardM_cardEq S)))).elim
  have hS_le_κ : CardLeM S κ :=
    cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq S)))
      (cardLeM_of_subM (hs.2.2.2 (cardM S) hS_lt (cardM_isCardinal S)))
  -- Every `β ∈ₘ S` is in `succCardM κ`, hence `|β| ≤ κ`!
  have hβ_le_κ : ∀ β : M, β ∈ₘ S → CardLeM β κ := by
    intro β hβS
    have hβ_lt : β ∈ₘ succCardM κ := hS_sub β hβS
    have hcard_lt : cardM β ∈ₘ succCardM κ := by
      have hle : cardM β ⊆ₘ β := by
        rcases ord_trichotomy (cardM_isCardinal β).1 (isOrdinalM_mem hs.1.1 hβ_lt) with h | heq | h
        · exact (isOrdinalM_mem hs.1.1 hβ_lt).1 _ h
        · rw [heq]; exact subM_refl _
        · exact ((cardM_isCardinal β).2 β h (cardEqM_symm (cardM_cardEq β))).elim
      rcases (ord_sub_iff (cardM_isCardinal β).1 (isOrdinalM_mem hs.1.1 hβ_lt)).mp hle with h | heq
      · exact ord_mem_trans hs.1.1 h hβ_lt
      · rw [heq]; exact hβ_lt
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq β)))
      (cardLeM_of_subM (hs.2.2.2 (cardM β) hcard_lt (cardM_isCardinal β)))
  have hsub_u : succCardM κ ⊆ₘ sUnionM S := by
    intro α hα
    have hαs : succOrdM α ∈ₘ succCardM κ := by
      have hsub : succOrdM α ⊆ₘ succCardM κ :=
        ord_succ_le_of_lt (isOrdinalM_mem hs.1.1 hα) hs.1.1 hα
      rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem hs.1.1 hα)) hs.1.1).mp hsub with h | heq
      · exact h
      · have hα_lt : cardM α ∈ₘ succCardM κ := by
          have hle : cardM α ⊆ₘ α := by
            rcases ord_trichotomy (cardM_isCardinal α).1 (isOrdinalM_mem hs.1.1 hα) with h | heq'
              | h
            · exact (isOrdinalM_mem hs.1.1 hα).1 _ h
            · rw [heq']; exact subM_refl _
            · exact ((cardM_isCardinal α).2 α h (cardEqM_symm (cardM_cardEq α))).elim
          rcases (ord_sub_iff (cardM_isCardinal α).1 (isOrdinalM_mem hs.1.1 hα)).mp hle with h
            | heq'
          · exact ord_mem_trans hs.1.1 h hα
          · rw [heq']; exact hα
        have hα_le_κ : CardLeM α κ :=
          cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq α)))
            (cardLeM_of_subM (hs.2.2.2 (cardM α) hα_lt (cardM_isCardinal α)))
        have hsucc_le : CardLeM (succOrdM α) κ := by
          have hsing : CardLeM (singM α) κ := by
            have h0 : emptyM M ∈ₘ κ := hκ.2 _ mem_omegaM_zero
            exact cardLeM_trans (cardLeM_of_cardEqM (by
              have hf : IsBijM (singM (opairM α (emptyM M))) (singM α) (singM (emptyM M)) := by
                refine ⟨⟨⟨fun p hp => by
                  rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl,
                    mem_singM.mpr rfl⟩,
                  fun x hx => by
                    rw [mem_singM.mp hx]; exact ⟨emptyM M, mem_singM.mpr rfl, mem_singM.mpr rfl,
                      fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩,
                  fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans (mem_singM.mp hx₂).symm⟩,
                  fun y hy => ⟨α, mem_singM.mpr rfl, by
                    rw [mem_singM.mp hy]; exact appM_eq_of_mem ⟨fun p hp => by
                      rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl,
                        mem_singM.mpr rfl⟩,
                      fun x hx => by
                        rw [mem_singM.mp hx]; exact ⟨emptyM M, mem_singM.mpr rfl, mem_singM.mpr rfl,
                          fun y hy => (opairM_inj (mem_singM.mp hy)).2⟩⟩ (mem_singM.mpr rfl)⟩⟩
              exact ⟨_, hf⟩)) (cardLeM_of_subM fun z hz => (mem_singM.mp hz) ▸ h0)
          exact cardLeM_union hκ hsing hα_le_κ
        exact (not_cardLeM_of_ord_lt hs.1 hs.2.2.1 (heq ▸ hsucc_le)).elim
    obtain ⟨β, hβS, hsub⟩ := hS_cof (succOrdM α) hαs
    exact mem_sUnionM.mpr ⟨β, hβS, hsub α (mem_succOrdM.mpr (Or.inl rfl))⟩
  have hle : CardLeM (succCardM κ) κ :=
    cardLeM_trans (cardLeM_of_subM hsub_u) (cardLeM_sUnion hκ hS_le_κ hβ_le_κ)
  exact not_cardLeM_of_ord_lt hs.1 hs.2.2.1 hle

/-- If `κ` is an infinite cardinal and `|X| ≤ κ`, then `|finSubM X| ≤ κ`! -/
theorem cardLeM_finSubM {κ X : M} (hκ : IsInfCardinalM κ) (hX : CardLeM X κ) :
    CardLeM (finSubM X) κ := by
  -- First prove by `omegaM_ind` that for every `n ∈ₘ ωₘ`, `|funsM n X| ≤ κ`!
  have hP : Def1 M (fun n => CardLeM (funsM n X) κ) := by
    have hfn : DefFn1 M (fun n => funsM n X) := by
      apply Def2.iff_of_equiv (R := fun n F => ∀ f, f ∈ₘ F ↔ IsFuncM f n X)
      · intro n F
        exact ⟨fun h => extM fun f => mem_funsM.trans (h f).symm, fun h f => h ▸ mem_funsM⟩
      · apply Def2.all_of_def3
        have hl : Def3 M (fun _ F f => f ∈ₘ F) := Def3.of_def2_12 Def2.mem.swap
        have hr : Def3 M (fun n _ f => IsFuncM f n X) :=
          Def3.of_def2_02 (Def2.of_def3_third X
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) def3_isFuncM)))
        exact hl.iff hr
    exact Def1.comp_fn hfn (Def1.of_def2_right κ def2_cardLeM)
  have hfuns_le : ∀ n : M, n ∈ₘ omegaM M → CardLeM (funsM n X) κ := by
    apply omegaM_ind hP
    · -- `funsM ∅ₘ X = {∅ₘ}ₘ` has size `1 ≤ κ`
      have h0 : emptyM M ∈ₘ κ := hκ.2 _ mem_omegaM_zero
      refine ⟨mkFuncM (funsM (emptyM M) X) (g := fun _ => emptyM M)
        (Def2.of_def1_right ((Def1.eq_const (emptyM M)).iff_of_equiv fun _ => eq_comm)),
        isFuncM_mkFuncM _ (fun _ _ => h0), fun f₁ hf₁ f₂ hf₂ _ => ?_⟩
      exact func_extM (mem_funsM.mp hf₁) (mem_funsM.mp hf₂) fun a ha => (notMem_emptyM a ha).elim
    · intro n hn ih
      have hmap_def : DefFn1 M (fun f => opairM (restrictM f n) (f ⬝ₘ n)) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            restrictM (xs 0) n = xs 2 ∧ (xs 0 ⬝ₘ n) = xs 3 ∧ opairM (xs 2) (xs 3) = xs 1) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) (DefFn2.fix_right defFn2_restrictM
              n))).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) (DefFn2.fix_right defFn2_appM
              n))).and
           (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) defFn2_opairM)))
        have h3 : Definable M (fun xs : Fin 3 → M =>
            ∃ v, restrictM (xs 0) n = xs 2 ∧ (xs 0 ⬝ₘ n) = v ∧ opairM (xs 2) v = xs 1) :=
          Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]; rfl) (Definable.ex h4)
        have h2 : Def2 M (fun f p =>
            ∃ r v, restrictM f n = r ∧ (f ⬝ₘ n) = v ∧ opairM r v = p) :=
          Definable.iff_of_equiv (fun xs => by simp [Fin.snoc]) (Definable.ex h3)
        exact h2.iff_of_equiv fun f p =>
          ⟨fun ⟨r, v, hr, hv, hp⟩ => by dsimp only; rw [hr, hv, hp],
           fun h => ⟨restrictM f n, f ⬝ₘ n, rfl, rfl, h⟩⟩
      have hmap_mem : ∀ f : M, f ∈ₘ funsM (succOrdM n) X →
          opairM (restrictM f n) (f ⬝ₘ n) ∈ₘ (funsM n X ×ₘ X) := by
        intro f hf
        have hfn : IsFuncM f (succOrdM n) X := mem_funsM.mp hf
        exact opairM_mem_prodM.mpr
          ⟨mem_funsM.mpr (isFuncM_restrict hfn fun z hz => mem_succOrdM.mpr (Or.inr hz)),
           appM_mem hfn (mem_succOrdM.mpr (Or.inl rfl))⟩
      have hinj : CardLeM (funsM (succOrdM n) X) (funsM n X ×ₘ X) := by
        refine ⟨mkFuncM (funsM (succOrdM n) X) hmap_def, isFuncM_mkFuncM hmap_def hmap_mem,
          fun f₁ hf₁ f₂ hf₂ heq => ?_⟩
        rw [appM_mkFuncM hmap_def hmap_mem hf₁, appM_mkFuncM hmap_def hmap_mem hf₂] at heq
        obtain ⟨hrest, hn_eq⟩ := opairM_inj heq
        apply func_extM (mem_funsM.mp hf₁) (mem_funsM.mp hf₂)
        intro a ha
        rcases mem_succOrdM.mp ha with rfl | han
        · exact hn_eq
        · rw [← appM_restrict (mem_funsM.mp hf₁) (fun z hz => mem_succOrdM.mpr (Or.inr hz)) han,
              ← appM_restrict (mem_funsM.mp hf₂) (fun z hz => mem_succOrdM.mpr (Or.inr hz)) han,
              hrest]
      exact cardLeM_trans hinj (cardLeM_prod hκ ih hX)
  -- Surject `⋃_{n ∈ ωₘ} funsM n X` onto `finSubM X` via `f ↦ ranM f`!
  have hfuns_def : DefFn1 M (fun n => funsM n X) := by
    apply Def2.iff_of_equiv (R := fun n F => ∀ f, f ∈ₘ F ↔ IsFuncM f n X)
    · intro n F
      exact ⟨fun h => extM fun f => mem_funsM.trans (h f).symm, fun h f => h ▸ mem_funsM⟩
    · apply Def2.all_of_def3
      have hl : Def3 M (fun _ F f => f ∈ₘ F) := Def3.of_def2_12 Def2.mem.swap
      have hr : Def3 M (fun n _ f => IsFuncM f n X) :=
        Def3.of_def2_02 (Def2.of_def3_third X
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![1, 0, 2] : Fin 3 → Fin 3)) def3_isFuncM)))
      exact hl.iff hr
  let AllF : M := sUnionM (imageM (omegaM M) hfuns_def)
  have hAllF_le : CardLeM AllF κ := by
    apply cardLeM_sUnion hκ
    · exact cardLeM_trans (cardLeM_of_surj (isFuncM_mkFuncM hfuns_def fun n hn =>
        (mem_imageM hfuns_def).mpr ⟨n, hn, rfl⟩) fun F hF => by
        rcases (mem_imageM hfuns_def).mp hF with ⟨n, hn, rfl⟩
        exact ⟨n, hn, appM_mkFuncM hfuns_def (fun m hm => (mem_imageM hfuns_def).mpr ⟨m, hm,
          rfl⟩) hn⟩)
        (cardLeM_of_subM hκ.2)
    · intro F hF
      rcases (mem_imageM hfuns_def).mp hF with ⟨n, hn, rfl⟩
      exact hfuns_le n hn
  have hran_mem : ∀ f : M, f ∈ₘ AllF → ranM f ∈ₘ finSubM X := by
    intro f hf
    rcases mem_sUnionM.mp hf with ⟨F, hF, hfF⟩
    rcases (mem_imageM hfuns_def).mp hF with ⟨n, hn, rfl⟩
    have hfn : IsFuncM f n X := mem_funsM.mp hfF
    rw [mem_finSubM]
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases mem_ranM.mp hy with ⟨a, ha⟩; exact (opairM_mem_prodM.mp (hfn.1 _ ha)).2
    · have hfn_ran : IsFuncM f n (ranM f) := by
        refine ⟨fun p hp => ?_, fun a ha => ?_⟩
        · rcases mem_prodM.mp (hfn.1 p hp) with ⟨a, ha, y, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩
        · obtain ⟨y, _, hay, huniq⟩ := hfn.2 a ha
          exact ⟨y, mem_ranM.mpr ⟨a, hay⟩, hay, huniq⟩
      have hle_n : CardLeM (ranM f) n := cardLeM_of_surj hfn_ran fun y hy => by
        rcases mem_ranM.mp hy with ⟨a, ha⟩
        exact ⟨a, (opairM_mem_prodM.mp (hfn.1 _ ha)).1, appM_eq_of_mem hfn_ran ha⟩
      rw [isFiniteM_iff_cardM_mem_omegaM]
      have hsub_n : cardM (ranM f) ⊆ₘ n := by
        rcases ord_trichotomy (cardM_isCardinal (ranM f)).1 (isOrdinalM_mem omegaM_isOrdinal
          hn) with h | rfl | h
        · exact (isOrdinalM_mem omegaM_isOrdinal hn).1 _ h
        · exact subM_refl _
        · exact (not_cardLeM_of_ord_lt (cardM_isCardinal (ranM f)) h
            (cardLeM_trans (cardLeM_of_cardEqM (cardM_cardEq (ranM f))) hle_n)).elim
      rcases (ord_sub_iff (cardM_isCardinal (ranM f)).1 (isOrdinalM_mem omegaM_isOrdinal hn)).mp
        hsub_n with h | rfl
      · exact ord_mem_trans omegaM_isOrdinal h hn
      · exact hn
  have hsurj : ∀ A : M, A ∈ₘ finSubM X → ∃ f : M, f ∈ₘ AllF ∧ (mkFuncM AllF defFn1_ranM ⬝ₘ f) =
    A := by
    intro A hA
    obtain ⟨hAX, n, hn, g, hg_bij⟩ := mem_finSubM.mp hA
    have hg_inv := isBijM_invFuncM hg_bij
    let f : M := invFuncM g n
    have hf_X : IsFuncM f n X :=
      ⟨fun p hp => by
        rcases mem_prodM.mp (hg_inv.1.1.1 p hp) with ⟨a, ha, y, hyA, rfl⟩
        exact opairM_mem_prodM.mpr ⟨ha, hAX y hyA⟩,
       fun a ha => by
        obtain ⟨y, hyA, hay, huniq⟩ := hg_inv.1.1.2 a ha
        exact ⟨y, hAX y hyA, hay, huniq⟩⟩
    have hf_AllF : f ∈ₘ AllF :=
      mem_sUnionM.mpr ⟨funsM n X, (mem_imageM hfuns_def).mpr ⟨n, hn, rfl⟩, mem_funsM.mpr hf_X⟩
    have hran_eq : ranM f = A := by
      apply extM; intro y; rw [mem_ranM]
      constructor
      · rintro ⟨a, ha⟩; exact (opairM_mem_prodM.mp (hg_inv.1.1.1 _ ha)).2
      · intro hyA
        obtain ⟨a, ha, hfa⟩ := hg_inv.2 y hyA
        exact ⟨a, hfa ▸ opairM_appM_mem hg_inv.1.1 ha⟩
    exact ⟨f, hf_AllF, (appM_mkFuncM defFn1_ranM hran_mem hf_AllF).trans hran_eq⟩
  exact cardLeM_trans (cardLeM_of_surj (isFuncM_mkFuncM defFn1_ranM hran_mem) hsurj) hAllF_le

end Model
end Erdos1127
