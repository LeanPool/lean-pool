/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
/- Upstream file notice: Released under MIT license as described in the file LICENSE. -/
module

public import LeanPool.Erdos1127.Constructible.CH

/-!
# Internal Δ-System Lemma for Finite Sets in `M ⊨ ZFC`

We prove the finite Δ-system lemma inside an arbitrary model `M ⊨ ZFC`:
every uncountable family `F` of finite sets contains an uncountable subfamily
`B ⊆ₘ F` (`CardLeM (succCardM (omegaM M)) B`) and a root `r` such that
`a ∩ₘ b = r` for all distinct `a, b ∈ₘ B`.

We also provide `isFiniteM_powersetM` (the powerset of a finite set is finite),
used directly to verify that Cohen forcing `Add(ω, ω₂)` satisfies the countable
chain condition (`IsKappaCCM (cohenPoset M) (succCardM (omegaM M))`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Cohen

open ZFCLanguage Model Constructible

section DeltaSystem

variable {M : Type*} [ZFCLanguage.Structure M] [M ⊨ ZFC]

/-- `cardM` is definable as a 1-ary function inside any `M ⊨ ZFC`. -/
lemma defFn1_cardM : DefFn1 M (cardM (M := M)) := by
  have h1 : Def2 M (fun X κ => IsCardinalM κ ∧ CardEqM κ X) :=
    (Def2.of_def1_right def1_isCardinalM).and def2_cardEqM.swap
  exact h1.iff_of_equiv fun X κ => by
    constructor
    · rintro ⟨hκ, hEq⟩
      rw [← cardM_eq_self hκ]
      exact (cardM_eq_iff.mpr hEq).symm
    · intro h; subst h
      exact ⟨cardM_isCardinal X, cardM_cardEq X⟩

/-- `CardLeM (succCardM (omegaM M)) X` is equivalent to `¬ CardLeM X (omegaM M)`. -/
lemma omega1_le_iff_not_countable (X : M) :
    CardLeM (succCardM (omegaM M)) X ↔ ¬ CardLeM X (omegaM M) := by
  have hω_card : IsCardinalM (omegaM M) := omegaM_isCardinal
  have hω₁_spec := succCardM_spec hω_card
  have hω₁_card : IsCardinalM (succCardM (omegaM M)) := hω₁_spec.1
  have hX_card : IsCardinalM (cardM X) := cardM_isCardinal X
  constructor
  · intro hle hcnt
    have h1 : CardLeM (succCardM (omegaM M)) (omegaM M) := cardLeM_trans hle hcnt
    exact not_cardLeM_of_ord_lt hω₁_card hω₁_spec.2.2.1 h1
  · intro hncnt
    have hlt : omegaM M ∈ₘ cardM X := by
      rcases ord_trichotomy hω_card.1 hX_card.1 with h | h | h
      · exact h
      · exfalso; apply hncnt
        exact cardLeM_of_cardEqM (cardEqM_symm (h ▸ cardM_cardEq X))
      · exfalso; apply hncnt
        exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X)))
          (cardLeM_of_subM (hω_card.1.1 _ h))
    have hsub : succCardM (omegaM M) ⊆ₘ cardM X := by
      rcases ord_trichotomy hω₁_card.1 hX_card.1 with h | h | h
      · exact hX_card.1.1 _ h
      · rw [h]; exact subM_refl _
      · exfalso
        have hle := hω₁_spec.2.2.2 _ h hX_card
        exact mem_irreflM _ (hle _ hlt)
    exact cardLeM_trans (cardLeM_of_subM hsub) (cardLeM_of_cardEqM (cardM_cardEq X))

/-- Every finite set is countable inside `M ⊨ ZFC`. -/
lemma cardLeM_omega_of_isFiniteM {A : M} (hA : IsFiniteM A) :
    CardLeM A (omegaM M) := by
  have hlt : cardM A ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hA
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq A)))
    (cardLeM_of_subM (omegaM_isOrdinal.1 _ hlt))

/-- Every natural number `k ∈ₘ omegaM M` is a cardinal. -/
lemma isCardinalM_of_mem_omegaM {k : M} (hk : k ∈ₘ omegaM M) : IsCardinalM k := by
  have hP : Def1 M (fun n => ∀ j : M, j ∈ₘ n → ¬ CardEqM j n) :=
    Def1.all_of_def2 (Def2.mem.swap.imp (def2_cardEqM.swap.not))
  refine ⟨isOrdinalM_mem omegaM_isOrdinal hk, ?_⟩
  refine omegaM_ind hP (fun j hj => (notMem_emptyM j hj).elim) (fun m hm ihm j hj hEq => ?_) k hk
  rcases hEq with ⟨h, hh⟩
  have hjm : j ⊆ₘ m := by
    rcases mem_succOrdM.mp hj with h1 | h1
    · rw [h1]; exact subM_refl m
    · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 j h1
  by_cases hj0 : j = emptyM M
  · obtain ⟨x, hx, _⟩ := hh.2 m (mem_succOrdM.mpr (Or.inl rfl))
    exact notMem_emptyM x (hj0 ▸ hx)
  · have hjω : j ∈ₘ omegaM M := omegaM_isOrdinal.1 _ (mem_omegaM_succ hm) j hj
    have hpred : ∃ j₀ : M, j₀ ∈ₘ omegaM M ∧ j = succOrdM j₀ := by
      have hR : Def1 M (fun z => z ≠ emptyM M → ∃ j₀ : M, j₀ ∈ₘ omegaM M ∧ z = succOrdM j₀) :=
        (Def1.eq_const (emptyM M)).not.imp
          (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
            (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
      exact omegaM_ind hR (fun h0 => (h0 rfl).elim) (fun z hz _ _ => ⟨z, hz, rfl⟩) j hjω hj0
    rcases hpred with ⟨j₀, hj₀ω, hj_eq⟩
    subst hj_eq
    have hj₀m : j₀ ∈ₘ m := hjm j₀ (mem_succOrdM.mpr (Or.inl rfl))
    obtain ⟨x₀, hx₀, hx₀m⟩ := hh.2 m (mem_succOrdM.mpr (Or.inl rfl))
    classical
    let val_j₀ := h ⬝ₘ j₀
    let q : M → M := fun x => if x = x₀ then val_j₀ else (h ⬝ₘ x)
    have hq_def : DefFn1 M q := by
      have h2 : Def2 M (fun x y => (x = x₀ ∧ y = val_j₀) ∨ (x ≠ x₀ ∧ (h ⬝ₘ x) = y)) :=
        ((Def2.of_def1_left (Def1.eq_const x₀)).and (Def2.of_def1_right (Def1.eq_const val_j₀))).or
        ((Def2.of_def1_left (Def1.eq_const x₀).not).and (DefFn2.fix_left defFn2_appM h))
      exact h2.iff_of_equiv fun x y => by
        dsimp only [q]; by_cases hx : x = x₀ <;> simp [hx, eq_comm]
    have hq_maps : ∀ x : M, x ∈ₘ j₀ → q x ∈ₘ m := fun x hx => by
      dsimp only [q]
      have hx_in : x ∈ₘ succOrdM j₀ := mem_succOrdM.mpr (Or.inr hx)
      have hxj₀ : x ≠ j₀ := fun hE => mem_irreflM j₀ (hE ▸ hx)
      split_ifs with hxx₀
      · have hx₀ne : x₀ ≠ j₀ := hxx₀ ▸ hxj₀
        have hval_ne : val_j₀ ≠ m := fun hE =>
          hx₀ne (hh.1.2 x₀ hx₀ j₀ (mem_succOrdM.mpr (Or.inl rfl)) (hx₀m.trans hE.symm))
        rcases mem_succOrdM.mp (appM_mem hh.1.1 (mem_succOrdM.mpr (Or.inl rfl))) with h1 | h2
        · exact (hval_ne h1).elim
        · exact h2
      · have hne : (h ⬝ₘ x) ≠ m := fun hE =>
          hxx₀ (hh.1.2 x hx_in x₀ hx₀ (hE.trans hx₀m.symm))
        rcases mem_succOrdM.mp (appM_mem hh.1.1 hx_in) with h1 | h2
        · exact (hne h1).elim
        · exact h2
    let g' := mkFuncM j₀ hq_def
    have hg' : IsFuncM g' j₀ m := isFuncM_mkFuncM hq_def hq_maps
    apply ihm j₀ hj₀m ⟨g', ⟨hg', fun a ha b hb hab => ?_⟩, fun y hy => ?_⟩
    · rw [appM_mkFuncM hq_def hq_maps ha, appM_mkFuncM hq_def hq_maps hb] at hab
      dsimp only [q] at hab
      have ha' : a ∈ₘ succOrdM j₀ := mem_succOrdM.mpr (Or.inr ha)
      have hb' : b ∈ₘ succOrdM j₀ := mem_succOrdM.mpr (Or.inr hb)
      split_ifs at hab with h1 h2 h2
      · exact h1.trans h2.symm
      · have hbj : b = j₀ := hh.1.2 b hb' j₀ (mem_succOrdM.mpr (Or.inl rfl)) hab.symm
        exact (mem_irreflM j₀ (hbj ▸ hb)).elim
      · have haj : a = j₀ := hh.1.2 a ha' j₀ (mem_succOrdM.mpr (Or.inl rfl)) hab
        exact (mem_irreflM j₀ (haj ▸ ha)).elim
      · exact hh.1.2 a ha' b hb' hab
    · have hy' : y ∈ₘ succOrdM m := mem_succOrdM.mpr (Or.inr hy)
      obtain ⟨x, hx, rfl⟩ := hh.2 y hy'
      have hxx₀ : x ≠ x₀ := fun hE => mem_irreflM m ((hE ▸ hx₀m) ▸ hy)
      rcases mem_succOrdM.mp hx with hx_eq | hxj₀
      · have hx₀_j₀ : x₀ ∈ₘ j₀ := by
          rcases mem_succOrdM.mp hx₀ with hE | h1
          · exact (hxx₀ (hx_eq.trans hE.symm)).elim
          · exact h1
        exact ⟨x₀, hx₀_j₀, by rw [appM_mkFuncM hq_def hq_maps hx₀_j₀, hx_eq]; simp [q, val_j₀]⟩
      · exact ⟨x, hxj₀, by rw [appM_mkFuncM hq_def hq_maps hxj₀]; simp [q, hxx₀]⟩

/-- Removing an element `x ∈ₘ s` from a finite set of cardinality `succOrdM n` leaves cardinality
  `n`. -/
lemma cardM_sdiff_singM {s x n : M} (hn : n ∈ₘ omegaM M) (hs : cardM s = succOrdM n) (hx : x ∈ₘ s) :
    cardM (s \ₘ singM x) = n := by
  obtain ⟨f, hbij⟩ := cardM_cardEq s
  rw [hs] at hbij
  obtain ⟨i₀, hi₀, hi₀x⟩ := hbij.2 x hx
  classical
  let val_n := f ⬝ₘ n
  let q : M → M := fun i => if i = i₀ then val_n else (f ⬝ₘ i)
  have hq_def : DefFn1 M q := by
    have h2 : Def2 M (fun i y => (i = i₀ ∧ y = val_n) ∨ (i ≠ i₀ ∧ (f ⬝ₘ i) = y)) :=
      ((Def2.of_def1_left (Def1.eq_const i₀)).and (Def2.of_def1_right (Def1.eq_const val_n))).or
      ((Def2.of_def1_left (Def1.eq_const i₀).not).and (DefFn2.fix_left defFn2_appM f))
    exact h2.iff_of_equiv fun i y => by
      dsimp only [q]; by_cases hi : i = i₀ <;> simp [hi, eq_comm]
  have hq_maps : ∀ i : M, i ∈ₘ n → q i ∈ₘ (s \ₘ singM x) := fun i hi => by
    dsimp only [q]
    have hi' : i ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inr hi)
    have hin : i ≠ n := fun hE => mem_irreflM n (hE ▸ hi)
    rw [mem_sdiffM, mem_singM]
    split_ifs with hii₀
    · refine ⟨appM_mem hbij.1.1 (mem_succOrdM.mpr (Or.inl rfl)), fun hE => ?_⟩
      have hi₀n : i₀ = n := hbij.1.2 i₀ hi₀ n (mem_succOrdM.mpr (Or.inl rfl)) (hi₀x.trans hE.symm)
      exact hin (hii₀.trans hi₀n)
    · refine ⟨appM_mem hbij.1.1 hi', fun hE => ?_⟩
      exact hii₀ (hbij.1.2 i hi' i₀ hi₀ (hE.trans hi₀x.symm))
  let g := mkFuncM n hq_def
  have hg : IsFuncM g n (s \ₘ singM x) := isFuncM_mkFuncM hq_def hq_maps
  have hbij_g : IsBijM g n (s \ₘ singM x) := by
    refine ⟨⟨hg, fun a ha b hb hab => ?_⟩, fun y hy => ?_⟩
    · rw [appM_mkFuncM hq_def hq_maps ha, appM_mkFuncM hq_def hq_maps hb] at hab
      dsimp only [q] at hab
      have ha' : a ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inr ha)
      have hb' : b ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inr hb)
      split_ifs at hab with h1 h2 h2
      · exact h1.trans h2.symm
      · exact (mem_irreflM n ((hbij.1.2 b hb' n (mem_succOrdM.mpr (Or.inl rfl)) hab.symm) ▸
        hb)).elim
      · exact (mem_irreflM n ((hbij.1.2 a ha' n (mem_succOrdM.mpr (Or.inl rfl)) hab) ▸ ha)).elim
      · exact hbij.1.2 a ha' b hb' hab
    · rcases mem_sdiffM.mp hy with ⟨hys, hynx⟩
      obtain ⟨i, hi, rfl⟩ := hbij.2 y hys
      have hii₀ : i ≠ i₀ := fun hE => hynx (mem_singM.mpr (hE ▸ hi₀x))
      rcases mem_succOrdM.mp hi with hi_eq | hin
      · have hi₀n : i₀ ∈ₘ n := by
          rcases mem_succOrdM.mp hi₀ with hE | h1
          · exact (hii₀ (hi_eq.trans hE.symm)).elim
          · exact h1
        exact ⟨i₀, hi₀n, by rw [appM_mkFuncM hq_def hq_maps hi₀n, hi_eq]; simp [q, val_n]⟩
      · exact ⟨i, hin, by rw [appM_mkFuncM hq_def hq_maps hin]; simp [q, hii₀]⟩
  rw [← cardM_eq_self (isCardinalM_of_mem_omegaM hn)]
  exact cardM_eq_iff.mpr (cardEqM_symm ⟨g, hbij_g⟩)

/-- Finite powerset: if `X` is finite, then `powersetM X` is finite. -/
lemma isFiniteM_powersetM {X : M} (hX : IsFiniteM X) : IsFiniteM (powersetM X) := by
  have hP : Def1 M (fun n => ∀ A : M, cardM A = n → IsFiniteM (powersetM A)) := by
    have h2 : Def2 M (fun n A => cardM A = n → IsFiniteM (powersetM A)) :=
      (defFn1_cardM (M := M)).swap.imp (Def2.of_def1_right (def1_isFiniteM.comp_fn
        defFn1_powersetM))
    exact Def1.all_of_def2 h2
  have hind : ∀ n : M, n ∈ₘ omegaM M → ∀ A : M, cardM A = n → IsFiniteM (powersetM A) := by
    refine omegaM_ind hP ?_ (fun k hk ih A hA => ?_)
    · intro A hA
      have hA0 : A = emptyM M := by
        obtain ⟨f, hbij⟩ := cardM_cardEq A
        rw [hA] at hbij
        apply extM; intro z
        refine ⟨fun hz => ?_, fun hz => (notMem_emptyM z hz).elim⟩
        obtain ⟨a, ha, _⟩ := hbij.2 z hz
        exact (notMem_emptyM a ha).elim
      rw [hA0]
      have hP0 : powersetM (emptyM M) = insertM (emptyM M) (emptyM M) :=
        extM fun z => by
          rw [mem_powersetM, mem_insertM]
          refine ⟨fun hsub => Or.inl (extM fun w => ⟨fun hw => hsub w hw, fun hw => (notMem_emptyM
            w hw).elim⟩),
            fun hz => ?_⟩
          rcases hz with rfl | h0
          · exact subM_refl _
          · exact (notMem_emptyM z h0).elim
      rw [hP0]; exact isFiniteM_insert isFiniteM_empty
    · obtain ⟨f, hbij⟩ := cardM_cardEq A
      rw [hA] at hbij
      set a := f ⬝ₘ k
      have ha_in : a ∈ₘ A := appM_mem hbij.1.1 (mem_succOrdM.mpr (Or.inl rfl))
      set A' := A \ₘ singM a
      have hA'_card : cardM A' = k := cardM_sdiff_singM hk hA ha_in
      have hPA'_fin : IsFiniteM (powersetM A') := ih A' hA'_card
      have hins_def : DefFn1 M (fun s => insertM a s) := DefFn2.fix_left defFn2_insertM a
      let P2 := imageM (powersetM A') hins_def
      have hP2_fin : IsFiniteM P2 := by
        have hle : CardLeM P2 (powersetM A') := cardLeM_imageM (powersetM A') hins_def
        have hlt : cardM (powersetM A') ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp hPA'_fin
        have hsub : cardM P2 ⊆ₘ cardM (powersetM A') := cardM_le_iff.mpr hle
        exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
          rcases (ord_sub_iff (cardM_isCardinal P2).1 (cardM_isCardinal (powersetM A')).1).mp
            hsub with h1 | h2
          · exact omegaM_isOrdinal.1 _ hlt _ h1
          · exact h2 ▸ hlt)
      have hPA_eq : powersetM A = powersetM A' ∪ₘ P2 := by
        apply extM; intro s
        rw [mem_powersetM, mem_unionM, mem_powersetM, mem_imageM hins_def]
        constructor
        · intro hsA
          by_cases has : a ∈ₘ s
          · right
            refine ⟨s \ₘ singM a, mem_powersetM.mpr fun z hz => ?_, ?_⟩
            · rcases mem_sdiffM.mp hz with ⟨hzs, hzna⟩
              exact mem_sdiffM.mpr ⟨hsA z hzs, hzna⟩
            · apply extM; intro z
              rw [mem_insertM, mem_sdiffM, mem_singM]
              constructor
              · rintro (rfl | ⟨hzs, _⟩)
                · exact has
                · exact hzs
              · intro hzs
                by_cases hza : z = a
                · exact Or.inl hza
                · exact Or.inr ⟨hzs, hza⟩
          · left
            intro z hzs
            exact mem_sdiffM.mpr ⟨hsA z hzs, fun hz => has (mem_singM.mp hz ▸ hzs)⟩
        · rintro (hsA' | ⟨t, ht, rfl⟩)
          · exact fun z hz => (mem_sdiffM.mp (hsA' z hz)).1
          · intro z hz
            rcases mem_insertM.mp hz with rfl | hzt
            · exact ha_in
            · exact (mem_sdiffM.mp (mem_powersetM.mp ht z hzt)).1
      rw [hPA_eq]
      exact isFiniteM_union hPA'_fin hP2_fin
  exact hind (cardM X) (isFiniteM_iff_cardM_mem_omegaM.mp hX) X rfl

/-- Helper: `IsDeltaSystemM B r` (`∀ a b ∈ B, a ≠ b → a ∩ b = r`) is definable (`Def2`). -/
private lemma def2_isDeltaSystemM :
    Def2 M (fun B r => ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r) := by
  have hmemA : Definable M (k := 4) (fun xs => xs 2 ∈ₘ xs 0) :=
    Definable.reindex (g := (![2, 0] : Fin 2 → Fin 4)) Def2.mem
  have hmemB : Definable M (k := 4) (fun xs => xs 3 ∈ₘ xs 0) :=
    Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem
  have hneq : Definable M (k := 4) (fun xs => xs 2 ≠ xs 3) :=
    (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.eq).not
  have hinter : Definable M (k := 4) (fun xs => (xs 2 ∩ₘ xs 3) = xs 1) :=
    Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) (defFn2_interM (M := M))
  have h4 : Definable M (k := 4)
      (fun xs => xs 2 ∈ₘ xs 0 → xs 3 ∈ₘ xs 0 → xs 2 ≠ xs 3 → (xs 2 ∩ₘ xs 3) = xs 1) :=
    hmemA.imp (hmemB.imp (hneq.imp hinter))
  have h3 : Definable M (k := 3)
      (fun xs => ∀ b : M, xs 2 ∈ₘ xs 0 → b ∈ₘ xs 0 → xs 2 ≠ b → (xs 2 ∩ₘ b) = xs 1) :=
    (Definable.all h4).iff_of_equiv fun xs => by
      constructor
      · intro h b; exact h b
      · intro h b; exact h b
  have h2 : Definable M (k := 2)
      (fun xs => ∀ a b : M, a ∈ₘ xs 0 → b ∈ₘ xs 0 → a ≠ b → (a ∩ₘ b) = xs 1) :=
    (Definable.all h3).iff_of_equiv fun xs => by
      constructor
      · intro h a b; exact h a b
      · intro h a b; exact h a b
  exact h2

/-- Helper: `Def1` for `{s ∈ F | cardM s = k}` as a function of `k`. -/
private lemma defFn1_cardFiber (F : M) :
    DefFn1 M (fun k => sepM F (defFn1_cardM.eq_fn (DefFn1.const k))) := by
  have h3 : Def3 M (fun k y s => s ∈ₘ y ↔ s ∈ₘ F ∧ cardM s = k) :=
    (Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def1_2 (Def1.mem_const F)).and (Def3.of_def2_02 (defFn1_cardM (M := M)).swap))
  have h2 : Def2 M (fun k y => ∀ s : M, s ∈ₘ y ↔ s ∈ₘ F ∧ cardM s = k) := Def2.all_of_def3 h3
  exact h2.iff_of_equiv fun k y => by
    constructor
    · intro hy; apply extM; intro s
      rw [mem_sepM (defFn1_cardM.eq_fn (DefFn1.const k))]
      exact (hy s).symm
    · intro hy s; subst hy
      exact mem_sepM (defFn1_cardM.eq_fn (DefFn1.const k))

private lemma exists_disjointSequence {G n : M} (hn : n ∈ₘ omegaM M)
    (hG_unc : CardLeM (succCardM (omegaM M)) G)
    (hG_size : ∀ s : M, s ∈ₘ G → cardM s = succOrdM n)
    (hcnt_x : ∀ x : M, CardLeM (sepM G (Def1.const_mem x)) (omegaM M)) :
    ∃ seq : M, ∀ α : M, IsOrdinalM α → α ∈ₘ succCardM (omegaM M) →
      (seq ⬝ₘ α) ∈ₘ G ∧ ∀ β : M, β ∈ₘ α → ((seq ⬝ₘ α) ∩ₘ (seq ⬝ₘ β)) = emptyM M := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω₁_card : IsCardinalM ω₁ := (succCardM_spec (omegaM_isCardinal (M := M))).1
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal (M := M), subM_refl ω⟩
  obtain ⟨e, he_bij⟩ := cardM_cardEq G
  set κG := cardM G
  have hκG_ord : IsOrdinalM κG := (cardM_isCardinal G).1
  -- Define `U(f) := sUnionM (ranM f)` (note `ranM f = {b | ∃ a, opairM a b ∈ₘ f}`)!
  have hU_def : DefFn1 M (fun f => sUnionM (ranM f)) :=
    DefFn1.comp defFn1_ranM defFn1_sUnionM
  have hgood_def : Def2 M (fun f β => β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) =
    emptyM M) := by
    have hinter_def : Def2 M (fun f β => ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) := by
      -- `∃ a b, (e ⬝ₘ β) = a ∧ sUnionM (ranM f) = b ∧ (a ∩ₘ b) = ∅`
      have h3 : Def3 M (fun f β a => (e ⬝ₘ β) = a ∧ (a ∩ₘ sUnionM (ranM f)) = emptyM M) := by
        have h3b : Def3 M (fun f a b => sUnionM (ranM f) = b ∧ (a ∩ₘ b) = emptyM M) :=
          (Def3.of_def2_02 hU_def).and
            (Def3.of_def2_12 (Def2.of_def3_third (emptyM M) defFn2_interM))
        have h2b : Def2 M (fun f a => (a ∩ₘ sUnionM (ranM f)) = emptyM M) :=
          (Def2.ex_of_def3 h3b).iff_of_equiv fun f a =>
            ⟨fun ⟨b, hb, hi⟩ => hb ▸ hi, fun hi => ⟨sUnionM (ranM f), rfl, hi⟩⟩
        exact (Def3.of_def2_12 (DefFn2.fix_left defFn2_appM e)).and (Def3.of_def2_02 h2b)
      exact (Def2.ex_of_def3 h3).iff_of_equiv fun f β =>
        ⟨fun ⟨a, ha, hi⟩ => ha ▸ hi, fun hi => ⟨e ⬝ₘ β, rfl, hi⟩⟩
    exact (Def2.of_def1_right (Def1.mem_const κG)).and hinter_def
  have hleast_def : Def2 M (fun f β =>
      (β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
      ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κG ∧ ((e ⬝ₘ γ) ∩ₘ sUnionM (ranM f)) = emptyM M)) :=
    hgood_def.and (Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp (Def3.of_def2_02
      hgood_def.not)))
  have hstep_ex : ∀ f : M, ∃ y : M,
      ((∃ β : M, (β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
        (∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κG ∧ ((e ⬝ₘ γ) ∩ₘ sUnionM (ranM f)) = emptyM M)) ∧
        y = (e ⬝ₘ β)) ∨
       ((¬ ∃ β : M, β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
        y = emptyM M)) := fun f => by
    by_cases hex : ∃ β : M, β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M
    · have hP1 : Def1 M (fun β => β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) :=
        Def1.of_def2_left f hgood_def
      obtain ⟨β₀, _, hβ₀_good, hβ₀_min⟩ := ord_least hP1
        (by rcases hex with ⟨β, hβκ, hdisj⟩; exact ⟨β, isOrdinalM_mem hκG_ord hβκ, hβκ,
          hdisj⟩)
      exact ⟨e ⬝ₘ β₀, Or.inl ⟨β₀, hβ₀_good, fun γ hγ => hβ₀_min γ hγ, rfl⟩⟩
    · exact ⟨emptyM M, Or.inr ⟨hex, rfl⟩⟩
  let stepFn : M → M := fun f => Classical.choose (hstep_ex f)
  have hstep_spec : ∀ f : M,
      ((∃ β : M, (β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
        (∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κG ∧ ((e ⬝ₘ γ) ∩ₘ sUnionM (ranM f)) = emptyM M)) ∧
        stepFn f = (e ⬝ₘ β)) ∨
       ((¬ ∃ β : M, β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
        stepFn f = emptyM M)) := fun f => Classical.choose_spec (hstep_ex f)
  have hstep_def : DefFn1 M stepFn := by
    have hbranch1 : Def2 M (fun f y => ∃ β : M,
        ((β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
          ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κG ∧ ((e ⬝ₘ γ) ∩ₘ sUnionM (ranM f)) = emptyM M)) ∧
        (e ⬝ₘ β) = y) :=
      Def2.ex_of_def3 ((Def3.of_def2_02 hleast_def).and
        (Def3.of_def2_12 (DefFn2.fix_left defFn2_appM e).swap))
    have hbranch2 : Def2 M (fun f y =>
        (¬ ∃ β : M, β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
        y = emptyM M) :=
      (Def2.of_def1_left (Def1.ex_of_def2 hgood_def).not).and
        (Def2.of_def1_right (Def1.eq_const (emptyM M)))
    refine (hbranch1.or hbranch2).iff_of_equiv fun f y => ?_
    have huniq : ∀ y₁ y₂ : M,
        ((∃ β : M, ((β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
          ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κG ∧ ((e ⬝ₘ γ) ∩ₘ sUnionM (ranM f)) = emptyM M)) ∧
          (e ⬝ₘ β) = y₁) ∨
         ((¬ ∃ β : M, β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
          y₁ = emptyM M)) →
        ((∃ β : M, ((β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
          ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κG ∧ ((e ⬝ₘ γ) ∩ₘ sUnionM (ranM f)) = emptyM M)) ∧
          (e ⬝ₘ β) = y₂) ∨
         ((¬ ∃ β : M, β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
          y₂ = emptyM M)) → y₁ = y₂ := fun y₁ y₂ h1 h2 => by
      rcases h1 with ⟨β₁, ⟨h1g, h1m⟩, rfl⟩ | ⟨hno, rfl⟩
      · rcases h2 with ⟨β₂, ⟨h2g, h2m⟩, rfl⟩ | ⟨hno, _⟩
        · rcases ord_trichotomy (isOrdinalM_mem hκG_ord h1g.1) (isOrdinalM_mem hκG_ord
          h2g.1) with hlt | heq | hgt
          · exact (h2m β₁ hlt h1g).elim
          · rw [heq]
          · exact (h1m β₂ hgt h2g).elim
        · exact (hno ⟨β₁, h1g⟩).elim
      · rcases h2 with ⟨β₂, ⟨h2g, _⟩, _⟩ | ⟨_, rfl⟩
        · exact (hno ⟨β₂, h2g⟩).elim
        · rfl
    have hsf : (∃ β : M, ((β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
          ∀ γ : M, γ ∈ₘ β → ¬ (γ ∈ₘ κG ∧ ((e ⬝ₘ γ) ∩ₘ sUnionM (ranM f)) = emptyM M)) ∧
          (e ⬝ₘ β) = stepFn f) ∨
         ((¬ ∃ β : M, β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ sUnionM (ranM f)) = emptyM M) ∧
          stepFn f = emptyM M) := by
      rcases hstep_spec f with ⟨β, hg, hm, heq⟩ | ⟨hno, heq⟩
      · exact Or.inl ⟨β, ⟨hg, hm⟩, heq.symm⟩
      · exact Or.inr ⟨hno, heq⟩
    exact ⟨fun hy => (huniq y (stepFn f) hy hsf).symm, fun h => h ▸ hsf⟩
  -- Run `transfinite_rec hstep_def ω₁` to obtain `seq : ω₁ → G`!
  obtain ⟨seq, hrec⟩ := transfinite_rec hstep_def ω₁ hω₁_card.1
  have hseq_props : ∀ α : M, IsOrdinalM α → α ∈ₘ ω₁ →
      (seq ⬝ₘ α) ∈ₘ G ∧ ∀ β : M, β ∈ₘ α → ((seq ⬝ₘ α) ∩ₘ (seq ⬝ₘ β)) = emptyM M := by
    have hdisj2 : Def2 M (fun α β => ((seq ⬝ₘ α) ∩ₘ (seq ⬝ₘ β)) = emptyM M) := by
      have h3a : Def3 M (fun α β a => (seq ⬝ₘ α) = a ∧ (a ∩ₘ (seq ⬝ₘ β)) = emptyM M) := by
        have h3b : Def3 M (fun β a b => (seq ⬝ₘ β) = b ∧ (a ∩ₘ b) = emptyM M) :=
          (Def3.of_def2_02 (DefFn2.fix_left defFn2_appM seq)).and
            (Def3.of_def2_12 (Def2.of_def3_third (emptyM M) defFn2_interM))
        have h2b : Def2 M (fun β a => (a ∩ₘ (seq ⬝ₘ β)) = emptyM M) :=
          (Def2.ex_of_def3 h3b).iff_of_equiv fun β a =>
            ⟨fun ⟨b, hb, hi⟩ => hb ▸ hi, fun hi => ⟨seq ⬝ₘ β, rfl, hi⟩⟩
        exact (Def3.of_def2_02 (DefFn2.fix_left defFn2_appM seq)).and (Def3.of_def2_12 h2b)
      exact (Def2.ex_of_def3 h3a).iff_of_equiv fun α β =>
        ⟨fun ⟨a, ha, hi⟩ => ha ▸ hi, fun hi => ⟨seq ⬝ₘ α, rfl, hi⟩⟩
    have hQ : Def1 M (fun α => α ∈ₘ ω₁ →
        (seq ⬝ₘ α) ∈ₘ G ∧ ∀ β : M, β ∈ₘ α → ((seq ⬝ₘ α) ∩ₘ (seq ⬝ₘ β)) = emptyM M) :=
      (Def1.mem_const ω₁).imp
        (((Def1.mem_const G).comp_fn (DefFn2.fix_left defFn2_appM seq)).and
          (Def1.all_of_def2 (Def2.mem.swap.imp hdisj2)))
    refine ord_ind hQ fun α hα ih hαω₁ => ?_
    set rest := restrictM seq α
    have hval : (seq ⬝ₘ α) = stepFn rest := hrec.2.2 α hαω₁
    have hα_cnt : CardLeM α ω := by
      by_contra hncnt
      have hle := (omega1_le_iff_not_countable α).mpr hncnt
      exact not_cardLeM_of_ord_lt hω₁_card hαω₁ hle
    have hran_eq : ranM rest = imageM α (DefFn2.fix_left defFn2_appM seq) := by
      apply extM; intro y
      rw [mem_ranM, mem_imageM (DefFn2.fix_left defFn2_appM seq)]
      constructor
      · rintro ⟨β, hβy⟩
        rcases mem_restrictM.mp hβy with ⟨hseq, β', hβ'α, z, hEq⟩
        rcases opairM_inj hEq with ⟨rfl, rfl⟩
        exact ⟨β, hβ'α, appM_eq_of_mem hrec.2.1 hseq⟩
      · rintro ⟨β, hβα, rfl⟩
        have hβω₁ : β ∈ₘ ω₁ := hω₁_card.1.1 α hαω₁ β hβα
        exact ⟨β, mem_restrictM.mpr ⟨opairM_appM_mem hrec.2.1 hβω₁, β, hβα, seq ⬝ₘ β, rfl⟩⟩
    set U := sUnionM (ranM rest)
    have hU_cnt : CardLeM U ω := by
      change CardLeM (sUnionM (ranM rest)) ω
      rw [hran_eq]
      refine cardLeM_sUnion hω_inf
        (cardLeM_trans (cardLeM_imageM α (DefFn2.fix_left defFn2_appM seq)) hα_cnt)
          fun S hS => ?_
      rcases (mem_imageM (DefFn2.fix_left defFn2_appM seq)).mp hS with ⟨β, hβα, rfl⟩
      have hβG : (seq ⬝ₘ β) ∈ₘ G := (ih β hβα (hω₁_card.1.1 α hαω₁ β hβα)).1
      have hfin : IsFiniteM (seq ⬝ₘ β) := isFiniteM_iff_cardM_mem_omegaM.mpr
        (by rw [hG_size _ hβG]; exact mem_omegaM_succ hn)
      exact cardLeM_omega_of_isFiniteM hfin
    have hbad_def : DefFn1 M (fun x => sepM G (Def1.const_mem x)) := by
      have h3 : Def3 M (fun x y s => s ∈ₘ y ↔ s ∈ₘ G ∧ x ∈ₘ s) :=
        (Def3.of_def2_12 Def2.mem.swap).iff
          ((Def3.of_def1_2 (Def1.mem_const G)).and (Def3.of_def2_02 Def2.mem))
      have h2 : Def2 M (fun x y => ∀ s : M, s ∈ₘ y ↔ s ∈ₘ G ∧ x ∈ₘ s) := Def2.all_of_def3 h3
      exact h2.iff_of_equiv fun x y => by
        constructor
        · intro hy; apply extM; intro s; rw [mem_sepM (Def1.const_mem x)]; exact (hy s).symm
        · intro hy s; subst hy; exact mem_sepM (Def1.const_mem x)
    let Bad := sUnionM (imageM U hbad_def)
    have hBad_cnt : CardLeM Bad ω :=
      cardLeM_sUnion hω_inf (cardLeM_trans (cardLeM_imageM U hbad_def) hU_cnt) fun S hS => by
        rcases (mem_imageM hbad_def).mp hS with ⟨x, _, rfl⟩
        exact hcnt_x x
    have hex_good : ∃ β : M, β ∈ₘ κG ∧ ((e ⬝ₘ β) ∩ₘ U) = emptyM M := by
      by_contra hno
      have hG_sub_Bad : G ⊆ₘ Bad := fun s hs => by
        obtain ⟨β, hβκ, rfl⟩ := he_bij.2 s hs
        have hne : ((e ⬝ₘ β) ∩ₘ U) ≠ emptyM M := fun hE => hno ⟨β, hβκ, hE⟩
        have hex_z : ∃ z : M, z ∈ₘ ((e ⬝ₘ β) ∩ₘ U) := by
          by_contra h0; push Not at h0
          exact hne (extM fun z => ⟨fun hz => (h0 z hz).elim, fun hz => (notMem_emptyM z
            hz).elim⟩)
        rcases hex_z with ⟨z, hz⟩
        rcases mem_interM.mp hz with ⟨hzs, hzU⟩
        exact mem_sUnionM.mpr ⟨sepM G (Def1.const_mem z),
          (mem_imageM hbad_def).mpr ⟨z, hzU, rfl⟩,
          (mem_sepM (Def1.const_mem z)).mpr ⟨hs, hzs⟩⟩
      exact (omega1_le_iff_not_countable G).mp hG_unc
        (cardLeM_trans (cardLeM_of_subM hG_sub_Bad) hBad_cnt)
    rcases hstep_spec rest with ⟨β₀, ⟨hβ₀κ, hβ₀_disj⟩, _, hEq⟩ | ⟨hno, _⟩
    · rw [hval, hEq]
      refine ⟨appM_mem he_bij.1.1 hβ₀κ, fun β hβα => ?_⟩
      have hseqβ_sub : (seq ⬝ₘ β) ⊆ₘ U := fun z hz => by
        change z ∈ₘ sUnionM (ranM rest)
        rw [hran_eq]
        exact mem_sUnionM.mpr ⟨seq ⬝ₘ β, (mem_imageM (DefFn2.fix_left defFn2_appM seq)).mpr
          ⟨β, hβα, rfl⟩, hz⟩
      apply extM; intro z
      refine ⟨fun hz => ?_, fun hz => (notMem_emptyM z hz).elim⟩
      rcases mem_interM.mp hz with ⟨hz1, hz2⟩
      exact (notMem_emptyM z (hβ₀_disj ▸ mem_interM.mpr ⟨hz1, hseqβ_sub z hz2⟩)).elim
    · exact (hno hex_good).elim
  exact ⟨seq, hseq_props⟩

private lemma exists_deltaSystem_of_countableFibers {G n : M} (hn : n ∈ₘ omegaM M)
    (hG_unc : CardLeM (succCardM (omegaM M)) G)
    (hG_size : ∀ s : M, s ∈ₘ G → cardM s = succOrdM n)
    (hcnt_x : ∀ x : M, CardLeM (sepM G (Def1.const_mem x)) (omegaM M)) :
    ∃ B r : M, B ⊆ₘ G ∧ CardLeM (succCardM (omegaM M)) B ∧
      ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω₁_card : IsCardinalM ω₁ := (succCardM_spec (omegaM_isCardinal (M := M))).1
  obtain ⟨seq, hseq_props⟩ := exists_disjointSequence hn hG_unc hG_size hcnt_x
  let B := imageM ω₁ (DefFn2.fix_left defFn2_appM seq)
  have hB_sub : B ⊆ₘ G := fun s hs => by
    rcases (mem_imageM (DefFn2.fix_left defFn2_appM seq)).mp hs with ⟨α, hα, rfl⟩
    exact (hseq_props α (isOrdinalM_mem hω₁_card.1 hα) hα).1
  have hseq_inj : ∀ α β : M, α ∈ₘ ω₁ → β ∈ₘ ω₁ → (seq ⬝ₘ α) = (seq ⬝ₘ β) → α = β := by
    intro α β hα hβ hEq
    have hne_empty : ∀ γ : M, γ ∈ₘ ω₁ → ∃ z : M, z ∈ₘ (seq ⬝ₘ γ) := fun γ hγ => by
      have hγG := (hseq_props γ (isOrdinalM_mem hω₁_card.1 hγ) hγ).1
      obtain ⟨f, hf⟩ := cardM_cardEq (seq ⬝ₘ γ)
      rw [hG_size _ hγG] at hf
      exact ⟨f ⬝ₘ n, appM_mem hf.1.1 (mem_succOrdM.mpr (Or.inl rfl))⟩
    rcases ord_trichotomy (isOrdinalM_mem hω₁_card.1 hα) (isOrdinalM_mem hω₁_card.1 hβ) with
      hlt | heq | hgt
    · exfalso
      obtain ⟨z, hz⟩ := hne_empty α hα
      have hdisj := (hseq_props β (isOrdinalM_mem hω₁_card.1 hβ) hβ).2 α hlt
      exact notMem_emptyM z (hdisj ▸ mem_interM.mpr ⟨hEq ▸ hz, hz⟩)
    · exact heq
    · exfalso
      obtain ⟨z, hz⟩ := hne_empty β hβ
      have hdisj := (hseq_props α (isOrdinalM_mem hω₁_card.1 hα) hα).2 β hgt
      exact notMem_emptyM z (hdisj ▸ mem_interM.mpr ⟨hEq.symm ▸ hz, hz⟩)
  have hB_unc : CardLeM ω₁ B := by
    have hmaps : ∀ α : M, α ∈ₘ ω₁ → (seq ⬝ₘ α) ∈ₘ B := fun α hα =>
      (mem_imageM (DefFn2.fix_left defFn2_appM seq)).mpr ⟨α, hα, rfl⟩
    let φ := mkFuncM ω₁ (DefFn2.fix_left defFn2_appM seq)
    refine ⟨φ, isFuncM_mkFuncM (DefFn2.fix_left defFn2_appM seq) hmaps, fun α hα β hβ hEq =>
      ?_⟩
    rw [appM_mkFuncM (DefFn2.fix_left defFn2_appM seq) hmaps hα,
        appM_mkFuncM (DefFn2.fix_left defFn2_appM seq) hmaps hβ] at hEq
    exact hseq_inj α β hα hβ hEq
  refine ⟨B, emptyM M, hB_sub, hB_unc, fun a b ha hb hab => ?_⟩
  rcases (mem_imageM (DefFn2.fix_left defFn2_appM seq)).mp ha with ⟨α, hα, rfl⟩
  rcases (mem_imageM (DefFn2.fix_left defFn2_appM seq)).mp hb with ⟨β, hβ, rfl⟩
  rcases ord_trichotomy (isOrdinalM_mem hω₁_card.1 hα) (isOrdinalM_mem hω₁_card.1 hβ) with
    hlt | heq | hgt
  · have hinter_comm : ((seq ⬝ₘ α) ∩ₘ (seq ⬝ₘ β)) = ((seq ⬝ₘ β) ∩ₘ (seq ⬝ₘ α)) :=
      extM fun z => by rw [mem_interM, mem_interM, and_comm]
    rw [hinter_comm]
    exact (hseq_props β (isOrdinalM_mem hω₁_card.1 hβ) hβ).2 α hlt
  · exact (hab (heq ▸ rfl)).elim
  · exact (hseq_props α (isOrdinalM_mem hω₁_card.1 hα) hα).2 β hgt

/-- **Internal Δ-System Lemma for Finite Sets**: every uncountable family `F` of finite sets
contains an uncountable Δ-system `B ⊆ₘ F` with root `r`. -/
theorem delta_system_lemma {F : M} (hF_unc : CardLeM (succCardM (omegaM M)) F)
    (hF_fin : ∀ s : M, s ∈ₘ F → IsFiniteM s) :
    ∃ B r : M, B ⊆ₘ F ∧ CardLeM (succCardM (omegaM M)) B ∧
      ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r := by
  set ω := omegaM M
  set ω₁ := succCardM ω
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal (M := M), subM_refl ω⟩
  -- Step 1: Reduce to constant size `n ∈ₘ ω` by pigeonhole!
  have hex_const : ∃ n : M, n ∈ₘ ω ∧
      CardLeM ω₁ (sepM F (defFn1_cardM.eq_fn (DefFn1.const n))) := by
    by_contra hall
    push Not at hall
    let hdef_fiber := defFn1_cardFiber F
    let I := imageM ω hdef_fiber
    have hI_cnt : CardLeM I ω := cardLeM_imageM ω hdef_fiber
    have hU_cnt : CardLeM (sUnionM I) ω := by
      refine cardLeM_sUnion hω_inf hI_cnt fun S hS => ?_
      rcases (mem_imageM hdef_fiber).mp hS with ⟨k, hk, rfl⟩
      by_contra hncnt
      exact hall k hk ((omega1_le_iff_not_countable _).mpr hncnt)
    have hF_sub : F ⊆ₘ sUnionM I := fun s hs => by
      have hk : cardM s ∈ₘ ω := isFiniteM_iff_cardM_mem_omegaM.mp (hF_fin s hs)
      exact mem_sUnionM.mpr ⟨sepM F (defFn1_cardM.eq_fn (DefFn1.const (cardM s))),
        (mem_imageM hdef_fiber).mpr ⟨cardM s, hk, rfl⟩,
        (mem_sepM (defFn1_cardM.eq_fn (DefFn1.const (cardM s)))).mpr ⟨hs, rfl⟩⟩
    exact (omega1_le_iff_not_countable F).mp hF_unc (cardLeM_trans (cardLeM_of_subM hF_sub) hU_cnt)
  obtain ⟨n₀, hn₀, hFn₀_unc⟩ := hex_const
  -- Step 2: Prove by `omegaM_ind` on `n ∈ₘ ω` for families of constant size `n`!
  have hP_def : Def1 M (fun n => ∀ G : M, CardLeM ω₁ G → (∀ s : M, s ∈ₘ G → cardM s = n) →
      ∃ B r : M, B ⊆ₘ G ∧ CardLeM ω₁ B ∧
        ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r) := by
    have hconst : Def2 M (fun n G => ∀ s : M, s ∈ₘ G → cardM s = n) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
        (Def3.of_def2_02 (defFn1_cardM (M := M)).swap))
    have hbody3 : Def3 M (fun G B r => B ⊆ₘ G ∧ CardLeM ω₁ B ∧
        ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r) :=
      (Def3.of_def2_01 def2_subM.swap).and
        ((Def3.of_def1_1 (Def1.of_def2_left ω₁ def2_cardLeM)).and (Def3.of_def2_12
          def2_isDeltaSystemM))
    have hexBr1 : Def1 M (fun G => ∃ B r : M, B ⊆ₘ G ∧ CardLeM ω₁ B ∧
        ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r) :=
      Def1.ex_of_def2 (Def2.ex_of_def3 hbody3)
    exact Def1.all_of_def2 ((Def2.of_def1_right (Def1.of_def2_left ω₁ def2_cardLeM)).imp
      (hconst.imp (Def2.of_def1_right hexBr1)))
  have hind : ∀ n : M, n ∈ₘ ω → ∀ G : M, CardLeM ω₁ G → (∀ s : M, s ∈ₘ G → cardM s = n) →
      ∃ B r : M, B ⊆ₘ G ∧ CardLeM ω₁ B ∧
        ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r := by
    refine omegaM_ind hP_def ?_ (fun n hn ih G hG_unc hG_size => ?_)
    · intro G hG_unc hG_size
      exfalso
      have hG_sub : G ⊆ₘ singM (emptyM M) := fun s hs => by
        rw [mem_singM]
        obtain ⟨f, hbij⟩ := cardM_cardEq s
        rw [hG_size s hs] at hbij
        apply extM; intro z
        refine ⟨fun hzs => ?_, fun hz => (notMem_emptyM z hz).elim⟩
        obtain ⟨a, ha, _⟩ := hbij.2 z hzs
        exact (notMem_emptyM a ha).elim
      have hsing_eq : singM (emptyM M) = insertM (emptyM M) (emptyM M) :=
        extM fun z => by
          rw [mem_singM, mem_insertM]
          exact ⟨Or.inl, fun h => h.elim id fun h0 => (notMem_emptyM z h0).elim⟩
      have hG_cnt : CardLeM G ω :=
        cardLeM_omega_of_isFiniteM (isFiniteM_of_subM (hsing_eq ▸ hG_sub) (isFiniteM_insert
          isFiniteM_empty))
      exact (omega1_le_iff_not_countable G).mp hG_unc hG_cnt
    · by_cases hcase : ∃ x : M, CardLeM ω₁ (sepM G (Def1.const_mem x))
      · -- Case A: some `x` belongs to uncountably many sets in `G`!
        obtain ⟨x, hx_unc⟩ := hcase
        set Gx := sepM G (Def1.const_mem x)
        have hdiff_def : DefFn1 M (fun s => s \ₘ singM x) := DefFn2.fix_right defFn2_sdiffM
          (singM x)
        let G' := imageM Gx hdiff_def
        have hG'_unc : CardLeM ω₁ G' := by
          have hmaps : ∀ s : M, s ∈ₘ Gx → (s \ₘ singM x) ∈ₘ G' := fun s hs =>
            (mem_imageM hdiff_def).mpr ⟨s, hs, rfl⟩
          let φ := mkFuncM Gx hdiff_def
          have hφ_inj : IsInjM φ Gx G' := ⟨isFuncM_mkFuncM hdiff_def hmaps, fun a ha b hb hab => by
            rw [appM_mkFuncM hdiff_def hmaps ha, appM_mkFuncM hdiff_def hmaps hb] at hab
            have hxa : x ∈ₘ a := ((mem_sepM (Def1.const_mem x)).mp ha).2
            have hxb : x ∈ₘ b := ((mem_sepM (Def1.const_mem x)).mp hb).2
            apply extM; intro z
            by_cases hzx : z = x
            · subst hzx; exact ⟨fun _ => hxb, fun _ => hxa⟩
            · have hz1 : z ∈ₘ (a \ₘ singM x) ↔ z ∈ₘ a := by
                rw [mem_sdiffM, mem_singM]; exact ⟨fun h => h.1, fun h => ⟨h, hzx⟩⟩
              have hz2 : z ∈ₘ (b \ₘ singM x) ↔ z ∈ₘ b := by
                rw [mem_sdiffM, mem_singM]; exact ⟨fun h => h.1, fun h => ⟨h, hzx⟩⟩
              rw [← hz1, ← hz2, hab]⟩
          exact cardLeM_trans hx_unc ⟨φ, hφ_inj⟩
        have hG'_size : ∀ t : M, t ∈ₘ G' → cardM t = n := fun t ht => by
          rcases (mem_imageM hdiff_def).mp ht with ⟨s, hs, rfl⟩
          rcases (mem_sepM (Def1.const_mem x)).mp hs with ⟨hsG, hxs⟩
          exact cardM_sdiff_singM hn (hG_size s hsG) hxs
        obtain ⟨B', r', hB'_sub, hB'_unc, hB'_ds⟩ := ih G' hG'_unc hG'_size
        have hins_def : DefFn1 M (fun t => insertM x t) := DefFn2.fix_left defFn2_insertM x
        let B := imageM B' hins_def
        let r := insertM x r'
        have hB_sub : B ⊆ₘ G := fun a ha => by
          rcases (mem_imageM hins_def).mp ha with ⟨t, htB', rfl⟩
          rcases (mem_imageM hdiff_def).mp (hB'_sub t htB') with ⟨s, hsGx, rfl⟩
          rcases (mem_sepM (Def1.const_mem x)).mp hsGx with ⟨hsG, hxs⟩
          have hEq : insertM x (s \ₘ singM x) = s := extM fun z => by
            rw [mem_insertM, mem_sdiffM, mem_singM]
            constructor
            · rintro (rfl | ⟨hz, _⟩)
              · exact hxs
              · exact hz
            · intro hz
              by_cases hzx : z = x
              · exact Or.inl hzx
              · exact Or.inr ⟨hz, hzx⟩
          rwa [hEq]
        have hB_unc : CardLeM ω₁ B := by
          have hmaps : ∀ t : M, t ∈ₘ B' → insertM x t ∈ₘ B := fun t ht =>
            (mem_imageM hins_def).mpr ⟨t, ht, rfl⟩
          let ψ := mkFuncM B' hins_def
          have hψ_inj : IsInjM ψ B' B := ⟨isFuncM_mkFuncM hins_def hmaps, fun t₁ ht₁ t₂ ht₂ hEq =>
            by
            rw [appM_mkFuncM hins_def hmaps ht₁, appM_mkFuncM hins_def hmaps ht₂] at hEq
            have hx1 : ¬ (x ∈ₘ t₁) := by
              rcases (mem_imageM hdiff_def).mp (hB'_sub t₁ ht₁) with ⟨s, _, rfl⟩
              intro hx1; exact (mem_sdiffM.mp hx1).2 (mem_singM.mpr rfl)
            have hx2 : ¬ (x ∈ₘ t₂) := by
              rcases (mem_imageM hdiff_def).mp (hB'_sub t₂ ht₂) with ⟨s, _, rfl⟩
              intro hx2; exact (mem_sdiffM.mp hx2).2 (mem_singM.mpr rfl)
            apply extM; intro z
            by_cases hzx : z = x
            · subst hzx; exact ⟨fun h => (hx1 h).elim, fun h => (hx2 h).elim⟩
            · have h1 : z ∈ₘ insertM x t₁ ↔ z ∈ₘ t₁ := by rw [mem_insertM]; exact
              ⟨fun h => h.resolve_left hzx, Or.inr⟩
              have h2 : z ∈ₘ insertM x t₂ ↔ z ∈ₘ t₂ := by rw [mem_insertM]; exact
                ⟨fun h => h.resolve_left hzx, Or.inr⟩
              rw [← h1, ← h2, hEq]⟩
          exact cardLeM_trans hB'_unc ⟨ψ, hψ_inj⟩
        refine ⟨B, r, hB_sub, hB_unc, fun a b ha hb hab => ?_⟩
        rcases (mem_imageM hins_def).mp ha with ⟨t₁, ht₁, rfl⟩
        rcases (mem_imageM hins_def).mp hb with ⟨t₂, ht₂, rfl⟩
        have htne : t₁ ≠ t₂ := fun hE => hab (congrArg (insertM x) hE)
        have hinter := hB'_ds t₁ t₂ ht₁ ht₂ htne
        apply extM; intro z
        rw [mem_interM, mem_insertM, mem_insertM, mem_insertM, ← hinter, mem_interM]
        tauto
      · -- Case B: every `x` lies in only countably many sets of `G`!
        push Not at hcase
        have hcnt_x : ∀ x : M, CardLeM (sepM G (Def1.const_mem x)) ω := fun x =>
          by_contra fun h => hcase x ((omega1_le_iff_not_countable _).mpr h)
        exact exists_deltaSystem_of_countableFibers hn hG_unc hG_size hcnt_x
  set Fn₀ := sepM F (defFn1_cardM.eq_fn (DefFn1.const n₀))
  obtain ⟨B, r, hB_sub, hB_unc, hB_ds⟩ := hind n₀ hn₀ Fn₀ hFn₀_unc
    fun s hs => ((mem_sepM (defFn1_cardM.eq_fn (DefFn1.const n₀))).mp hs).2
  exact ⟨B, r, fun s hs => ((mem_sepM (defFn1_cardM.eq_fn (DefFn1.const n₀))).mp (hB_sub s hs)).1,
    hB_unc, hB_ds⟩

end DeltaSystem

end Cohen
end Erdos1127
