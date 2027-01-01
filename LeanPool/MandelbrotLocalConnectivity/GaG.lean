/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaF
public import LeanPool.MandelbrotLocalConnectivity.RgF

/-! # Alignment: package T9 of `notes-review/AL-blueprint-B.md`

* `kill`: the endomorphism of a free group that deletes the letters of a set. `two`: **a word that
  is, for each letter `j`, of the form `j^m · h · j^n` with `h` free of `j`, where `m = 0` if `j ≠
  A` and `n = 0` if `j ≠ B`, is `A^m · B^n`.**
* `align`: **an invariant finite set of nontrivial classes with disjoint realizations consists of
  aligned classes.** `alignA`: the same with one rectangle for each class. `align_chain`: for a
  polynomial with a chain of satellite levels.

*Proof.* Every ray at a cusp has a gate (`gates_real`), so every class of `A` has the form in
`two` for every letter (`gauge_word`). A letter other than those of the two ends does not occur,
so the letters other than the first one form a power of the last one.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Ga
open MLC.StarRot MLC.Prim MLC.Nc

/-! ## 1. Free groups -/
section
variable {α : Type*} [DecidableEq α]

/-- delete the letters of `S` -/
def kill (S : Finset α) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun i => if i ∈ S then 1 else FreeGroup.of i

lemma kill_of (S : Finset α) (i : α) :
    kill S (FreeGroup.of i) = if i ∈ S then 1 else FreeGroup.of i :=
  FreeGroup.lift_apply_of

/-- a word without the letters of `S`, for each letter separately -/
lemma kill_fix (S : Finset α) {w : FreeGroup α}
    (h : ∀ j ∈ S, w ∈ Subgroup.closure (FreeGroup.of '' ({ j }ᶜ : Set α))) : kill S w = w :=
  by
  induction S using Finset.induction_on with
  | empty =>
    have : kill (∅ : Finset α) = MonoidHom.id _ := by ext i; simp [kill_of]
    rw [this]; rfl
  | insert j S hj
    ih =>
    have h1 : kill (insert j S) = (kill S).comp (kill { j }) :=
      by
      ext i; rw [MonoidHom.comp_apply, kill_of, kill_of]
      by_cases h2 : i = j
      · simp [h2]
      · simp [h2, kill_of]
    have h2 :
      Subgroup.closure (FreeGroup.of '' ({ j }ᶜ : Set α)) ≤
        (kill { j }).eqLocus (MonoidHom.id _) :=
      by
      rw [Subgroup.closure_le]; rintro _ ⟨i, hi, rfl⟩
      have hi : i ≠ j := hi
      change kill { j } (FreeGroup.of i) = FreeGroup.of i
      rw [kill_of]; simp [hi]
    have h3 : kill { j } w = w := h2 (h j (Finset.mem_insert_self _ _))
    rw [h1, MonoidHom.comp_apply, h3, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

omit [DecidableEq α] in
/-- **the algebra of the alignment** -/
theorem two [Finite α] {A B : α} {w : FreeGroup α} (h : ∀ j, ∃ m n : ℤ, ∃ u ∈ Subgroup.closure
    (FreeGroup.of '' ({j}ᶜ : Set α)), w = FreeGroup.of j ^ m * u * FreeGroup.of j ^ n ∧ (A ≠ j → m
    = 0) ∧ (B ≠ j → n = 0)) :
    ∃ m n : ℤ, w = FreeGroup.of A ^ m * FreeGroup.of B ^ n := by
  classical
  let := Fintype.ofFinite α
  set S : Finset α := Finset.univ.filter fun i => i ≠ A ∧ i ≠ B with hS
  have h1 : kill S w = w := kill_fix S fun j hj => by
    obtain ⟨m, n, u, hu, e, hm, hn⟩ := h j
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
    rw [e, hm h1.symm, hn h2.symm]; simpa using hu
  have hA : kill S (FreeGroup.of A) = FreeGroup.of A := by rw [kill_of]; simp [hS]
  obtain ⟨m, n, u, hu, e, -, hn⟩ := h A
  -- the middle part is a power of the last letter
  obtain ⟨k, hk⟩ : ∃ k : ℤ, kill S u = FreeGroup.of B ^ k ∧ (B = A → k = 0) := by
    have h2 : Subgroup.closure (FreeGroup.of '' ({A}ᶜ : Set α)) ≤ (if B = A then ⊥ else
        Subgroup.zpowers (FreeGroup.of B)).comap (kill S) := by
      rw [Subgroup.closure_le]; rintro _ ⟨i, hi, rfl⟩
      have hi : i ≠ A := hi
      rw [Subgroup.coe_comap, mem_preimage, SetLike.mem_coe]
      rw [kill_of]
      by_cases hB : i = B
      · subst hB; rw [ite_eq_right hi]; split_ifs
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
      · rw [ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hB⟩)]; exact one_mem _
    have h3 := h2 hu
    rw [Subgroup.mem_comap] at h3
    split_ifs at h3 with hBA
    · exact ⟨0, by rw [zpow_zero]; exact Subgroup.mem_bot.1 h3, fun _ => rfl⟩
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h3
      exact ⟨k, hk.symm, fun h => absurd h hBA⟩
  have e2 : w = FreeGroup.of A ^ m * FreeGroup.of B ^ k * FreeGroup.of A ^ n := by
    conv_lhs => rw [← h1, e]
    rw [map_mul, map_mul, map_zpow, map_zpow, hA, hk.1]
  by_cases hBA : B = A
  · subst hBA; exact ⟨m, n, by rw [e2, hk.2 rfl]; simp⟩
  · exact ⟨m, k, by rw [e2, hn hBA]; simp⟩
end

/-! ## 2. Alignment -/
section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} (N : Nest c r p q K a θ Z)
include N

/-- a class that crosses no gate is aligned -/
theorem okay_of_gates {A : Set (Cl p q)} (h : ∀ l, Gate r K a θ Z A l) {τ : Cl p q}
    (hτ : τ ∈ A) : Okay τ := fun s hs => by
  classical
  refine two fun j => ?_
  obtain ⟨k, x, v, h1, h2, h3, -, h4, h5⟩ := h (s j)
  obtain ⟨m, n, u, hu, e, hm, hn⟩ :=
    gauge_word N.toNestP h1 h2 h3 h4 (h5 τ hτ) (s := s) (by rw [hs])
  rw [hs] at hu e hm hn
  exact ⟨m, n, u, hu, e, hm, hn⟩

/-- **T9, alignment**: some of the classes of disjoint rectangles, invariant -/
theorem align {A : Set (Cl p q)} (ι : Type) [Finite ι] (W : ι → ℝ) (Q : ι → ℂ → ℂ)
    (σ : ι → Cl p q) (R : Real r K a θ ι W Q σ) (hAσ : A ⊆ range σ) (hT : ∀ τ ∈ A, ¬τ.Triv)
    (hA : ∀ τ ∈ A, Rz c r K a θ A τ) : ∀ τ ∈ A, Okay τ := fun τ hτ =>
  by
  have : Nonempty ι :=
    let ⟨i, _⟩ := hAσ hτ;
    ⟨i⟩
  exact okay_of_gates N (gates_real N N.one ι W Q σ R hAσ hT hA) hτ

end

end MLC.Ga
