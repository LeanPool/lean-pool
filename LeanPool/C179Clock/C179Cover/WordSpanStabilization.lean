/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.CalibratedAcquisition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.List.Induction

/-! Appendix E: Word Span Stabilization. -/

@[expose] public section
namespace C179Cover

open Set Module
open scoped Pointwise
open C179Cover.CalibratedAcquisition

variable {G V : Type*} [Group G] [AddCommGroup V]
variable (K : Type*) [Field K] [Module K V]

/-- The linear span of feature values reached from words up to the specified depth. -/
def wordReachSpan (A : Set G) (φ : G → V) (n : ℕ) : Submodule K V :=
  Submodule.span K (φ '' wordBall A n)

private theorem word_one (A : Set G) (n : ℕ) : 1 ∈ wordBall A n :=
  ⟨[], by simp, by simp, by simp⟩

private theorem word_append {A : Set G} {g a : G} {n : ℕ}
    (hg : g ∈ wordBall A n) (ha : a ∈ A) : g * a ∈ wordBall A (n + 1) := by
  obtain ⟨w, hw, hn, hprod⟩ := hg
  refine ⟨w ++ [a], ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hw s hs
    · simpa only [List.mem_singleton.mp hs] using ha
  · simpa only [List.length_append, List.length_singleton] using Nat.succ_le_succ hn
  · simp only [List.prod_append, List.prod_singleton, hprod]

theorem word_reach_span_mono (A : Set G) (φ : G → V) : Monotone (wordReachSpan K A φ) := by
  intro n m hnm
  apply Submodule.span_mono
  rintro _ ⟨g, ⟨w, hw, hn, hprod⟩, rfl⟩
  exact ⟨g, ⟨w, hw, hn.trans hnm, hprod⟩, rfl⟩

theorem word_reach_first_plateau (A : Set G) (φ : G → V) {d : ℕ}
    [FiniteDimensional K (wordReachSpan K A φ d)]
    (hφ : φ 1 ≠ 0) (hd : finrank K (wordReachSpan K A φ d) ≤ d) :
    ∃ k < d, wordReachSpan K A φ k = wordReachSpan K A φ (k + 1) := by
  let W := wordReachSpan K A φ
  have hMon : Monotone W := word_reach_span_mono K A φ
  by_contra hnone
  have hStrict (k : ℕ) (hk : k < d) : W k < W (k + 1) :=
    lt_of_le_of_ne (hMon (Nat.le_succ k)) (fun he => hnone ⟨k, hk, he⟩)
  have hgrow (k : ℕ) : k ≤ d → k + 1 ≤ finrank K (W k) := by
    induction k with
    | zero =>
      intro _
      let _ : FiniteDimensional K (W 0) :=
        Submodule.finiteDimensional_of_le (hMon (Nat.zero_le d))
      have hmem : φ 1 ∈ W 0 := Submodule.subset_span ⟨1, word_one A 0, rfl⟩
      have hpos : 0 < finrank K (W 0) := Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨φ 1, hmem⟩, fun hz => hφ (congrArg Subtype.val hz)⟩
      exact hpos
    | succ k ih =>
      intro hk
      let _ : FiniteDimensional K (W (k + 1)) := Submodule.finiteDimensional_of_le (hMon hk)
      have hi := ih (Nat.le_of_succ_le hk)
      have ht := Submodule.finrank_lt_finrank_of_lt (hStrict k (Nat.lt_of_succ_le hk))
      omega
  have hh := hgrow d le_rfl
  change finrank K (W d) ≤ d at hd
  omega

theorem word_span_of_plateau_eq_all (A : Set G) (φ : G → V) (R : G → V →ₗ[K] V)
    (hR : ∀ a g, R a (φ g) = φ (g * a))
    (hSym : ∀ a ∈ A, a⁻¹ ∈ A) (hGen : Subgroup.closure A = ⊤)
    (k : ℕ) (hPl : wordReachSpan K A φ k = wordReachSpan K A φ (k + 1)) :
    wordReachSpan K A φ k = Submodule.span K (Set.range φ) := by
  let W := wordReachSpan K A φ k
  have hStable (a : G) (ha : a ∈ A) : W ≤ Submodule.comap (R a) W := by
    apply Submodule.span_le.2
    rintro _ ⟨g, hg, rfl⟩
    change R a (φ g) ∈ wordReachSpan K A φ k
    rw [hR a g, hPl]
    exact Submodule.subset_span ⟨g * a, word_append hg ha, rfl⟩
  have hList (w : List G) (hw : ∀ a ∈ w, a ∈ A) : φ w.prod ∈ W := by
    induction w using List.reverseRecOn with
    | nil =>
      change φ 1 ∈ W
      exact Submodule.subset_span ⟨1, word_one A k, rfl⟩
    | append_singleton w a ih =>
      have ha : a ∈ A := hw a (by simp)
      have hW : φ w.prod ∈ W :=
        ih (fun s hs => hw s (List.mem_append.2 (Or.inl hs)))
      have hStep : R a (φ w.prod) ∈ W := hStable a ha hW
      simpa only [hR a w.prod, List.prod_append, List.prod_singleton] using hStep
  have hInv : A⁻¹ ⊆ A := by
    intro a ha
    simpa only [inv_inv] using hSym a⁻¹ (Set.mem_inv.mp ha)
  have hMonoid : Submonoid.closure A = ⊤ := by
    have hh := Subgroup.closure_toSubmonoid A
    rw [hGen, Subgroup.top_toSubmonoid, Set.union_eq_left.mpr hInv] at hh
    exact hh.symm
  have hAll (g : G) : φ g ∈ W := by
    have hg : g ∈ Submonoid.closure A := hMonoid.symm ▸ Submonoid.mem_top g
    obtain ⟨w, hw, he⟩ := Submonoid.exists_list_of_mem_closure hg
    rw [← he]
    exact hList w hw
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨g, _, rfl⟩
    exact ⟨g, rfl⟩
  · apply Submodule.span_le.2
    rintro _ ⟨g, rfl⟩
    exact hAll g

theorem word_span_eq_all_from_rank_cap (A : Set G) (φ : G → V) (R : G → V →ₗ[K] V)
    (hR : ∀ a g, R a (φ g) = φ (g * a))
    (hSym : ∀ a ∈ A, a⁻¹ ∈ A) (hGen : Subgroup.closure A = ⊤)
    {d r : ℕ} [FiniteDimensional K (wordReachSpan K A φ d)]
    (hφ : φ 1 ≠ 0) (hd : finrank K (wordReachSpan K A φ d) ≤ d) (hr : d ≤ r + 1) :
    wordReachSpan K A φ r = Submodule.span K (Set.range φ) := by
  obtain ⟨k, hk, hPl⟩ := word_reach_first_plateau K A φ hφ hd
  have hAll := word_span_of_plateau_eq_all K A φ R hR hSym hGen k hPl
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨g, _, rfl⟩
    exact ⟨g, rfl⟩
  · rw [← hAll]
    exact word_reach_span_mono K A φ (show k ≤ r by omega)

theorem depth54_span_from_55_coordinates (A : Set G) (φ : G → Fin 55 → ℝ)
    (R : G → (Fin 55 → ℝ) →ₗ[ℝ] (Fin 55 → ℝ))
    (hR : ∀ a g, R a (φ g) = φ (g * a)) (hφ : φ 1 ≠ 0)
    (hSym : ∀ a ∈ A, a⁻¹ ∈ A) (hGen : Subgroup.closure A = ⊤) :
    wordReachSpan ℝ A φ 54 = Submodule.span ℝ (Set.range φ) := by
  let W := wordReachSpan ℝ A φ 55
  let _ : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le
    (show W ≤ (⊤ : Submodule ℝ (Fin 55 → ℝ)) from le_top)
  have hBound : finrank ℝ W ≤ 55 := by
    have hh := LinearMap.finrank_le_finrank_of_injective (f := W.subtype) Subtype.val_injective
    simpa only [Module.finrank_pi, Fintype.card_fin] using hh
  exact word_span_eq_all_from_rank_cap ℝ A φ R hR hSym hGen hφ hBound (by decide)

end C179Cover
