/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Kernel
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-! # Pruning by maximizing retained mass minus a vertex penalty -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w d : ℝ} {T : α → α → ℝ} {A B : Finset α}

section Erase
variable [DecidableEq α] {x : α}

theorem edges_erase (hx : x ∈ A) (w : ℝ) (T : α → α → ℝ) (B : Finset α) :
    edges w T A B = w * deg w T x B + edges w T (A.erase x) B := by
  have h := avg_insert (notMem_erase x A) w (fun y => deg w T y B)
  rw [insert_erase hx] at h
  exact h

theorem mass_erase (hx : x ∈ A) (w : ℝ) : mass w A = w + mass w (A.erase x) := by
  have h := mass_insert (notMem_erase x A) w
  rw [insert_erase hx] at h
  exact h

theorem score_degree (hw : 0 < w) (hx : x ∈ A)
    (h : edges w T (A.erase x) B - d * mass w (A.erase x) ≤
      edges w T A B - d * mass w A) : d ≤ deg w T x B := by
  rw [edges_erase hx, mass_erase hx] at h
  exact le_of_mul_le_mul_left (by linarith) hw

end Erase

variable [Fintype α]

/-- Removing vertices of too small degree costs at most twice the
threshold times the ambient mass, counting both directions. -/
theorem prune (ht : Bounds w T) (hw : 0 < w) (hd : 0 ≤ d) (A : Finset α) :
    ∃ B ⊆ A, edges w T A A - 2 * d * mass w A ≤ edges w T B B ∧
      ∀ x ∈ B, d ≤ deg w T x B := by
  classical
  obtain ⟨B, hB, hmax⟩ := A.powerset.exists_max_image
    (fun B => edges w T B B - 2 * d * mass w B) ⟨A, mem_powerset.mpr (Subset.refl _)⟩
  have hBA := mem_powerset.mp hB
  refine ⟨B, hBA, ?_, ?_⟩
  · refine (hmax A (mem_powerset.mpr (Subset.refl _))).trans ?_
    exact sub_le_self _ (mul_nonneg (by positivity) (mass_nonneg ht.hw _))
  intro x hx
  have hmax' := hmax (B.erase x) (mem_powerset.mpr ((erase_subset x B).trans hBA))
  change edges w T (B.erase x) (B.erase x) - 2 * d * mass w (B.erase x) ≤
    edges w T B B - 2 * d * mass w B at hmax'
  have h1 := edges_erase hx w T B
  have h2 := edges_erase hx w T (B.erase x)
  have h3 := edges_swap ht.symm w (B.erase x) B
  have h4 := mul_le_mul_of_nonneg_left (ht.deg_mono x (erase_subset x B)) ht.hw
  have h5 := mass_erase hx w
  rw [h5] at hmax'
  exact le_of_mul_le_mul_left (by linarith) hw

/-- Minimum degree on two possibly overlapping sides. The chosen copies are
independent, so a vertex in both sides has both degree guarantees. -/
theorem prune_pair (ht : Bounds w T) (hw : 0 < w) (hd : 0 ≤ d) (A B : Finset α) :
    ∃ U ⊆ A, ∃ W ⊆ B, edges w T A B - d * (mass w A + mass w B) ≤ edges w T U W ∧
      (∀ x ∈ U, d ≤ deg w T x W) ∧ (∀ x ∈ W, d ≤ deg w T x U) := by
  classical
  let score (P : Finset α × Finset α) :=
    edges w T P.1 P.2 - d * (mass w P.1 + mass w P.2)
  have hAB : (A, B) ∈ A.powerset ×ˢ B.powerset := by simp
  obtain ⟨⟨U, W⟩, h, hmax⟩ := (A.powerset ×ˢ B.powerset).exists_max_image score ⟨_, hAB⟩
  have hU := mem_powerset.mp (mem_product.mp h).1
  have hW := mem_powerset.mp (mem_product.mp h).2
  refine ⟨U, hU, W, hW, ?_, ?_, ?_⟩
  · refine (hmax (A, B) hAB).trans ?_
    exact sub_le_self _ (mul_nonneg hd (add_nonneg (mass_nonneg ht.hw _) (mass_nonneg ht.hw _)))
  · intro x hx
    have hh := hmax (U.erase x, W)
      (mem_product.mpr ⟨mem_powerset.mpr ((erase_subset x U).trans hU), (mem_product.mp h).2⟩)
    dsimp [score] at hh
    exact score_degree hw hx (by linarith)
  · intro x hx
    have hh := hmax (U, W.erase x)
      (mem_product.mpr ⟨(mem_product.mp h).1, mem_powerset.mpr ((erase_subset x W).trans hW)⟩)
    dsimp [score] at hh
    rw [edges_swap ht.symm w U (W.erase x), edges_swap ht.symm w U W] at hh
    exact score_degree hw hx (by linarith)

theorem min_degree_mass (ht : Bounds w T) (h : ∀ x ∈ A, d ≤ deg w T x B) :
    d * mass w A ≤ edges w T A B := by
  rw [mul_comm, ← avg_const]
  exact avg_le ht.hw h

theorem bipartite (ht : Bounds w T) (hw : 0 < w) (hm : mass w (univ : Finset α) ≤ 2)
    {d₀ κ : ℝ} (hd₀ : 0 ≤ d₀) (hd : 0 ≤ d) (hk : κ ≤ mass w A)
    (hdeg : ∀ x ∈ A, d₀ ≤ deg w T x B) (hsmall : 5 * d ≤ d₀ * κ) :
    ∃ U ⊆ A, ∃ W ⊆ B, d ≤ mass w U ∧ d ≤ mass w W ∧
      (∀ x ∈ U, d ≤ deg w T x W) ∧ (∀ x ∈ W, d ≤ deg w T x U) := by
  obtain ⟨U, hU, W, hW, he, h₁, h₂⟩ := prune_pair ht hw hd A B
  have h1 := (mul_le_mul_of_nonneg_left hk hd₀).trans (min_degree_mass ht hdeg)
  have h2 : mass w A + mass w B ≤ 4 := by
    linarith [(mass_mono ht.hw (subset_univ A)).trans hm,
      (mass_mono ht.hw (subset_univ B)).trans hm]
  have h3 : d ≤ edges w T U W := by
    linarith [mul_le_mul_of_nonneg_left h2 hd]
  exact ⟨U, hU, W, hW, h3.trans (ht.edges_mass U W),
    (h3.trans_eq (edges_swap ht.symm w U W)).trans (ht.edges_mass W U), h₁, h₂⟩

end Chowla.Paths
