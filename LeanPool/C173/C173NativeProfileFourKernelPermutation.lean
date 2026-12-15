/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourTimeKernelNative
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Symmetry of the literal original E8 six-edge four-time kernel -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace C173.Call47

open C173.SpringProfile C173.Call08

private theorem physical_edge_strict (e : Fin 6) : edgeStart e < edgeEnd e := by
  have h : ∀ e : Fin 6, edgeStart e < edgeEnd e := by decide +kernel
  exact h e

private theorem physical_edge_unique (e f : Fin 6)
    (ha : edgeStart e = edgeStart f) (hb : edgeEnd e = edgeEnd f) : e = f := by
  have h : ∀ e f : Fin 6, edgeStart e = edgeStart f → edgeEnd e = edgeEnd f → e = f := by
    decide +kernel
  exact h e f ha hb

private theorem physical_edge_exists (i j : Fin 4) (h : i < j) :
    ∃ e : Fin 6, edgeStart e = i ∧ edgeEnd e = j := by
  have hh : ∀ i j : Fin 4, i < j → ∃ e : Fin 6, edgeStart e = i ∧ edgeEnd e = j := by decide +kernel
  exact hh i j h

private theorem physical_edge_image_exists (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    ∃ f : Fin 6,
      (edgeStart f = σ (edgeStart e) ∧ edgeEnd f = σ (edgeEnd e)) ∨
      (edgeStart f = σ (edgeEnd e) ∧ edgeEnd f = σ (edgeStart e)) := by
  have hne : σ (edgeStart e) ≠ σ (edgeEnd e) :=
    fun h ↦ (physical_edge_strict e).ne (σ.injective h)
  rcases lt_or_gt_of_ne hne with ha | hb
  · obtain ⟨f,hf⟩ := physical_edge_exists _ _ ha
    exact ⟨f,Or.inl hf⟩
  · obtain ⟨f,hf⟩ := physical_edge_exists _ _ hb
    exact ⟨f,Or.inr hf⟩

private def physicalEdgeImage (σ : Equiv.Perm (Fin 4)) (e : Fin 6) : Fin 6 :=
  Classical.choose (physical_edge_image_exists σ e)

private theorem physicalEdgeImage_spec (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    (edgeStart (physicalEdgeImage σ e) = σ (edgeStart e) ∧
      edgeEnd (physicalEdgeImage σ e) = σ (edgeEnd e)) ∨
    (edgeStart (physicalEdgeImage σ e) = σ (edgeEnd e) ∧
      edgeEnd (physicalEdgeImage σ e) = σ (edgeStart e)) :=
  Classical.choose_spec (physical_edge_image_exists σ e)

private theorem physical_edge_flip_impossible (e f : Fin 6)
    (ha : edgeStart e = edgeEnd f) (hb : edgeEnd e = edgeStart f) : False := by
  have h := (physical_edge_strict e)
  rw [ha,hb] at h
  exact (not_lt_of_ge (physical_edge_strict f).le) h

private theorem physicalEdgeImage_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (physicalEdgeImage σ) := by
  intro e f h
  have he := physicalEdgeImage_spec σ e
  have hf := physicalEdgeImage_spec σ f
  rw [h] at he
  rcases he with ⟨he₀,he₁⟩ | ⟨he₀,he₁⟩ <;> rcases hf with ⟨hf₀,hf₁⟩ | ⟨hf₀,hf₁⟩
  · exact physical_edge_unique e f
      (σ.injective (he₀.symm.trans hf₀)) (σ.injective (he₁.symm.trans hf₁))
  · exact (physical_edge_flip_impossible e f
      (σ.injective (he₀.symm.trans hf₀)) (σ.injective (he₁.symm.trans hf₁))).elim
  · exact (physical_edge_flip_impossible e f
      (σ.injective (he₁.symm.trans hf₁)) (σ.injective (he₀.symm.trans hf₀))).elim
  · exact physical_edge_unique e f
      (σ.injective (he₁.symm.trans hf₁)) (σ.injective (he₀.symm.trans hf₀))

/-- A coordinate permutation induces a permutation of the six literal
unordered K4 edges. Orientation is retained only for the absolute gap. -/
private def nativeProfilePhysicalEdgePerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (physicalEdgeImage σ)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨physicalEdgeImage_injective σ,rfl⟩)

private theorem physical_edge_incident (σ : Equiv.Perm (Fin 4)) (e : Fin 6) (i : Fin 4) :
    edgeStart (nativeProfilePhysicalEdgePerm σ e) = σ i ∨
      edgeEnd (nativeProfilePhysicalEdgePerm σ e) = σ i ↔
      edgeStart e = i ∨ edgeEnd e = i := by
  rcases physicalEdgeImage_spec σ e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · change edgeStart (physicalEdgeImage σ e) = σ i ∨ edgeEnd (physicalEdgeImage σ e) = σ i ↔ _
    simp [h₁,h₂]
  · change edgeStart (physicalEdgeImage σ e) = σ i ∨ edgeEnd (physicalEdgeImage σ e) = σ i ↔ _
    simp [h₁,h₂,or_comm]

private theorem physical_edge_gap (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ) (e : Fin 6) :
    |t (edgeEnd (nativeProfilePhysicalEdgePerm σ e)) -
      t (edgeStart (nativeProfilePhysicalEdgePerm σ e))| =
      |t (σ (edgeEnd e))-t (σ (edgeStart e))| := by
  change |t (edgeEnd (physicalEdgeImage σ e))-t (edgeStart (physicalEdgeImage σ e))| = _
  rcases physicalEdgeImage_spec σ e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,abs_sub_comm]

/-- The actual signed modal E8 kernel is symmetric under the original
four physical clock coordinates. Every color and each incident
physical rate is reindexed, rather than symmetrizing a new kernel. -/
theorem nativeProfile_four_time_kernel_original_permutation (α κ : ℝ)
    (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ) :
    nativeProfileFourTimeKernel α κ (t ∘ σ) = nativeProfileFourTimeKernel α κ t := by
  let τ := nativeProfilePhysicalEdgePerm σ
  let γ : Equiv.Perm (Fin 6 → Bool) := Equiv.arrowCongr τ (Equiv.refl Bool)
  have hγ (b : Fin 6 → Bool) (e : Fin 6) : γ b (τ e) = b e := by simp [γ]
  have hInc (b : Fin 6 → Bool) (i : Fin 4) :
      (∑ e : Fin 6, if edgeStart e = i ∨ edgeEnd e = i then darkRate α κ (b e) else 0) =
        ∑ e : Fin 6, if edgeStart e = σ i ∨ edgeEnd e = σ i then darkRate α κ (γ b e) else 0 := by
    rw [← Equiv.sum_comp τ (fun e ↦
      if edgeStart e = σ i ∨ edgeEnd e = σ i then darkRate α κ (γ b e) else 0)]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [hγ]
      have he : (edgeStart (τ e) = σ i ∨ edgeEnd (τ e) = σ i) ↔ (edgeStart e = i ∨ edgeEnd e = i) :=
        physical_edge_incident σ e i
      by_cases hi : edgeStart e = i ∨ edgeEnd e = i
      · rw [ite_eq_left hi,ite_eq_left (he.mpr hi)]
      · rw [ite_eq_right hi,ite_eq_right (mt he.mp hi)]
  have hCoeff (b : Fin 6 → Bool) : physicalCoefficient α κ b = physicalCoefficient α κ (γ b) := by
    unfold physicalCoefficient
    congr 1
    · rw [← Equiv.prod_comp τ (fun e ↦ (if γ b e then (-1:ℝ) else 1)/(4*darkRate α κ (γ b e)))]
      simp only [hγ]
    · rw [← Equiv.prod_comp σ (fun i ↦ α + ∑ e,
        if edgeStart e = i ∨ edgeEnd e = i then darkRate α κ (γ b e) else 0)]
      exact Finset.prod_congr rfl fun i _ ↦ congrArg (α+·) (hInc b i)
  have hGap (b : Fin 6 → Bool) :
      (∑ e : Fin 6, darkRate α κ (b e)*|(t ∘ σ) (edgeEnd e) - (t ∘ σ) (edgeStart e)|) =
        ∑ e : Fin 6, darkRate α κ (γ b e)*|t (edgeEnd e)-t (edgeStart e)| := by
    rw [← Equiv.sum_comp τ (fun e ↦ darkRate α κ (γ b e)*|t (edgeEnd e)-t (edgeStart e)|)]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [hγ,physical_edge_gap σ t e]
      rfl
  unfold nativeProfileFourTimeKernel
  rw [← Equiv.sum_comp γ (fun b ↦ physicalCoefficient α κ b *
    Real.exp (-(∑ e : Fin 6, darkRate α κ (b e)*|t (edgeEnd e)-t (edgeStart e)|)))]
  apply Finset.sum_congr rfl
  intro b _
  rw [hCoeff b,hGap b]

end C173.Call47
