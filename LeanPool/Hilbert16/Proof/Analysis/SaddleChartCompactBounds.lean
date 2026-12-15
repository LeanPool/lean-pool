/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Compact derivative bounds for a smooth chart and its inverse
Source: §2.4, lines 265–267, parameter-uniform regularity in PROOF_ROUTE §2 item 4.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Each finite derivative order has one bound for a chart, two scalar coefficients,
and its inverse over a compact parameter rectangle and the corresponding image.
Source: G09A7_SaddleChartCompactBounds, §2.4 lines 265–267.
Proof: the closed half-size square lies in the open square. Its product with P is
compact. Smoothness on the open source gives continuity of each iterated derivative.
The product chart sends this compact set to a compact subset of the open inverse
domain. Bound the inverse derivative there. Take the maximum of zero and these four
bounds. No bound uniform over all derivative orders or compact sets is asserted.
-/
theorem saddleChartCompactBounds {m : ℕ}
    (V P : Set (Fin m → ℝ)) (hV : IsOpen V) (hP : IsCompact P) (hPV : P ⊆ V)
    (radius : ℝ) (hradius : 0 < radius)
    (H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hT : IsOpen {q : (Fin m → ℝ) × (ℝ × ℝ) |
      q.1 ∈ V ∧ q.2 ∈ H q.1 '' (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)})
    (hInv : ContDiffOn ℝ ∞
      (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2)
      {q | q.1 ∈ V ∧ q.2 ∈ H q.1 '' (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)})
    (hf : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ f q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hg : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ g q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius))) :
    let C := Icc (-radius / 2) (radius / 2) ×ˢ Icc (-radius / 2) (radius / 2)
    (∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        (∀ q ∈ P ×ˢ C,
          ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2) q‖ ≤ M ∧
          ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ f q.1 q.2) q‖ ≤ M ∧
          ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ g q.1 q.2) q‖ ≤ M) ∧
        (∀ p ∈ P, ∀ z ∈ C,
          ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2)
            (p, H p z)‖ ≤ M)) := by
  intro C n
  let B := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
  let S := V ×ˢ B
  let T := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ H q.1 '' B}
  let F : (Fin m → ℝ) × (ℝ × ℝ) → (Fin m → ℝ) × (ℝ × ℝ) :=
    fun q ↦ (q.1, H q.1 q.2)
  have hCB : C ⊆ B := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hcompact : IsCompact (P ×ˢ C) := hP.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : P ×ˢ C ⊆ S := fun q hq ↦ ⟨hPV hq.1, hCB hq.2⟩
  have hS : IsOpen S := hV.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hFc : ContinuousOn F S := continuousOn_fst.prodMk hH.continuousOn
  have himage : IsCompact (F '' (P ×ˢ C)) := hcompact.image_of_continuousOn (hFc.mono hsub)
  have himageT : F '' (P ×ˢ C) ⊆ T := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hPV hq.1, ⟨q.2, hCB hq.2, rfl⟩⟩
  obtain ⟨MH, hMH⟩ := hcompact.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv hH hS (by simp)).mono hsub)
  obtain ⟨Mf, hMf⟩ := hcompact.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv hf hS (by simp)).mono hsub)
  obtain ⟨Mg, hMg⟩ := hcompact.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv hg hS (by simp)).mono hsub)
  obtain ⟨MI, hMI⟩ := himage.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv hInv hT (by simp)).mono himageT)
  let M := max 0 (max MH (max Mf (max Mg MI)))
  have h1 : MH ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : Mf ≤ M := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : Mg ≤ M := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h4 : MI ≤ M := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨M, le_max_left _ _, fun q hq ↦
    ⟨(hMH q hq).trans h1, (hMf q hq).trans h2, (hMg q hq).trans h3⟩,
    fun p hp z hz ↦ (hMI (F (p, z)) ⟨(p,z), ⟨hp,hz⟩, rfl⟩).trans h4⟩

end Hilbert16
