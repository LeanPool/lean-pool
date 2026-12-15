/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalTrapConvergence
public import LeanPool.C187.C187CutoffInversesAbove
public import LeanPool.C187.C187NativeTrappedAbove
public import LeanPool.C187.C187ExactPhysicalCutoffDifference
public import LeanPool.C187.C187PhysicalPairCutoffNorm
public import LeanPool.C187.C187MovingFormResidual

/-! Strong resolvent convergence for the simultaneous physical cutoffs at one shift. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "G₀" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "J₀" => oscillatorHilbertState N M 0 0
local notation "E" => oscillatorHilbertEraseTrap N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "Bilin₀" => G₀ →L[ℝ] G₀ →L[ℝ] ℝ

attribute [local irreducible] physicalForm physicalPairCutoffResidual oscillatorHilbertState in
private theorem tendsto_jointCutoffGraph_solutions {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) {g s : ℝ}
    {B C : ℕ → Bilin₀} (hB : ∀ n, clippedTrapGraphPair ωx ωy g w s n (B n))
    (hC : ∀ n, jointCutoffGraphPair ωx ωy g w s n (C n))
    (hLower : ∀ n x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ C n x x)
    (f : State) (u v : ℕ → G₀) {x : G₀} (hu : Tendsto u atTop (𝓝 x))
    (hU : ∀ n y, B n (u n) y = ⟪f, J₀ y⟫_ℝ)
    (hV : ∀ n y, C n (v n) y = ⟪f, J₀ y⟫_ℝ) :
    Tendsto v atTop (𝓝 x) := by
  have hDiff (n : ℕ) (y z : G₀) : (B n - C n) y z =
      g * physicalPairCutoffResidual w n (J₀ y) (J₀ z) :=
    (congrArg₂ (· - ·) (hB n y z) (hC n y z)).trans
      (physical_clipped_fullPair_minus_jointCutoff hw hrel ωx ωy g s n y z)
  obtain ⟨⟨K, hK, hUnit⟩, hTail⟩ := physical_pair_tail_unit_control hw hrel g
  let F : G₀ →L[ℝ] ℝ := (innerSL ℝ f).comp J₀
  refine tendsto_weak_solutions_of_moving_form_unit_residual B C F u v x hu hU hV
    (show 0 < (1 / 4 : ℝ) by norm_num) (fun n y => ?_) hK (fun n y z hy hz => ?_) ?_
  · simpa only [pow_two, ← mul_assoc] using hLower n y
  · exact (congrArg abs (hDiff n y z)).le.trans (hUnit n y z hy hz)
  · intro ε hε
    filter_upwards [hTail x ε hε] with n hn
    exact fun y hy => (congrArg abs (hDiff n x y)).le.trans (hn y hy)

attribute [local irreducible] physicalForm oscillatorHilbertState oscillatorHilbertEraseTrap in
/-- A common positive mass shift works for all exact simultaneous cutoffs and
the true trapped inverse. Their ambient operators converge strongly on every input. -/
theorem exists_strong_physicalCutoff_inverses {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (g : ℝ) :
    ∃ s > (0 : ℝ), ∃ (C : ℕ → Bilin₀) (S : ℕ → State →L[ℝ] G₀)
      (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G),
      (∀ n, jointCutoffGraphPair ωx ωy g w s n (C n)) ∧
      (∀ n x y, C n x y = C n y x) ∧
      (∀ n x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ C n x x) ∧
      (∀ n f y, C n (S n f) y = ⟪f, J₀ y⟫_ℝ) ∧
      trappedGraphPair g w s A ∧
      (∀ x y, A x y = A y x) ∧
      (∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ A x x) ∧
      (∀ f y, A (T f) y = ⟪f, J y⟫_ℝ) ∧
      ∀ f, Tendsto (fun n => J₀ (S n f)) atTop (𝓝 (J (T f))) := by
  have hCutExists := @exists_jointCutoffInverse_above N M w hw hrel ωx ωy g
  have hOrderedExists := @exists_monotone_clippedTrap_exactPair_forms N M w hw hrel ωx ωy g
  have hFullExists := @exists_nativeTrappedInverse_above N M ωx ωy w hw hrel g
  rcases hCutExists with ⟨sC, hsC, cut⟩
  rcases hOrderedExists with ⟨sB, _, c, hc, ord⟩
  rcases hFullExists with ⟨sA, _, full⟩
  let s := max sC (max sB sA)
  have hSC : sC ≤ s := le_max_left _ _
  have hBC : sB ≤ s := (le_max_left sB sA).trans (le_max_right sC _)
  have hAC : sA ≤ s := (le_max_right sB sA).trans (le_max_right sC _)
  have hCut := cut s hSC
  have hOrd := ord s hBC
  have hFull := full s hAC
  rcases hCut with ⟨C, S, hC, hCs, hCl, hS⟩
  rcases hOrd with ⟨B, hB, hBs, hBl, hBm⟩
  rcases hFull with ⟨A, T, hA, hAs, hAl, hT⟩
  have hCoerce : IsCoercive A := ⟨1 / 4, by norm_num, hAl⟩
  have hOrdered (n : ℕ) : ∃ P : State →L[ℝ] G₀, ∀ f y, B n (P f) y = ⟪f, J₀ y⟫_ℝ := by
    refine exists_weakGraphBilin_solver (X := G₀) (H := State) (B := B n) ?_ J₀
    refine ⟨c, hc, fun x => ?_⟩
    simpa only [pow_two, ← mul_assoc] using hBl n x
  choose P hP using hOrdered
  refine ⟨s, hsC.trans_le (le_max_left _ _), C, S, A, T, hC, hCs, hCl, hS,
    hA, hAs, hAl, hT, fun f => ?_⟩
  have hOrderedLimit := tendsto_exact_clippedTrap_solutions hB hA hCoerce hBs hAs hc hBl hBm
    f (fun n => P n f) (fun n => hP n f) (T f) (hT f)
  have hJoint := tendsto_jointCutoffGraph_solutions hw hrel hB hC hCl f
    (fun n => P n f) (fun n => S n f) hOrderedLimit (fun n => hP n f) (fun n => hS n f)
  have hAmbient : Tendsto (fun n => J₀ (S n f)) atTop (𝓝 (J₀ (E (T f)))) :=
    ((J₀).continuous.tendsto (E (T f))).comp hJoint
  exact oscillatorHilbertEraseTrap_state (T f) ▸ hAmbient

end C187.PassB
