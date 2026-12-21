/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeCommonCellCoefficients

/-! Use one two-dimensional torus for any finite list of frontier generators.
All cells have exactly the same visible mobility. -/
@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector.Common
open StationaryExp SpeedChange.OneSided

open scoped ContDiff
open Cells

theorem common_frontier_family {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → FrontierGenerator) {m : ℕ → ℝ} (hm : ∀ k, 0 < m k) (hm0 : Tendsto m atTop (𝓝 0))
    (w : Plane → ι → ℝ≥0) (hw : Continuous w) (mw : ∀ p, ∑ i, (w p i : ℝ) = 1) {floor : ℝ}
    (hp : 0 < floor) (hwlo : ∀ p i, floor ≤ w p i) :
    ∃ (D : ℕ → Cells ι Horizontal) (J : ℕ → ι → CellVector) (σ : ℕ → ι → Fin 2 → CellVector),
      (∀ k, (D k).w = w) ∧
        (∀ k i,
            ContDiff ℝ ∞ (fun x => (D k).d i (quotient x)) ∧
              (∫ y, (D k).d i y ∂haar) = 1 ∧
                (blockA (σ k) i).PosDef ∧ blockA (σ k) i 0 0 = m k) ∧
          (∀ i,
              Tendsto (fun k => fluxCost (blockA (σ k) i) (J k i) / m k) atTop
                (𝓝 (frontierVector (g i)).2.2)) ∧
            ∀ i n,
              n = 1 ∨ n = 2 →
                Tendsto
                  (fun k =>
                    (1 - (D k).separate (J k) (σ k) quotient continuous_quotient haar 0 n i) /
                      m k)
                  atTop
                  (𝓝
                    (if n = 1 then (frontierVector (g i)).1
                    else (frontierVector (g i)).2.1)) := by
  classical
  have H := fun i => stationary_all_frontier_atoms hm hm0 (g i)
  unfold CellSequence at H
  choose L hL ρ e b d lo lp dl facts using H
  let F := fun (k : ℕ) (i : ι) => @density (L i) (hL i) (d i k)
  let J := fun (k : ℕ) (i : ι) => drift (L i) (b i k)
  let σ := fun (k : ℕ) (i : ι) => diffusion (L i) (m k - e i k) (e i k)
  have lower (k : ℕ) : ∃ l : ℝ, 0 < l ∧ ∀ i y, l ≤ F k i y := by
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_min_image Finset.univ (fun i => lo i k) Finset.univ_nonempty
    refine ⟨lo j k, lp j k, fun i y => (hj i (Finset.mem_univ i)).trans ?_⟩
    exact dl i k (@scale (L i) (hL i) y.2)
  choose l hl hD using lower
  let D : ℕ → Cells ι Horizontal := fun k =>
    ⟨F k, w, hw, mw, l k, hl k, hD k, floor, hp, hwlo⟩
  have mass (i : ι) (k : ℕ) : (∫ t in 0..L i, d i k (t : AddCircle (L i))) = L i := by
    have h₁ := (facts i).1 k
    simp only [h₁.2.2.2.2.2.1]
    exact h₁.2.2.1
  refine ⟨D, J, σ, fun _ => rfl, ?_, ?_, ?_⟩
  · intro k i
    let : Fact (0 < L i) := hL i
    obtain ⟨hc, _, _, he, he', hd, _⟩ := (facts i).1 k
    have ht := sub_pos.mpr he'
    refine
      ⟨density_smooth (L i) (d i k) hc hd, density_mass (L i) (d i k) (mass i k),
        rescaled_posDef i (σ k) (hL i).out ht he rfl, ?_⟩
    rw [rescaled_block i (σ k) ht he (L := L i) rfl]
    simp
  · intro i
    refine (facts i).2.2.1.congr' (Eventually.of_forall fun k => ?_)
    obtain ⟨_, _, _, he, he', _, ht, _⟩ := (facts i).1 k
    have hn := sub_pos.mpr he'
    rw [SmoothCell.coefficientEntropy_eq (hL i).out hn he (fun t _ => (ht t).1)]
    exact
      congrArg (fun x => x / m k) (rescaled_cost i (σ k) (hL i).out hn he rfl (b i k)).symm
  · intro i n hn
    let : Fact (0 < L i) := hL i
    refine ((facts i).2.2.2 n hn).congr' (Eventually.of_forall fun k => ?_)
    exact
      congrArg (fun x => (1 - x) / m k)
        (separate_eq_stationary (L i) (d i k) i (b i k) (m k - e i k) (e i k) (lp i k)
            (dl i k) (J k) (σ k) rfl rfl (D k) rfl (mass i k) n).symm

end C201.AppendixB.Selector.Common
