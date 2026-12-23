/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.LimitOfTruncations
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels
import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives

/-! # Thm DMOP: Fixed Height -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- The gradients of the integer truncations eventually agree with the common gradient
at almost every point. -/
private theorem aeStronglyMeasurable_of_truncationGradients {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |v x| < k}.indicator G) :
    AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  choose z _ _ hz using fun j : ℕ => htr ((j : ℝ) + 1) (Nat.cast_add_one_pos j)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (z j).grad)) ?_
  filter_upwards [ae_all_iff.2 hz] with x hx
  obtain ⟨j, hj⟩ := exists_nat_gt |v x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  have hxi : x ∈ {y | |v y| < (i : ℝ) + 1} := by
    have hji : (j : ℝ) ≤ i := Nat.cast_le.mpr hi
    change |v x| < (i : ℝ) + 1
    linarith
  exact ((hx i).trans (Set.indicator_of_mem hxi G)).symm

/-- `thm:DMOP#fixed-height` (clause D-c).
For a renormalized solution, there are two finite positive diffuse level measures at every
positive real height. They are carried by the corresponding quasi continuous levels, converge
narrowly to the respective concentrated parts, and satisfy (DMOP-levels) for every bounded
zero-trace test and every quasi continuous representative of that test. -/
theorem thm_DMOP.fixed_height {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (v : (Fin n → ℝ) → ℝ)
    (hv : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v) :
    ∃ (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal)
      (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)),
      IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm ∧
      DMOP.TruncationRep (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
        Ω hΩb p (by linarith) v G U ∧
      ∃ βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
        DMOP.LevelLaws (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
          Ω hΩb p (by linarith) a₀ μd μp μm v G U βp βm := by
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp₁ : 1 < p := by linarith
  obtain ⟨ha, ⟨ν, Λ, κ, hν, hνΛ, hκ, hfield⟩, hvm, G, μd, μp, μm, hd, htr, hmom, hid⟩ := hv
  obtain ⟨U, hrep⟩ := DMOP.DE1_truncationRep_of_limit hn Ω hΩb p hp₁ hvm
    (aeStronglyMeasurable_of_truncationGradients Ω p v G htr) htr
  have htail : DMOP.IsTail hn Ω hΩb p hp₁ a₀ μd μp μm v G U := by
    refine ⟨hrep, hmom, ?_⟩
    intro w hw hwb k r wp wm hk hr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt hwt hwte
    refine hid w hw hwb k r wp wm hk hr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt
      ⟨hwt, hwte, ?_⟩
    intro W F hW hF
    exact Capacity.qe_eq_of_ae_eq hp₁ Ω hwt (DMOP.DP1_qc_mono hF.1 (Set.subset_univ _))
      (hwte.trans (hW.symm.trans (hF.2.symm.filter_mono ae_restrict_le)))
  have hlevel := DMOP.isLevel_of_isTail_or_isProduct hn Ω hΩb p hp₁ hpn.le a₀ ν Λ κ
    ha hν (hν.trans_le hνΛ) hκ hfield μ μd μp μm hd (Or.inl htail)
  exact ⟨G, U, μd, μp, μm, hd, hrep, hlevel.2.2⟩

end PLaplace.Paper

end
