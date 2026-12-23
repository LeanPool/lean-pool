/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Paper.Prelim.DMOPStructure
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail

/-! # Thm DMOP: Exists -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `thm:DMOP#exists`. The homogeneous Dirichlet problem
with a field satisfying (DMOP-structure) and finite signed data has a renormalized solution
in the tail-test formulation. -/
theorem thm_DMOP.exists {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ν₀ Λ₀ : ℝ) (κ₀ : (Fin n → ℝ) → ℝ)
    (ha₀ : SatisfiesDMOPStructure Ω p hp hpn a₀ ν₀ Λ₀ κ₀)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) :
    ∃ v : (Fin n → ℝ) → ℝ, IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v := by
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp₁ : 1 < p := by linarith
  obtain ⟨⟨μd, μp, μm⟩, hd, -⟩ := DMOP.existsUnique_capSplit hn Ω hΩb p hp₁ μ
  obtain ⟨ha, hν, hνΛ, hκ, hfield⟩ := ha₀
  obtain ⟨v, G, U, htail⟩ := DMOP.exists_isTail hn Ω hΩb p hp₁ hpn.le a₀ ν₀ Λ₀ κ₀
    ha hν (hν.trans_le hνΛ) hκ hfield μ μd μp μm hd
  refine ⟨v, ha, ⟨ν₀, Λ₀, κ₀, hν, hνΛ, hκ, hfield⟩, htail.1.1, G, μd, μp, μm, hd,
    ?_, htail.2.1, ?_⟩
  · intro k hk
    obtain ⟨w, hw, hwv, hwg, -⟩ := htail.1.2.2.2.2 k hk
    exact ⟨w, hw, hwv, hwg⟩
  · intro w hw hwb k r wp wm hk hr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt hwt
    exact htail.2.2 w hw hwb k r wp wm hk hr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt hwt.1 hwt.2.1

end PLaplace.Paper

end
