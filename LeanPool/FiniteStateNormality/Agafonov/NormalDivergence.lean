/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence

/-!
# Normal Divergence
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

open Classical in
/-- At a full-support reference law, convergence of coordinates gives KL convergence.
The approximating laws may have zero coordinates. -/
theorem LetterDistribution.klBits_tendsto_self {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (μ : ℕ → LetterDistribution b)
    (hμ : ∀ a, Tendsto (fun n => (μ n).prob a) atTop (𝓝 (α.prob a))) :
    Tendsto (fun n => (μ n).klBits α) atTop (𝓝 0) := by
  have hterm (a : Fin b) : Tendsto
      (fun n => (μ n).prob a * Real.log ((μ n).prob a / α.prob a)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => (μ n).prob a / α.prob a) atTop (𝓝 1) := by
      simpa [ne_of_gt (hα a)] using (hμ a).div_const (α.prob a)
    simpa using (hμ a).mul (hr.log (by norm_num))
  have hs := (tendsto_finsetSum Finset.univ (fun a _ => hterm a)).div_const (Real.log 2)
  have he := ENNReal.tendsto_ofReal hs
  simpa only [Finset.sum_const_zero, zero_div, ENNReal.ofReal_zero,
    LetterDistribution.klBits_of_fullSupport_right _ α hα] using he

open Classical in
theorem IsWeightedNormal.empiricalBlockLaw_tendsto {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (k : ℕ) (hk : 0 < k)
    (i : Fin (Fintype.card (Fin k → Fin b))) :
    Tendsto (fun n => (empiricalBlockLaw x k n).prob i) atTop
      (𝓝 ((α.blockLaw k).prob i)) := by
  have h := hx.isWeightedBlockingNormal (List.ofFn (blockWordEquiv b k i))
    (by simpa using hk)
  simpa [empiricalBlockLaw, LetterDistribution.blockLaw, Function.comp_def] using
    h.comp (tendsto_add_atTop_nat 1)

open Classical in
theorem IsWeightedNormal.blockKL_tendsto_zero {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (hα : α.FullSupport)
    (k : ℕ) (hk : 0 < k) : Tendsto (blockKL x α k) atTop (𝓝 0) :=
  (α.blockLaw k).klBits_tendsto_self (α.blockLaw_fullSupport hα k)
    (empiricalBlockLaw x k) (hx.empiricalBlockLaw_tendsto k hk)

open Classical in
theorem IsWeightedNormal.lowerBlockDivergence_eq_zero {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (hα : α.FullSupport)
    (k : ℕ) (hk : 0 < k) : lowerBlockDivergence x α k = 0 :=
  (hx.blockKL_tendsto_zero hα k hk).liminf_eq

open Classical in
theorem IsWeightedNormal.upperBlockDivergence_eq_zero {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (hα : α.FullSupport)
    (k : ℕ) (hk : 0 < k) : upperBlockDivergence x α k = 0 :=
  (hx.blockKL_tendsto_zero hα k hk).limsup_eq

open Classical in
theorem IsWeightedNormal.lowerDivergence_eq_zero {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (hα : α.FullSupport) :
    lowerDivergence x α = 0 := by
  simp [lowerDivergence, hx.lowerBlockDivergence_eq_zero hα _ (Nat.succ_pos _)]

open Classical in
theorem IsWeightedNormal.upperDivergence_eq_zero {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (hα : α.FullSupport) :
    upperDivergence x α = 0 := by
  simp [upperDivergence, hx.upperBlockDivergence_eq_zero hα _ (Nat.succ_pos _)]

end
end Agafonov
