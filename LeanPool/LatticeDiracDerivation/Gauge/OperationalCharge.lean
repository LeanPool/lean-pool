/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.LatticeDiracDerivation.Gauge.Noether

/-! # Operational regional phase charge

The native phase charge becomes an operational detector readout only after a
region and its boundary bookkeeping are named explicitly.  These theorems do
not identify the readout with SI electric charge; they establish the exact
finite-region balance supplied by the native update.
-/

@[expose] public section
namespace LeanGauge.Matter

open LeanDirac
open BigOperators

noncomputable section
variable {S E : Type}
variable [Fintype S] [Fintype E]

/-- The native phase charge read out over a finite detector region. -/
def regionalCharge (region : Finset S) (h : ℝ) (s t : State S) : ℝ :=
  region.sum (fun x => charge h s t x)

/-- The outward native phase flux through a finite detector region. -/
def regionalFlux (region : Finset S) (s : State S) (b : E → Bond S) : ℝ :=
  region.sum (fun x => outward s b x)

theorem regional_balance (region : Finset S) (h : ℝ) (hh : h ≠ 0)
    (p s t : State S) (b : E → Bond S)
    (step : t = advance h b p s) :
    regionalCharge region h s t - regionalCharge region h p s =
      -h * regionalFlux region s b := by
  unfold regionalCharge regionalFlux
  have hs : region.sum (fun x =>
      (charge h s t x - charge h p s x) / h + outward s b x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact continuity h hh p s t b step x
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib] at hs
  field_simp [hh] at hs
  linarith

theorem closed_detector_balance (h : ℝ) (hh : h ≠ 0)
    (p s t : State S) (b : E → Bond S)
    (step : t = advance h b p s) :
    (∑ x, charge h s t x) = ∑ x, charge h p s x := by
  exact total_charge h hh p s t b step

omit [Fintype S] in
theorem zero_readout_has_zero_boundary (region : Finset S) (s : State S)
    (b : E → Bond S) (hz : ∀ x ∈ region, outward s b x = 0) :
    regionalFlux region s b = 0 := by
  unfold regionalFlux
  apply Finset.sum_eq_zero
  intro x hx
  exact hz x hx

end
end LeanGauge.Matter



