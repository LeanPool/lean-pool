/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceAveragedSelection.Basic

/-! # Admissible regimes and scaling

Physically admissible regimes are characterized
exactly: zero width is sharp, critical width is
neutral in the flip regime, scale width averages
bulk and interface fitness, double scale width
weights the interface twice, the interface-at-or-
above-rival regime never flips, the no-win regime
never wins, and effective fitness always lies
between interface and sharp fitness. Joint scale
and width scaling leaves effective fitness, ratio,
and balance invariant while critical, recovered,
and width-margin widths scale; joint fitness
scaling scales effective fitness and leaves ratio,
balance, and critical width invariant. The width
law is derived from measure averaging in Basic.
Candidate only, no added numbers, declared inputs
only.
-/

namespace LeanPool.InterfaceAveragedSelection

public section

/-! ## Main declarations -/

theorem admissible_regimes :
    ∀ {a b c H sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : 0 ≤ sigma),
    effFit a c H 0 = a ∧
    balanceShare a b c H 0 = sharpBalance a b ∧
    effFit a c H (critSigma a b c H) = b ∧
    fitRatio a b c H (critSigma a b c H) = 1 ∧
    balanceShare a b c H (critSigma a b c H) = 1 / 2 ∧
    selMargin a b c H (critSigma a b c H) = 0 ∧
    effFit a c H H = (a + c) / 2 ∧
    effFit a c H (2 * H) = (a + 2 * c) / 3 ∧
    widthMargin a b c H 0 = critSigma a b c H ∧
    widthMargin a b c H (critSigma a b c H) = 0 ∧
    c ≤ effFit a c H sigma ∧ effFit a c H sigma ≤ a ∧
    (∀ w : Rat, 0 ≤ w → b ≤ c → b ≤ a →
      b ≤ effFit a c H w) ∧
    (∀ w : Rat, 0 ≤ w → a ≤ b → c ≤ b →
      effFit a c H w ≤ b) ∧
    (0 < critSigma a b c H ↔ b < a) := by
  intro a b c H sigma ha hb hc hcb hab hH hs
  have hcritpos : (0:Rat) < critSigma a b c H :=
    (crit_pos_iff hcb hH).mpr hab
  have htot : H + critSigma a b c H ≠ 0 := by grind
  refine ⟨effFit_zero_width a c H (by grind),
    balance_zero_width (by grind),
    effFit_at_crit (by grind) (by grind) htot,
    fitRatio_at_crit (by grind) (by grind) (by grind) htot,
    balance_at_crit (by grind) (by grind) (by grind) htot,
    selMargin_at_crit (by grind) (by grind) htot,
    ?_, ?_, by unfold widthMargin; grind,
    widthMargin_at_crit a b c H,
    (eff_between (by grind) hH hs).1,
    (eff_between (by grind) hH hs).2,
    fun w hw hcb' hab' =>
      eff_ge_rival_of_interface_ge hab' hcb' hH hw,
    fun w hw hab' hcb' =>
      eff_le_rival_of_no_win hab' hcb' hH hw,
    crit_pos_iff hcb hH⟩
  · rw [effFit_eq (by grind : H + H ≠ 0)]; grind
  · rw [effFit_eq (by grind : H + 2 * H ≠ 0)]; grind

theorem scaling_regimes :
    ∀ {a b c H sigma lam r : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hlam : 0 < lam) (_hr : r ≠ c),
    effFit a c (lam * H) (lam * sigma)
      = effFit a c H sigma ∧
    fitRatio a b c (lam * H) (lam * sigma)
      = fitRatio a b c H sigma ∧
    balanceShare a b c (lam * H) (lam * sigma)
      = balanceShare a b c H sigma ∧
    critSigma a b c (lam * H) = lam * critSigma a b c H ∧
    recSigma a c (lam * H) r = lam * recSigma a c H r ∧
    widthMargin a b c (lam * H) (lam * sigma)
      = lam * widthMargin a b c H sigma ∧
    effFit (lam * a) (lam * c) H sigma
      = lam * effFit a c H sigma ∧
    fitRatio (lam * a) (lam * b) (lam * c) H sigma
      = fitRatio a b c H sigma ∧
    balanceShare (lam * a) (lam * b) (lam * c) H sigma
      = balanceShare a b c H sigma ∧
    critSigma (lam * a) (lam * b) (lam * c) H
      = critSigma a b c H := by
  intro a b c H sigma lam r ha hb hc hcb hH hs hlam hr
  have htot : H + sigma ≠ 0 := by grind
  have htot2 : lam * H + lam * sigma ≠ 0 := by
    have h1 : (0:Rat) < lam * H := Rat.mul_pos hlam hH
    have h2 : (0:Rat) ≤ lam * sigma :=
      Rat.mul_nonneg (by grind) hs
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effFit_eq htot2, effFit_eq htot]; grind
  · unfold fitRatio
    rw [effFit_eq htot2, effFit_eq htot]; grind
  · unfold balanceShare
    rw [effFit_eq htot2, effFit_eq htot]; grind
  · unfold critSigma; grind
  · unfold recSigma; grind
  · unfold widthMargin critSigma; grind
  · rw [effFit_eq htot, effFit_eq htot]; grind
  · unfold fitRatio
    rw [effFit_eq htot, effFit_eq htot]; grind
  · unfold balanceShare
    rw [effFit_eq htot, effFit_eq htot]; grind
  · unfold critSigma; grind
