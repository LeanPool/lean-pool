/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Extended-real finite-state gale values

This module keeps the rational-wager finite-state gamblers and their real
capital process, but evaluates the alpha-s gale in the extended nonnegative
reals. In particular, a zero-mass prefix has infinite gale value at every
exponent greater than one. On positive-mass prefixes the new value is exactly
the ENNReal embedding of the existing real gale value.

The success predicate quantifies over finite thresholds, represented by
NNReal. Quantifying over every ENNReal threshold without excluding infinity
would make success impossible, since no value is strictly greater than
infinity.

Reference: Huang, Lutz, Mayordomo and Stull, Asymptotic Divergences and
Strong Dichotomy, IEEE Transactions on Information Theory (2021),
Section IV; see also the P06 boundary-convention erratum.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped ENNReal

noncomputable section

namespace WeightedGambler

variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- The alpha-s gale value in the extended nonnegative reals. The word
mass is embedded with ENNReal.ofReal, so its negative-exponent value
at zero is infinity, as required by the extended-real convention.
ADSD, IEEE TIT (2021), Section IV; P06 boundary convention. -/
def extendedGaleValue (G : WeightedGambler α Q) (s : ℝ) (q : Q)
    (w : List (Fin b)) : ℝ≥0∞ :=
  ENNReal.ofReal (α.wordMass w) ^ (1 - s) *
    ENNReal.ofReal (G.capital q w)

/-- Extended-real gale values are nonnegative. -/
theorem extendedGaleValue_nonneg (G : WeightedGambler α Q) (s : ℝ)
    (q : Q) (w : List (Fin b)) :
    0 ≤ G.extendedGaleValue s q w :=
  bot_le

/-- The empty prefix has gale value one at every exponent. -/
@[simp]
theorem extendedGaleValue_nil (G : WeightedGambler α Q) (s : ℝ) (q : Q) :
    G.extendedGaleValue s q [] = 1 := by
  simp [extendedGaleValue, WeightedGambler.capital]

/-- Ordinary extended-real success: every finite threshold is exceeded
at arbitrarily late prefixes. Thresholds are NNReal, rather than all of
ENNReal, so the impossible threshold infinity is excluded. -/
def ExtendedGaleSucceeds (G : WeightedGambler α Q) (s : ℝ)
    (x : ℕ → Fin b) : Prop :=
  ∀ M : NNReal, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (M : ℝ≥0∞) < G.extendedGaleValue s G.start (prefixList x n)

/-- Strong extended-real success is convergence of the prefix gale
values to infinity in the order topology at the top element. The target
is the neighborhood filter at infinity, not the order filter atTop:
the latter would require the values to equal infinity eventually. -/
def ExtendedGaleSucceedsStrongly (G : WeightedGambler α Q) (s : ℝ)
    (x : ℕ → Fin b) : Prop :=
  Tendsto
    (fun n : ℕ => G.extendedGaleValue s G.start (prefixList x n))
    atTop (𝓝 ∞)

/-- Convergence to infinity implies exceeding every finite threshold
arbitrarily far out. -/
theorem ExtendedGaleSucceedsStrongly.succeeds
    {G : WeightedGambler α Q} {s : ℝ} {x : ℕ → Fin b}
    (h : G.ExtendedGaleSucceedsStrongly s x) :
    G.ExtendedGaleSucceeds s x := by
  intro M N
  have hM := (ENNReal.tendsto_nhds_top_iff_nnreal.mp h) M
  obtain ⟨n, hn, hval⟩ := (eventually_ge_atTop N).and hM |>.exists
  exact ⟨n, hn, hval⟩

/-- On a prefix of positive reference mass, the extended-real gale is
the ENNReal embedding of the original real-valued gale value. -/
theorem extendedGaleValue_eq_ofReal_galeValue
    (G : WeightedGambler α Q) (s : ℝ) (q : Q)
    (w : List (Fin b)) (hw : 0 < α.wordMass w) :
    G.extendedGaleValue s q w =
      ENNReal.ofReal (G.galeValue s q w) := by
  change
    ENNReal.ofReal (α.wordMass w) ^ (1 - s) *
        ENNReal.ofReal (G.capital q w) =
      ENNReal.ofReal
        (α.wordMass w ^ (1 - s) * G.capital q w)
  rw [ENNReal.ofReal_rpow_of_pos hw]
  rw [← ENNReal.ofReal_mul
    (Real.rpow_nonneg (α.wordMass_nonneg w) (1 - s))]

/-- Under full support every finite prefix has positive mass, so the
positive-mass bridge applies to every prefix of every stream. -/
theorem extendedGaleValue_eq_ofReal_of_fullSupport
    (G : WeightedGambler α Q) (hα : α.FullSupport)
    (s : ℝ) (q : Q) (x : ℕ → Fin b) (n : ℕ) :
    G.extendedGaleValue s q (prefixList x n) =
      ENNReal.ofReal (G.galeValue s q (prefixList x n)) :=
  G.extendedGaleValue_eq_ofReal_galeValue s q (prefixList x n)
    (LetterDistribution.wordMass_pos α hα (prefixList x n))

/-- On full-support laws, ordinary extended-real success agrees with
the existing real-valued success predicate. -/
theorem extendedGaleSucceeds_iff_of_fullSupport
    (G : WeightedGambler α Q) (hα : α.FullSupport)
    (s : ℝ) (x : ℕ → Fin b) :
    G.ExtendedGaleSucceeds s x ↔ G.GaleSucceeds s x := by
  constructor
  · intro h M N
    let T : NNReal :=
      ⟨max (M : ℝ) 0 + 1,
        add_nonneg (le_max_right (M : ℝ) 0) zero_le_one⟩
    obtain ⟨n, hn, hv⟩ := h T N
    have hbridge :=
      G.extendedGaleValue_eq_ofReal_of_fullSupport hα s G.start x n
    rw [hbridge] at hv
    have hv' :
        (T : ℝ) < G.galeValue s G.start (prefixList x n) :=
      ENNReal.coe_lt_ofReal.mp hv
    have hMT : (M : ℝ) < (T : ℝ) := by
      change (M : ℝ) < max (M : ℝ) 0 + 1
      linarith [le_max_left (M : ℝ) 0]
    exact ⟨n, hn, hMT.trans hv'⟩
  · intro h M N
    obtain ⟨n, hn, hv⟩ := h (M : ℝ) N
    have hbridge :=
      G.extendedGaleValue_eq_ofReal_of_fullSupport hα s G.start x n
    refine ⟨n, hn, ?_⟩
    rw [hbridge]
    exact ENNReal.coe_lt_ofReal.mpr hv

/-- On full-support laws, strong extended-real success agrees with
the existing real-valued strong-success predicate. -/
theorem extendedGaleSucceedsStrongly_iff_of_fullSupport
    (G : WeightedGambler α Q) (hα : α.FullSupport)
    (s : ℝ) (x : ℕ → Fin b) :
    G.ExtendedGaleSucceedsStrongly s x ↔ G.GaleSucceedsStrongly s x := by
  have hEq :
      (fun n : ℕ =>
        G.extendedGaleValue s G.start (prefixList x n)) =
      (fun n : ℕ =>
        ENNReal.ofReal (G.galeValue s G.start (prefixList x n))) := by
    funext n
    exact G.extendedGaleValue_eq_ofReal_of_fullSupport hα s G.start x n
  constructor
  · intro h
    change
      Tendsto
        (fun n : ℕ => G.extendedGaleValue s G.start (prefixList x n))
        atTop (𝓝 ∞) at h
    rw [hEq] at h
    exact ENNReal.tendsto_ofReal_nhds_top.mp h
  · intro h
    change
      Tendsto
        (fun n : ℕ => G.extendedGaleValue s G.start (prefixList x n))
        atTop (𝓝 ∞)
    rw [hEq]
    exact ENNReal.tendsto_ofReal_nhds_top.mpr h

end WeightedGambler


end
end Agafonov
