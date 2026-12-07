/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockEntropy
public import LeanPool.FiniteStateNormality.Agafonov.OrdinaryDimensionBound
public import LeanPool.FiniteStateNormality.Agafonov.RationalGridLaw
public import LeanPool.FiniteStateNormality.Agafonov.RationalLogScore
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Linarith

/-!
# A common-index rational block law

The KL liminf, entropy limsup, and a fixed rational block-law approximation
are witnessed at the same block counts. This is the finite-family argument
needed for Huang–Lutz–Mayordomo–Stull, Section V.2.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- A uniform finite-alphabet Shannon-entropy bound. -/
theorem ADSD_entropyBits_le_card {m : ℕ}
    (μ : LetterDistribution m) :
    μ.entropyBits ≤ (m : ℝ) / Real.log 2 := by
  have hpoint (a : Fin m) :
      -(μ.prob a * Real.log (μ.prob a)) ≤ (1 : ℝ) := by
    have hlog := Real.self_sub_one_le_mul_log (μ.nonneg a)
    linarith [μ.nonneg a]
  have hsum :
      -(∑ a : Fin m, μ.prob a * Real.log (μ.prob a)) ≤ (m : ℝ) := by
    calc
      -(∑ a : Fin m, μ.prob a * Real.log (μ.prob a)) =
          ∑ a : Fin m, -(μ.prob a * Real.log (μ.prob a)) := by
            rw [Finset.sum_neg_distrib]
      _ ≤ ∑ _a : Fin m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        exact hpoint a
      _ = (m : ℝ) := by simp
  unfold LetterDistribution.entropyBits
  exact div_le_div_of_nonneg_right hsum
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Entropy per block is eventually below its limsup by any positive margin.
This is the entropy estimate in ADSD, Section V.2. -/
private theorem ADSD_entropy_eventually_upper {b : ℕ}
    (S : ℕ → Fin b) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (empiricalBlockLaw S k n).entropyBits / (k : ℝ) <
        upperBlockEntropy S k + ε := by
  let m : ℕ := Fintype.card (Fin k → Fin b)
  let u : ℕ → ℝ := fun n => (empiricalBlockLaw S k n).entropyBits
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
    refine Filter.isBoundedUnder_of ⟨(m : ℝ) / Real.log 2, fun n => ?_⟩
    exact ADSD_entropyBits_le_card (empiricalBlockLaw S k n)
  have hlim :
      Filter.limsup u Filter.atTop <
        (upperBlockEntropy S k + ε) * (k : ℝ) := by
    change Filter.limsup u Filter.atTop <
      (Filter.limsup u Filter.atTop / (k : ℝ) + ε) * (k : ℝ)
    calc
      Filter.limsup u Filter.atTop =
          (Filter.limsup u Filter.atTop / (k : ℝ)) * (k : ℝ) :=
        (div_mul_cancel₀ _ (ne_of_gt hkpos)).symm
      _ < (Filter.limsup u Filter.atTop / (k : ℝ) + ε) * (k : ℝ) :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hε) hkpos
  have hevent : ∀ᶠ n : ℕ in Filter.atTop,
      u n < (upperBlockEntropy S k + ε) * (k : ℝ) :=
    Filter.eventually_lt_of_limsup_lt hlim hbdd
  filter_upwards [hevent] with n hn
  change u n / (k : ℝ) <
    Filter.limsup u Filter.atTop / (k : ℝ) + ε
  change u n < (Filter.limsup u Filter.atTop / (k : ℝ) + ε) * (k : ℝ) at hn
  exact (div_lt_iff₀ hkpos).mpr hn

/-- Under full support, the extended-real fixed-block KL liminf is finite.
ADSD, Sections II and V.2. -/
private theorem ADSD_lowerBlockDivergence_ne_top {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b) (k : ℕ) :
    lowerBlockDivergence S α k ≠ ∞ := by
  let c : ℝ := α.maxLetterInformation (by omega)
  have hbound (n : ℕ) :
      blockKL S α k n ≤ ENNReal.ofReal (c * (k : ℝ)) :=
    blockKL_le_of_log_bound α hα S c
      (α.maxLetterInformation_bound hα (by omega)) k n
  have hupper :
      upperBlockDivergence S α k ≤ ENNReal.ofReal (c * (k : ℝ)) := by
    unfold upperBlockDivergence
    exact limsup_le_of_le (h := Filter.Eventually.of_forall hbound)
  have hlow :
      lowerBlockDivergence S α k ≤ upperBlockDivergence S α k := by
    exact liminf_le_limsup
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlow.trans hupper)

/-- Fixed-block KL is frequently arbitrarily close to its liminf.
The KL subsequence is selected before the rational grid. ADSD, Section V.2. -/
private theorem ADSD_KL_frequently_near_liminf {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in Filter.atTop,
      |(blockKL S α k n).toReal / (k : ℝ) -
        (lowerBlockDivergence S α k).toReal / (k : ℝ)| < ε := by
  have hfinite := ADSD_lowerBlockDivergence_ne_top hb α hα S k
  obtain ⟨indices, hKL, hindices⟩ :=
    (exists_seq_tendsto_liminf
      (f := Filter.atTop) (u := blockKL S α k))
  change Filter.Tendsto (fun j => blockKL S α k (indices j))
    Filter.atTop (𝓝 (lowerBlockDivergence S α k)) at hKL
  have hreal : Filter.Tendsto
      (fun j => (blockKL S α k (indices j)).toReal)
      Filter.atTop (𝓝 (lowerBlockDivergence S α k).toReal) :=
    (ENNReal.tendsto_toReal hfinite).comp hKL
  have hnorm : Filter.Tendsto
      (fun j => (blockKL S α k (indices j)).toReal / (k : ℝ))
      Filter.atTop
      (𝓝 ((lowerBlockDivergence S α k).toReal / (k : ℝ))) :=
    hreal.div_const (k : ℝ)
  have hdist : ∀ᶠ j : ℕ in Filter.atTop,
      dist ((blockKL S α k (indices j)).toReal / (k : ℝ))
        ((lowerBlockDivergence S α k).toReal / (k : ℝ)) < ε := by
    change ∀ᶠ j : ℕ in Filter.atTop,
      ((blockKL S α k (indices j)).toReal / (k : ℝ)) ∈
        Metric.ball ((lowerBlockDivergence S α k).toReal / (k : ℝ)) ε
    exact hnorm.eventually (Metric.ball_mem_nhds _ hε)
  have hnear : ∀ᶠ j : ℕ in Filter.atTop,
      |(blockKL S α k (indices j)).toReal / (k : ℝ) -
        (lowerBlockDivergence S α k).toReal / (k : ℝ)| < ε := by
    filter_upwards [hdist] with j hj
    simpa only [Real.dist_eq] using hj
  exact hindices.frequently hnear.frequently

/-- The KL-liminf window and entropy-limsup window meet frequently.
ADSD, Section V.2. -/
private theorem ADSD_KL_entropy_frequently {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in Filter.atTop,
      |(blockKL S α k n).toReal / (k : ℝ) -
        (lowerBlockDivergence S α k).toReal / (k : ℝ)| < ε ∧
      (empiricalBlockLaw S k n).entropyBits / (k : ℝ) <
        upperBlockEntropy S k + ε := by
  exact (ADSD_KL_frequently_near_liminf hb α hα S k ε hε).and_eventually
    (ADSD_entropy_eventually_upper S k hk ε hε)

/-- A single positive rational block law witnesses all three estimates at
the same unbounded block counts, as required by
Huang–Lutz–Mayordomo–Stull, Section V.2. -/
theorem ADSD_sameIndex_rational_block_law {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ β : LetterDistribution (Fintype.card (Fin k → Fin b)),
      β.FullSupport ∧
      (∀ a, ∃ q : ℚ, (q : ℝ) = β.prob a) ∧
      (∃ᶠ n in Filter.atTop,
        |(blockKL S α k n).toReal / (k : ℝ) -
          (lowerBlockDivergence S α k).toReal / (k : ℝ)| < ε ∧
        (empiricalBlockLaw S k n).entropyBits / (k : ℝ) <
          upperBlockEntropy S k + ε ∧
        ((empiricalBlockLaw S k n).klBits β).toReal / (k : ℝ) < ε) := by
  classical
  let m : ℕ := Fintype.card (Fin k → Fin b)
  let A : LetterDistribution m := α.blockLaw k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmargin : 0 < ε * (k : ℝ) := mul_pos hε hkpos
  have hgridEventually : ∀ᶠ N : ℕ in Filter.atTop,
      LetterDistribution.gridError m (N + 1) < ε * (k : ℝ) :=
    (LetterDistribution.gridError_tendsto_zero m).eventually
      (Iio_mem_nhds hmargin)
  obtain ⟨N, hN⟩ := hgridEventually.exists
  let I := Fin m → Fin ((N + 1) + 1)
  have hgrid (μ : LetterDistribution m) :
      ((μ.klBits
        (LetterDistribution.rationalGridLaw A.alphabet_pos (N + 1)
          (μ.gridIndex (N + 1)))).toReal / (k : ℝ)) < ε := by
    have hle :=
      LetterDistribution.gridKL_le_error A.alphabet_pos μ
        (N + 1) (Nat.succ_pos N)
    exact (div_lt_iff₀ hkpos).mpr (hle.trans_lt hN)
  have hboth := ADSD_KL_entropy_frequently hb α hα S k hk ε hε
  have hexists : ∃ᶠ n : ℕ in Filter.atTop,
      ∃ j : I,
        (|(blockKL S α k n).toReal / (k : ℝ) -
          (lowerBlockDivergence S α k).toReal / (k : ℝ)| < ε ∧
         (empiricalBlockLaw S k n).entropyBits / (k : ℝ) <
           upperBlockEntropy S k + ε) ∧
        (empiricalBlockLaw S k n).gridIndex (N + 1) = j := by
    apply hboth.mono
    intro n hn
    exact ⟨(empiricalBlockLaw S k n).gridIndex (N + 1), hn, rfl⟩
  obtain ⟨j, hj⟩ := (Filter.frequently_exists).mp hexists
  let β : LetterDistribution m :=
    LetterDistribution.rationalGridLaw A.alphabet_pos (N + 1) j
  refine ⟨β, ?_, ?_, ?_⟩
  · exact LetterDistribution.rationalGridLaw_fullSupport
      A.alphabet_pos (N + 1) j
  · intro a
    exact LetterDistribution.rationalGridLaw_rational
      A.alphabet_pos (N + 1) j a
  · apply hj.mono
    intro n hn
    rcases hn with ⟨⟨hkl, hent⟩, hidx⟩
    refine ⟨hkl, hent, ?_⟩
    have hv := hgrid (empiricalBlockLaw S k n)
    rw [hidx] at hv
    exact hv

end

end Agafonov
