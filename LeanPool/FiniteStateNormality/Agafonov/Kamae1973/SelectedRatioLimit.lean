/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectedPrefixCounts
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Selected-frequency ratio limits

A positive limiting density of selector positions makes the selected-prefix
lengths cofinal.  Dividing the joint one-letter frequency by that selector
density then gives the corresponding frequency in the selected sequence.  A
cofinal subsequence with a different real limit contradicts convergence of the
full sequence.  These are the analytic steps in Kamae (1973), Lemma 22 and
Theorem 3, pp. 139–140.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

/-- A positive asymptotic selector density forces the selected-prefix lengths
to tend to infinity.  This is the cofinality assertion in Kamae (1973), Lemma
22, pp. 139–140. -/
theorem rangeOneCount_subseq_tendsto_atTop
    (τ : ℕ → ℕ) (N : ℕ → ℕ) (d : ℝ)
    (hN : Tendsto N atTop atTop)
    (hd : 0 < d)
    (hfreq : Tendsto
      (fun k => (rangeOneCount τ (N k) : ℝ) / (N k : ℝ))
      atTop (𝓝 d)) :
    Tendsto (fun k => rangeOneCount τ (N k)) atTop atTop := by
  have hNreal :
      Tendsto (fun k => (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hN
  have hproduct :
      Tendsto
        (fun k =>
          (N k : ℝ) *
            ((rangeOneCount τ (N k) : ℝ) / (N k : ℝ)))
        atTop atTop :=
    hNreal.atTop_mul_pos hd hfreq
  have hcountReal :
      Tendsto (fun k => (rangeOneCount τ (N k) : ℝ))
        atTop atTop := by
    refine hproduct.congr' ?_
    filter_upwards [hN.eventually_ne_atTop 0] with k hk
    have hkReal : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    calc
      (N k : ℝ) *
          ((rangeOneCount τ (N k) : ℝ) / (N k : ℝ)) =
          ((rangeOneCount τ (N k) : ℝ) / (N k : ℝ)) *
            (N k : ℝ) := by rw [mul_comm]
      _ = (rangeOneCount τ (N k) : ℝ) :=
        div_mul_cancel₀ _ hkReal
  exact tendsto_natCast_atTop_iff.mp hcountReal

/-- The one-letter frequency in the selected sequence is the quotient of the
joint `(a,true)` frequency by the selector's true frequency.  This is the ratio
limit in Kamae (1973), Lemma 22, pp. 139–140. -/
theorem selected_letter_frequency_tendsto {b : ℕ}
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (x : ℕ → Fin b) (a : Fin b)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (c d : ℝ) (hd : 0 < d)
    (hselected : Tendsto
      (fun k => empiricalLaw (rangeIndicator τ) (N k) 1 boolTrueWord)
      atTop (𝓝 d))
    (hpair : Tendsto
      (fun k => empiricalLaw
        (fun n => (x n, rangeIndicator τ n)) (N k) 1
        (fun _ => (a, true)))
      atTop (𝓝 c)) :
    Tendsto
      (fun k =>
        (wordCount (fun n => x (τ n)) [a]
            (rangeOneCount τ (N k)) : ℝ) /
          (rangeOneCount τ (N k) : ℝ))
      atTop (𝓝 (c / d)) := by
  have hselectedRatio :
      Tendsto
        (fun k => (rangeOneCount τ (N k) : ℝ) / (N k : ℝ))
        atTop (𝓝 d) := by
    refine hselected.congr' ?_
    exact Filter.Eventually.of_forall fun k =>
      (rangeOneCount_ratio_eq_empiricalLaw τ (N k)).symm
  have hpairWord :
      List.ofFn (fun _ : Fin 1 => (a, true)) = [(a, true)] := by
    simp
  have hpairRatio :
      Tendsto
        (fun k =>
          (wordCount (fun n => (x n, rangeIndicator τ n))
              [(a, true)] (N k) : ℝ) /
            (N k : ℝ))
        atTop (𝓝 c) := by
    refine hpair.congr' ?_
    exact Filter.Eventually.of_forall fun k => by
      simp only [empiricalLaw, hpairWord]
  have hquotient :
      Tendsto
        (fun k =>
          ((wordCount (fun n => (x n, rangeIndicator τ n))
              [(a, true)] (N k) : ℝ) /
            (N k : ℝ)) /
          ((rangeOneCount τ (N k) : ℝ) / (N k : ℝ)))
        atTop (𝓝 (c / d)) :=
    Filter.Tendsto.div hpairRatio hselectedRatio (ne_of_gt hd)
  refine hquotient.congr' ?_
  filter_upwards [hN.eventually_ne_atTop 0] with k hkN
  rw [selected_letter_count_eq_pair_wordCount τ hτ x a (N k)]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hkN) _ _

/-- A real sequence cannot converge to `p` when a cofinal subsequence converges
to a distinct value `q`.  This is the subsequence contradiction used in Kamae
(1973), Theorem 3, pp. 139–140. -/
theorem not_tendsto_of_subsequence_tendsto_ne
    {f : ℕ → ℝ} {m : ℕ → ℕ} {p q : ℝ}
    (hm : Tendsto m atTop atTop)
    (hq : Tendsto (fun k => f (m k)) atTop (𝓝 q))
    (hne : q ≠ p) :
    ¬ Tendsto f atTop (𝓝 p) := by
  intro hf
  have hp : Tendsto (fun k => f (m k)) atTop (𝓝 p) := by
    simpa [Function.comp_def] using hf.comp hm
  exact hne (tendsto_nhds_unique hq hp)

end

end Agafonov.Kamae1973
