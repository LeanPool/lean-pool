/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveFactorEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompleteDeterminism
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linear factor complexity implies complete determinism

A uniform linear upper bound on factor complexity gives sublinear empirical
block entropy.  This is the entropy conclusion used in Kamae (1973), Example 2,
p. 149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open Filter Topology

/-- Empirical block entropy is nonnegative at every cutoff, including the
zero cutoff where the empirical array is identically zero.  This is the
boundary fact used with the finite-block criterion in Kamae (1973), Example 2,
p. 149. -/
private theorem empiricalLawEntropy_nonneg
    (x : ℕ → Bool) (n N : ℕ) :
    0 ≤ finiteLawEntropy (empiricalLaw x N n) := by
  by_cases hN : N = 0
  · subst N
    have hzero : empiricalLaw x 0 n = fun _ => 0 := by
      funext w
      simp [empiricalLaw, wordCount]
    rw [hzero]
    simp [finiteLawEntropy]
  · exact finiteLawEntropy_nonneg
      (empiricalLaw x N n)
      (empiricalLaw_nonneg x N n)
      (empiricalLaw_sum_eq_one x (Nat.pos_of_ne_zero hN) n)

/-- A linear factor-complexity bound gives the corresponding uniform logarithmic
bound on empirical block entropy, including at cutoff zero.  This is the finite
support estimate in Kamae (1973), Example 2, p. 149. -/
private theorem empiricalLawEntropy_le_log_linear
    (x : ℕ → Bool) (M : ℕ)
    (hcomplexity : ∀ n : ℕ,
      factorComplexity x n ≤ M + n + 1)
    (n N : ℕ) :
    finiteLawEntropy (empiricalLaw x N n) ≤
      Real.log (((M + n + 1 : ℕ) : ℝ)) := by
  by_cases hN : N = 0
  · subst N
    have hzero : empiricalLaw x 0 n = fun _ => 0 := by
      funext w
      simp [empiricalLaw, wordCount]
    have harg : (1 : ℝ) ≤ ((M + n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ M + n + 1)
    have hlog : 0 ≤ Real.log (((M + n + 1 : ℕ) : ℝ)) :=
      Real.log_nonneg harg
    rw [hzero]
    simpa [finiteLawEntropy] using hlog
  · have hentropy :=
      empiricalLaw_entropy_le_log_factorComplexity x
        (Nat.pos_of_ne_zero hN) n
    have hfactorPos : 0 < (factorComplexity x n : ℝ) :=
      Nat.cast_pos.mpr (factorComplexity_pos x n)
    have hfactorLe :
        (factorComplexity x n : ℝ) ≤
          ((M + n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (hcomplexity n)
    exact hentropy.trans (Real.log_le_log hfactorPos hfactorLe)

/-- For a fixed natural offset, `log (n+c) / n` tends to zero.  This is the
analytic estimate used after the linear factor-complexity bound in Kamae
(1973), Example 2, p. 149. -/
private theorem tendsto_log_nat_add_div (c : ℕ) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((n + c : ℕ) : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hcast :
      Tendsto (fun n : ℕ => ((n + c : ℕ) : ℝ)) atTop atTop := by
    exact
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat c)
  have hleft :
      Tendsto
        (fun n : ℕ =>
          Real.log (((n + c : ℕ) : ℝ)) /
            (((n + c : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    exact
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcast)
  have hratioAux :
      Tendsto
        (fun n : ℕ => (1 : ℝ) + (c : ℝ) / (n : ℝ))
        atTop (𝓝 1) := by
    simpa using
      (tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)))
  have hright :
      Tendsto
        (fun n : ℕ => ((n + c : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 1) := by
    apply hratioAux.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
    have hnzero : (n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnpos)
    rw [Nat.cast_add]
    field_simp [hnzero]
  have hproduct :
      Tendsto
        (fun n : ℕ =>
          (Real.log (((n + c : ℕ) : ℝ)) /
              (((n + c : ℕ) : ℝ))) *
            (((n + c : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
    simpa using hleft.mul hright
  apply hproduct.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnzero : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnpos)
  have hsumpos : 0 < n + c := Nat.add_pos_left hnpos c
  have hsumzero : ((n + c : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsumpos)
  field_simp [hnzero, hsumzero]

/-- A binary sequence whose length-`n` factor complexity is bounded by
`M + n + 1` is completely deterministic.  This is the finite-complexity
criterion used in Kamae (1973), Example 2, p. 149. -/
theorem completelyDeterministic_of_factorComplexity_le_linear
    (x : ℕ → Bool) (M : ℕ)
    (hcomplexity : ∀ n : ℕ,
      factorComplexity x n ≤ M + n + 1) :
    IsCompletelyDeterministic x := by
  apply (completelyDeterministic_iff x).2
  intro ε hε
  have hlimit :
      Tendsto
        (fun n : ℕ =>
          Real.log (((M + n + 1 : ℕ) : ℝ)) / (n : ℝ))
        atTop (𝓝 0) := by
    apply (tendsto_log_nat_add_div (M + 1)).congr'
    exact Eventually.of_forall fun n => by
      change Real.log (((n + (M + 1) : ℕ) : ℝ)) / (n : ℝ) =
        Real.log (((M + n + 1 : ℕ) : ℝ)) / (n : ℝ)
      rw [show M + n + 1 = n + (M + 1) by omega]
  have hsmallEventually :
      ∀ᶠ n : ℕ in atTop,
        Real.log (((M + n + 1 : ℕ) : ℝ)) / (n : ℝ) < ε :=
    hlimit.eventually (Iio_mem_nhds hε)
  have hpositiveEventually : ∀ᶠ n : ℕ in atTop, 1 ≤ n :=
    eventually_ge_atTop 1
  obtain ⟨n, hn, hsmall⟩ :=
    (hpositiveEventually.and hsmallEventually).exists
  refine ⟨n, hn, ?_⟩
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  let f : ℕ → ℝ := fun N =>
    finiteLawEntropy (empiricalLaw x N n) / (n : ℝ)
  have hfNonneg (N : ℕ) : 0 ≤ f N := by
    dsimp [f]
    exact div_nonneg (empiricalLawEntropy_nonneg x n N)
      (Nat.cast_nonneg n)
  have hfCobounded : Filter.IsCoboundedUnder (· ≤ ·) atTop f := by
    exact Filter.isCoboundedUnder_le_of_le atTop hfNonneg
  have hfLe :
      ∀ N : ℕ,
        f N ≤ Real.log (((M + n + 1 : ℕ) : ℝ)) / (n : ℝ) := by
    intro N
    dsimp [f]
    exact (div_le_div_iff_of_pos_right hnreal).2
      (empiricalLawEntropy_le_log_linear x M hcomplexity n N)
  have hlimsup :
      limsup f atTop ≤
        Real.log (((M + n + 1 : ℕ) : ℝ)) / (n : ℝ) :=
    limsup_le_of_le hfCobounded (Eventually.of_forall hfLe)
  change limsup f atTop < ε
  exact hlimsup.trans_lt hsmall

end Kamae1973
end Agafonov
