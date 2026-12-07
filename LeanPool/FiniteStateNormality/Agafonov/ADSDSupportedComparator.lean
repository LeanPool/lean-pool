/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDRelativeNormality
public import LeanPool.FiniteStateNormality.Agafonov.ADSDKLFaceContinuity
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormalAlmostSure
public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Supported comparison streams and relative normality

The supported form of the universal comparison criterion in
Huang–Lutz–Mayordomo–Stull, *Asymptotic Divergences and Strong Dichotomy*,
Section II, Lemma II.1(3) and Theorem II.2(3).
-/

@[expose] public section



namespace Agafonov

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Every coordinate of a Bernoulli stream has positive reference mass almost
surely, even when the reference distribution lies on a proper simplex face. -/
private theorem ADSD_ae_supported {b : ℕ} (α : LetterDistribution b) :
    ∀ᵐ x ∂α.bernoulli, ADSDSupported α x := by
  change ∀ᵐ x ∂α.bernoulli, ∀ n : ℕ, 0 < α.prob (x n)
  apply ae_all_iff.mpr
  intro n
  have hzero :
      α.bernoulli {x : ℕ → Fin b | α.prob (x n) = 0} = 0 := by
    classical
    let P : (Fin (n + 1) → Fin b) → Prop :=
      fun w => α.prob (w ⟨n, Nat.lt_succ_self n⟩) = 0
    change α.bernoulli
      {x : ℕ → Fin b | P (fun j : Fin (n + 1) => x j)} = 0
    rw [α.bernoulli_prefix_predicate (n + 1) P]
    have hsum :
        (∑ w ∈ Finset.univ.filter P, α.wordMass (List.ofFn w)) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [α.wordMass_ofFn]
      exact Finset.prod_eq_zero
        (Finset.mem_univ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))
        (Finset.mem_filter.mp hw).2
    rw [hsum]
    simp
  have hne : ∀ᵐ x ∂α.bernoulli, α.prob (x n) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_ne_iff] using hzero
  filter_upwards [hne] with x hx
  exact lt_of_le_of_ne (α.nonneg (x n)) (Ne.symm hx)

/-- A supported normal comparator exists for any finite letter distribution.
This is the full-measure intersection of the normal and supported events. -/
theorem ADSD_exists_supported_isWeightedNormal {b : ℕ}
    (α : LetterDistribution b) :
    ∃ T : ℕ → Fin b,
      IsWeightedNormal α T ∧ ADSDSupported α T := by
  exact (α.ae_isWeightedNormal.and (ADSD_ae_supported α)).exists

/-- If a comparison stream uses only positive-mass letters, an aligned word of
zero reference mass has no occurrences among any of its complete blocks. -/
private theorem ADSD_stepBlockCount_zero_of_supported {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b)
    (hx : ADSDSupported α x) (k : ℕ)
    (w : Fin k → Fin b) (hw : α.wordMass (List.ofFn w) = 0)
    (n : ℕ) :
    stepBlockCount x (List.ofFn w) k 0 n = 0 := by
  classical
  unfold stepBlockCount
  apply Finset.sum_eq_zero
  intro j _hj
  have hnot :
      prefixList (fun t => x (j * k + t)) k ≠ List.ofFn w := by
    intro hmatch
    have heq : (fun r : Fin k => x (j * k + r.val)) = w := by
      apply List.ofFn_injective
      simpa only [prefixList] using hmatch
    have hpositive : 0 < α.wordMass (List.ofFn w) := by
      rw [α.wordMass_ofFn]
      apply Finset.prod_pos
      intro r _
      rw [← congrFun heq r]
      exact hx (j * k + r.val)
    exact (ne_of_gt hpositive) hw
  simp [blockIndicator, hnot]

/-- Any unsupported letter in the numerator forces an infinite relative KL
after the aligned block containing that letter has been observed. -/
private theorem ADSD_relativeBlockKL_top_of_unsupported {b : ℕ}
    (α : LetterDistribution b) (S T : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k) (hT : ADSDSupported α T)
    (i : ℕ) (hi : α.prob (S i) = 0)
    (n : ℕ) (hn : i / k ≤ n) :
    relativeBlockKL S T k n = ∞ := by
  let j : ℕ := i / k
  let w : Fin k → Fin b := fun r => S (j * k + r.val)
  let r : Fin k := ⟨i % k, Nat.mod_lt i hk⟩
  have hr : w r = S i := by
    change S ((i / k) * k + i % k) = S i
    rw [Nat.mul_comm (i / k) k, Nat.add_comm, Nat.mod_add_div]
  have hmem : S i ∈ List.ofFn w := by
    apply List.mem_ofFn.mpr
    exact ⟨r, by simp [hr]⟩
  have hw : α.wordMass (List.ofFn w) = 0 :=
    α.wordMass_eq_zero_of_mem hi hmem
  have hcountT :
      stepBlockCount T (List.ofFn w) k 0 (n + 1) = 0 :=
    ADSD_stepBlockCount_zero_of_supported α T hT k w hw (n + 1)
  have hmatch : blockIndicator S (List.ofFn w) (j * k) = 1 := by
    simp [blockIndicator, prefixList, w]
  have hj : j ∈ Finset.range (n + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  have hle :=
    Finset.single_le_sum
      (f := fun t => blockIndicator S (List.ofFn w) (t * k))
      (s := Finset.range (n + 1))
      (fun t _ => Nat.zero_le _) hj
  have hpositive :
      0 < stepBlockCount S (List.ofFn w) k 0 (n + 1) := by
    rw [hmatch] at hle
    have hlt : 0 <
        ∑ t ∈ Finset.range (n + 1),
          blockIndicator S (List.ofFn w) (t * k) :=
      lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) hle
    simpa only [stepBlockCount, Nat.zero_add] using hlt
  change (empiricalBlockLaw S k n).klBits
    (empiricalBlockLaw T k n) = ∞
  apply LetterDistribution.klBits_of_zero _ _
    ((blockWordEquiv b k).symm w)
  · have hp : (0 : ℝ) <
        (stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) := by
      exact_mod_cast hpositive
    simpa only [empiricalBlockLaw, Equiv.apply_symm_apply] using
      (div_pos hp (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  · simp only [empiricalBlockLaw, Equiv.apply_symm_apply,
      hcountT, Nat.cast_zero, zero_div]

/-- A single unsupported input position makes the entire fixed-length upper
relative divergence infinite against any supported comparison stream. -/
private theorem ADSD_relativeUpperBlock_top_of_unsupported {b : ℕ}
    (α : LetterDistribution b) (S T : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k) (hT : ADSDSupported α T)
    (i : ℕ) (hi : α.prob (S i) = 0) :
    relativeUpperBlockDivergence S T k = ∞ := by
  have hevent :
      (relativeBlockKL S T k) =ᶠ[atTop] (fun _ => ∞) :=
    eventually_atTop.mpr
      ⟨i / k, fun n hn =>
        ADSD_relativeBlockKL_top_of_unsupported α S T k hk hT i hi n hn⟩
  unfold relativeUpperBlockDivergence
  rw [Filter.limsup_congr hevent]
  simp

/-- Supported numerators satisfy the face condition of the moving-denominator
KL continuity lemma at every empirical block-count index. -/
private theorem ADSD_empirical_face {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ADSDSupported α S) (k : ℕ) :
    ∀ᶠ n in atTop,
      ∀ i : Fin (Fintype.card (Fin k → Fin b)),
        (α.blockLaw k).prob i = 0 →
          (empiricalBlockLaw S k n).prob i = 0 := by
  apply Filter.Eventually.of_forall
  intro n i hi
  have hword :
      α.wordMass (List.ofFn (blockWordEquiv b k i)) = 0 := hi
  have hcount := ADSD_stepBlockCount_zero_of_supported α S hS k
    (blockWordEquiv b k i) hword (n + 1)
  change (stepBlockCount S
    (List.ofFn (blockWordEquiv b k i)) k 0 (n + 1) : ℝ) / (n + 1) = 0
  rw [hcount]
  simp

/-- The universal fixed-length relative-divergence criterion characterizes
supported aligned normality, including boundary reference laws.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem II.1(3) (corrected). -/
theorem ADSD_relative_universal_zero_iff_supported_normal_at {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (k : ℕ) (hk : 0 < k) :
    (∀ T : ℕ → Fin b,
      ADSDNormalAt α T k →
        relativeUpperBlockDivergence S T k = 0) ↔
      ADSDNormalAt α S k ∧ ADSDSupported α S := by
  constructor
  · intro hall
    obtain ⟨T, hnormalT, hsupportT⟩ :=
      ADSD_exists_supported_isWeightedNormal α
    have hatT :=
      (ADSD_isWeightedNormal_iff_normalAt α T).mp hnormalT k hk
    have hzero := hall T hatT
    refine ⟨ADSD_relative_zero_normal_transfer_at α S T k hatT hzero, ?_⟩
    intro i
    by_contra hpositive
    have hi : α.prob (S i) = 0 :=
      le_antisymm (le_of_not_gt hpositive) (α.nonneg (S i))
    have htop :=
      ADSD_relativeUpperBlock_top_of_unsupported α S T k hk hsupportT i hi
    simp [htop] at hzero
  · rintro ⟨hnormalS, hsupportS⟩ T hnormalT
    have hface := ADSD_empirical_face α S hsupportS k
    have hkl := ADSD_KL_moving_tendsto_zero_of_face
      (α.blockLaw k)
      (fun n => empiricalBlockLaw S k n)
      (fun n => empiricalBlockLaw T k n)
      hnormalS hnormalT hface
    change limsup
      (fun n => (empiricalBlockLaw S k n).klBits (empiricalBlockLaw T k n))
      atTop = 0
    exact hkl.limsup_eq

/-- The universal relative-divergence condition at all positive lengths
characterizes weighted normality together with literal support inclusion.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem II.2(3) (corrected). -/
theorem ADSD_relative_universal_zero_iff_supported_normal {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b) :
    (∀ T : ℕ → Fin b,
      IsWeightedNormal α T →
        relativeUpperDivergence S T = 0) ↔
      IsWeightedNormal α S ∧ ADSDSupported α S := by
  constructor
  · intro hall
    obtain ⟨T, hnormalT, hsupportT⟩ :=
      ADSD_exists_supported_isWeightedNormal α
    have hzero := (relativeUpperDivergence_eq_zero_iff S T).mp
      (hall T hnormalT)
    constructor
    · apply (ADSD_isWeightedNormal_iff_normalAt α S).mpr
      intro k hk
      exact ADSD_relative_zero_normal_transfer_at α S T k
        ((ADSD_isWeightedNormal_iff_normalAt α T).mp hnormalT k hk)
        (hzero k hk)
    · intro i
      by_contra hpositive
      have hi : α.prob (S i) = 0 :=
        le_antisymm (le_of_not_gt hpositive) (α.nonneg (S i))
      have htop := ADSD_relativeUpperBlock_top_of_unsupported
        α S T 1 (by decide) hsupportT i hi
      have hone := hzero 1 (by decide)
      simp [htop] at hone
  · rintro ⟨hnormalS, hsupportS⟩ T hnormalT
    apply (relativeUpperDivergence_eq_zero_iff S T).mpr
    intro k hk
    apply ((ADSD_relative_universal_zero_iff_supported_normal_at
      α S k hk).mpr
        ⟨(ADSD_isWeightedNormal_iff_normalAt α S).mp hnormalS k hk,
         hsupportS⟩) T
    exact (ADSD_isWeightedNormal_iff_normalAt α T).mp hnormalT k hk

end
end Agafonov
