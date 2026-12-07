/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorWindowLimit
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectedPrefixCounts
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Selector frequencies from product limit profiles

The density of selected positions is first identified with the one-site true
mass of the selector profile.  Bounded physical windows then squeeze every
nonempty selected-block frequency between a product-profile window limit and a
packing error.  Enlarging the window removes the error, and division by the
positive selector density gives the selected-clock frequency.  This is Kamae
(1973), Lemma 4.1, p. 141.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- A strictly increasing natural-number sequence lies above the identity.
This is the elementary growth fact used in the density estimate of Kamae
(1973), Lemma 4.1, p. 141. -/
private theorem index_le_of_strictMono
    (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) :
    n ≤ f n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      have hstep : f n < f (n + 1) := hf (Nat.lt_succ_self n)
      omega

/-- Along selector-image cutoffs, the selected density is the one-site true
mass of the selector profile.  This is the density identity in Kamae (1973),
Lemma 4.1, p. 141. -/
theorem selector_density_tendsto
    (τ ψ : ℕ → ℕ) (hτ : StrictMono τ)
    (μ : BlockFamily Bool)
    (hselector : ∀ n v,
      Tendsto
        (fun k => empiricalLaw (rangeIndicator τ) (τ (ψ k)) n v)
        atTop (𝓝 (μ.law n v))) :
    Tendsto (fun k => (ψ k : ℝ) / (τ (ψ k) : ℝ))
      atTop (𝓝 (μ.law 1 (fun _ => true))) := by
  have heq :
      (fun k =>
        empiricalLaw (rangeIndicator τ) (τ (ψ k)) 1 boolTrueWord) =
      (fun k => (ψ k : ℝ) / (τ (ψ k) : ℝ)) := by
    funext k
    rw [← rangeOneCount_ratio_eq_empiricalLaw τ (τ (ψ k)),
      rangeIndicator_count_below hτ]
  have hlimit :
      Tendsto (fun k => (ψ k : ℝ) / (τ (ψ k) : ℝ))
        atTop (𝓝 (μ.law 1 boolTrueWord)) := by
    rw [← heq]
    exact hselector 1 boolTrueWord
  exact hlimit

/-- Under eventual linear growth, the selector density limit is strictly
positive.  This is the positive-density step in Kamae (1973), Lemma 4.1,
p. 141. -/
theorem selector_density_pos
    (τ ψ : ℕ → ℕ) (hτ : StrictMono τ) (hψ : StrictMono ψ)
    (hgrowth : HasLinearGrowth τ)
    (μ : BlockFamily Bool)
    (hselector : ∀ n v,
      Tendsto
        (fun k => empiricalLaw (rangeIndicator τ) (τ (ψ k)) n v)
        atTop (𝓝 (μ.law n v))) :
    0 < μ.law 1 (fun _ => true) := by
  obtain ⟨C, hlinear⟩ := hgrowth
  let C' : ℝ := max C 1
  have hC' : 0 < C' := by
    simp [C']
  have hlinear' :
      ∀ᶠ n : ℕ in atTop, (τ n : ℝ) ≤ C' * (n : ℝ) := by
    filter_upwards [hlinear] with n hn
    exact hn.trans
      (mul_le_mul_of_nonneg_right
        (by simp [C'])
        (Nat.cast_nonneg n))
  have hlinearComp :
      ∀ᶠ k : ℕ in atTop,
        (τ (ψ k) : ℝ) ≤ C' * (ψ k : ℝ) :=
    hψ.tendsto_atTop.eventually hlinear'
  have hψpos : ∀ᶠ k : ℕ in atTop, 0 < ψ k :=
    hψ.tendsto_atTop.eventually (eventually_gt_atTop 0)
  have hlower :
      ∀ᶠ k : ℕ in atTop,
        1 / C' ≤ (ψ k : ℝ) / (τ (ψ k) : ℝ) := by
    filter_upwards [hlinearComp, hψpos] with k hk hkpos
    have hindex : ψ k ≤ τ (ψ k) :=
      index_le_of_strictMono τ hτ (ψ k)
    have hτposNat : 0 < τ (ψ k) := hkpos.trans_le hindex
    have hτpos : (0 : ℝ) < (τ (ψ k) : ℝ) :=
      Nat.cast_pos.mpr hτposNat
    apply (div_le_div_iff₀ hC' hτpos).2
    simpa [mul_comm] using hk
  have hdensity := selector_density_tendsto τ ψ hτ μ hselector
  have hbound :
      1 / C' ≤ μ.law 1 (fun _ => true) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdensity hlower
  exact (one_div_pos.mpr hC').trans_le hbound

/-- A nonnegative real number can be made smaller than any positive tolerance
by division by a sufficiently large positive natural number.  This is the
window-length choice in Kamae (1973), Lemma 4.1, p. 141. -/
private theorem exists_nat_div_lt
    (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ a / (L : ℝ) < ε := by
  obtain ⟨L, hlarge⟩ := exists_nat_gt (a / ε)
  have hLreal : (0 : ℝ) < (L : ℝ) :=
    lt_of_le_of_lt (div_nonneg ha hε.le) hlarge
  refine ⟨L, Nat.cast_pos.mp hLreal, ?_⟩
  apply (div_lt_iff₀ hLreal).2
  have haLt : a < (L : ℝ) * ε :=
    (div_lt_iff₀ hε).1 hlarge
  simpa [mul_comm] using haLt

/-- The packing estimate gives a real-valued bound for the proportion of bad
starts by a window term and a terminal-cutoff term.  This is the finite error
bound in Kamae (1973), Lemma 4.1, p. 141. -/
private theorem badStart_ratio_le
    (t : ℕ → Bool) (q L N : ℕ) (hL : 0 < L) (hN : 0 < N) :
    ((badStartSet t q L N).card : ℝ) / (N : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) / (L : ℝ) +
        ((q - 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpackCast :
      ((badStartSet t q L N).card : ℝ) ≤
        (((q - 1) * (N / L + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (badStart_packing_bound t q L N hL)
  have hpack :
      ((badStartSet t q L N).card : ℝ) ≤
        ((q - 1 : ℕ) : ℝ) *
          ((((N / L : ℕ) : ℝ)) + 1) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hpackCast
  have hdivCastRaw :
      ((((N / L) * L : ℕ) : ℝ)) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (Nat.div_mul_le_self N L)
  have hdivCast :
      ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by
    simpa only [Nat.cast_mul] using hdivCastRaw
  have hfloor :
      ((N / L : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (L : ℝ) := by
    apply (div_le_div_iff₀ hNreal hLreal).2
    simpa only [one_mul] using hdivCast
  have hpackDiv :
      ((badStartSet t q L N).card : ℝ) / (N : ℝ) ≤
        (((q - 1 : ℕ) : ℝ) *
          (((N / L : ℕ) : ℝ) + 1)) / (N : ℝ) := by
    apply (div_le_iff₀ hNreal).2
    rw [div_mul_cancel₀ _ hNreal.ne']
    exact hpack
  calc
    ((badStartSet t q L N).card : ℝ) / (N : ℝ) ≤
        (((q - 1 : ℕ) : ℝ) *
          (((N / L : ℕ) : ℝ) + 1)) / (N : ℝ) := hpackDiv
    _ = ((q - 1 : ℕ) : ℝ) *
          (((N / L : ℕ) : ℝ) / (N : ℝ)) +
        ((q - 1 : ℕ) : ℝ) / (N : ℝ) := by
      ring
    _ ≤ ((q - 1 : ℕ) : ℝ) * (1 / (L : ℝ)) +
        ((q - 1 : ℕ) : ℝ) / (N : ℝ) := by
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)) _
    _ = ((q - 1 : ℕ) : ℝ) / (L : ℝ) +
        ((q - 1 : ℕ) : ℝ) / (N : ℝ) := by
      ring

/-- Along cutoffs tending to infinity, a sufficiently large physical window
makes the proportion of bad starts smaller than any prescribed tolerance.
This is the packing-error limit in Kamae (1973), Lemma 4.1, p. 141. -/
private theorem badStart_ratio_eventually_lt
    (t : ℕ → Bool) (q : ℕ) (Nseq : ℕ → ℕ)
    (hNseq : Tendsto Nseq atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧
      ∀ᶠ k : ℕ in atTop,
        ((badStartSet t q L (Nseq k)).card : ℝ) / (Nseq k : ℝ) < ε := by
  obtain ⟨L, hL, hwindow⟩ :=
    exists_nat_div_lt ((q - 1 : ℕ) : ℝ) (ε / 2)
      (Nat.cast_nonneg _) (half_pos hε)
  have htailLimit :
      Tendsto
        (fun k => ((q - 1 : ℕ) : ℝ) / (Nseq k : ℝ))
        atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat
      ((q - 1 : ℕ) : ℝ)).comp hNseq
  have htail :
      ∀ᶠ k : ℕ in atTop,
        ((q - 1 : ℕ) : ℝ) / (Nseq k : ℝ) < ε / 2 :=
    htailLimit.eventually (Iio_mem_nhds (half_pos hε))
  have hNpos : ∀ᶠ k : ℕ in atTop, 0 < Nseq k :=
    hNseq.eventually (eventually_gt_atTop 0)
  refine ⟨L, hL, ?_⟩
  filter_upwards [htail, hNpos] with k htailk hNk
  have hbound := badStart_ratio_le t q L (Nseq k) hL hNk
  exact hbound.trans_lt (by linarith)

/-- Every nonempty selected block has physical-start frequency equal to its
Bernoulli word mass times the selector density.  The lower bound uses eligible
windows, while the upper bound adds the packing error.  This is the finite-word
squeeze in Kamae (1973), Lemma 4.1, p. 141. -/
private theorem selectedBlockCount_ratio_tendsto
    {b : ℕ} (P : LetterDistribution b) (x : ℕ → Fin b)
    (τ ψ : ℕ → ℕ) (hτ : StrictMono τ) (hψ : StrictMono ψ)
    (μ : BlockFamily Bool) (ν : BlockFamily (Fin b × Bool))
    (hjoint : ∀ n z,
      Tendsto
        (fun k =>
          empiricalLaw (fun i => (x i, rangeIndicator τ i))
            (τ (ψ k)) n z)
        atTop (𝓝 (ν.law n z)))
    (hselector : ∀ n v,
      Tendsto
        (fun k => empiricalLaw (rangeIndicator τ) (τ (ψ k)) n v)
        atTop (𝓝 (μ.law n v)))
    (hproduct : ∀ n, ν.law n = BlockFamily.prod P μ n)
    (w : List (Fin b)) (hw : 0 < w.length) :
    Tendsto
      (fun k =>
        (selectedBlockCount x τ w (τ (ψ k)) : ℝ) /
          (τ (ψ k) : ℝ))
      atTop
      (𝓝 (P.wordMass w * μ.law 1 (fun _ => true))) := by
  let rho : ℝ := μ.law 1 (fun _ => true)
  change Tendsto
    (fun k =>
      (selectedBlockCount x τ w (τ (ψ k)) : ℝ) /
        (τ (ψ k) : ℝ))
    atTop (𝓝 (P.wordMass w * rho))
  have hcutoff : Tendsto (fun k => τ (ψ k)) atTop atTop :=
    hτ.tendsto_atTop.comp hψ.tendsto_atTop
  have hNpos : ∀ᶠ k : ℕ in atTop, 0 < τ (ψ k) :=
    hcutoff.eventually (eventually_gt_atTop 0)
  have hmassNonneg : 0 ≤ P.wordMass w := P.wordMass_nonneg w
  have hmassLeOne : P.wordMass w ≤ 1 := P.wordMass_le_one w
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hgap : 0 < P.wordMass w * rho - a := sub_pos.mpr ha
    obtain ⟨L, hL, hsmall⟩ :=
      exists_nat_div_lt ((w.length - 1 : ℕ) : ℝ)
        (P.wordMass w * rho - a) (Nat.cast_nonneg _) hgap
    let err : ℝ := ((w.length - 1 : ℕ) : ℝ) / (L : ℝ)
    have hsmall' : err < P.wordMass w * rho - a := by
      simpa [err] using hsmall
    have herrNonneg : 0 ≤ err := by
      dsimp [err]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have heligLower :
        rho - err ≤ eligibleMass μ w.length L := by
      simpa [rho, err] using
        density_sub_le_eligibleMass τ ψ hτ hψ μ hselector
          w.length L hL
    have hscaledError : P.wordMass w * err ≤ err := by
      calc
        P.wordMass w * err ≤ 1 * err :=
          mul_le_mul_of_nonneg_right hmassLeOne herrNonneg
        _ = err := one_mul err
    have hcompare :
        P.wordMass w * rho - err ≤
          P.wordMass w * (rho - err) := by
      calc
        P.wordMass w * rho - err ≤
            P.wordMass w * rho - P.wordMass w * err :=
          sub_le_sub_left hscaledError _
        _ = P.wordMass w * (rho - err) := by
          ring
    have hmul :
        P.wordMass w * (rho - err) ≤
          P.wordMass w * eligibleMass μ w.length L :=
      mul_le_mul_of_nonneg_left heligLower hmassNonneg
    have haBelow : a < P.wordMass w * rho - err := by
      linarith
    have hlimit :
        a < P.wordMass w * eligibleMass μ w.length L :=
      haBelow.trans_le (hcompare.trans hmul)
    have hwindow :=
      windowCount_ratio_tendsto P x τ ψ hτ hψ μ ν
        hjoint hproduct w L hL
    have hwindowLower :
        ∀ᶠ k : ℕ in atTop,
          a <
            (windowCount x (rangeIndicator τ) w L (τ (ψ k)) : ℝ) /
              (τ (ψ k) : ℝ) :=
      hwindow.eventually (Ioi_mem_nhds hlimit)
    filter_upwards [hwindowLower, hNpos] with k hwin hNk
    have hcount :=
      windowCount_le_selectedBlockCount x τ hτ w L (τ (ψ k)) hw
    have hcountReal :
        (windowCount x (rangeIndicator τ) w L (τ (ψ k)) : ℝ) ≤
          (selectedBlockCount x τ w (τ (ψ k)) : ℝ) :=
      Nat.cast_le.mpr hcount
    have hNkReal : (0 : ℝ) < (τ (ψ k) : ℝ) := Nat.cast_pos.mpr hNk
    have hratio :
        (windowCount x (rangeIndicator τ) w L (τ (ψ k)) : ℝ) /
            (τ (ψ k) : ℝ) ≤
          (selectedBlockCount x τ w (τ (ψ k)) : ℝ) /
            (τ (ψ k) : ℝ) := by
      apply (div_le_iff₀ hNkReal).2
      rw [div_mul_cancel₀ _ hNkReal.ne']
      exact hcountReal
    exact hwin.trans_le hratio
  · intro c hc
    have hgap : 0 < c - P.wordMass w * rho := sub_pos.mpr hc
    obtain ⟨L, hL, hbad⟩ :=
      badStart_ratio_eventually_lt
        (rangeIndicator τ) w.length (fun k => τ (ψ k)) hcutoff
        ((c - P.wordMass w * rho) / 2) (half_pos hgap)
    have hwindow :=
      windowCount_ratio_tendsto P x τ ψ hτ hψ μ ν
        hjoint hproduct w L hL
    have hwindowNear :
        ∀ᶠ k : ℕ in atTop,
          (windowCount x (rangeIndicator τ) w L (τ (ψ k)) : ℝ) /
              (τ (ψ k) : ℝ) <
            P.wordMass w * eligibleMass μ w.length L +
              (c - P.wordMass w * rho) / 2 :=
      hwindow.eventually
        (Iio_mem_nhds
          (lt_add_of_pos_right _ (half_pos hgap)))
    have heligUpper :
        P.wordMass w * eligibleMass μ w.length L ≤
          P.wordMass w * rho := by
      apply mul_le_mul_of_nonneg_left _ hmassNonneg
      simpa [rho] using eligibleMass_le_density μ w.length L hL
    filter_upwards [hwindowNear, hbad, hNpos] with k hwin hbadk hNk
    have hcount :=
      selectedBlockCount_le_windowCount_add_bad
        x τ hτ w L (τ (ψ k)) hw
    have hcountCast :
        (selectedBlockCount x τ w (τ (ψ k)) : ℝ) ≤
          ((windowCount x (rangeIndicator τ) w L (τ (ψ k)) +
            (badStartSet (rangeIndicator τ) w.length L
              (τ (ψ k))).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcount
    have hcountReal :
        (selectedBlockCount x τ w (τ (ψ k)) : ℝ) ≤
          (windowCount x (rangeIndicator τ) w L (τ (ψ k)) : ℝ) +
            ((badStartSet (rangeIndicator τ) w.length L
              (τ (ψ k))).card : ℝ) := by
      simpa only [Nat.cast_add] using hcountCast
    have hNkReal : (0 : ℝ) < (τ (ψ k) : ℝ) := Nat.cast_pos.mpr hNk
    have hratio :
        (selectedBlockCount x τ w (τ (ψ k)) : ℝ) /
            (τ (ψ k) : ℝ) ≤
          (windowCount x (rangeIndicator τ) w L (τ (ψ k)) : ℝ) /
              (τ (ψ k) : ℝ) +
            ((badStartSet (rangeIndicator τ) w.length L
              (τ (ψ k))).card : ℝ) / (τ (ψ k) : ℝ) := by
      apply (div_le_iff₀ hNkReal).2
      rw [add_mul, div_mul_cancel₀ _ hNkReal.ne',
        div_mul_cancel₀ _ hNkReal.ne']
      exact hcountReal
    exact hratio.trans_lt (by linarith)

/-- A product limit profile forces every selected sliding block frequency to be
its Bernoulli word mass.  This is the frequency conclusion of Kamae (1973),
Lemma 4.1, p. 141. -/
theorem selected_frequency_of_product_profile
    {b : ℕ} (P : LetterDistribution b) (x : ℕ → Fin b)
    (τ ψ : ℕ → ℕ) (hτ : StrictMono τ) (hψ : StrictMono ψ)
    (hgrowth : HasLinearGrowth τ)
    (μ : BlockFamily Bool) (ν : BlockFamily (Fin b × Bool))
    (hjoint : ∀ n z,
      Tendsto (fun k => empiricalLaw (fun i => (x i, rangeIndicator τ i)) (τ (ψ k)) n z)
        atTop (𝓝 (ν.law n z)))
    (hselector : ∀ n v,
      Tendsto (fun k => empiricalLaw (rangeIndicator τ) (τ (ψ k)) n v)
        atTop (𝓝 (μ.law n v)))
    (hproduct : ∀ n, ν.law n = BlockFamily.prod P μ n) :
    ∀ w : List (Fin b),
      Tendsto (fun k => (blockCount (fun i => x (τ i)) w (ψ k) : ℝ) / (ψ k : ℝ))
        atTop (𝓝 (P.wordMass w)) := by
  have hdensity := selector_density_tendsto τ ψ hτ μ hselector
  have hdensityPos :=
    selector_density_pos τ ψ hτ hψ hgrowth μ hselector
  have hcutoff : Tendsto (fun k => τ (ψ k)) atTop atTop :=
    hτ.tendsto_atTop.comp hψ.tendsto_atTop
  have hψpos : ∀ᶠ k : ℕ in atTop, 0 < ψ k :=
    hψ.tendsto_atTop.eventually (eventually_gt_atTop 0)
  have hNpos : ∀ᶠ k : ℕ in atTop, 0 < τ (ψ k) :=
    hcutoff.eventually (eventually_gt_atTop 0)
  intro w
  cases w with
  | nil =>
      have heq :
          (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop]
            (fun k =>
              (blockCount (fun i => x (τ i)) [] (ψ k) : ℝ) /
                (ψ k : ℝ)) := by
        filter_upwards [hψpos] with k hk
        simp [blockCount, prefixList, hk.ne']
      simpa using (tendsto_const_nhds.congr' heq)
  | cons a tail =>
      let w : List (Fin b) := a :: tail
      have hw : 0 < w.length := by
        simp [w]
      have hphysical :=
        selectedBlockCount_ratio_tendsto P x τ ψ hτ hψ μ ν
          hjoint hselector hproduct w hw
      have hnumEq :
          (fun k =>
            (selectedBlockCount x τ w (τ (ψ k)) : ℝ) /
              (τ (ψ k) : ℝ)) =ᶠ[atTop]
          (fun k =>
            (blockCount (fun i => x (τ i)) w (ψ k) : ℝ) /
              (τ (ψ k) : ℝ)) :=
        Eventually.of_forall fun k => by
          simp only [selectedBlockCount_at_image x τ hτ w (ψ k)]
      have hnum :
          Tendsto
            (fun k =>
              (blockCount (fun i => x (τ i)) w (ψ k) : ℝ) /
                (τ (ψ k) : ℝ))
            atTop
            (𝓝 (P.wordMass w * μ.law 1 (fun _ => true))) :=
        hphysical.congr' hnumEq
      have hquot :
          Tendsto
            (fun k =>
              ((blockCount (fun i => x (τ i)) w (ψ k) : ℝ) /
                  (τ (ψ k) : ℝ)) /
                ((ψ k : ℝ) / (τ (ψ k) : ℝ)))
            atTop
            (𝓝 ((P.wordMass w * μ.law 1 (fun _ => true)) /
              μ.law 1 (fun _ => true))) :=
        hnum.div hdensity hdensityPos.ne'
      have hlimit :
          (P.wordMass w * μ.law 1 (fun _ => true)) /
              μ.law 1 (fun _ => true) =
            P.wordMass w := by
        field_simp [hdensityPos.ne']
      rw [hlimit] at hquot
      have hquotEq :
          (fun k =>
            ((blockCount (fun i => x (τ i)) w (ψ k) : ℝ) /
                (τ (ψ k) : ℝ)) /
              ((ψ k : ℝ) / (τ (ψ k) : ℝ))) =ᶠ[atTop]
          (fun k =>
            (blockCount (fun i => x (τ i)) w (ψ k) : ℝ) /
              (ψ k : ℝ)) := by
        filter_upwards [hψpos, hNpos] with k hψk hNk
        have hψne : (ψ k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hψk)
        have hNne : (τ (ψ k) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNk)
        field_simp [hψne, hNne]
      simpa [w] using hquot.congr' hquotEq

end

end Agafonov.Kamae1973
