/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.Halves
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.DyadicBounds
import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.GaussianRegimes

/-! # The dyadic estimate behind [DZ, Lemma 4.5]

On the product of two drifted two-sided Brownian laws, the probability that `X < Y + ε` at all
dyadic times `2^{-i}`, `m < i ≤ 2m`, jointly with a `Y`-event `M₀` of mass at least `2^{-100(m+1)}`,
is at most `C κ^m ν(M₀)` with `κ < 1`.

Proof: split according to the set `G` of indices where the normalized value of `Y` is below a
high threshold `H`. If `|G| ≥ m/2`, then `X` stays below `H + 3/√v` (normalized) at the indices of
`G`, which costs `ρ_l^{|G|}` by the lower-regime Lyapunov bound and the independence of `X` and
`Y`. If `|G| < m/2`, then `Y` stays above `H` at more than `m/2` indices, which costs
`ρ_u^{m/2}` with `ρ_u` tiny, enough to absorb both the `2^m` choices of `G` and the lower bound
on `ν(M₀)`. This replaces the stochastic-domination Claim of the paper by Lyapunov bounds. -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

open KPZDirectedLandscape.Brownian

/-- The positive standardized half is a pre-Brownian motion under `brownianLaw v a`. -/
theorem isPreBrownianReal_posHalf {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    IsPreBrownianReal (fun t f => posHalf v a f t) (brownianLaw v a : Measure C(ℝ, ℝ)) where
  hasLaw I := (PathLaws.DL.standardWienerPathLaw_isBrownian.hasLaw I).comp
    ⟨(measurable_posHalf v a).aemeasurable, map_posHalf_brownianLaw hv a⟩

/-- The normalized dyadic readout `posHalf v a f (2^{-i}) / 2^{-i/2}`. -/
private noncomputable def dyV (v : ℝ≥0) (a : ℝ) (i : ℕ) (f : C(ℝ, ℝ)) : ℝ :=
  posHalf v a f (dyadicTime i) / √(dyadicTime i : ℝ)

private theorem measurable_dyV (v : ℝ≥0) (a : ℝ) (i : ℕ) : Measurable (dyV v a i) :=
  ((show Measurable fun w : C(ℝ≥0, ℝ) => w (dyadicTime i) from
    (continuous_eval_const _).measurable).comp (measurable_posHalf v a)).div_const _

/-- The deterministic comparison at one dyadic time. -/
private theorem dyV_lt_of_lt {v : ℝ≥0} (hv : 0 < v) {aX aY D ε H : ℝ} {i : ℕ}
    (hX : |aX| ≤ D) (hY : |aY| ≤ D) (hε : ε ≤ √(dyadicTime i : ℝ))
    (hD : D * √(dyadicTime i : ℝ) ≤ 1) {f g : C(ℝ, ℝ)}
    (hfg : f (dyadicTime i) < g (dyadicTime i) + ε) (hg : dyV v aY i g < H) :
    dyV v aX i f < H + 3 / √(v : ℝ) := by
  set t : ℝ := ((dyadicTime i : ℝ≥0) : ℝ) with ht_def
  have ht : 0 < t := by rw [ht_def]; exact_mod_cast dyadicTime_pos i
  set r : ℝ := √t with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have hrt : r ^ 2 = t := sq_sqrt ht.le
  set s : ℝ := √(v : ℝ) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hsr : 0 < s * r := mul_pos hs hr
  have hx : s * r * dyV v aX i f = f t - aX * t := by
    simp only [dyV, posHalf_apply, ← ht_def, ← hr_def, ← hs_def]
    field_simp
  have hy : s * r * dyV v aY i g = g t - aY * t := by
    simp only [dyV, posHalf_apply, ← ht_def, ← hr_def, ← hs_def]
    field_simp
  have hdrift : (aY - aX) * t ≤ 2 * r := by
    have h1 : (aY - aX) * t ≤ 2 * D * t := by
      have : aY - aX ≤ 2 * D := by
        have := (abs_le.1 hX).1
        have := (abs_le.1 hY).2
        linarith
      exact mul_le_mul_of_nonneg_right this ht.le
    have h2 : D * t ≤ r := by
      rw [← hrt]
      nlinarith
    linarith
  have key : s * r * dyV v aX i f < s * r * (H + 3 / s) := by
    have h3 : s * r * (3 / s) = 3 * r := by field_simp
    rw [mul_add, h3, hx]
    have := mul_lt_mul_of_pos_left hg hsr
    rw [hy] at this
    linarith
  exact lt_of_mul_lt_mul_left key hsr.le

/-- The `Y`-cell where exactly the indices of `S` are below the threshold `H`. -/
private noncomputable def dyCell (v : ℝ≥0) (a H : ℝ) (I S : Finset ℕ) : Set C(ℝ, ℝ) :=
  ⋂ i ∈ I, if i ∈ S then {g | dyV v a i g < H} else {g | dyV v a i g < H}ᶜ

private theorem measurableSet_dyCell (v : ℝ≥0) (a H : ℝ) (I S : Finset ℕ) :
    MeasurableSet (dyCell v a H I S) := by
  refine Finset.measurableSet_biInter I fun i _ => ?_
  have hm : MeasurableSet {g | dyV v a i g < H} := measurableSet_lt (measurable_dyV v a i)
    measurable_const
  split_ifs
  · exact hm
  · exact hm.compl

private theorem mem_dyCell {v : ℝ≥0} {a H : ℝ} {I S : Finset ℕ} {g : C(ℝ, ℝ)} :
    g ∈ dyCell v a H I S ↔ ∀ i ∈ I, (dyV v a i g < H ↔ i ∈ S) := by
  simp only [dyCell, mem_iInter]
  refine forall₂_congr fun i _ => ?_
  by_cases h : i ∈ S
  · simp only [h, ite_true, mem_ofPred_eq, iff_true]
  · simp only [h, ite_false, mem_compl_iff, mem_ofPred_eq, iff_false]

/-- The cells `dyCell` of distinct subsets of `I` are disjoint. -/
private theorem dyCell_pairwiseDisjoint (v : ℝ≥0) (a H : ℝ) (I : Finset ℕ) (M0 : Set C(ℝ, ℝ)) :
    PairwiseDisjoint (↑I.powerset) fun S => M0 ∩ dyCell v a H I S := by
  intro S hS S' hS' hne
  refine Set.disjoint_left.2 fun g hg hg' => hne ?_
  have h1 := mem_dyCell.1 hg.2
  have h2 := mem_dyCell.1 hg'.2
  have hSI : S ⊆ I := Finset.mem_powerset.1 hS
  have hSI' : S' ⊆ I := Finset.mem_powerset.1 hS'
  ext i
  by_cases hi : i ∈ I
  · rw [← h1 i hi, h2 i hi]
  · exact ⟨fun h => absurd (hSI h) hi, fun h => absurd (hSI' h) hi⟩

/-- Time bounds in the window `m < i ≤ 2m`. -/
private theorem dyadic_window_bounds {D ε : ℝ} {m i : ℕ} (hD : 0 ≤ D) (hε : 0 < ε)
    (hεm : ε ≤ (1 / 2) ^ m) (hDm : D ^ 2 ≤ 2 ^ (m + 1)) (hi : i ∈ Finset.Icc (m + 1) (2 * m)) :
    ε ≤ √(dyadicTime i : ℝ) ∧ D * √(dyadicTime i : ℝ) ≤ 1 := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  have ht : (dyadicTime i : ℝ) = (1 / 2) ^ i := coe_dyadicTime i
  have ht0 : (0 : ℝ) ≤ (dyadicTime i : ℝ) := NNReal.coe_nonneg _
  constructor
  · rw [Real.le_sqrt' hε, ht]
    calc ε ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ hε.le hεm 2
      _ = (1 / 2 : ℝ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ (1 / 2 : ℝ) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi2
  · have hsq : (D * √(dyadicTime i : ℝ)) ^ 2 ≤ 1 := by
      rw [mul_pow, sq_sqrt ht0, ht]
      have h1 : (1 / 2 : ℝ) ^ i ≤ (1 / 2) ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hi1
      have h2 : (2 : ℝ) ^ (m + 1) * (1 / 2) ^ (m + 1) = 1 := by
        rw [← mul_pow]
        norm_num
      have h3 : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
      have h4 : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      nlinarith [sq_nonneg D]
    have h0 : 0 ≤ D * √(dyadicTime i : ℝ) := mul_nonneg hD (Real.sqrt_nonneg _)
    nlinarith

/-- **Dyadic estimate for [DZ, Lemma 4.5].** -/
theorem lemma45_dyadic_bound {v : ℝ≥0} (hv : 0 < v) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 ≤ κ ∧ κ < 1 ∧ ∀ (aX aY D ε : ℝ) (m : ℕ) (M0 : Set C(ℝ, ℝ)),
      MeasurableSet M0 → 0 ≤ D → 0 < ε → ε ≤ (1 / 2) ^ m → D ^ 2 ≤ 2 ^ (m + 1) →
      |aX| ≤ D → |aY| ≤ D →
      ENNReal.ofReal ((1 / 2) ^ (100 * (m + 1))) ≤ (brownianLaw v aY : Measure C(ℝ, ℝ)) M0 →
      ((brownianLaw v aX : Measure C(ℝ, ℝ)).prod (brownianLaw v aY : Measure C(ℝ, ℝ)))
        ({p | ∀ i ∈ Finset.Icc (m + 1) (2 * m),
            p.1 (dyadicTime i) < p.2 (dyadicTime i) + ε} ∩ univ ×ˢ M0) ≤
        ENNReal.ofReal (C * κ ^ m) * (brownianLaw v aY : Measure C(ℝ, ℝ)) M0 := by
  obtain ⟨H, γu, -, hγu1, hu⟩ :=
    lyapunovStep_upper (ρ := (1 / 2) ^ 204) (by positivity) (by norm_num)
  obtain ⟨γl, ρl, -, hγl1, hρl1, hl⟩ := lyapunovStep_lower (H + 3 / √(v : ℝ))
  have hρl0 : 0 ≤ ρl := hl.2.1
  set κl : ℝ := √ρl with hκl_def
  have hκl0 : 0 ≤ κl := Real.sqrt_nonneg _
  have hκl1 : κl < 1 := by
    rw [hκl_def, Real.sqrt_lt' one_pos]
    simpa using hρl1
  have hκlsq : κl ^ 2 = ρl := sq_sqrt hρl0
  refine ⟨2 + 2 ^ 101, max κl (1 / 2), by positivity, le_max_of_le_right (by norm_num),
    max_lt hκl1 (by norm_num), ?_⟩
  intro aX aY D ε m M0 hM0 hD hε hεm hDm hX hY hνM0
  set μ : Measure C(ℝ, ℝ) := (brownianLaw v aX : Measure C(ℝ, ℝ)) with hμ_def
  set ν : Measure C(ℝ, ℝ) := (brownianLaw v aY : Measure C(ℝ, ℝ)) with hν_def
  set I : Finset ℕ := Finset.Icc (m + 1) (2 * m) with hI_def
  have hIcard : I.card = m := by
    rw [hI_def, Nat.card_Icc]
    omega
  set L : Finset ℕ → Set C(ℝ, ℝ) := fun S => {f | ∀ i ∈ S, dyV v aX i f < H + 3 / √(v : ℝ)}
    with hL_def
  set G : Finset ℕ → Set C(ℝ, ℝ) := fun S => M0 ∩ dyCell v aY H I S with hG_def
  -- Covering of the dyadic event by the cells.
  have hcover : {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ i ∈ I, p.1 (dyadicTime i) < p.2 (dyadicTime i) + ε} ∩
      univ ×ˢ M0 ⊆ ⋃ S ∈ I.powerset, L S ×ˢ G S := by
    rintro p ⟨hp, hpM⟩
    have hgM : p.2 ∈ M0 := (mem_prod.1 hpM).2
    refine mem_iUnion₂.2 ⟨I.filter (fun i => dyV v aY i p.2 < H),
      Finset.mem_powerset.2 (Finset.filter_subset _ _), mem_prod.2 ⟨?_, hgM, ?_⟩⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hb := dyadic_window_bounds hD hε hεm hDm hi.1
      exact dyV_lt_of_lt hv hX hY hb.1 hb.2 (hp i hi.1) hi.2
    · refine mem_dyCell.2 fun i hi => ?_
      simp only [Finset.mem_filter, hi, true_and]
  -- Each cell term is bounded by one of two geometric bounds.
  have hterm : ∀ S ∈ I.powerset, μ (L S) * ν (G S) ≤
      ENNReal.ofReal (2 * κl ^ m) * ν (G S) + ENNReal.ofReal (2 * (1 / 2) ^ (102 * m)) := by
    intro S hS
    have hSI : S ⊆ I := Finset.mem_powerset.1 hS
    by_cases hbig : m ≤ 2 * S.card
    · refine le_add_right (mul_le_mul_left ?_ _)
      have hBX := (isPreBrownianReal_posHalf hv aX).neg
      calc μ (L S) ≤ μ {f | ∀ i ∈ S, -(H + 3 / √(v : ℝ)) ≤
            (-fun t f => posHalf v aX f t) (dyadicTime i) f / √(dyadicTime i : ℝ)} := by
            refine measure_mono fun f hf i hi => ?_
            have := hf i hi
            simp only [dyV] at this
            simp only [Pi.neg_apply, neg_div]
            linarith
        _ ≤ ENNReal.ofReal (2 * ρl ^ S.card) := dyadic_measure_le hBX hl hγl1 S
        _ ≤ ENNReal.ofReal (2 * κl ^ m) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← hκlsq, ← pow_mul]
            have := pow_le_pow_of_le_one hκl0 hκl1.le hbig
            linarith
    · rw [not_le] at hbig
      refine le_add_left ?_
      have hBY := isPreBrownianReal_posHalf hv aY
      have hcard : (I \ S).card = m - S.card := by
        rw [Finset.card_sdiff_of_subset hSI, hIcard]
      calc μ (L S) * ν (G S) ≤ 1 * ν (G S) := by gcongr; exact prob_le_one
        _ = ν (G S) := one_mul _
        _ ≤ ν {g | ∀ i ∈ I \ S, H ≤ (fun t f => posHalf v aY f t) (dyadicTime i) g /
            √(dyadicTime i : ℝ)} := by
            refine measure_mono fun g hg i hi => ?_
            rw [Finset.mem_sdiff] at hi
            have h := (mem_dyCell.1 hg.2) i hi.1
            have hn : ¬ dyV v aY i g < H := fun h' => hi.2 (h.1 h')
            simp only [dyV, not_lt] at hn
            exact hn
        _ ≤ ENNReal.ofReal (2 * ((1 / 2) ^ 204) ^ (I \ S).card) := dyadic_measure_le hBY hu hγu1 _
        _ ≤ ENNReal.ofReal (2 * (1 / 2) ^ (102 * m)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← pow_mul, hcard]
            have : (1 / 2 : ℝ) ^ (204 * (m - S.card)) ≤ (1 / 2) ^ (102 * m) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
  -- Disjointness of the `Y`-cells.
  have hcells : ∑ S ∈ I.powerset, ν (G S) ≤ ν M0 := by
    rw [← measure_biUnion_finset (dyCell_pairwiseDisjoint v aY H I M0)
      fun S _ => hM0.inter (measurableSet_dyCell v aY H I S)]
    exact measure_mono (iUnion₂_subset fun S _ => inter_subset_left)
  -- The absorbed term.
  have habs : ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (1 / 2) ^ (102 * m)) ≤
      ENNReal.ofReal (2 ^ 101 * (1 / 2) ^ m) * ν M0 := by
    calc ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (1 / 2) ^ (102 * m))
        = ENNReal.ofReal (2 ^ 101 * (1 / 2) ^ m) *
            ENNReal.ofReal ((1 / 2) ^ (100 * (m + 1))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          set u : ℝ := (1 / 2) ^ m with hu_def
          have h2u : (2 : ℝ) ^ m * u = 1 := by
            rw [hu_def, ← mul_pow]
            norm_num
          have e1 : (1 / 2 : ℝ) ^ (102 * m) = u ^ 102 := by rw [hu_def, ← pow_mul, mul_comm]
          have e2 : (1 / 2 : ℝ) ^ (100 * (m + 1)) = u ^ 100 * (1 / 2) ^ 100 := by
            rw [hu_def, ← pow_mul, ← pow_add]
            ring_nf
          push_cast
          rw [e1, e2]
          linear_combination (2 * u ^ 101) * h2u
      _ ≤ ENNReal.ofReal (2 ^ 101 * (1 / 2) ^ m) * ν M0 := by gcongr
  -- Assemble.
  have hκ1 : κl ^ m ≤ max κl (1 / 2) ^ m := pow_le_pow_left₀ hκl0 (le_max_left _ _) m
  have hκ2 : (1 / 2 : ℝ) ^ m ≤ max κl (1 / 2) ^ m :=
    pow_le_pow_left₀ (by norm_num) (le_max_right _ _) m
  calc (μ.prod ν) ({p | ∀ i ∈ I, p.1 (dyadicTime i) < p.2 (dyadicTime i) + ε} ∩ univ ×ˢ M0)
      ≤ (μ.prod ν) (⋃ S ∈ I.powerset, L S ×ˢ G S) := measure_mono hcover
    _ ≤ ∑ S ∈ I.powerset, (μ.prod ν) (L S ×ˢ G S) := measure_biUnion_finset_le _ _
    _ = ∑ S ∈ I.powerset, μ (L S) * ν (G S) := by simp only [Measure.prod_prod]
    _ ≤ ∑ S ∈ I.powerset, (ENNReal.ofReal (2 * κl ^ m) * ν (G S) +
          ENNReal.ofReal (2 * (1 / 2) ^ (102 * m))) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (2 * κl ^ m) * ∑ S ∈ I.powerset, ν (G S) +
          ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (1 / 2) ^ (102 * m)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_powerset,
          hIcard, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * κl ^ m) * ν M0 + ENNReal.ofReal (2 ^ 101 * (1 / 2) ^ m) * ν M0 := by
        gcongr
    _ = ENNReal.ofReal (2 * κl ^ m + 2 ^ 101 * (1 / 2) ^ m) * ν M0 := by
        rw [← add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((2 + 2 ^ 101) * max κl (1 / 2) ^ m) * ν M0 := by
        gcongr
        nlinarith

end KPZIdentification.DZ.Brownian
