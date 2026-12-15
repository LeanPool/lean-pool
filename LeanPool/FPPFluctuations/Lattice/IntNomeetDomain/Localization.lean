/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Minima
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Offers
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Probability
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! On a common high-probability event, the added starts have costs above
the rounded-chord competitor throughout the physical lag window. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

private theorem domain_rounded_endpoint {n N l : ℕ} {h t : ℝ}
    (hs : (1 : ℝ) ≤ n) (hl₁ : h + 1 ≤ l) (ht : |t| ≤ 1)
    (hNup : (N : ℝ) ≤ h * n) :
    let J := Finset.Icc (-((l * n : ℕ) : ℤ)) ((l * n : ℕ) : ℤ)
    let j₀ := round (t * N)
    (∀ j : ℤ, j ∈ J ↔ |(j : ℝ)| ≤ (l : ℝ) * n) ∧
      |(j₀ : ℝ) - t * N| ≤ 1 / 2 ∧ j₀ ∈ J ∧ (J.card : ℝ) ≤ (2 * l + 1) * n := by
  intro J j₀
  let s : ℝ := n
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hjBound (j : ℤ) : j ∈ J ↔ |(j : ℝ)| ≤ (l : ℝ) * s := by
    rw [Finset.mem_Icc, ← abs_le]
    rw [← Int.cast_abs, ← Nat.cast_mul, ← Int.cast_natCast]
    exact Int.cast_le.symm
  have hround : |(j₀ : ℝ) - t * N| ≤ 1 / 2 :=
    (abs_sub_comm _ _).trans_le (abs_sub_round _)
  have hj₀ : j₀ ∈ J := by
    apply (hjBound j₀).mpr
    have hh' := abs_add_le ((j₀ : ℝ) - t * N) (t * N)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hN₀] at hh'
    have hls := mul_le_mul_of_nonneg_right hl₁ (zero_le_one.trans hs)
    linarith only [hh', hround, hNup, hls, hs, mul_le_of_le_one_left hN₀ ht]
  have hcardJ : (J.card : ℝ) ≤ (2 * l + 1) * s := by
    change ((Finset.Icc (-((l * n : ℕ) : ℤ)) ((l * n : ℕ) : ℤ)).card : ℝ) ≤ _
    rw [int_nomeet_cutoff_card_real, Nat.cast_mul]
    linarith only [hs]
  exact ⟨hjBound, hround, hj₀, hcardJ⟩

private theorem domain_three_exceptions (P : Measure (Config 1)) {E₁ E₂ E₃ : Set (Config 1)}
    {q : ℝ} (hq : 0 ≤ q) (hp₁ : P E₁ ≤ ENNReal.ofReal q) (hp₂ : P E₂ ≤ ENNReal.ofReal q)
    (hp₃ : P E₃ ≤ ENNReal.ofReal q) :
    P (toMeasurable P ((E₁ ∪ E₂) ∪ E₃)) ≤ ENNReal.ofReal (3 * q) := by
  rw [measure_toMeasurable]
  calc
    _ ≤ P E₁ + P E₂ + P E₃ :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (q) + ENNReal.ofReal (q) + ENNReal.ofReal (q) :=
      add_le_add (add_le_add hp₁ hp₂) hp₃
    _ = _ := by
      rw [← ENNReal.ofReal_add hq hq,
        ← ENNReal.ofReal_add (add_nonneg hq hq) hq]
      congr 1
      ring

private theorem domain_eventually_sublinear {U r : ℝ} (hr : r < 1) :
    ∀ᶠ n : ℕ+ in atTop, U * ((n : ℕ) : ℝ) ^ r ≤ (n : ℕ) := by
  have hsmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp
    int_nomeet_domain_cast_tendsto).const_mul U
  filter_upwards [(tendsto_order.1 hsmall).2 1 (by simpa only [mul_zero] using
    (one_pos : (0 : ℝ) < 1))] with n hn
  have hn' : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  change U * ((n : ℕ) : ℝ) ^ (-(1 - r)) < 1 at hn
  rw [show -(1 - r) = r - 1 by ring, Real.rpow_sub hn', Real.rpow_one, ← mul_div_assoc] at hn
  exact (by simpa only [one_mul] using (div_lt_iff₀ hn').mp hn : U * ((n : ℕ) : ℝ) ^ r < _).le

private theorem domain_reference_cost (μ : PtNorm 1) {N : ℕ} {ω : Config 1}
    {s t β M C a b u v L S η r : ℝ} (hs : 1 ≤ s) (hNpos : 0 < N)
    (hM₀ : 0 ≤ M) (hab : a ≤ b) (huv : u ≤ v) (hS : 0 ≤ S)
    (hηle : η ≤ r) (hsr : 1 ≤ s ^ r) :
    let V := μ.1 (pt2 0 1)
    let q := scaleR μ s t
    let j₀ := round (t * N)
    let U := L + S + V + M * V / 2 + C * M * (|a| + |u|)
    |β| ≤ V → 0 < q → q ≤ C * s ^ r → |(j₀ : ℝ) - t * N| ≤ 1 / 2 →
    (passageTime ω (vtx 0 0) (vtx N j₀) : ℝ) - μ.1 (pt2 N j₀) ≤ L * s ^ r →
    (stripTime 0 N ω (vtx 0 0) (vtx N j₀)).toReal ≤
      (passageTime ω (vtx 0 0) (vtx N j₀) : ℝ) + S * s ^ η →
    q * M * Metric.infDist 0 (Icc a b) + (stripTime 0 N ω (vtx 0 0) (vtx N j₀)).toReal +
      (-(N : ℝ) * slopeCost μ t - β * ((j₀ : ℝ) - t * N) +
        q * M * Metric.infDist (((j₀ : ℝ) - t * N) / q ^ 2) (Icc u v)) ≤ U * s ^ r := by
  intro V q j₀ U hβ hq hqsmall hround hn₀' hW
  have hV : 0 ≤ V := apply_nonneg _ _
  have hnorm := int_nomeet_rounded_norm_upper μ hNpos t
  have hpen₁ := (int_nomeet_penalty_bounds (x := 0) hq hM₀ hab).2
  have hpen₂ := (int_nomeet_penalty_bounds (x := (j₀ : ℝ) - t * N) hq hM₀ huv).2
  have hqinv := int_nomeet_scale_inv_le μ (zero_lt_one.trans_le hs) t
  have hpt : M * |(j₀ : ℝ) - t * N| / q ≤ M * V / 2 := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hround hM₀) hqinv
      (inv_nonneg.mpr hq.le) (by positivity)
    linarith only [h]
  have hlin : -β * ((j₀ : ℝ) - t * N) ≤ V / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact (mul_le_mul hβ hround (abs_nonneg _) hV).trans_eq (by ring)
  have hηr : s ^ η ≤ s ^ r := Real.rpow_le_rpow_of_exponent_le hs hηle
  simp only [abs_zero, mul_zero, zero_div, zero_add] at hpen₁
  dsimp only [U]
  linarith only [hn₀', hW, hnorm, hpen₁, hpen₂, hpt, hlin,
    mul_le_mul_of_nonneg_left hηr hS,
    mul_le_mul_of_nonneg_right hqsmall (show 0 ≤ M * (|a| + |u|) by positivity),
    mul_le_mul_of_nonneg_left hsr (show 0 ≤ V + M * V / 2 by positivity)]

theorem int_nomeet_domain_eventually_eq
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hS : StrictConvex ℝ {x : Pt 1 | μ.1 x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) {C ξ κ : ℝ}
    (hC : 0 < C) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6) (hκ : 0 < κ)
    (hupper : ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
      scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (h M a b d e u v p : ℝ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v) (m : ℕ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
      |intNomeetTilt μ n t γ| ≤ μ.1 (pt2 0 1) - 4 * κ →
      ∃ E : Set (Config 1), MeasurableSet E ∧
        P E ≤ ENNReal.ofReal (3 * ((n : ℕ) : ℝ) ^ (-p)) ∧
        ∀ ω ∉ E, ∀ δ : ℝ, δ ≤ 1 → ∀ c ∈ intNomeetLagWindow (scaleR μ (n : ℕ) t) δ,
          (intNomeetCompetition μ n t γ h ξ M m (Icc a b) (Icc d e) (Icc u v)).U ω c =
            (intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)).U ω c := by
  let η := ξ / 4
  let r := 1 / 2 + η
  let T : ℝ := 1 + m
  let V := μ.1 (pt2 0 1)
  let H := μ.1 (pt2 1 0)
  have hη : 0 < η := by dsimp [η]; positivity
  have hr : r < 1 := by dsimp [r, η]; linarith only [hξ']
  have hM₀ : 0 ≤ M := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hV : 0 ≤ V := apply_nonneg _ _
  have hH : 0 ≤ H := apply_nonneg _ _
  obtain ⟨B, A, τ, hB, hA, hτ, hfar⟩ :=
    int_nomeet_measure_lower_bad F hW P hP μ hμ κ hκ
  let Kfar := (2 * H + 2 * V + κ) * h + 2 * B + T + 3 * C
  obtain ⟨l, hl⟩ := exists_nat_gt (max (2 * h + 1) (T + (Kfar + 1) / (3 * κ)))
  have hl₁ : 2 * h + 1 ≤ (l : ℝ) := (le_max_left _ _).trans hl.le
  have hl₂ : Kfar + 1 ≤ 3 * κ * ((l : ℝ) - T) := by
    have hh' := (le_max_right (2 * h + 1) (T + (Kfar + 1) / (3 * κ))).trans hl.le
    have hdiv : (Kfar + 1) / (3 * κ) ≤ (l : ℝ) - T := by linarith only [hh']
    simpa only [mul_comm (3 * κ)] using (div_le_iff₀ (by positivity : 0 < 3 * κ)).mp hdiv
  obtain ⟨L, hL, hnear⟩ := int_nomeet_eventually_free_rectangle F hW P hP μ hμ
    (h + T + l) η (by positivity) hη
  obtain ⟨S, hS', hstrip⟩ := int_nomeet_eventually_strip_rounded F hW P hP μ hμ hS hC1 h η hh hη p
  let U := L + S + V + M * V / 2 + C * M * (|a| + |u|)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let R := max (max |a| |b|) (max |d| |e|)
  let Z := U + L + (2 * h + 3 + M * R) * C + T
  have hZ : 0 ≤ Z := by dsimp [Z, R]; positivity
  have hpot := int_nomeet_domain_eventually_penalty μ hξ hξ' hupper Z hZ
  have hsmall' := domain_eventually_sublinear (U := U) hr
  filter_upwards [int_nomeet_domain_eventually_length h hh, hnear, hstrip, hpot, hsmall',
    int_nomeet_domain_cast_tendsto.eventually_ge_atTop (4 / h),
    int_nomeet_eventually_exp_le_rpow one_pos hη ((2 * T + 1) * (2 * l + 1)) 2 p,
    int_nomeet_eventually_exp_le_rpow hτ one_pos ((2 * T + 1) * A) 1 p]
    with n hn hnear' hstrip' hpot' hsmalln hnlarge hprob₁ hprob₂ t γ ht hγ hb
  let s : ℝ := (n : ℕ)
  let q := scaleR μ s t
  let β := intNomeetTilt μ n t γ
  let N := intNomeetLength n h
  let A₀ := intNomeetCutoff n ξ
  let D := Finset.Icc (-(A₀ : ℤ)) (A₀ : ℤ)
  let D' := Finset.Icc (-((A₀ : ℤ) + (m : ℤ))) ((A₀ : ℤ) + (m : ℤ))
  let J := Finset.Icc (-(l * (n : ℕ) : ℕ) : ℤ) (l * (n : ℕ) : ℕ)
  let j₀ : ℤ := round (t * N)
  have hs : 1 ≤ s := by change (1 : ℝ) ≤ (n : ℕ); exact_mod_cast n.pos
  have hs' := zero_lt_one.trans_le hs
  have hr' : 0 ≤ r := by dsimp [r]; positivity
  have hsr : 1 ≤ s ^ r := Real.one_le_rpow hs hr'
  have hq : 0 < q := (scaleR_spec μ hs' t).1
  have hqsmall : q ≤ C * s ^ r := (hupper n t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs (by dsimp [r, η]; linarith only [hξ])) hC.le)
  have hqlin : q ≤ C * s := hqsmall.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le hs hr.le) hC.le)
  have hβ : |β| ≤ V := by change |β| ≤ V - 4 * κ at hb; linarith only [hb, hκ]
  have hN : 2 ≤ N := by
    have hh' := (div_le_iff₀ hh).mp hnlarge
    have h : (2 : ℝ) ≤ N := by linarith only [hh', hn.1]
    exact_mod_cast h
  have hNpos : 0 < N := by omega
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNup : (N : ℝ) ≤ h * s := hn.2
  have hDs : D ⊆ D' := by
    intro i hi
    have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg _
    have hi' := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by linarith only [hi'.1, hm], by linarith only [hi'.2, hm]⟩
  have h0 : 0 ∈ D := Finset.mem_Icc.mpr
    ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩
  have hA₀ : (A₀ : ℝ) ≤ s := by
    change (intNomeetCutoff n ξ : ℝ) ≤ ((n : ℕ) : ℝ)
    exact_mod_cast int_nomeet_domain_cutoff_le n hξ.le
  have hiBound {i : ℤ} (hi : i ∈ D') : |(i : ℝ)| ≤ T * s := by
    have ha := abs_le.mpr (Finset.mem_Icc.mp hi)
    have ha' : |(i : ℝ)| ≤ (A₀ : ℝ) + m := by exact_mod_cast ha
    dsimp only [T]
    linarith only [ha', hA₀, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  have hlh : h + 1 ≤ (l : ℝ) := by linarith only [hl₁, hh]
  obtain ⟨hjBound, hround, hj₀, hcardJ⟩ := domain_rounded_endpoint hs hlh ht hNup
  have hcardD : (D'.card : ℝ) ≤ (2 * T + 1) * s := by
    change ((Finset.Icc (-((A₀ : ℤ) + (m : ℤ))) ((A₀ : ℤ) + (m : ℤ))).card : ℝ) ≤ _
    rw [← Int.natCast_add, int_nomeet_cutoff_card_real, Nat.cast_add]
    dsimp only [T]
    linarith only [hA₀, hs, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  let E₁ := {ω : Config 1 | ∃ i ∈ D', ∃ j ∈ J, L * s ^ r <
    |(passageTime ω (vtx 0 i) (vtx N j) : ℝ) - μ.1 (pt2 N ((j : ℝ) - i))|}
  let E₂ := {ω : Config 1 | ∃ i ∈ D', ∃ j : ℤ,
    (passageTime ω (vtx 0 i) (vtx N j) : ℝ) <
      μ.1 (pt2 N ((j : ℝ) - i)) - κ * (N + |(j : ℝ) - i|) - B * (1 + s)}
  let E₃ := {ω : Config 1 | (passageTime ω (vtx 0 0) (vtx N j₀) : ℝ) + S * s ^ η <
    (stripTime 0 N ω (vtx 0 0) (vtx N j₀)).toReal}
  have hp₁ : P E₁ ≤ ENNReal.ofReal (s ^ (-p)) := by
    refine (hnear' N D' J hNpos (fun i hi j hj => ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
    · linarith only [hNup, hiBound hi, (hjBound j).mp hj]
    · have hmul := mul_le_mul hcardD hcardJ (Nat.cast_nonneg J.card : 0 ≤ (J.card : ℝ))
        (by positivity)
      change ((2 * T + 1) * (2 * (l : ℝ) + 1)) * s ^ (2 : ℝ) *
        Real.exp (-(1 * s ^ η)) ≤ _ at hprob₁
      rw [Real.rpow_two, one_mul] at hprob₁
      exact (mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)).trans
        (by linear_combination hprob₁)
  have hp₂ : P E₂ ≤ ENNReal.ofReal (s ^ (-p)) := by
    refine (hfar D' N s hs'.le).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Real.rpow_one] at hprob₂
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardD hA.le)
      (Real.exp_nonneg _)).trans (by linear_combination hprob₂)
  have hp₃ : P E₃ ≤ ENNReal.ofReal (s ^ (-p)) := hstrip' t ht
  let E := toMeasurable P ((E₁ ∪ E₂) ∪ E₃)
  have hsubE := subset_toMeasurable P ((E₁ ∪ E₂) ∪ E₃)
  refine ⟨E, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · exact domain_three_exceptions P (by positivity) hp₁ hp₂ hp₃
  intro ω hω δ hδ c hc
  have hn₁ : ω ∉ E₁ := fun he => hω (hsubE (Or.inl (Or.inl he)))
  have hn₂ : ω ∉ E₂ := fun he => hω (hsubE (Or.inl (Or.inr he)))
  have hn₃ : ω ∉ E₃ := fun he => hω (hsubE (Or.inr he))
  have hc' := int_nomeet_lag_abs_le hq.le hδ hc
  let G (I : Set ℝ) (ε l : ℝ) (i : ℤ) :=
    β * i + q * M * Metric.infDist ((i : ℝ) / q ^ 2) I + ε * i + l
  let F' (j : ℤ) := -(N : ℝ) * slopeCost μ t - β * ((j : ℝ) - t * N) +
      q * M * Metric.infDist (((j : ℝ) - t * N) / q ^ 2) (Icc u v)
  let W (i j : ℤ) := (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal
  let ε := intNomeetPerturbation n
  have hg (i j : ℤ) : (passageTime ω (vtx 0 i) (vtx N j) : ℝ) ≤ W i j := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono (int_nomeet_stripTime_ne_top hN ω i j)
      (passageTime_le_stripTime 0 N ω (vtx 0 i) (vtx N j))
  have hwinner : G (Icc a b) ε 0 0 + W 0 j₀ + F' j₀ ≤ U * s ^ r := by
    have hn₀ := (le_abs_self _).trans
      (le_of_not_gt (fun hf => hn₁ ⟨0, hDs h0, j₀, hj₀, hf⟩))
    rw [Int.cast_zero, sub_zero] at hn₀
    have hW : W 0 j₀ ≤ (passageTime ω (vtx 0 0) (vtx N j₀) : ℝ) + S * s ^ η :=
      le_of_not_gt hn₃
    simpa only [G, W, F', Int.cast_zero, mul_zero, zero_div, zero_add, add_zero] using
      domain_reference_cost μ hs hNpos hM₀ hab huv hS'.le
        (by dsimp [r]; linarith) hsr hβ hq hqsmall hround hn₀ hW
  have hloser (I : Set ℝ) (ε' lag : ℝ) (i j : ℤ) (hi : i ∈ D') (hi' : i ∉ D)
      (hp : T * (-1) ≤ ε' * i) (hlag : -(3 * q) ≤ lag)
      (hpen : M * (A₀ : ℝ) / q - q * M * R ≤
        q * M * Metric.infDist ((i : ℝ) / q ^ 2) I) :
      U * s ^ r ≤ G I ε' lag i + W i j + F' j := by
    have hpenY : 0 ≤ q * M * Metric.infDist (((j : ℝ) - t * N) / q ^ 2) (Icc u v) :=
      mul_nonneg (mul_nonneg hq.le hM₀) Metric.infDist_nonneg
    by_cases hj : j ∈ J
    · have hfree := (neg_le_abs _).trans (le_of_not_gt (fun hf => hn₁ ⟨i, hi, j, hj, hf⟩))
      have hnorm := int_nomeet_reduced_norm_lower μ n N hNpos t γ hγ ((j : ℝ) - i)
      have hd : (N : ℝ) / s ≤ h := (div_le_iff₀ hs').mpr hNup
      have hnd := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * q by positivity)
      have ha : Z * s ^ r ≤ (A₀ : ℝ) / q := hpot' t ht
      have ha' : (A₀ : ℝ) / q ≤ M * (A₀ : ℝ) / q := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      have hqr := mul_le_mul_of_nonneg_right hqsmall
        (show 0 ≤ 2 * h + 3 + M * R by dsimp [R]; positivity)
      have hTs := mul_le_mul_of_nonneg_left hsr hT
      dsimp only [G, F', Z]
      linarith only [hfree, hg i j, hnorm, hnd, ha, ha', hp, hlag, hpen, hpenY, hqr, hTs]
    · have hfree := le_of_not_gt (fun hf => hn₂ ⟨i, hi, j, hf⟩)
      have hnorm := int_nomeet_reduced_cost_coercive μ ht hb hκ hN₀ ((j : ℝ) - i)
      have hj' : (l : ℝ) * s ≤ |(j : ℝ)| := le_of_lt (lt_of_not_ge (fun h => hj ((hjBound j).mpr
        h)))
      have hdiff : ((l : ℝ) - T) * s ≤ |(j : ℝ) - i| := by
        linarith only [hj', hiBound hi, abs_sub_abs_le_abs_sub (j : ℝ) (i : ℝ)]
      have hh₁ := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 3 * κ)
      have hh₂ := mul_le_mul_of_nonneg_right hl₂ hs'.le
      have hN' := mul_le_mul_of_nonneg_left hNup (show 0 ≤ 2 * H + 2 * V + κ by positivity)
      have hB' : B * (1 + s) ≤ 2 * B * s := by
        linarith only [mul_le_mul_of_nonneg_left hs hB.le]
      have hTi := mul_le_mul_of_nonneg_left hs hT
      have hnpen : 0 ≤ q * M * Metric.infDist ((i : ℝ) / q ^ 2) I :=
        mul_nonneg (mul_nonneg hq.le hM₀) Metric.infDist_nonneg
      dsimp only [G, F', Kfar] at *
      linarith only [hsmalln, hfree, hg i j, hnorm, hh₁, hh₂, hN', hB', hTi, hqlin,
        hp, hlag, hnpen, hpenY]
  have hpOuter {i : ℤ} (hi : i ∉ D) {x y : ℝ} (hxy : x ≤ y) (hR : max |x| |y| ≤ R) :
      M * (A₀ : ℝ) / q - q * M * R ≤
        q * M * Metric.infDist ((i : ℝ) / q ^ 2) (Icc x y) := by
    have ha : (A₀ : ℝ) ≤ |(i : ℝ)| := by
      exact_mod_cast le_of_lt (lt_of_not_ge (fun h => hi (Finset.mem_Icc.mpr (abs_le.mp h))))
    have hb' := (int_nomeet_penalty_bounds (x := (i : ℝ)) hq hM₀ hxy).1
    have hD₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hM₀) hq.le
    have hD₂ := mul_le_mul_of_nonneg_left hR (mul_nonneg hq.le hM₀)
    linarith only [hb', hD₁, hD₂]
  suffices heq : min (famMin N ω D' (G (Icc a b) ε 0) F') (famMin N ω D' (G (Icc d e) (-ε) c) F') =
    min (famMin N ω D (G (Icc a b) ε 0) F') (famMin N ω D (G (Icc d e) (-ε) c) F') by
    simpa only [intNomeetCompetition, StripCompetition.U, powCompetition, G, F', ε, β, q,
      s, N, D, D', A₀, Int.cast_zero, Int.natCast_zero, add_zero, neg_mul, sub_eq_add_neg] using heq
  refine int_nomeet_min_eq_of_outer hN ω hDs _ _ _ (U * s ^ r) ?_ ?_
  · exact (min_le_left _ _).trans ((int_nomeet_famMin_le hN ω D _ _ h0 j₀).trans
      (EReal.coe_le_coe_iff.mpr hwinner))
  · intro i hi hi' j
    have hh' := abs_le.mp (int_nomeet_perturbation_mul_le (hiBound hi) hT)
    exact ⟨hloser (Icc a b) ε 0 i j hi hi' (by linarith only [hh'.1])
      (neg_nonpos.mpr (by positivity))
      (hpOuter hi' hab (le_max_left _ _)),
      hloser (Icc d e) (-ε) c i j hi hi' (by linarith only [hh'.2]) (abs_le.mp hc').1
        (hpOuter hi' hde (le_max_right _ _))⟩

end FPPLattice
