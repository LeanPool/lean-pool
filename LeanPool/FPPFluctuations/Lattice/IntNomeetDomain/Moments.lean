/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Minima
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Offers
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Probability
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! A polynomial tail scale for the difference of the two minima. The
prescribed upper path and coercive lower bound work for both domains. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

private theorem domain_union_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E₁ E₂ : Set Ω} {A J L D Z s x ρ τ σ : ℝ}
    (hA : 0 ≤ A) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hs : 1 ≤ s) (hx : 1 ≤ x) (hρs : 1 ≤ ρ * s) (hρτ : 2 * ρ ≤ τ) (hρσ : 2 * ρ ≤ σ)
    (hcard : D ≤ Z * s) (hncoef : (Z * J + A) * s * Real.exp (-(ρ * s)) ≤ 1)
    (hp₁ : P E₁ ≤ ENNReal.ofReal (A * Real.exp (-(τ * (L + s * x)))))
    (hp₂ : P E₂ ≤ ENNReal.ofReal (D * J * Real.exp (-(σ * (s * x))))) :
    P (E₁ ∪ E₂) ≤ ENNReal.ofReal (Real.exp (-x)) := by
  let w := s * x
  have hw := one_le_mul_of_one_le_of_one_le hs hx
  have hexp (c' : ℝ) (hh' : 2 * ρ ≤ c') :
      Real.exp (-(c' * w)) ≤ Real.exp (-(ρ * s)) * Real.exp (-x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right hh' (zero_le_one.trans hw)
    have h₂ := mul_le_mul_of_nonneg_left hx (mul_nonneg hρ (zero_le_one.trans hs))
    have h₃ := mul_le_mul_of_nonneg_right hρs (zero_le_one.trans hx)
    dsimp only [w] at *
    linarith only [h₁, h₂, h₃]
  have hbnd₁ : P E₁ ≤ ENNReal.ofReal (A * s * (Real.exp (-(ρ * s)) * Real.exp (-x))) := by
    refine hp₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by
      positivity)))
    · exact le_mul_of_one_le_right hA hs
    · exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left hL) hτ))).trans (hexp τ hρτ)
  have hbnd₂ : P E₂ ≤
      ENNReal.ofReal (Z * J * s * (Real.exp (-(ρ * s)) * Real.exp (-x))) := by
    refine hp₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (hexp σ hρσ)
      (Real.exp_nonneg _) (by positivity)))
    calc
      _ ≤ (Z * s) * J := mul_le_mul_of_nonneg_right hcard hJ
      _ = _ := by ring
  refine (measure_union_le _ _).trans ((add_le_add hbnd₁ hbnd₂).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh' := mul_le_mul_of_nonneg_right
    (show (Z * J + A) * s * Real.exp (-(ρ * s)) ≤ 1 by
      exact hncoef)
    (Real.exp_nonneg (-x))
  linarith only [hh']

theorem int_nomeet_domain_eventually_moment_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {C ξ κ : ℝ}
    (hC : 0 < C) (hξ : 0 < ξ) (hκ : 0 < κ)
    (hupper : ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
      scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (h M a b d e u v : ℝ) (hh : 0 < h) (hM : 0 ≤ M) (hab : a ≤ b) (huv : u ≤ v) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 →
      |intNomeetTilt μ n t γ| ≤ μ.val (pt2 0 1) - 4 * κ →
      ∀ δ : ℝ, δ ≤ 1 → ∀ c ∈ intNomeetLagWindow (scaleR μ (n : ℕ) t) δ,
        ∀ x : ℝ, 1 ≤ x →
          let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
          let K' := intNomeetCompetition μ n t γ h ξ M m (Icc a b) (Icc d e) (Icc u v)
          P {ω | x ^ 2 * (B * (n : ℕ)) < |(K'.U ω c).toReal - (K.U ω c).toReal|} ≤
            ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨A, τ, hA, hτ, hwalk⟩ := measure_walkCost_gt_le F hW.1
  obtain ⟨D, J, σ, hD, hJ, hσ, hlow⟩ := int_nomeet_measure_lower_bad F hW P hP μ hμ κ hκ
  let T : ℝ := 1 + m
  let V := μ.val (pt2 0 1)
  let H := μ.val (pt2 1 0)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hV : 0 ≤ V := apply_nonneg _ _
  have hH : 0 ≤ H := apply_nonneg _ _
  let b₀ := (2 * H + 2 * V + κ) * h + T + 3 * C + D
  let b₁ := A * (h + 2) + V * h + M * V * h + C * M * (|a| + |u|)
  let B := b₀ + b₁ + D + 1
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hb₁ : 0 ≤ b₁ := by dsimp [b₁]; positivity
  let ρ := min τ σ / 2
  have hρ : 0 < ρ := half_pos (lt_min hτ hσ)
  have hρτ : 2 * ρ ≤ τ := by dsimp [ρ]; linarith only [min_le_left τ σ]
  have hρσ : 2 * ρ ≤ σ := by dsimp [ρ]; linarith only [min_le_right τ σ]
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [int_nomeet_domain_eventually_length h hh,
    int_nomeet_domain_cast_tendsto.eventually_ge_atTop (4 / h),
    int_nomeet_domain_cast_tendsto.eventually_ge_atTop (1 / ρ),
    int_nomeet_eventually_exp_le_rpow hρ one_pos ((2 * T + 1) * J + A) 1 0]
    with n hn hnlarge hnρ hncoef t γ ht hβ δ hδ c hc x hx
  let s : ℝ := (n : ℕ)
  let N := intNomeetLength n h
  let q := scaleR μ s t
  let β := intNomeetTilt μ n t γ
  let ε := intNomeetPerturbation n
  let K (j : ℕ) := intNomeetCompetition μ n t γ h ξ M j (Icc a b) (Icc d e) (Icc u v)
  let D' := (K m).I₁
  have hs : 1 ≤ s := by change (1 : ℝ) ≤ (n : ℕ); exact_mod_cast n.pos
  have hs' := zero_lt_one.trans_le hs
  have hq : 0 < q := (scaleR_spec μ hs' t).1
  have hqinv := int_nomeet_scale_inv_le μ hs' t
  have hqlin : q ≤ C * s := (hupper n t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le hs (by linarith only [hξ])) hC.le)
  have hβ' : |β| ≤ V := by change |β| ≤ V - 4 * κ at hβ; linarith only [hβ, hκ]
  have hc' := int_nomeet_lag_abs_le hq.le hδ hc
  have hN : 2 ≤ N := by
    have hh' := (div_le_iff₀ hh).mp hnlarge
    have hhN : (2 : ℝ) ≤ N := by linarith only [hh', hn.1]
    exact_mod_cast hhN
  have hNup : (N : ℝ) ≤ h * s := hn.2
  have hA₀ : (intNomeetCutoff n ξ : ℝ) ≤ s := by
    change (intNomeetCutoff n ξ : ℝ) ≤ ((n : ℕ) : ℝ)
    exact_mod_cast int_nomeet_domain_cutoff_le n hξ.le
  have hdom (j : ℕ) (hj : j ≤ m) : (K j).I₁ ⊆ D' := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hm : (j : ℤ) ≤ m := by exact_mod_cast hj
    exact Finset.mem_Icc.mpr ⟨by linarith only [hi'.1, hm], by linarith only [hi'.2, hm]⟩
  have hcard : (D'.card : ℝ) ≤ (2 * T + 1) * s := by
    dsimp only [D', K, intNomeetCompetition, powCompetition]
    rw [← Int.natCast_add, int_nomeet_cutoff_card_real, Nat.cast_add]
    dsimp only [T]
    linarith only [hs, hA₀, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  have hiBound {i : ℤ} (hi : i ∈ D') : |(i : ℝ)| ≤ T * s := by
    have ha := abs_le.mpr (Finset.mem_Icc.mp hi)
    have ha' : |(i : ℝ)| ≤ (intNomeetCutoff n ξ : ℝ) + m := by exact_mod_cast ha
    dsimp only [T]
    linarith only [ha', hA₀, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  obtain ⟨π, hπ, hpath, hlen⟩ := exists_isStripWalk_isPath_length_le
    (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (N : ℤ))
    (show InStrip 0 N (vtx 0 0) from ⟨le_rfl, Int.natCast_nonneg N⟩)
    (show InStrip 0 N (vtx N 0) from ⟨Int.natCast_nonneg N, le_rfl⟩)
  have hlen' : (π.length : ℝ) ≤ (h + 2) * s := by
    have he : l1Norm (vtx N 0 - vtx 0 0) = N := by simp [l1Norm, vtx]
    rw [he] at hlen
    have hh' : (π.length : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hlen
    linarith only [hh', hs, hNup]
  let w := s * x
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le hs hx
  let E₁ := {ω : Config 1 | A * π.length + w < (walkCost ω π : ℝ)}
  let E₂ := {ω : Config 1 | ∃ i ∈ D', ∃ j : ℤ,
    (passageTime ω (vtx 0 i) (vtx N j) : ℝ) <
      μ.val (pt2 N ((j : ℝ) - i)) - κ * (N + |(j : ℝ) - i|) - D * (1 + w)}
  have hp₁ := hwalk P hP π hpath.isTrail w (zero_le_one.trans hw)
  have hp₂ := hlow D' N w (zero_le_one.trans hw)
  have hρs : 1 ≤ ρ * s := by
    have hh' := (div_le_iff₀ hρ).mp hnρ
    linarith only [hh']
  have hpBound := domain_union_exponential_tail P hA.le hJ.le (Nat.cast_nonneg π.length)
    (show 0 ≤ 2 * T + 1 by positivity) hρ.le hτ.le hs hx hρs hρτ hρσ hcard
    (by simpa only [Real.rpow_one, neg_zero, Real.rpow_zero] using hncoef) hp₁ hp₂
  refine (measure_mono ?_).trans hpBound
  intro ω hω
  by_contra hb
  have hb₁' : ω ∉ E₁ := fun he => hb (Or.inl he)
  have hb₂' : ω ∉ E₂ := fun he => hb (Or.inr he)
  let Lo := -(b₀ * s + D * w)
  let Hi := b₁ * s + w
  have hcost (i j : ℤ) (hi : i ∈ D') :
      μ.val (pt2 N ((j : ℝ) - i)) - κ * (N + |(j : ℝ) - i|) - D * (1 + w) ≤
        (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal := by
    refine (le_of_not_gt fun hf => hb₂' ⟨i, hi, j, hf⟩).trans ?_
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono (int_nomeet_stripTime_ne_top hN ω i j)
      (passageTime_le_stripTime 0 N ω (vtx 0 i) (vtx N j))
  have hl (j : ℕ) (hj : j ≤ m) : (Lo : EReal) ≤ (K j).U ω c := by
    have hhN := mul_le_mul_of_nonneg_left hNup (show 0 ≤ 2 * H + 2 * V + κ by positivity)
    have hqM : 0 ≤ q * M := mul_nonneg hq.le hM
    unfold StripCompetition.U
    refine le_min (int_nomeet_le_famMin hN ω _ _ _ _ ?_)
      (int_nomeet_le_famMin hN ω _ _ _ _ ?_)
    all_goals
      intro i hi y
      have hi' : i ∈ D' := hdom j hj (show i ∈ (K j).I₁ from hi)
      have hfree := hcost i y hi'
      have hnorm := int_nomeet_reduced_cost_coercive μ ht hβ hκ (Nat.cast_nonneg N) ((y : ℝ) - i)
      have hh := abs_le.mp (int_nomeet_perturbation_mul_le (hiBound hi') hT)
      have hpos := mul_nonneg hκ.le (abs_nonneg ((y : ℝ) - i))
      have hY := mul_nonneg hqM (Metric.infDist_nonneg (x := ((y : ℝ) - t * N) / q ^ 2) (s :=
        Icc u v))
      have hTs := mul_le_mul_of_nonneg_left hs hT
      have hDs := mul_le_mul_of_nonneg_left hs hD.le
      simp only [K, intNomeetCompetition, powCompetition]
      dsimp only [Lo, b₀]
    · have hI := mul_nonneg hqM (Metric.infDist_nonneg (x := (i : ℝ) / q ^ 2) (s := Icc a b))
      linarith only [hhN, hfree, hnorm, hh.1, hpos, hY, hI, hTs, hDs, hqlin,
        show 0 ≤ C * s by positivity]
    · have hI := mul_nonneg hqM (Metric.infDist_nonneg (x := (i : ℝ) / q ^ 2) (s := Icc d e))
      linarith only [hhN, hfree, hnorm, hh.2, hpos, hY, hI, hTs, hDs, hqlin, (abs_le.mp hc').1]
  have hu (j : ℕ) : (K j).U ω c ≤ (Hi : EReal) := by
    have h0 : 0 ∈ (K j).I₁ := by
      have hh' : (0 : ℤ) ≤ (intNomeetCutoff n ξ : ℤ) + j := by positivity
      exact Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hh', hh'⟩
    refine (min_le_left _ _).trans ((int_nomeet_famMin_le hN ω _ _ _ h0 0).trans
      (EReal.coe_le_coe_iff.mpr ?_))
    have hw' := ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 N ω π hπ)
    rw [ENNReal.coe_toReal] at hw'
    have hcost' : (walkCost ω π : ℝ) ≤ A * π.length + w := le_of_not_gt hb₁'
    have htN : |t * N| ≤ h * s := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
      exact (mul_le_of_le_one_left (Nat.cast_nonneg N) ht).trans hNup
    have hlin : β * (t * N) ≤ V * (h * s) := (le_abs_self (β * (t * N))).trans (by
      rw [abs_mul]
      exact mul_le_mul hβ' htN (abs_nonneg _) hV)
    have hpenI := (int_nomeet_penalty_bounds (x := 0) hq hM hab).2
    have hpenY := (int_nomeet_penalty_bounds (x := -(t * N)) hq hM huv).2
    have hqi : M * |-(t * N)| / q ≤ M * V * (h * s) := by
      rw [abs_neg, div_eq_mul_inv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left htN hM) hqinv
        (inv_nonneg.mpr hq.le) (by positivity)).trans_eq (by ring)
    simp only [abs_zero, mul_zero, zero_div, zero_add] at hpenI
    simp only [K, intNomeetCompetition, powCompetition, Int.cast_zero, mul_zero, zero_div,
      zero_add, add_zero, zero_sub, mul_neg, sub_neg_eq_add]
    change q * M * Metric.infDist 0 (Icc a b) +
      (stripTime 0 N ω (vtx 0 0) (vtx N 0)).toReal +
      (-(N : ℝ) * slopeCost μ t + β * (t * N) +
        q * M * Metric.infDist (-(t * N) / q ^ 2) (Icc u v)) ≤ b₁ * s + w
    have hshape : 0 ≤ (N : ℝ) * slopeCost μ t :=
      mul_nonneg (Nat.cast_nonneg N) (apply_nonneg μ.val (pt2 1 t))
    dsimp only [b₁]
    linarith only [hw', hcost', mul_le_mul_of_nonneg_left hlen' hA.le, hlin, hpenI, hpenY, hqi,
      mul_le_mul_of_nonneg_right hqlin (show 0 ≤ M * (|a| + |u|) by positivity),
      hshape]
  have hreal (j : ℕ) (hj : j ≤ m) :
      Lo ≤ ((K j).U ω c).toReal ∧ ((K j).U ω c).toReal ≤ Hi := by
    constructor
    · simpa only [EReal.toReal_coe] using
        EReal.toReal_le_toReal (hl j hj) (EReal.coe_ne_bot _)
          (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hu j))
    · simpa only [EReal.toReal_coe] using
        EReal.toReal_le_toReal (hu j) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hl j hj))
          (EReal.coe_ne_top _)
  have hdiff : |((K m).U ω c).toReal - ((K 0).U ω c).toReal| ≤ Hi - Lo :=
    abs_le.mpr ⟨by linarith only [(hreal m le_rfl).1, (hreal 0 (Nat.zero_le m)).2],
      by linarith only [(hreal m le_rfl).2, (hreal 0 (Nat.zero_le m)).1]⟩
  have hdiff' : Hi - Lo ≤ x ^ 2 * (B * s) := by
    have hsx := le_mul_of_one_le_right hs'.le hx
    dsimp only [Hi, Lo, B, w] at *
    calc
      _ ≤ (b₀ + b₁ + D + 1) * (s * x) := by
        linarith only [mul_le_mul_of_nonneg_left hsx hb₀, mul_le_mul_of_nonneg_left hsx hb₁]
      _ ≤ _ := by
        have hx' : x ≤ x ^ 2 := by
          simpa only [pow_one] using (pow_le_pow_right₀ hx (show (1 : ℕ) ≤ 2 by decide))
        have hh' := mul_le_mul_of_nonneg_left hx' (show 0 ≤ (b₀ + b₁ + D + 1) * s by positivity)
        linarith only [hh']
  exact (not_lt_of_ge (hdiff.trans hdiff')) hω

end FPPLattice
