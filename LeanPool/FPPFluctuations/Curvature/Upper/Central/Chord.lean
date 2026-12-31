/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Pair.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.TestWalk
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.FieldSimp

/-! A sublinear upper quantile on a long rounded chord (pl:1182–1185). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice Filter MeasureTheory
  ProbabilityTheory Set
open scoped NNReal ENNReal Topology

private theorem upper_central_reduced_chord_le (μ : PtNorm 1) {t p Q r B : ℝ}
    (hQ : 1 ≤ Q) (hp : |p| ≤ μ.val (pt2 0 1)) (s : ℕ) (k : ℤ) (hs : 1 ≤ s)
    (hk : |(k : ℝ) - t * s| ≤ 2)
    (hr : |r - s * slopeCost μ ((k : ℝ) / s)| ≤ B * Q) :
    (r - upperForm μ t p (point (vtx s k))) / Q ≤ B + 4 * μ.val (pt2 0 1) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast zero_lt_one.trans_le hs
  have hm : 0 ≤ μ.val (pt2 0 1) := apply_nonneg _ _
  have hL := abs_slopeCost_sub_le μ ((k : ℝ) / s) t
  rw [show (k : ℝ) / s - t = ((k : ℝ) - t * s) / s by field_simp, abs_div, abs_of_pos hs'] at hL
  have hL' := mul_le_mul_of_nonneg_right hL hs'.le
  rw [mul_assoc, div_mul_cancel₀ _ hs'.ne'] at hL'
  have hshape := (mul_le_mul_of_nonneg_right (le_abs_self
    (slopeCost μ ((k : ℝ) / s) - slopeCost μ t)) hs'.le).trans (hL'.trans
      (mul_le_mul_of_nonneg_left hk hm))
  have hsec : -(p * ((k : ℝ) - t * s)) ≤ μ.val (pt2 0 1) * 2 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hp hk (abs_nonneg _) hm
  rw [upper_local_form_eq_scLinear, div_le_iff₀ (zero_lt_one.trans_le hQ)]
  have he : scLinear μ t p (vtx s k) = (s : ℝ) * slopeCost μ t + p * ((k : ℝ) - t * s) := by
    change ((s : ℤ) : ℝ) * slopeCost μ t + p * ((k : ℝ) - t * ((s : ℤ) : ℝ)) = _
    rw [Int.cast_natCast]
  rw [he]
  nlinarith only [(le_abs_self _).trans hr, hshape, hsec,
    mul_le_mul_of_nonneg_left hQ (show 0 ≤ 4 * μ.val (pt2 0 1) by positivity)]

private theorem upper_central_support_box {v : Vertex 1} (γ : (latticeGraph 1).Walk 0 v)
    {n : ℕ} (hγ : γ.length ≤ n ^ 2) (q : Vertex 1) (hq : q ∈ γ.support) :
    |(q.1 : ℝ)| ≤ (n : ℝ) ^ (2 : ℝ) ∧ |(q.2 0 : ℝ)| ≤ (n : ℝ) ^ (2 : ℝ) := by
  have hnorm := norm_point_sub_le_length_of_mem γ hq
  rw [point_zero, sub_zero] at hnorm
  have hlen : (γ.length : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact_mod_cast hγ
  have h₁ := WithLp.norm_fst_le ℝ (point q)
  have h₂ := (PiLp.norm_apply_le (point q).snd 0).trans (WithLp.norm_snd_le ℝ (point q))
  simp only [point_fst, point_snd, transversePoint_apply, Real.norm_eq_abs] at h₁ h₂
  exact ⟨h₁.trans (hnorm.trans hlen), h₂.trans (hnorm.trans hlen)⟩

theorem upper_central_chord (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (Cw : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∃ n₀ : ℕ, ∀ (n : ℕ) (Z x t : ℝ) (σ : ℤ) (N : ℕ),
      let Q := envelopeB μ ρ Z n t
      let w := upperWidth μ ρ Z n t
      let p := upperSecant μ ρ Z n t
      let Λ := 1 + (σ : ℝ) * t
      let k : ℤ := ⌊t * N / Λ⌋
      n₀ ≤ n → 1 ≤ n → 1 ≤ Z → 1 ≤ x → |t| ≤ 1 → |σ| ≤ 1 → 1 ≤ Λ → Λ ≤ 2 →
      2 ≤ N → (N : ℝ) / (Λ * n) ≤ 2 * r →
      1 ≤ Q → 1 ≤ w → w ≤ Cw * n → |p| + Q / w ≤ μ.val (pt2 0 1) →
      Z ^ 2 * w ≤ Q ^ 2 →
      UpperTailProfile P μ ρ 1 x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      P {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (corVtx σ N k),
        ((walkCost ω γ : ℝ) - upperForm μ t p (point (corVtx σ N k))) / Q ≤ B * r ^ (1 - ρ / 2) ∧
        ∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (n : ℝ) ^ (2 : ℝ) ∧ |(q.2 0 : ℝ)| ≤ (n : ℝ) ^ (2 : ℝ)} ≤
        ENNReal.ofReal ε := by
  obtain ⟨C, hC, hpair⟩ := measure_pair_error_gt_le F hF P hP μ hμ ρ hρ hρ' 3 1 zero_lt_one
  obtain ⟨v, hv, hve⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually_lt_const (half_pos
      hε))).exists
  obtain ⟨a, a', D, ha, ha', hD, hcheap⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hF.assumptionW.2
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let γ := 1 - ρ / 2
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith only [hρ']
  have hγ₁ : γ ≤ 1 := by dsimp [γ]; linarith only [hρ]
  let B₀ := 9 * C * v ^ 2
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  refine ⟨B₀ + 4 * V, by positivity, ?_⟩
  intro r hr
  let M := 2 * r + 1
  let R := B₀ * r ^ γ
  have hrγ : 1 ≤ r ^ γ := Real.one_le_rpow hr hγ
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hr]
  have hR : 0 ≤ R := mul_nonneg hB₀.le (zero_le_one.trans hrγ)
  let B := R + 4 * V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBr : B ≤ (B₀ + 4 * V) * r ^ γ := by
    dsimp only [B, R]
    rw [add_mul]
    exact add_le_add_right (le_mul_of_one_le_right (show 0 ≤ 4 * V by positivity) hrγ) _
  let T := B * V * Cw + M * (slopeCost μ 0 + V) + 2 * V
  have hcheaplim : Tendsto (fun n : ℕ => D * Real.exp (-(a' * (n : ℝ)))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha'))
    simpa only [mul_zero, Function.comp_apply] using hl.const_mul D
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hcheaplim.eventually_lt_const (half_pos hε)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (T / a)))
  refine ⟨n₀, ?_⟩
  intro n Z x t σ N Q w p Λ k hnn hn hZ hx ht hσ hΛ₁ hΛ₂ hN hHN hQ hw hwu hp hsq hprof
  obtain ⟨s, hsEq, hs, hk, hsN⟩ := upper_tight_test_coordinates hn ht hσ hΛ₁ hΛ₂ hN hHN
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn₁
  have hks : |(k : ℝ)| ≤ 3 * s := by
    have hh := abs_add_le ((k : ℝ) - t * s) (t * s)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hs₀.le] at hh
    linarith only [hh, hk, hs₁, mul_le_mul_of_nonneg_right ht hs₀.le]
  have hsM : (s : ℝ) ≤ M * n := (div_le_iff₀ hnpos).mp hsN
  have hr₀ : 0 ≤ (s : ℝ) / n := by positivity
  have hpM : M ^ γ ≤ 3 * r ^ γ := by
    calc
      M ^ γ ≤ (3 * r) ^ γ :=
        Real.rpow_le_rpow (zero_le_one.trans hM) (by dsimp [M]; linarith only [hr]) hγ
      _ = 3 ^ γ * r ^ γ := Real.mul_rpow (by norm_num) (zero_le_one.trans hr)
      _ ≤ 3 * r ^ γ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγ₁)
        (zero_le_one.trans hrγ)
  have hpow (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ γ) : ((s : ℝ) / n) ^ a ≤ 3 * r ^ γ :=
    ((Real.rpow_le_rpow hr₀ hsN ha).trans
      (Real.rpow_le_rpow_of_exponent_le hM ha')).trans hpM
  have htFactor : scTimeFactor ρ ((s : ℝ) / n) ≤ 3 * r ^ γ := by
    unfold scTimeFactor
    split
    · exact hpow _ hρ.le (by dsimp [γ]; linarith only [hρ'])
    · exact hpow _ hγ le_rfl
  have hmax : max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4)) ≤ 3 * r ^ γ :=
    max_le (by linarith only [hrγ])
      (hpow _ (by linarith only [hρ']) (by dsimp [γ]; linarith only [hρ']))
  have hsqrt : Real.sqrt |((k : ℝ) - t * s) / w| ≤ 2 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hw)]
    exact (Real.sqrt_le_sqrt ((div_le_self (abs_nonneg _) hw).trans hk)).trans
      ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩)
  have hvx : v / x ≤ v := div_le_self (zero_le_one.trans hv) hx
  have hvx₀ : 0 ≤ v / x := by positivity
  have hvmax : max (v / x) ((v / x) ^ 2) ≤ v ^ 2 := by
    refine max_le (hvx.trans ?_) (pow_le_pow_left₀ hvx₀ hvx _)
    nlinarith only [mul_le_mul_of_nonneg_left hv (zero_le_one.trans hv)]
  let E := {ω | R * Q < |(passageTime ω 0 (vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|}
  have hE : P E ≤ ENNReal.ofReal (ε / 2) := by
    have hh := hpair n Z x t hn hZ hx ht hprof hsq 0 s k hs hks v hv
    rw [zero_add] at hh
    refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal hve.le))
    intro ω hω
    change R * Q < _ at hω
    change C * max (v / x) ((v / x) ^ 2) * scPairWeight ρ ((s : ℝ) / n)
      (((k : ℝ) - t * s) / w) * Q < _
    apply lt_of_le_of_lt _ hω
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hQ)
    have hW : scPairWeight ρ ((s : ℝ) / n) (((k : ℝ) - t * s) / w) ≤ 9 * r ^ γ := by
      unfold scPairWeight
      nlinarith only [htFactor, mul_le_mul hmax hsqrt (Real.sqrt_nonneg _) (by positivity)]
    calc
      _ ≤ C * v ^ 2 * (9 * r ^ γ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvmax hC.le) hW (by
          unfold scPairWeight
          have hf : 0 ≤ scTimeFactor ρ ((s : ℝ) / n) := by unfold scTimeFactor; split <;> positivity
          positivity) (by positivity)
      _ = R := by dsimp only [R, B₀]; ring
  let G := {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk 0 y), γ.IsPath ∧
    n ^ 2 ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  let J := {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (vtx s k), γ.IsPath ∧
    walkCost ω γ = passageTime ω 0 (vtx s k)}
  have hJ : P J = 0 := by
    rw [← ae_iff]
    filter_upwards [CurvatureVariance.Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime
      le_rfl F hF.assumptionW.2 P hP] with ω hω
    exact hω 0 (vtx s k)
  have hG : P G ≤ ENNReal.ofReal (ε / 2) := by
    refine (hcheap P hP 0 (n ^ 2)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (hn₀ n hnn).1.le
    gcongr
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  refine (measure_mono (t := (E ∪ G) ∪ J) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro ω hω
    by_contra hb
    have hb' : (ω ∉ E ∧ ω ∉ G) ∧ ω ∉ J := by simpa only [mem_union, not_or] using hb
    obtain ⟨γ, hγ, hcost⟩ := not_not.mp hb'.2
    have hdev : |(walkCost ω γ : ℝ) - s * slopeCost μ ((k : ℝ) / s)| ≤ R * Q := by
      rw [hcost]
      exact le_of_not_gt hb'.1.1
    have hpV : |p| ≤ V := by
      have hquot := div_nonneg (zero_le_one.trans hQ) (zero_le_one.trans hw)
      linarith only [hp, hquot]
    have hred := upper_central_reduced_chord_le μ hQ hpV s k hs hk hdev
    have hqV : Q ≤ V * w := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hw)).mp
      linarith only [hp, abs_nonneg p]
    have hbase : slopeCost μ t ≤ slopeCost μ 0 + V := by
      have hh := (le_abs_self _).trans (abs_slopeCost_sub_le μ t 0)
      rw [sub_zero] at hh
      linarith only [hh, mul_le_mul_of_nonneg_left ht hV]
    have hsc : 0 ≤ slopeCost μ 0 + V := add_nonneg (apply_nonneg _ _) hV
    have hlin : upperForm μ t p (point (vtx s k)) ≤ M * (slopeCost μ 0 + V) * n + 2 * V := by
      rw [upper_local_form_eq_scLinear]
      change ((s : ℤ) : ℝ) * slopeCost μ t + p * ((k : ℝ) - t * ((s : ℤ) : ℝ)) ≤ _
      rw [Int.cast_natCast]
      have h₁ := (mul_le_mul_of_nonneg_left hbase hs₀.le).trans (mul_le_mul_of_nonneg_right hsM hsc)
      have h₂ : p * ((k : ℝ) - t * s) ≤ V * 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hpV hk (abs_nonneg _) hV
      nlinarith only [h₁, h₂]
    have hphys : (walkCost ω γ : ℝ) ≤ T * n := by
      have hred' := (div_le_iff₀ (zero_lt_one.trans_le hQ)).mp hred
      have hh := mul_le_mul_of_nonneg_left (hqV.trans (mul_le_mul_of_nonneg_left hwu hV)) hB
      dsimp only [T]
      nlinarith only [hred', hlin, hh, mul_le_mul_of_nonneg_left hn₁ (show 0 ≤ 2 * V by positivity)]
    have hlen : γ.length ≤ n ^ 2 := by
      by_contra! hlt
      have ha'': T ≤ a * n := by
        simpa only [mul_comm a] using (div_le_iff₀ ha).mp (hn₀ n hnn).2
      have hmul := mul_le_mul_of_nonneg_right ha'' hnpos.le
      have hcast : (n : ℝ) ^ 2 ≤ γ.length := by exact_mod_cast hlt.le
      exact hb'.1.2 ⟨_, γ, hγ, hlt.le, hphys.trans (by
        nlinarith only [hmul, mul_le_mul_of_nonneg_left hcast ha.le])⟩
    rw [hsEq] at hω
    exact hω ⟨γ, hred.trans hBr, upper_central_support_box γ hlen⟩
  · rw [hJ, add_zero]
    refine (measure_union_le E G).trans ((add_le_add hE hG).trans ?_)
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end FPPCurvature
