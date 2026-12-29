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
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.FieldSimp

/-! A free minimizing test walk to the rounded point on the terminal face (pl:1092–1094). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice Filter MeasureTheory
  ProbabilityTheory Set
open scoped NNReal ENNReal Topology

theorem upper_tight_test_coordinates {σ : ℤ} {t H : ℝ} {n N : ℕ} (hn : 1 ≤ n)
    (ht : |t| ≤ 1) (hσ : |σ| ≤ 1) (hΛ₁ : 1 ≤ 1 + (σ : ℝ) * t) (hΛ₂ : 1 + (σ : ℝ) * t ≤ 2)
    (hN : 2 ≤ N) (hH : (N : ℝ) / ((1 + σ * t) * n) ≤ H) :
    let k : ℤ := ⌊t * N / (1 + σ * t)⌋
    ∃ s : ℕ, corVtx σ N k = vtx s k ∧ 1 ≤ s ∧ |(k : ℝ) - t * s| ≤ 2 ∧
      (s : ℝ) / n ≤ H + 1 := by
  intro k
  let Λ := 1 + (σ : ℝ) * t
  let ξ := (N : ℝ) / Λ
  let s : ℤ := (N : ℤ) - σ * k
  have hΛ : 0 < Λ := zero_lt_one.trans_le hΛ₁
  have hk : |(k : ℝ) - t * ξ| ≤ 1 := by
    simpa only [k, ξ, Λ, mul_div_assoc] using sc_tight_round_dist (t * N / (1 + (σ : ℝ) * t))
  have hs : (s : ℝ) = ξ - σ * ((k : ℝ) - t * ξ) := by
    have he : ξ * Λ = (N : ℝ) := div_mul_cancel₀ _ hΛ.ne'
    change ξ * (1 + (σ : ℝ) * t) = _ at he
    push_cast [s]
    linarith only [he]
  have hσ' : |(σ : ℝ)| ≤ 1 := by exact_mod_cast hσ
  have he : |(σ : ℝ) * ((k : ℝ) - t * ξ)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hσ' hk (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hξ : 1 ≤ ξ := by
    apply (le_div_iff₀ hΛ).mpr
    exact (one_mul Λ).trans_le (hΛ₂.trans (by exact_mod_cast hN))
  have hs₀ : 0 ≤ s := by
    have : (0 : ℝ) ≤ s := by linarith only [hs, hξ, (abs_le.mp he).2]
    exact_mod_cast this
  have hcast : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hs₀
  have hcastR : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast hcast
  have hδ : |(k : ℝ) - t * (s : ℝ)| = Λ * |(k : ℝ) - t * ξ| := by
    rw [hs, show (k : ℝ) - t * (ξ - σ * ((k : ℝ) - t * ξ)) =
      Λ * ((k : ℝ) - t * ξ) by dsimp [Λ]; ring, abs_mul, abs_of_pos hΛ]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξn : ξ ≤ H * n := by
    have h := (div_le_iff₀ (mul_pos hΛ (zero_lt_one.trans_le hnR))).mp hH
    apply (div_le_iff₀ hΛ).mpr
    simpa only [Λ, mul_assoc, mul_comm Λ, mul_left_comm] using h
  have hs₁ : 1 ≤ s := by
    by_contra! hbad
    have hzero : s = 0 := by omega
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hzeroR : (s : ℝ) = 0 := by exact_mod_cast hzero
    have hs' : (s : ℝ) = N - σ * (k : ℝ) := by push_cast [s]; rfl
    have hδ' : |(k : ℝ)| ≤ Λ := by
      simpa only [hzeroR, mul_zero, sub_zero, mul_one] using
        hδ.trans_le (mul_le_mul_of_nonneg_left hk hΛ.le)
    have hξ' : ξ ≤ 1 := by linarith only [hs, hzeroR, (abs_le.mp he).2]
    have hΛ' : Λ = 2 := by
      have hh := (div_le_iff₀ hΛ).mp hξ'
      linarith only [hh, hΛ₂, hN', one_mul Λ]
    have hσt : (σ : ℝ) * t = 1 := by dsimp [Λ] at hΛ'; linarith only [hΛ']
    have hξeq : ξ = 1 := le_antisymm hξ' hξ
    have ht' : t = 1 ∨ t = -1 := by
      have hσt' : |(σ : ℝ)| * |t| = 1 := by rw [← abs_mul, hσt, abs_one]
      have hta : |t| = 1 :=
        le_antisymm ht (by nlinarith only [hσt', mul_le_mul_of_nonneg_right hσ' (abs_nonneg t)])
      exact abs_eq_abs.mp (by simpa only [abs_one] using hta)
    have hkEq : (k : ℝ) = t := by
      rcases ht' with ht' | ht'
      · have hk₁ : t * N / Λ = (1 : ℤ) := by rw [mul_div_assoc]; change t * ξ = _; simp [ht', hξeq]
        change (⌊t * N / Λ⌋ : ℝ) = t
        rw [hk₁, Int.floor_intCast, ht', Int.cast_one]
      · have hk₁ : t * N / Λ = (-1 : ℤ) := by rw [mul_div_assoc]; change t * ξ = _; simp [ht', hξeq]
        change (⌊t * N / Λ⌋ : ℝ) = t
        rw [hk₁, Int.floor_intCast, ht', Int.cast_neg, Int.cast_one]
    rw [hkEq, hσt, hzeroR] at hs'
    linarith only [hs', hN']
  refine ⟨s.toNat, ?_, by omega, ?_, ?_⟩
  · rw [hcast]
    rfl
  · rw [hcastR, hδ]
    exact (mul_le_mul_of_nonneg_left hk hΛ.le).trans (by simpa only [mul_one] using hΛ₂)
  · rw [hcastR]
    apply (div_le_iff₀ (zero_lt_one.trans_le hnR)).mpr
    linarith only [hs, hξn, (abs_le.mp he).1, hnR,
      show (H + 1) * (n : ℝ) = H * n + n by ring]

private theorem upper_tight_reduced_test_le (μ : PtNorm 1) {t p Q r B : ℝ}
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

private theorem upper_tight_support_box {v : Vertex 1} (γ : (latticeGraph 1).Walk 0 v)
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

theorem upper_tight_test_walk (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (Cw H ε : ℝ) (_hCw : 0 < Cw) (hH : 1 ≤ H) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (Z x t : ℝ) (σ : ℤ) (N : ℕ),
      let Q := envelopeB μ ρ Z n t
      let w := upperWidth μ ρ Z n t
      let p := upperSecant μ ρ Z n t
      let Λ := 1 + (σ : ℝ) * t
      let k : ℤ := ⌊t * N / Λ⌋
      n₀ ≤ n → 1 ≤ n → 1 ≤ Z → 1 ≤ x → |t| ≤ 1 → |σ| ≤ 1 → 1 ≤ Λ → Λ ≤ 2 →
      2 ≤ N → (N : ℝ) / (Λ * n) ≤ H →
      1 ≤ Q → 1 ≤ w → w ≤ Cw * n → |p| + Q / w ≤ μ.val (pt2 0 1) →
      Z ^ 2 * w ≤ Q ^ 2 →
      UpperTailProfile P μ ρ 1 x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      P {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (corVtx σ N k),
        ((walkCost ω γ : ℝ) - upperForm μ t p (point (corVtx σ N k))) / Q ≤ B ∧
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
  let M := H + 1
  let R := C * v ^ 2 * (M + M * Real.sqrt 2)
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hH]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B := R + 4 * V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let T := B * V * Cw + M * (slopeCost μ 0 + V) + 2 * V
  have hcheaplim : Tendsto (fun n : ℕ => D * Real.exp (-(a' * (n : ℝ)))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha'))
    simpa only [mul_zero, Function.comp_apply] using hl.const_mul D
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hcheaplim.eventually_lt_const (half_pos hε)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (T / a)))
  refine ⟨B, hB, n₀, ?_⟩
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
  have hpow (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : ((s : ℝ) / n) ^ r ≤ M :=
    (Real.rpow_le_rpow hr₀ hsN hr).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM hr')
  have htFactor : scTimeFactor ρ ((s : ℝ) / n) ≤ M := by
    unfold scTimeFactor
    split
    · exact hpow _ hρ.le (by linarith)
    · exact hpow _ (by linarith) (by linarith)
  have hmax : max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4)) ≤ M :=
    max_le hM (hpow _ (by linarith) (by linarith))
  have hsqrt : Real.sqrt |((k : ℝ) - t * s) / w| ≤ Real.sqrt 2 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hw)]
    exact Real.sqrt_le_sqrt ((div_le_self (abs_nonneg _) hw).trans hk)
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
    unfold R scPairWeight
    have hf : 0 ≤ scTimeFactor ρ ((s : ℝ) / n) := by unfold scTimeFactor; split <;> positivity
    gcongr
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
      have hq := div_nonneg (zero_le_one.trans hQ) (zero_le_one.trans hw)
      linarith only [hp, hq]
    have hred := upper_tight_reduced_test_le μ hQ hpV s k hs hk hdev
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
    exact hω ⟨γ, hred, upper_tight_support_box γ hlen⟩
  · rw [hJ, add_zero]
    refine (measure_union_le E G).trans ((add_le_add hE hG).trans ?_)
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end FPPCurvature
