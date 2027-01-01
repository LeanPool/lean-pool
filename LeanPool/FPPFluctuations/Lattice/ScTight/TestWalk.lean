/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScTight.Sequence
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ScPair.Main
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A free minimizing test walk in a polynomial box, with bounded reduced cost. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

theorem sc_tight_round_dist (s : ℝ) : |(⌊s⌋ : ℝ) - s| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le s))]
  linarith only [Int.lt_floor_add_one s]

private theorem sc_tight_round_slope (t : ℝ) (N : ℕ) (hN : 1 ≤ N) (ht : |t| ≤ 2) :
    |(⌊t * N⌋ : ℝ)| ≤ 3 * (N : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha := abs_add_le ((⌊t * N⌋ : ℝ) - t * N) (t * N)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ N from Nat.cast_nonneg N)] at ha
  have hb := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  linarith only [ha, hb, sc_tight_round_dist (t * N), hn]

private theorem sc_tight_reduced_test_le (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 1 ≤ N) {r R V : ℝ} (hV : |b.secant μ| ≤ V)
    (hr : |r - N * slopeCost μ ((⌊b.t * N⌋ : ℝ) / N)| ≤ R * b.Q)
    (hμv : μ.val (pt2 0 1) ≤ V) (hVp : 0 ≤ V) :
    b.reduced μ 0 (vtx N ⌊b.t * N⌋) r ≤ R + 2 * V / b.Q := by
  let k := (⌊b.t * N⌋ : ℝ)
  have hn : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hL := abs_slopeCost_sub_le μ (k / N) b.t
  have he : |k / N - b.t| = |k - b.t * N| / N := by
    rw [show k / N - b.t = (k - b.t * N) / N by field_simp, abs_div, abs_of_pos hn]
  rw [he] at hL
  have hshape := mul_le_mul_of_nonneg_left hL hn.le
  rw [mul_comm (N : ℝ) (_ * _), mul_assoc, div_mul_cancel₀ _ hn.ne'] at hshape
  have hshape' : (N : ℝ) * (slopeCost μ (k / N) - slopeCost μ b.t) ≤ V := by
    calc
      _ ≤ (N : ℝ) * |slopeCost μ (k / N) - slopeCost μ b.t| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hn.le
      _ ≤ μ.val (pt2 0 1) * |k - b.t * N| := hshape
      _ ≤ V * 1 := mul_le_mul hμv (sc_tight_round_dist _) (abs_nonneg _) hVp
      _ = V := mul_one _
  have hs : -(b.secant μ * (k - b.t * N)) ≤ V := by
    rw [← mul_one V]
    calc
      _ ≤ |b.secant μ * (k - b.t * N)| := neg_le_abs _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul hV (sc_tight_round_dist _) (abs_nonneg _) hVp
  have hr' := (le_abs_self _).trans hr
  rw [ScStripFrame.reduced, sub_zero, div_le_iff₀ b.hQ, add_mul, div_mul_cancel₀ _ b.hQ.ne']
  change r - ((N : ℝ) * slopeCost μ b.t + b.secant μ * (k - b.t * N)) ≤ _
  change r - (N : ℝ) * slopeCost μ (k / N) ≤ R * b.Q at hr'
  linarith only [hr', hshape', hs]

private theorem sc_tight_support_box {v : Vertex 1} (γ : (latticeGraph 1).Walk 0 v)
    {n : ℕ} (hγ : γ.length ≤ n ^ 2) (q : Vertex 1) (hq : q ∈ γ.support) :
    |(q.1 : ℝ)| ≤ (2 + (n : ℝ)) ^ 2 ∧ |(q.2 0 : ℝ)| ≤ (2 + (n : ℝ)) ^ 2 := by
  have hnorm := norm_point_sub_le_length_of_mem γ hq
  rw [point_zero, sub_zero] at hnorm
  have hlen : (γ.length : ℝ) ≤ (2 + (n : ℝ)) ^ 2 := by
    have hh : (γ.length : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hγ
    nlinarith only [hh, (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have h₁ := WithLp.norm_fst_le ℝ (point q)
  have h₂ := (PiLp.norm_apply_le (point q).snd 0).trans (WithLp.norm_snd_le ℝ (point q))
  simp only [point_fst, point_snd, transversePoint_apply, Real.norm_eq_abs] at h₁ h₂
  exact ⟨h₁.trans (hnorm.trans hlen), h₂.trans (hnorm.trans hlen)⟩

theorem sc_tight_exists_test_walk
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop,
      let b := c j
      let k : ℤ := ⌊b.t * N j⌋
      P {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (vtx (N j) k),
        b.reduced μ 0 (vtx (N j) k) (walkCost ω γ : ℝ) ≤ R ∧
        ∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2 ∧
          |(q.2 0 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2} ≤ ENNReal.ofReal ε := by
  obtain ⟨q, hq, hscale⟩ := sc_tight_exists_scale_lower μ hρ hρ' c A x ht hA hx hQ
  obtain ⟨C, hC, hpair⟩ := sc_pair_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨a, a', D, ha, ha', _hD, hcheap⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨v, hv⟩ := ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually_lt_const
    (half_pos hε)).and (eventually_ge_atTop (1 : ℝ)) |>.exists
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let H := h + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  let B := C * v ^ 2 * (H + H * Real.sqrt (1 / (q * q)))
  let R := B + 2 * V / q + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  let T := H * (slopeCost μ 0 + 2 * V) + V + R * V
  obtain ⟨m, hm⟩ := exists_nat_ge (T / a)
  have hncheap : ∀ᶠ j in atTop,
      D * Real.exp (-(a' * ((c j).n : ℝ) ^ 2)) < ε / 2 := by
    have hc : Tendsto (fun j => ((c j).n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    have hp := ((tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp hc).const_mul_atTop ha'
    have hlim := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)).const_mul D
    apply (show Tendsto (fun j => D * Real.exp (-(a' * ((c j).n : ℝ) ^ 2)))
      atTop (𝓝 0) by simpa only [Function.comp_def, mul_zero] using hlim).eventually_lt_const
    exact half_pos hε
  refine ⟨R, hR, ?_⟩
  filter_upwards [sc_tight_eventually_scale μ c N hh hn hw hN m zero_lt_one, hncheap]
    with j hj hcheapj
  obtain ⟨hmj, hwj, hNj, hNupper⟩ := hj
  let b := c j
  let s := N j
  let k : ℤ := ⌊b.t * s⌋
  have hs : 1 ≤ s := by omega
  have hn₁ : (1 : ℝ) ≤ b.n := by exact_mod_cast b.hn
  have hn₀ := zero_lt_one.trans_le hn₁
  obtain ⟨hlo, hqw, hp⟩ := hscale j
  have hwpos := b.sc_tight_width_pos μ
  have hqQ : q ≤ b.Q := by
    have := Real.one_le_rpow hn₁ hρ.le
    nlinarith only [hlo, mul_le_mul_of_nonneg_left this hq.le]
  have hww : q * q ≤ b.width μ :=
    (mul_le_mul_of_nonneg_left hqQ hq.le).trans hqw
  have hQupper : b.Q ≤ V * (b.n : ℝ) := by
    have hp' : b.Q / b.width μ ≤ V := by linarith only [hp, abs_nonneg (b.secant μ)]
    exact ((div_le_iff₀ hwpos).mp hp').trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hwj) hV)
  have hpV : |b.secant μ| ≤ V := by
    linarith only [hp, (div_pos b.hQ hwpos).le]
  have hratio : (s : ℝ) / b.n ≤ H := (div_le_iff₀ hn₀).mpr hNupper
  have hratio₀ : 0 ≤ (s : ℝ) / b.n := by positivity
  have hpow (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : ((s : ℝ) / b.n) ^ r ≤ H :=
    (Real.rpow_le_rpow hratio₀ hratio hr).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH hr')
  have htFactor : scTimeFactor ρ ((s : ℝ) / b.n) ≤ H := by
    unfold scTimeFactor
    split
    · exact hpow _ hρ.le (by linarith)
    · exact hpow _ (by linarith) (by linarith)
  have hmax : max 1 (((s : ℝ) / b.n) ^ ((1 - ρ) / 4)) ≤ H :=
    max_le hH (hpow _ (by linarith) (by linarith))
  have hsqrt : Real.sqrt (|(k : ℝ) - b.t * s| / b.width μ) ≤ Real.sqrt (1 / (q * q)) :=
    Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right (sc_tight_round_dist _) hwpos.le).trans
      (div_le_div_of_nonneg_left zero_le_one (mul_pos hq hq) hww))
  have hvx : v / x j ≤ v := div_le_self (zero_le_one.trans hv.2) (hx j)
  have hvx₀ : 0 ≤ v / x j := div_nonneg (zero_le_one.trans hv.2) (zero_le_one.trans (hx j))
  have hvmax : max (v / x j) ((v / x j) ^ 2) ≤ v ^ 2 := by
    refine max_le (hvx.trans ?_) (pow_le_pow_left₀ hvx₀ hvx _)
    nlinarith only [mul_le_mul_of_nonneg_left hv.2 (zero_le_one.trans hv.2)]
  have he : P {ω | B * b.Q <
      |(passageTime ω 0 (vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤
      ENNReal.ofReal (ε / 2) := by
    have hhpair := hpair b.n (A j) (x j) b.t b.hn (hA j) (hx j) (ht j) (hreg j) 0 s k
      hs (sc_tight_round_slope _ _ hs (ht j)) v hv.2
    rw [← hQ j, zero_add] at hhpair
    refine (measure_mono ?_).trans (hhpair.trans (ENNReal.ofReal_le_ofReal hv.1.le))
    intro ω hω
    change B * b.Q < _ at hω
    exact lt_of_le_of_lt (by
      change _ ≤ B * b.Q
      have hfactor : 0 ≤ scTimeFactor ρ ((s : ℝ) / b.n) := by
        unfold scTimeFactor
        split <;> positivity
      have hmax₀ : 0 ≤ max 1 (((s : ℝ) / b.n) ^ ((1 - ρ) / 4)) :=
        zero_le_one.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hvmax hC.le)
          (add_le_add htFactor (mul_le_mul hmax hsqrt (Real.sqrt_nonneg _) (zero_le_one.trans hH)))
          (add_nonneg hfactor (mul_nonneg hmax₀ (Real.sqrt_nonneg _))) (by positivity)) b.hQ.le) hω
  let E := {ω | B * b.Q <
    |(passageTime ω 0 (vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|}
  let G := {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk 0 y), γ.IsPath ∧
    b.n ^ 2 ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  let J := {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (vtx s k), γ.IsPath ∧
    walkCost ω γ = passageTime ω 0 (vtx s k)}
  have hJ : P J = 0 := by
    rw [← ae_iff]
    filter_upwards [CurvatureVariance.Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime
      le_rfl F hW.2 P hP] with ω hω
    exact hω 0 (vtx s k)
  have hG : P G ≤ ENNReal.ofReal (ε / 2) :=
    (hcheap P hP 0 (b.n ^ 2)).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hcheapj.le))
  refine (measure_mono (t := (E ∪ G) ∪ J) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · intro ω hω
    by_contra hb
    have hb' : (ω ∉ E ∧ ω ∉ G) ∧ ω ∉ J := by simpa only [mem_union, not_or] using hb
    obtain ⟨γ, hγ, hcost⟩ := not_not.mp hb'.2
    have hc : |(walkCost ω γ : ℝ) - s * slopeCost μ ((k : ℝ) / s)| ≤ B * b.Q := by
      rw [hcost]
      exact le_of_not_gt hb'.1.1
    have hred := sc_tight_reduced_test_le b μ s hs hpV hc le_rfl hV
    have hred' : b.reduced μ 0 (vtx s k) (walkCost ω γ : ℝ) ≤ R := by
      have hh := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hV) hq hqQ
      dsimp only [R]
      linarith only [hred, hh]
    have hbase : slopeCost μ b.t ≤ slopeCost μ 0 + 2 * V := by
      have hh := (le_abs_self _).trans (abs_slopeCost_sub_le μ b.t 0)
      rw [sub_zero] at hh
      change _ ≤ V * |b.t| at hh
      linarith only [hh, mul_le_mul_of_nonneg_left (ht j) hV]
    have hsc : 0 ≤ slopeCost μ 0 + 2 * V := by unfold slopeCost; positivity
    have hlin : scLinear μ b.t (b.secant μ) (vtx s k) ≤
        H * (slopeCost μ 0 + 2 * V) * b.n + V := by
      change (s : ℝ) * slopeCost μ b.t + b.secant μ * ((k : ℝ) - b.t * s) ≤ _
      have h₁ := (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg s)).trans
        (mul_le_mul_of_nonneg_right hNupper hsc)
      have h₂ : b.secant μ * ((k : ℝ) - b.t * s) ≤ V * 1 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hpV (sc_tight_round_dist _) (abs_nonneg _) hV
      nlinarith only [h₁, h₂]
    have hphys : (walkCost ω γ : ℝ) ≤ T * b.n := by
      rw [ScStripFrame.reduced, div_le_iff₀ b.hQ, sub_zero] at hred'
      have hq' := mul_le_mul_of_nonneg_left hQupper hR.le
      have hv' := mul_le_mul_of_nonneg_left hn₁ hV
      dsimp only [T]
      nlinarith only [hred', hlin, hq', hv']
    have hlen : γ.length ≤ b.n ^ 2 := by
      by_contra! hlt
      have ha'': T ≤ a * b.n := by
        have hcast : (m : ℝ) ≤ b.n := by exact_mod_cast hmj
        simpa only [mul_comm a] using (div_le_iff₀ ha).mp (hm.trans hcast)
      have hmul := mul_le_mul_of_nonneg_right ha'' hn₀.le
      have hcast : (b.n : ℝ) ^ 2 ≤ γ.length := by exact_mod_cast hlt.le
      exact hb'.1.2 ⟨_, γ, hγ, hlt.le, hphys.trans (by
        nlinarith only [hmul, mul_le_mul_of_nonneg_left hcast ha.le])⟩
    exact (show ¬ ∃ γ : (latticeGraph 1).Walk 0 (vtx s k),
      b.reduced μ 0 (vtx s k) (walkCost ω γ : ℝ) ≤ R ∧
      ∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2 ∧
        |(q.2 0 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2 from hω) ⟨γ, hred', sc_tight_support_box γ hlen⟩
  · rw [hJ, add_zero]
    refine (measure_union_le E G).trans ((add_le_add he hG).trans ?_)
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end FPPLattice
