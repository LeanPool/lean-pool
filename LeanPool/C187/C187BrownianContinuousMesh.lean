/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianMesh
public import LeanPool.C187.C187BrownianOccupationPath

/-!
# A continuous scalar Brownian modification

Rounding each time down to the nested mesh gives a geometrically Cauchy
sequence on the full-measure good set. Its limits have a deterministic
modulus on each bounded time interval.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace C187

/-- The floor index at the level-`n` mesh. -/
noncomputable def brownianRoundIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌊(t : ℝ) * (32 : ℝ) ^ n⌋₊

/-- Evaluate the original cylinder process at a time rounded down to the mesh. -/
noncomputable def brownianRoundEvaluation (n : ℕ) (t : ℝ≥0) (ω : BrownianCylinder) : ℝ :=
  brownianCoordinate (brownianMeshTime n (brownianRoundIndex n t)) ω

/-- A node in the coarse mesh is the same time as its successor-mesh refinement. -/
theorem brownianMeshTime_refine (n k : ℕ) :
    brownianMeshTime (n + 1) (32 * k) = brownianMeshTime n k := by
  apply Subtype.ext
  change ((32 * k : ℕ) : ℝ) / (32 : ℝ) ^ (n + 1) = (k : ℝ) / (32 : ℝ) ^ n
  push_cast
  rw [pow_succ]
  field_simp

/-- The refined rounded index sits at most 31 edges past its coarse node. -/
theorem brownianRoundIndex_refine (n : ℕ) (t : ℝ≥0) :
    32 * brownianRoundIndex n t ≤ brownianRoundIndex (n + 1) t ∧
      brownianRoundIndex (n + 1) t ≤ 32 * brownianRoundIndex n t + 31 := by
  have hnonneg : 0 ≤ (t : ℝ) * (32 : ℝ) ^ n := by positivity
  have hLo : (brownianRoundIndex n t : ℝ) ≤ (t : ℝ) * (32 : ℝ) ^ n :=
    Nat.floor_le hnonneg
  have hHi : (t : ℝ) * (32 : ℝ) ^ n < (brownianRoundIndex n t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  constructor
  · change 32 * brownianRoundIndex n t ≤ ⌊(t : ℝ) * (32 : ℝ) ^ (n + 1)⌋₊
    apply Nat.le_floor
    push_cast
    rw [pow_succ, ← mul_assoc, mul_comm (32 : ℝ)]
    exact mul_le_mul_of_nonneg_right hLo (by norm_num)
  · have h : brownianRoundIndex (n + 1) t < 32 * (brownianRoundIndex n t + 1) := by
      change ⌊(t : ℝ) * (32 : ℝ) ^ (n + 1)⌋₊ < 32 * (brownianRoundIndex n t + 1)
      have hpos : 0 ≤ (t : ℝ) * (32 : ℝ) ^ (n + 1) := by positivity
      apply (Nat.floor_lt hpos).2
      push_cast
      rw [pow_succ, ← mul_assoc, mul_comm (32 : ℝ)]
      exact mul_lt_mul_of_pos_right hHi (by norm_num)
    omega

/-- Rounding a time in `[0, K]` gives a node in the mesh on that horizon. -/
theorem brownianRoundIndex_le_horizon {K n : ℕ} {t : ℝ≥0} (h : (t : ℝ) ≤ (K : ℝ)) :
    brownianRoundIndex n t ≤ K * 32 ^ n := by
  unfold brownianRoundIndex
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Ordered times less than one mesh spacing apart round to at most one edge apart. -/
theorem brownianRoundIndex_close (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (hclose : dist s t < (1 / 32 : ℝ) ^ n) :
    brownianRoundIndex n s ≤ brownianRoundIndex n t ∧
      brownianRoundIndex n t ≤ brownianRoundIndex n s + 1 := by
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  have ha : 0 < (32 : ℝ) ^ n := by positivity
  have hcloseR : (t : ℝ) - (s : ℝ) < 1 / (32 : ℝ) ^ n := by
    change dist (s : ℝ) (t : ℝ) < _ at hclose
    rwa [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hstR), div_pow, one_pow] at hclose
  have hscaled := (lt_div_iff₀ ha).1 hcloseR
  rw [sub_mul] at hscaled
  have hfloor := Nat.lt_floor_add_one ((s : ℝ) * (32 : ℝ) ^ n)
  constructor
  · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hstR ha.le)
  · have h : brownianRoundIndex n t < brownianRoundIndex n s + 2 := by
      change ⌊(t : ℝ) * (32 : ℝ) ^ n⌋₊ < brownianRoundIndex n s + 2
      apply (Nat.floor_lt (mul_nonneg t.coe_nonneg ha.le)).2
      push_cast
      change (s : ℝ) * (32 : ℝ) ^ n < (brownianRoundIndex n s : ℝ) + 1 at hfloor
      linarith only [hfloor, hscaled]
    omega

private theorem cutoff_nonneg (n : ℕ) : 0 ≤ brownianMeshCutoff n := by
  unfold brownianMeshCutoff
  positivity

/-- A level refinement changes rounded values by at most 31 fine-mesh jumps. -/
theorem brownianRoundEvaluation_step (n : ℕ) (t : ℝ≥0) (ω : BrownianCylinder) {K : ℕ}
    (ht : (t : ℝ) ≤ (K : ℝ))
    (hjump : ∀ k < K * 32 ^ (n + 1),
      dist (brownianCoordinate (brownianMeshTime (n + 1) k) ω)
        (brownianCoordinate (brownianMeshTime (n + 1) (k + 1)) ω) ≤ brownianMeshCutoff (n + 1)) :
    dist (brownianRoundEvaluation n t ω) (brownianRoundEvaluation (n + 1) t ω) ≤
      31 * brownianMeshCutoff (n + 1) := by
  let f (k : ℕ) := brownianCoordinate (brownianMeshTime (n + 1) k) ω
  let i := 32 * brownianRoundIndex n t
  let j := brownianRoundIndex (n + 1) t
  obtain ⟨hij, hij'⟩ := brownianRoundIndex_refine n t
  have hK := brownianRoundIndex_le_horizon (n := n + 1) ht
  have hcount : j - i ≤ 31 := by
    dsimp only [j, i]
    omega
  unfold brownianRoundEvaluation
  rw [← brownianMeshTime_refine n (brownianRoundIndex n t)]
  change dist (f i) (f j) ≤ _
  refine (brownianMesh_dist_le_steps (f := f) hij (fun k _ hk => hjump k (hk.trans_le hK))).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (cutoff_nonneg _)

/-- A mesh-level increment between close times is bounded by a single adjacent jump. -/
theorem brownianRoundEvaluation_close (n : ℕ) {s t : ℝ≥0} (ω : BrownianCylinder) {K : ℕ}
    (hs : (s : ℝ) ≤ (K : ℝ)) (ht : (t : ℝ) ≤ (K : ℝ))
    (hclose : dist s t < (1 / 32 : ℝ) ^ n)
    (hjump : ∀ k < K * 32 ^ n,
      dist (brownianCoordinate (brownianMeshTime n k) ω)
        (brownianCoordinate (brownianMeshTime n (k + 1)) ω) ≤ brownianMeshCutoff n) :
    dist (brownianRoundEvaluation n s ω) (brownianRoundEvaluation n t ω) ≤ brownianMeshCutoff
        n := by
  have ordered (a b : ℝ≥0) (hab : a ≤ b) (hb : (b : ℝ) ≤ (K : ℝ))
      (hnear : dist a b < (1 / 32 : ℝ) ^ n) :
      dist (brownianRoundEvaluation n a ω) (brownianRoundEvaluation n b ω) ≤
        brownianMeshCutoff n := by
    obtain ⟨hij, hij'⟩ := brownianRoundIndex_close n hab hnear
    have hK := brownianRoundIndex_le_horizon (n := n) hb
    have hcount : brownianRoundIndex n b - brownianRoundIndex n a ≤ 1 := by omega
    let f (k : ℕ) := brownianCoordinate (brownianMeshTime n k) ω
    change dist (f (brownianRoundIndex n a)) (f (brownianRoundIndex n b)) ≤ _
    refine (brownianMesh_dist_le_steps (f := f) hij (fun k _ hk => hjump k (hk.trans_le
        hK))).trans ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right
        (show ((brownianRoundIndex n b - brownianRoundIndex n a : ℕ) : ℝ) ≤ 1 by
          exact_mod_cast hcount) (cutoff_nonneg _)
  obtain h | h := le_total s t
  · exact ordered s t h ht hclose
  · rw [dist_comm]
    exact ordered t s h hs (by simpa only [dist_comm t s] using hclose)

private theorem shifted_geometric_steps (t : ℝ≥0) (ω : BrownianCylinder) {K N : ℕ}
    (ht : (t : ℝ) ≤ (K : ℝ))
    (hN : ∀ n ≥ N, ∀ k < K * 32 ^ n,
      dist (brownianCoordinate (brownianMeshTime n k) ω)
        (brownianCoordinate (brownianMeshTime n (k + 1)) ω) ≤ brownianMeshCutoff n) :
    ∀ j, dist (brownianRoundEvaluation (j + N) t ω) (brownianRoundEvaluation (j + 1 + N) t ω) ≤
      (31 * brownianMeshCutoff N) / 2 / (2 : ℝ) ^ j := by
  intro j
  rw [show j + 1 + N = j + N + 1 by omega]
  refine (brownianRoundEvaluation_step (j + N) t ω ht (hN _ (by omega))).trans_eq ?_
  unfold brownianMeshCutoff
  rw [pow_succ, pow_add, show ((1 / 2 : ℝ) ^ j) = 1 / (2 : ℝ) ^ j by rw [div_pow, one_pow]]
  ring

/-- Every rounded sequence converges on the simultaneous good set. -/
theorem brownianRoundEvaluation_tendsto_occupation (t : ℝ≥0) (ω : BrownianCylinder)
    (hω : ω ∈ brownianMeshGood) :
    Tendsto (fun n => brownianRoundEvaluation n t ω) atTop (𝓝 (occupationBrownian t ω)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (brownianMeshGood_eventually ω hω K)
  have hc : CauchySeq (fun j => brownianRoundEvaluation (j + N) t ω) :=
    cauchySeq_of_le_geometric_two (shifted_geometric_steps t ω hK.le hN)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hx' : Tendsto (fun n => brownianRoundEvaluation n t ω) atTop (𝓝 x) :=
    (tendsto_add_atTop_iff_nat N).mp hx
  have hocc : occupationBrownian t ω = x := by
    classical
    unfold occupationBrownian
    change (if ∃ a, Tendsto (fun n => brownianRoundEvaluation n t ω) atTop (𝓝 a) then
      limUnder atTop (fun n => brownianRoundEvaluation n t ω) else 0) = x
    rw [ite_eq_left ⟨x, hx'⟩, hx'.limUnder_eq]
  rwa [hocc]

/-- Past a horizon's good mesh level, the rounded-to-limit error is uniform in time. -/
theorem brownianRoundEvaluation_tail (t : ℝ≥0) (ω : BrownianCylinder)
    (hω : ω ∈ brownianMeshGood) {K N : ℕ} (ht : (t : ℝ) ≤ (K : ℝ))
    (hN : ∀ n ≥ N, ∀ k < K * 32 ^ n,
      dist (brownianCoordinate (brownianMeshTime n k) ω)
        (brownianCoordinate (brownianMeshTime n (k + 1)) ω) ≤ brownianMeshCutoff n) :
    dist (brownianRoundEvaluation N t ω) (occupationBrownian t ω) ≤ 31 * brownianMeshCutoff N := by
  have hx : Tendsto (fun j => brownianRoundEvaluation (j + N) t ω) atTop
      (𝓝 (occupationBrownian t ω)) :=
    (brownianRoundEvaluation_tendsto_occupation t ω hω).comp (tendsto_add_atTop_nat N)
  simpa only [zero_add] using
    dist_le_of_le_geometric_two_of_tendsto₀ (shifted_geometric_steps t ω ht hN) hx

/-- On the good set, the step-function limits have continuous paths. -/
theorem continuous_occupationBrownian_on_good (ω : BrownianCylinder) (hω : ω ∈ brownianMeshGood) :
    Continuous (fun t => occupationBrownian t ω) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((t : ℝ) + 1)
  have htK : (t : ℝ) ≤ (K : ℝ) := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (brownianMeshGood_eventually ω hω K)
  have hdec : Tendsto (fun n => 63 * brownianMeshCutoff n) atTop (𝓝 0) := by
    have hx : Tendsto brownianMeshCutoff atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using hx.const_mul (63 : ℝ)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hdec.eventually_lt_const hε)
  let n := max N M
  have hnN : N ≤ n := le_max_left _ _
  have hnM : M ≤ n := le_max_right _ _
  refine ⟨min 1 ((1 / 32 : ℝ) ^ n), lt_min (by norm_num) (by positivity), ?_⟩
  intro s hs
  have hs1 : dist s t < 1 := hs.trans_le (min_le_left _ _)
  have hsK : (s : ℝ) ≤ (K : ℝ) := by
    change dist (s : ℝ) (t : ℝ) < 1 at hs1
    rw [Real.dist_eq] at hs1
    have hst := (abs_lt.mp hs1).2
    linarith
  have hnear : dist s t < (1 / 32 : ℝ) ^ n := hs.trans_le (min_le_right _ _)
  have hst := brownianRoundEvaluation_close n ω hsK htK hnear (hN n hnN)
  have htail (u : ℝ≥0) (hu : (u : ℝ) ≤ (K : ℝ)) :=
    brownianRoundEvaluation_tail u ω hω (N := n) hu (fun m hm => hN m (hnN.trans hm))
  calc
    dist (occupationBrownian s ω) (occupationBrownian t ω) ≤
        dist (occupationBrownian s ω) (brownianRoundEvaluation n s ω) +
          dist (brownianRoundEvaluation n s ω) (occupationBrownian t ω) := dist_triangle _ _ _
    _ ≤ (31 * brownianMeshCutoff n) +
        (dist (brownianRoundEvaluation n s ω) (brownianRoundEvaluation n t ω) +
          dist (brownianRoundEvaluation n t ω) (occupationBrownian t ω)) := by
      apply add_le_add
      · rw [dist_comm]
        exact htail s hsK
      · exact dist_triangle _ _ _
    _ ≤ (31 * brownianMeshCutoff n) +
        (brownianMeshCutoff n + 31 * brownianMeshCutoff n) :=
      add_le_add le_rfl (add_le_add hst (htail t htK))
    _ = 63 * brownianMeshCutoff n := by ring
    _ < ε := hM n hnM

open scoped Classical in
/-- The original occupation version on good samples and the constant-zero path elsewhere. -/
noncomputable def continuousBrownian (t : ℝ≥0) (ω : BrownianCylinder) : ℝ :=
  if ω ∈ brownianMeshGood then occupationBrownian t ω else 0

/-- Each individual sample path of the modified process is continuous. -/
theorem continuous_continuousBrownian (ω : BrownianCylinder) :
    Continuous (fun t => continuousBrownian t ω) := by
  by_cases hω : ω ∈ brownianMeshGood
  · simpa only [continuousBrownian, ite_eq_left hω] using continuous_occupationBrownian_on_good ω hω
  · simpa only [continuousBrownian, ite_eq_right hω] using (continuous_const : Continuous fun _
        : ℝ≥0 => (0 : ℝ))

/-- The continuous process retains the original law at each deterministic time. -/
theorem ae_eq_continuousBrownian (t : ℝ≥0) :
    brownianCoordinate t =ᵐ[brownianCylinderMeasure] continuousBrownian t := by
  filter_upwards [ae_eq_occupationBrownian t, ae_mem_brownianMeshGood] with ω h hω
  simpa only [continuousBrownian, ite_eq_left hω] using h

/-- The continuous modification is jointly measurable. -/
theorem measurable_continuousBrownian : Measurable (Function.uncurry continuousBrownian) := by
  classical
  exact Measurable.ite (measurableSet_brownianMeshGood.preimage measurable_snd)
    measurable_occupationBrownian measurable_const

/-- The continuous modification is Brownian for the literal cylinder measure. -/
theorem continuousBrownian_isBrownianReal :
    IsBrownianReal continuousBrownian brownianCylinderMeasure := by
  refine (brownianModification_of_continuous ae_eq_continuousBrownian
      ?_ continuous_continuousBrownian).1
  intro t
  exact measurable_continuousBrownian.comp (measurable_const.prodMk measurable_id)

end C187
