/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryPreliminaryModulus
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryComponentTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAirySameLawClockReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonPrefixWeakLimit

/-! # DV airy wall confinement -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace PathLaws.DL
open BrownianBridgeGibbs

/-- DV Corollary 5.3 on the actual path law: the singleton clock readout
`actual_padded_singleton_clock_readout` transfers `detrended_clock_rank_tail`
to the event at a fixed time. -/
theorem dv_airy_actual_path_rank_tail :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (P : ProbabilityMeasure LineEnsemble)
        (_ : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun f (i : Fin (k * r)) =>
                f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (s : ℝ) (i : ℕ+) (m : ℝ),
        β * Real.log ((i.val : ℝ) + 1) < m →
        (P : Measure LineEnsemble).real {L |
          m * (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
            |L (i.val - 1) s + s ^ 2 + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
              (i.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤ C * Real.exp (-m / 5) := by
  obtain ⟨β, C, hβ, hC, htail⟩ := actual_padded_clock_rank_tail
  refine ⟨β, C, hβ, hC, ?_⟩
  intro P hrect s i m hm
  let e : LineEnsemble → ℕ → ℝ := fun L j => L j s + s ^ 2
  have he : Measurable e := Measurable.of_eval fun j =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply j)).add_const _
  let E : Set (ℕ → ℝ) := {v |
    m * (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
      |v (i.val - 1) + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        (i.val : ℝ) ^ ((2 : ℝ) / 3)|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (((measurable_pi_apply (i.val - 1)).add_const _).abs)
  have ht := htail P hrect s i m hm
  -- The measurable singleton evaluation has the same distribution as the clock.
  rw [ProbabilityMeasure.toMeasure_map, measureReal_def, Measure.map_apply he hE] at ht
  exact ht

/-- The finite-mesh part of DV Corollary 6.3, equation (55): applying
`dv_airy_actual_path_rank_tail` at every point of the mesh gives the
rigidity contribution, including the endpoint and the case `k = 1`. -/
theorem dv_airy_actual_mesh_rank_tail :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (P : ProbabilityMeasure LineEnsemble)
        (_ : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun f (i : Fin (k * r)) =>
                f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (a : ℝ) (k : ℕ+) (m : ℝ),
        β * Real.log ((k.val : ℝ) + 1) < m →
        (P : Measure LineEnsemble).real {L | ∃ j : Fin (k.val ^ 2 + 1),
          (2 * m / 3) * (k.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
            |L (k.val - 1) (a + (j.val : ℝ) / (k.val : ℝ) ^ 2) +
              (a + (j.val : ℝ) / (k.val : ℝ) ^ 2) ^ 2 +
              (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
                (k.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤
          ((k.val ^ 2 + 1 : ℕ) : ℝ) * C * Real.exp (-2 * m / 15) := by
  obtain ⟨β, C, hβ, hC, htail⟩ := dv_airy_actual_path_rank_tail
  refine ⟨3 * β / 2, C, by positivity, hC, ?_⟩
  intro P hrect a k m hm
  have hm' : β * Real.log ((k.val : ℝ) + 1) < 2 * m / 3 := by linarith
  let E (j : Fin (k.val ^ 2 + 1)) : Set LineEnsemble := {L |
    (2 * m / 3) * (k.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
      |L (k.val - 1) (a + (j.val : ℝ) / (k.val : ℝ) ^ 2) +
        (a + (j.val : ℝ) / (k.val : ℝ) ^ 2) ^ 2 +
        (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
          (k.val : ℝ) ^ ((2 : ℝ) / 3)|}
  -- Union over all k² + 1 mesh points, with the two-thirds budget.
  have hE : {L | ∃ j : Fin (k.val ^ 2 + 1),
      (2 * m / 3) * (k.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
        |L (k.val - 1) (a + (j.val : ℝ) / (k.val : ℝ) ^ 2) +
          (a + (j.val : ℝ) / (k.val : ℝ) ^ 2) ^ 2 +
          (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
            (k.val : ℝ) ^ ((2 : ℝ) / 3)|} = ⋃ j, E j := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
  rw [hE]
  calc
    _ ≤ ∑ j, (P : Measure LineEnsemble).real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (k.val ^ 2 + 1), C * Real.exp (-(2 * m / 3) / 5) := by
      apply Finset.sum_le_sum
      intro j _
      exact htail P hrect (a + (j.val : ℝ) / (k.val : ℝ) ^ 2) k (2 * m / 3) hm'
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf

/-- The left mesh point in the unit-interval covering used in DV
Corollary 6.3 lies at distance at most one mesh width. -/
theorem dv_airy_unit_mesh_cover (n : ℕ) (hn : 0 < n) (a q : ℝ)
    (hq : q ∈ Icc a (a + 1)) :
    ∃ j : Fin (n + 1),
      a + (j.val : ℝ) / n ∈ Icc a (a + 1) ∧
      0 ≤ q - (a + (j.val : ℝ) / n) ∧
      q - (a + (j.val : ℝ) / n) ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 ≤ (q - a) * n := mul_nonneg (by linarith [hq.1]) hn'.le
  have hxn : (q - a) * n ≤ n := by nlinarith [hq.2]
  let j := ⌊(q - a) * n⌋₊
  have hj : j ≤ n := Nat.floor_le_of_le hxn
  have hjlow : (j : ℝ) ≤ (q - a) * n := Nat.floor_le hx
  have hjhigh : (q - a) * n < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨⟨j, by omega⟩, ?_, ?_, ?_⟩
  · constructor
    · have : 0 ≤ (j : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn'.le
      linarith
    · have : (j : ℝ) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hj)
      linarith
  · have : (j : ℝ) / n ≤ q - a := (div_le_iff₀ hn').2 (by simpa [mul_comm] using hjlow)
    linarith
  · have : q - a < ((j : ℝ) + 1) / n := (lt_div_iff₀ hn').2 (by simpa [mul_comm] using hjhigh)
    rw [add_div] at this
    linarith

/-- A uniform bound for the logarithmic modulus in DV Theorem 6.2 on
scales below `t ≤ 1`. The extra `1` also covers the endpoint `t = 1`. -/
theorem dv_airy_modulus_scale_bound (s t : ℝ) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) (htpos : 0 < t) :
    s * Real.log (2 / s) ≤ t * (1 + Real.log (2 / t)) := by
  by_cases hs0 : s = 0
  · subst s
    have hlog : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by
      rw [le_div_iff₀ htpos]; linarith)
    simp only [zero_mul]
    positivity
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hlog : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by
      rw [le_div_iff₀ htpos]; linarith)
    have hratio := Real.log_le_sub_one_of_pos (div_pos htpos hspos)
    have hlogeq : Real.log (2 / s) = Real.log (2 / t) + Real.log (t / s) := by
      rw [← Real.log_mul (by positivity : (2 / t : ℝ) ≠ 0) (by positivity : (t / s : ℝ) ≠ 0)]
      congr 1
      field_simp
    rw [hlogeq, mul_add]
    have hr : s * Real.log (t / s) ≤ t - s := by
      have hh := mul_le_mul_of_nonneg_left hratio hs
      have he : s * (t / s - 1) = t - s := by field_simp
      rwa [he] at hh
    have hl := mul_le_mul_of_nonneg_right hst hlog
    nlinarith

/-- The DV Theorem 6.2 provider `dv_airy_preliminary_modulus` gives the same-law
measurable modulus at the mesh width in Corollary 6.3. The added `1` in
the logarithmic factor makes the bound valid also at rank one. -/
theorem dv_airy_mesh_modulus :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto Q atTop (𝓝 P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun L (i : Fin (k * r)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (k : ℕ+) (a : ℝ),
        ∃ M : LineEnsemble → ℝ, Measurable M ∧ (∀ L, 0 ≤ M L) ∧
          (∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t s : ℝ, 0 ≤ s →
            s ≤ 1 / (k.val : ℝ) ^ 2 →
            t ∈ Icc a (a + 1) → t + s ∈ Icc a (a + 1) →
            |(L (k.val - 1) t + t ^ 2) -
              (L (k.val - 1) (t + s) + (t + s) ^ 2)| ≤
                M L * Real.sqrt ((1 / (k.val : ℝ) ^ 2) *
                  (1 + Real.log (2 / (1 / (k.val : ℝ) ^ 2))))) ∧
          ∀ m : ℝ, 0 < m →
            (P : Measure LineEnsemble).real {L | m < M L} ≤
              Real.exp (C * (k.val : ℝ) - d * m ^ 2) := by
  obtain ⟨C, d, hC, hd, hmod⟩ := dv_airy_preliminary_modulus
  refine ⟨C, d, hC, hd, ?_⟩
  intro Q hQ P hP hstrict hrect k a
  obtain ⟨M, hM, hM0, hinc, htail⟩ := hmod Q hQ P hP hstrict hrect k a
  refine ⟨M, hM, hM0, ?_, htail⟩
  filter_upwards [hinc] with L hL
  intro t s hs hsmesh ht hts
  have hk : (1 : ℝ) ≤ k.val := by exact_mod_cast k.pos
  have hwidth : (0 : ℝ) < 1 / (k.val : ℝ) ^ 2 := by positivity
  have hwidth1 : 1 / (k.val : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (k.val : ℝ) ^ 2)]
    nlinarith
  have hscale := dv_airy_modulus_scale_bound s (1 / (k.val : ℝ) ^ 2)
    hs hsmesh hwidth1 hwidth
  have hsqrt := Real.sqrt_le_sqrt hscale
  have hincrement := hL t s hs ht hts
  rw [mul_assoc, ← Real.sqrt_mul hs] at hincrement
  exact hincrement.trans (mul_le_mul_of_nonneg_left hsqrt (hM0 L))

private theorem dv_airy_mesh_modulus_threshold (x m : ℝ) (hx : 1 ≤ x) :
    let w := Real.sqrt ((1 / x ^ 2) * (1 + Real.log (2 / (1 / x ^ 2))))
    0 < w ∧ x * m ^ 2 / 72 ≤ (m / 3 * x ^ (-(1 : ℝ) / 3) / w) ^ 2 := by
  dsimp only
  set b := 1 + Real.log (2 / (1 / x ^ 2))
  set w := Real.sqrt ((1 / x ^ 2) * b)
  have hx0 : 0 < x := by linarith
  have hb_eq : b = 1 + Real.log 2 + 2 * Real.log x := by
    dsimp [b]
    rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    ring
  have hb : 0 < b := by
    have hlogx := Real.log_nonneg hx
    rw [hb_eq]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hw : 0 < w := Real.sqrt_pos.2 (by positivity)
  refine ⟨hw, ?_⟩
  -- Bound the logarithmic factor by a constant times x^(1/3).
  have hy : 0 < x ^ ((1 : ℝ) / 3) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx0] at hlog
  have hb_le : b ≤ 8 * x ^ ((1 : ℝ) / 3) := by
    rw [hb_eq]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hw2 : w ^ 2 = (1 / x ^ 2) * b := Real.sq_sqrt (by positivity)
  have hpow : x * (x ^ (-(1 : ℝ) / 3)) ^ 2 = x ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx0.le]
    conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    norm_num
  have hw_bound : x * w ^ 2 ≤ 8 * (x ^ (-(1 : ℝ) / 3)) ^ 2 := by
    rw [hw2]
    calc
      _ ≤ x * ((1 / x ^ 2) * (8 * x ^ ((1 : ℝ) / 3))) := by gcongr
      _ = _ := by rw [← hpow]; field_simp
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hw)]
  calc
    x * m ^ 2 / 72 * w ^ 2 = (m ^ 2 / 72) * (x * w ^ 2) := by ring
    _ ≤ (m ^ 2 / 72) * (8 * (x ^ (-(1 : ℝ) / 3)) ^ 2) := by gcongr
    _ = _ := by ring

private theorem dv_airy_unit_mesh_absorb (x m C : ℝ) (hx : 1 ≤ x)
    (hm : 60 * Real.log (x + 1) ≤ m) (hC : 0 < C) :
    (x ^ 2 + 1) * C * Real.exp (-2 * m / 15) ≤ C * Real.exp (-m / 10) := by
  have hx1 : 0 < x + 1 := by linarith
  have hpow : x ^ 2 + 1 ≤ Real.exp (2 * Real.log (x + 1)) := by
    rw [show Real.exp (2 * Real.log (x + 1)) = Real.exp (Real.log (x + 1)) ^ 2 from
      Real.exp_natCast_mul 2 _, Real.exp_log hx1]
    nlinarith
  calc
    _ ≤ Real.exp (2 * Real.log (x + 1)) * C * Real.exp (-2 * m / 15) := by gcongr
    _ = C * Real.exp (2 * Real.log (x + 1) - 2 * m / 15) := by
      rw [sub_eq_add_neg, Real.exp_add]
      rw [show -(2 * m / 15) = -2 * m / 15 by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le

private theorem dv_airy_mesh_modulus_absorb (x m C d u : ℝ) (hx : 1 ≤ x)
    (hm : 1 ≤ m) (hC : 0 < C) (hd : 0 < d) (hlarge : 72 * (C + 1) / d ≤ m)
    (hu : x * m ^ 2 / 72 ≤ u ^ 2) :
    Real.exp (C * x - d * u ^ 2) ≤ Real.exp (-m / 10) := by
  apply Real.exp_le_exp.mpr
  have hdlarge : 72 * (C + 1) ≤ m * d := (div_le_iff₀ hd).mp hlarge
  have hmx : m * x ≥ m := by nlinarith
  have hdm : d * u ^ 2 ≥ (C + 1) * (m * x) := calc
    _ ≥ d * (x * m ^ 2 / 72) := by gcongr
    _ = (m * d) / 72 * (m * x) := by ring
    _ ≥ (C + 1) * (m * x) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
  have hCmx : C * x ≤ C * (m * x) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    nlinarith
  linarith

private theorem dv_airy_exceedance_measurable {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (row : Ω → C(ℝ, ℝ)) (hrow : Continuous row) (a b r c : ℝ) :
    MeasurableSet {L | ∃ q ∈ Icc a b, r < |row L q + q ^ 2 + c|} := by
  let E (q : Icc a b) : Set Ω := {L | r < |row L q + (q : ℝ) ^ 2 + c|}
  have heq : {L | ∃ q ∈ Icc a b, r < |row L q + q ^ 2 + c|} = ⋃ q, E q := by
    ext L
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨q, hq, hr⟩ => ⟨⟨q, hq⟩, hr⟩, fun ⟨q, hr⟩ => ⟨q, q.property, hr⟩⟩
  rw [heq]
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun q => isOpen_lt continuous_const
    ((((continuous_eval_const (q : ℝ)).comp hrow).add continuous_const).add continuous_const).abs

private theorem dv_airy_unit_wall_confinement :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto Q atTop (𝓝 P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun L (i : Fin (k * r)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (k : ℕ+),
        ∀ m : ℝ, β * Real.log ((k.val : ℝ) + 1) < m →
          (P : Measure LineEnsemble).real {L | ∃ q ∈ Icc (0 : ℝ) (0 + 1),
            m * (k.val : ℝ) ^ (-(1 : ℝ) / 3) <
              |L (k.val - 1) q + q ^ 2 + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
                (k.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤ C * Real.exp (-m / 10) := by
  obtain ⟨βr, Cr, hβr, hCr, hrig⟩ := dv_airy_actual_mesh_rank_tail
  obtain ⟨Cm, d, hCm, hd, hmod⟩ := dv_airy_mesh_modulus
  let B := max 1 (72 * (Cm + 1) / d)
  let β := max βr (max 60 (B / Real.log 2))
  have hβ : 0 < β := hβr.trans_le (le_max_left ..)
  refine ⟨β, Cr + 1, hβ, by positivity, ?_⟩
  intro Q hQ P hP hstrict hrect k m hm
  let a : ℝ := 0
  let x : ℝ := k.val
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast k.pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (x + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hm_rig : βr * Real.log (x + 1) < m :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) (hlog2.le.trans hlog)).trans_lt hm
  have hm_mesh : 60 * Real.log (x + 1) ≤ m :=
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
      (hlog2.le.trans hlog)).trans hm.le
  have hB : B ≤ m := calc
    B = (B / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
    _ ≤ β * Real.log 2 := mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) hlog2.le
    _ ≤ β * Real.log (x + 1) := mul_le_mul_of_nonneg_left hlog hβ.le
    _ ≤ m := hm.le
  have hm1 : 1 ≤ m := (le_max_left ..).trans hB
  have hm0 : 0 < m := by linarith
  let w := Real.sqrt ((1 / x ^ 2) * (1 + Real.log (2 / (1 / x ^ 2))))
  let u := (m / 3) * x ^ (-(1 : ℝ) / 3) / w
  obtain ⟨hw, hu⟩ := dv_airy_mesh_modulus_threshold x m hx
  have hu0 : 0 < u := by dsimp [u]; positivity
  obtain ⟨M, hM, _, hinc, htail⟩ := hmod Q hQ P hP hstrict hrect k a
  let A (L : LineEnsemble) (q : ℝ) := L (k.val - 1) q + q ^ 2 +
    (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)
  let t (j : Fin (k.val ^ 2 + 1)) : ℝ := a + (j.val : ℝ) / x ^ 2
  let E : Set LineEnsemble := {L | ∃ q ∈ Icc a (a + 1), m * x ^ (-(1 : ℝ) / 3) < |A L q|}
  let R : Set LineEnsemble := {L | ∃ j, (2 * m / 3) * x ^ (-(1 : ℝ) / 3) ≤ |A L (t j)|}
  -- Each mesh deviation is measurable by fixed-time evaluation.
  have hR_meas : MeasurableSet R := by
    have hR : R = ⋃ j, {L | (2 * m / 3) * x ^ (-(1 : ℝ) / 3) ≤ |A L (t j)|} := by
      ext L
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, R]
    rw [hR]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const
      ((((ContinuousMap.measurable_eval (t j)).comp (measurable_pi_apply (k.val - 1))).add_const
        ((t j) ^ 2)).add_const _).abs
  -- The modulus failure is a measurable superlevel set of the random modulus.
  let D : Set LineEnsemble := {L | u < M L}
  have hD_meas : MeasurableSet D := measurableSet_lt measurable_const hM
  -- Equation (55): outside the two bad events, split the deviation at the left mesh point.
  have hsplit : E ≤ᵐ[(P : Measure LineEnsemble)] R ∪ D := by
    filter_upwards [hinc] with L hL
    rintro ⟨q, hq, hbad⟩
    by_contra hgood
    have hR : L ∉ R := fun h => hgood (Or.inl h)
    have hD : M L ≤ u := le_of_not_gt (fun h => hgood (Or.inr h))
    obtain ⟨j, hj, hs, hs'⟩ := dv_airy_unit_mesh_cover (k.val ^ 2) (by positivity) a q hq
    have hj' : t j ∈ Icc a (a + 1) := by simpa [t, x, Nat.cast_pow] using hj
    have hs0 : 0 ≤ q - t j := by simpa [t, x, Nat.cast_pow] using hs
    have hs1 : q - t j ≤ 1 / x ^ 2 := by simpa [t, x, Nat.cast_pow] using hs'
    have hq' : t j + (q - t j) = q := by ring
    have hqt : t j + (q - t j) ∈ Icc a (a + 1) := hq'.symm ▸ hq
    have hi := hL (t j) (q - t j) hs0 hs1 hj' hqt
    rw [hq'] at hi
    have hib : |A L q - A L (t j)| ≤ (m / 3) * x ^ (-(1 : ℝ) / 3) := by
      have heq : A L q - A L (t j) =
          -((L (k.val - 1) (t j) + (t j) ^ 2) - (L (k.val - 1) q + q ^ 2)) := by
        dsimp [A]
        ring
      rw [heq, abs_neg]
      exact hi.trans ((mul_le_mul_of_nonneg_right hD hw.le).trans (by
        dsimp [u]; rw [div_mul_cancel₀ _ hw.ne']))
    have hr : |A L (t j)| < (2 * m / 3) * x ^ (-(1 : ℝ) / 3) :=
      lt_of_not_ge (fun h => hR ⟨j, h⟩)
    have ht := abs_add_le (A L q - A L (t j)) (A L (t j))
    rw [sub_add_cancel] at ht
    change m * x ^ (-(1 : ℝ) / 3) < |A L q| at hbad
    linarith
  -- The mesh factor and Gaussian tail each fit the printed exponential rate.
  have hrig' := hrig P hrect a k m hm_rig
  have hr : (P : Measure LineEnsemble).real R ≤ Cr * Real.exp (-m / 10) := by
    refine hrig'.trans ?_
    simpa [x, Nat.cast_add, Nat.cast_pow] using dv_airy_unit_mesh_absorb x m Cr hx hm_mesh hCr
  have hd' : (P : Measure LineEnsemble).real D ≤ Real.exp (-m / 10) :=
    (htail u hu0).trans (dv_airy_mesh_modulus_absorb x m Cm d u hx hm1 hCm hd
      ((le_max_right ..).trans hB) hu)
  calc
    (P : Measure LineEnsemble).real E ≤ (P : Measure LineEnsemble).real (R ∪ D) :=
      ENNReal.toReal_mono (by finiteness) (measure_mono_ae hsplit)
    _ ≤ (P : Measure LineEnsemble).real R + (P : Measure LineEnsemble).real D :=
      calc
        (P : Measure LineEnsemble).real (R ∪ D) =
            (P : Measure LineEnsemble).real (R \ D) + (P : Measure LineEnsemble).real D := by
          simpa only [sdiff_union_self] using
            (measureReal_union' (μ := (P : Measure LineEnsemble))
              (s₂ := D) disjoint_sdiff_left (hR_meas.diff hD_meas))
        _ ≤ _ := add_le_add (measureReal_mono (s₁ := R \ D) (s₂ := R) sdiff_subset) le_rfl
    _ ≤ (Cr + 1) * Real.exp (-m / 10) := by rw [add_mul, one_mul]; exact add_le_add hr hd'

/-- DV Corollary 6.3 on the actual path law. The same-law DV Theorem 6.2
modulus and the actual singleton clock rigidity give confinement on every
compact interval, with constants universal in the rank and window. -/
theorem dv_airy_wall_confinement :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto Q atTop (𝓝 P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun L (i : Fin (k * r)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (k : ℕ+) (a T : ℝ) (_ : 0 < T) (m : ℝ),
        β * Real.log ((k.val : ℝ) + 1) < m →
          (P : Measure LineEnsemble).real {L | ∃ q ∈ Icc a (a + T),
            m * (k.val : ℝ) ^ (-(1 : ℝ) / 3) <
              |L (k.val - 1) q + q ^ 2 + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
                (k.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤ (T + 1) * C * Real.exp (-m / 10) := by
  obtain ⟨β, C, hβ, hC, hunit⟩ := dv_airy_unit_wall_confinement
  refine ⟨β, C, hβ, hC, ?_⟩
  intro Q hQ P hP hstrict hrect k a T hT m hm
  let n := ⌊T⌋₊ + 1
  let E (j : Fin n) : Set LineEnsemble := {L | ∃ q ∈ Icc (a + j.val) (a + j.val + 1),
    m * (k.val : ℝ) ^ (-(1 : ℝ) / 3) <
      |L (k.val - 1) q + q ^ 2 + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        (k.val : ℝ) ^ ((2 : ℝ) / 3)|}
  -- DV Corollary 6.3 transports each unit-window event to [0,1] by stationarity.
  let j₀ := k.val - 1
  let proj : LineEnsemble → RowProfiles j₀ := fun L i => L i.val
  have hproj : Measurable proj := (continuous_pi fun i => continuous_apply i.val).measurable
  let S := P.map proj
  let r := m * (k.val : ℝ) ^ (-(1 : ℝ) / 3)
  let c := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * (k.val : ℝ) ^ ((2 : ℝ) / 3)
  let F (b : ℝ) : Set (RowProfiles j₀) := {f | ∃ q ∈ Icc b (b + 1),
    r < |f (Fin.last j₀) q + q ^ 2 + c|}
  have hF (b : ℝ) : MeasurableSet (F b) :=
    dv_airy_exceedance_measurable _ (continuous_apply (Fin.last j₀)) b (b + 1) r c
  have hstation (b : ℝ) : S.toMeasure (F b) = S.toMeasure (F 0) := by
    let shift : RowProfiles j₀ → RowProfiles j₀ := fun f i =>
      (f i).comp ⟨fun q => q - b, continuous_id.sub continuous_const⟩ +
        ⟨fun q => -2 * b * q + b ^ 2, by fun_prop⟩
    have hshift : Measurable shift := by
      apply Continuous.measurable (continuous_pi fun i => ?_)
      exact ((ContinuousMap.continuous_precomp
        (⟨fun q : ℝ => q - b, continuous_id.sub continuous_const⟩ : C(ℝ, ℝ))).comp
        (continuous_apply i)).add continuous_const
    have hmap : Measure.map shift S.toMeasure = S.toMeasure :=
      (actual_top_rows_time_symmetries P j₀ hrect).2 b
    have hpre : shift ⁻¹' F b = F 0 := by
      have hcenter (f : RowProfiles j₀) (q : ℝ) :
          shift f (Fin.last j₀) q + q ^ 2 = f (Fin.last j₀) (q - b) + (q - b) ^ 2 := by
        change f (Fin.last j₀) (q - b) + (-2 * b * q + b ^ 2) + q ^ 2 = _
        ring
      ext f
      change (∃ q ∈ Icc b (b + 1), r < |shift f (Fin.last j₀) q + q ^ 2 + c|) ↔
        ∃ q ∈ Icc (0 : ℝ) (0 + 1), r < |f (Fin.last j₀) q + q ^ 2 + c|
      constructor
      · rintro ⟨q, ⟨hlo, hhi⟩, hq⟩
        rw [hcenter] at hq
        exact ⟨q - b, ⟨by linarith, by linarith⟩, hq⟩
      · rintro ⟨q, ⟨hlo, hhi⟩, hq⟩
        refine ⟨q + b, ⟨by linarith, by linarith⟩, ?_⟩
        rwa [hcenter, add_sub_cancel_right]
    calc
      S.toMeasure (F b) = (S.toMeasure.map shift) (F b) := by rw [hmap]
      _ = S.toMeasure (F 0) := by rw [Measure.map_apply hshift (hF b), hpre]
  have hunit0 := hunit Q hQ P hP hstrict hrect k m hm
  have hwindow (j : Fin n) :
      (P : Measure LineEnsemble).real (E j) ≤ C * Real.exp (-m / 10) := by
    have hproj_measure (b : ℝ) :
        S.toMeasure (F b) = (P : Measure LineEnsemble) (proj ⁻¹' F b) := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hproj (hF b)]
    have h := hstation (a + j.val)
    rw [hproj_measure, hproj_measure] at h
    change (P : Measure LineEnsemble).real (proj ⁻¹' F 0) ≤ _ at hunit0
    change (P : Measure LineEnsemble).real (proj ⁻¹' F (a + j.val)) ≤ _
    simpa only [measureReal_def, h] using hunit0
  -- Cover the full interval by floor(T) + 1 unit windows, including the last endpoint.
  have hcover : {L | ∃ q ∈ Icc a (a + T),
      m * (k.val : ℝ) ^ (-(1 : ℝ) / 3) <
        |L (k.val - 1) q + q ^ 2 + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
          (k.val : ℝ) ^ ((2 : ℝ) / 3)|} ⊆ ⋃ j, E j := by
    rintro L ⟨q, hq, hbad⟩
    have hqa : 0 ≤ q - a := sub_nonneg.mpr hq.1
    have hqT : q - a ≤ T := by linarith [hq.2]
    let j : Fin n := ⟨⌊q - a⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hqT)⟩
    refine mem_iUnion.mpr ⟨j, q, ⟨?_, ?_⟩, hbad⟩
    · have hj := Nat.floor_le hqa
      change a + (⌊q - a⌋₊ : ℝ) ≤ q
      linarith
    · have hj := Nat.lt_floor_add_one (q - a)
      change q ≤ a + (⌊q - a⌋₊ : ℝ) + 1
      linarith
  have hn : (n : ℝ) ≤ T + 1 := by
    simpa [n] using add_le_add_right (Nat.floor_le hT.le) 1
  calc
    _ ≤ (P : Measure LineEnsemble).real (⋃ j, E j) := measureReal_mono hcover
    _ ≤ ∑ j, (P : Measure LineEnsemble).real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin n, C * Real.exp (-m / 10) := by
      apply Finset.sum_le_sum
      intro j _
      exact hwindow j
    _ = (n : ℝ) * C * Real.exp (-m / 10) := by
      simp [mul_assoc]
    _ ≤ _ := by gcongr

/-- DV Lemma 7.3, Step 4: Corollary 6.3 bounds failure of condition (i)
for the actual bottom wall beneath the top `2 * k` curves. -/
theorem dv_airy_actual_lower_wall_failure :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto Q atTop (𝓝 P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun L (i : Fin (k * r)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (k : ℕ) (_ : 2 ≤ k) (T : ℝ) (_ : 0 < T) (_ : T ≤ 1) (b : ℝ),
        β * Real.log (k : ℝ) < b →
          (P : Measure LineEnsemble).real {L | ∃ q ∈ Icc (0 : ℝ) T,
            -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) -
              q ^ 2 + b * (k : ℝ) ^ (-(1 : ℝ) / 3) < L (2 * k) q} ≤
            C * Real.exp (-b / 10) := by
  obtain ⟨β, C, hβ, hC, htail⟩ := dv_airy_wall_confinement
  refine ⟨3 * β, 2 * C, by positivity, by positivity, ?_⟩
  intro Q hQ P hP hstrict hrect k hk T hT hT1 b hb
  let j : ℕ+ := ⟨2 * k + 1, by omega⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hk2
  have hlog : Real.log ((j.val : ℝ) + 1) ≤ 3 * Real.log (k : ℝ) := calc
    _ ≤ Real.log (4 * (k : ℝ)) := by
      apply Real.log_le_log (by positivity)
      dsimp [j]
      push_cast
      linarith
    _ = Real.log (2 : ℝ) + Real.log (2 : ℝ) + Real.log (k : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) hk0.ne',
        Real.log_mul (by norm_num) (by norm_num)]
    _ ≤ _ := by linarith
  have hb0 : 0 < b := (mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ k))).trans_lt hb
  have hjb : β * Real.log ((j.val : ℝ) + 1) < b := by
    have hh := mul_le_mul_of_nonneg_left hlog hβ.le
    linarith
  have hkj : (k : ℝ) ≤ j.val := by
    dsimp [j]
    push_cast
    linarith
  have hscale := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hk0 hkj (by norm_num : -(1 : ℝ) / 3 ≤ 0)) hb0.le
  -- An upper-wall violation implies a two-sided deviation at rank 2k + 1.
  refine (measureReal_mono (s₂ := {L | ∃ q ∈ Icc (0 : ℝ) (0 + T),
      b * (j.val : ℝ) ^ (-(1 : ℝ) / 3) <
        |L (j.val - 1) q + q ^ 2 + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
          (j.val : ℝ) ^ ((2 : ℝ) / 3)|}) ?_).trans
    ((htail Q hQ P hP hstrict hrect j 0 T hT b hjb).trans ?_)
  · rintro L ⟨q, hq, hbad⟩
    refine ⟨q, by simpa only [zero_add] using hq, ?_⟩
    apply hscale.trans_lt
    apply lt_of_lt_of_le _ (le_abs_self _)
    have hjrow : j.val - 1 = 2 * k := by dsimp [j]
    rw [hjrow]
    change -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * (j.val : ℝ) ^ ((2 : ℝ) / 3) -
      q ^ 2 + b * (k : ℝ) ^ (-(1 : ℝ) / 3) < L (2 * k) q at hbad
    linarith
  · gcongr
    linarith

end PathLaws.DL
