/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGeneralOnePointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGeneralIncrementTail

/-! Log-time Brownian bulk increments, Brownian tail route Step 6. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

-- Algebraic core of the log-time normalization; the time increment is
-- `s² * (q² - 1)`, where `s = sqrt (exp u)` and `q = exp (h / 2)`.
private theorem log_time_increment_algebra (a s q r w₀ w₁ : ℝ)
    (hs : s ≠ 0) (hq : q ≠ 0) :
    a * ((q * s)⁻¹ * w₁ - 2 * r) - a * (s⁻¹ * w₀ - 2 * r) =
      a * (q * s)⁻¹ * (w₁ - w₀ - (s ^ 2 * (q ^ 2 - 1)) * (r / s)) +
      (q⁻¹ - 1) * (a * (s⁻¹ * w₀ - 2 * r)) +
      (a * r) * (q + q⁻¹ - 2) := by
  field_simp
  ring

/-- The exact log-time normalization identity in Brownian tail route Step 6.
The two real inputs are the bulk values at the earlier and later times. -/
theorem brownian_log_time_increment_decomposition (N u h w₀ w₁ : ℝ) (hN : 0 < N) :
    N ^ ((1 : ℝ) / 6) * (Real.exp (-(u + h) / 2) * w₁ - 2 * Real.sqrt N) -
      N ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) * w₀ - 2 * Real.sqrt N) =
    N ^ ((1 : ℝ) / 6) * Real.exp (-h / 2) / Real.sqrt (Real.exp u) *
      (w₁ - w₀ - Real.exp u * (Real.exp h - 1) * Real.sqrt (N / Real.exp u)) +
    (Real.exp (-h / 2) - 1) *
      (N ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) * w₀ - 2 * Real.sqrt N)) +
    N ^ ((2 : ℝ) / 3) * (Real.exp (h / 2) + Real.exp (-h / 2) - 2) := by
  -- Express both exponential times through their positive square roots.
  have hs : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have hq : Real.exp (h / 2) ^ 2 = Real.exp h := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hs2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hneg (x : ℝ) : Real.exp (-x / 2) = (Real.exp (x / 2))⁻¹ := by
    rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg]
  have hsum : Real.exp (-(u + h) / 2) =
      (Real.exp (h / 2) * Real.exp (u / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have hp : N ^ ((1 : ℝ) / 6) * Real.sqrt N = N ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]; congr 1; norm_num
  rw [Real.sqrt_div hN.le, hs, hsum, hneg, hneg]
  have hid := log_time_increment_algebra (N ^ ((1 : ℝ) / 6))
    (Real.exp (u / 2)) (Real.exp (h / 2)) (Real.sqrt N) w₀ w₁
    (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.exp_pos _))
  rw [hs2, hq, hp] at hid
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using hid

/-- The admissible log-time interval gives an admissible ordinary-time increment
with parameter two (Brownian tail route Step 6). -/
theorem brownian_log_time_duration_bound (N u h : ℝ) (hN : 1 ≤ N)
    (hh : 0 ≤ h) (hscale : h ≤ N ^ (-(1 : ℝ) / 3)) :
    0 ≤ Real.exp u * (Real.exp h - 1) ∧
    Real.exp u * (Real.exp h - 1) ≤ 2 * Real.exp u * N ^ (-(1 : ℝ) / 3) := by
  have hh1 : h ≤ 1 := hscale.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num))
  have hexp : Real.exp h - 1 ≤ 2 * h := by
    have hb := Real.abs_exp_sub_one_le (x := h) (by rwa [abs_of_nonneg hh])
    exact (le_abs_self _).trans (by simpa only [abs_of_nonneg hh] using hb)
  constructor
  · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp hh))
  · calc
      _ ≤ Real.exp u * (2 * h) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hscale (Real.exp_pos u).le]

/-- The exponential normalization has a quadratic deterministic remainder on a
log-time cell (Brownian tail route Step 6). -/
theorem brownian_log_time_remainder_bound (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    |Real.exp (h / 2) + Real.exp (-h / 2) - 2| ≤ h ^ 2 := by
  -- The linear terms in the two Taylor remainders cancel.
  have hp := Real.abs_exp_sub_one_sub_id_le (x := h / 2)
    (by rw [abs_of_nonneg (by linarith : 0 ≤ h / 2)]; linarith)
  have hn := Real.abs_exp_sub_one_sub_id_le (x := -h / 2)
    (by rw [abs_of_nonpos (by linarith : -h / 2 ≤ 0)]; linarith)
  calc
    _ = |(Real.exp (h / 2) - 1 - h / 2) +
        (Real.exp (-h / 2) - 1 - -h / 2)| := by congr 1; ring
    _ ≤ |Real.exp (h / 2) - 1 - h / 2| +
        |Real.exp (-h / 2) - 1 - -h / 2| := abs_add_le _ _
    _ ≤ h ^ 2 := by nlinarith only [hp, hn, sq_nonneg h]

/-- All three normalization errors fit the square-root scale on a log-time cell
(Brownian tail route Step 6). -/
theorem brownian_log_time_scales (N t h : ℝ) (hN : 1 ≤ N) (ht : 0 < t)
    (hh : 0 ≤ h) (hscale : h ≤ N ^ (-(1 : ℝ) / 3)) :
    (N ^ ((1 : ℝ) / 6) * Real.exp (-h / 2) / Real.sqrt t) *
        Real.sqrt (t * (Real.exp h - 1)) ≤ 2 * Real.sqrt (N ^ ((1 : ℝ) / 3) * h) ∧
    |Real.exp (-h / 2) - 1| ≤ Real.sqrt (N ^ ((1 : ℝ) / 3) * h) ∧
    N ^ ((2 : ℝ) / 3) * |Real.exp (h / 2) + Real.exp (-h / 2) - 2| ≤
      Real.sqrt (N ^ ((1 : ℝ) / 3) * h) := by
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hpow : 1 ≤ N ^ ((1 : ℝ) / 3) := Real.one_le_rpow hN (by norm_num)
  have hh1 : h ≤ 1 := hscale.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num))
  have hcancel : N ^ ((1 : ℝ) / 3) * N ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hNp]; norm_num
  have hq0 : 0 ≤ N ^ ((1 : ℝ) / 3) * h := mul_nonneg (by positivity) hh
  have hq1 : N ^ ((1 : ℝ) / 3) * h ≤ 1 := by
    calc
      _ ≤ N ^ ((1 : ℝ) / 3) * N ^ (-(1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = 1 := hcancel
  have hs0 := Real.sqrt_nonneg (N ^ ((1 : ℝ) / 3) * h)
  have hs2 := Real.sq_sqrt hq0
  have hhS : h ≤ Real.sqrt (N ^ ((1 : ℝ) / 3) * h) := by
    have hh2 : h ^ 2 ≤ h := by nlinarith only [hh, hh1]
    have hhq : h ≤ N ^ ((1 : ℝ) / 3) * h := by nlinarith only [hpow, hh]
    nlinarith only [hh2, hhq, hs2, hs0, hh]
  have hs1 : Real.sqrt (N ^ ((1 : ℝ) / 3) * h) ≤ 1 := by
    nlinarith only [hs2, hs0, hq1]
  have hp2 : (N ^ ((1 : ℝ) / 6)) ^ 2 = N ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]; congr 1; norm_num
  have hp4 : N ^ ((2 : ℝ) / 3) = (N ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]; congr 1; norm_num
  have he0 : 0 ≤ Real.exp h - 1 := sub_nonneg.mpr (Real.one_le_exp hh)
  have he2 : Real.exp h - 1 ≤ 2 * h := by
    have hb := Real.abs_exp_sub_one_le (x := h) (by rwa [abs_of_nonneg hh])
    exact (le_abs_self _).trans (by simpa only [abs_of_nonneg hh] using hb)
  have hen : Real.exp (-h / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor
  · -- Cancel the ordinary-time square root, then square the remaining bound.
    have hts : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
    rw [Real.sqrt_mul ht.le]
    have heq : N ^ ((1 : ℝ) / 6) * Real.exp (-h / 2) / Real.sqrt t *
        (Real.sqrt t * Real.sqrt (Real.exp h - 1)) =
        Real.exp (-h / 2) * (N ^ ((1 : ℝ) / 6) * Real.sqrt (Real.exp h - 1)) := by
      field_simp
    rw [heq]
    have hx0 : 0 ≤ N ^ ((1 : ℝ) / 6) * Real.sqrt (Real.exp h - 1) := by positivity
    have hx2 : (N ^ ((1 : ℝ) / 6) * Real.sqrt (Real.exp h - 1)) ^ 2 ≤
        2 * (N ^ ((1 : ℝ) / 3) * h) := by
      rw [mul_pow, hp2, Real.sq_sqrt he0]
      nlinarith only [mul_le_mul_of_nonneg_left he2 (Real.rpow_nonneg hNp.le ((1 : ℝ) / 3))]
    have hx : N ^ ((1 : ℝ) / 6) * Real.sqrt (Real.exp h - 1) ≤
        2 * Real.sqrt (N ^ ((1 : ℝ) / 3) * h) := by
      nlinarith only [hx2, hx0, hs0, hs2]
    exact (mul_le_of_le_one_left hx0 hen).trans hx
  constructor
  · have hb := Real.abs_exp_sub_one_le (x := -h / 2)
      (by rw [abs_of_nonpos (by linarith : -h / 2 ≤ 0)]; linarith)
    have hab : |-h / 2| = h / 2 := by rw [abs_of_nonpos (by linarith : -h / 2 ≤ 0)]; ring
    rw [hab] at hb
    exact (by linarith only [hb] : |Real.exp (-h / 2) - 1| ≤ h).trans hhS
  · calc
      _ ≤ N ^ ((2 : ℝ) / 3) * h ^ 2 := mul_le_mul_of_nonneg_left
        (brownian_log_time_remainder_bound h hh hh1) (by positivity)
      _ = (N ^ ((1 : ℝ) / 3) * h) ^ 2 := by rw [hp4]; ring
      _ ≤ Real.sqrt (N ^ ((1 : ℝ) / 3) * h) := by
        have hqS : N ^ ((1 : ℝ) / 3) * h ≤ Real.sqrt (N ^ ((1 : ℝ) / 3) * h) := by
          nlinarith only [hs2, hs0, hs1]
        nlinarith only [hq0, hq1, hqS]

/-- Strict log-time bulk increment events are measurable (Brownian tail route
Step 6); the threshold may be any real number. -/
theorem measurableSet_brownian_log_time_increment (n : ℕ+) (u h r : ℝ) :
    MeasurableSet {g | r <
      |(n.val : ℝ) ^ ((1 : ℝ) / 6) *
          (Real.exp (-(u + h) / 2) *
            shortExitBulkValue n 0 (Real.toNNReal (Real.exp (u + h))) zero_le g -
              2 * Real.sqrt (n.val : ℝ)) -
        (n.val : ℝ) ^ ((1 : ℝ) / 6) *
          (Real.exp (-u / 2) *
            shortExitBulkValue n 0 (Real.toNNReal (Real.exp u)) zero_le g -
              2 * Real.sqrt (n.val : ℝ))|} := by
  have hx (v : ℝ) : Measurable (fun g => (n.val : ℝ) ^ ((1 : ℝ) / 6) *
      (Real.exp (-v / 2) *
        shortExitBulkValue n 0 (Real.toNNReal (Real.exp v)) zero_le g -
          2 * Real.sqrt (n.val : ℝ))) :=
    (((measurable_shortExitBulkValue n 0 (Real.toNNReal (Real.exp v)) zero_le).const_mul
      (Real.exp (-v / 2))).sub_const _).const_mul _
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hx (u + h)).sub (hx u)))

/-- Pointwise Brownian bulk log-time increments have a uniform three-halves
 tail on each characteristic log-time cell (Brownian tail route Step 6). -/
theorem brownian_bulk_log_time_increment_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun
          (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
        ∀ (u h m : ℝ), 0 ≤ h → h ≤ (n.val : ℝ) ^ (-(1 : ℝ) / 3) → 0 ≤ m →
        (rectangleBrownianInputLaw n P).real {g |
          m * Real.sqrt ((n.val : ℝ) ^ ((1 : ℝ) / 3) * h) <
          |(n.val : ℝ) ^ ((1 : ℝ) / 6) *
              (Real.exp (-(u + h) / 2) *
                shortExitBulkValue n 0 (Real.toNNReal (Real.exp (u + h))) zero_le g -
                  2 * Real.sqrt (n.val : ℝ)) -
            (n.val : ℝ) ^ ((1 : ℝ) / 6) *
              (Real.exp (-u / 2) *
                shortExitBulkValue n 0 (Real.toNNReal (Real.exp u)) zero_le g -
                  2 * Real.sqrt (n.val : ℝ))|} ≤
            K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  classical
  obtain ⟨Ki, ci, hKi, hci, hi⟩ := brownian_bulk_increment_general_strict_tail 2 (by norm_num)
  obtain ⟨Kp, cp, hKp, hcp, hp⟩ := brownian_bulk_general_one_point_tail
  let c := min ci cp / (8 : ℝ) ^ ((3 : ℝ) / 2)
  have hc : 0 < c := div_pos (lt_min hci hcp) (by positivity)
  let K := Ki + Kp + Real.exp (c * (4 : ℝ) ^ ((3 : ℝ) / 2))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, c, hK, hc, ?_⟩
  intro n P _ hB hind u h m hh hscale hm
  let N : ℝ := n.val
  let ν := rectangleBrownianInputLaw n P
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast n.pos
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have : MeasureTheory.IsProbabilityMeasure ν :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  -- A bounded threshold is absorbed in an absolute prefactor.
  by_cases hm4 : m ≤ 4
  · have hmp : m ^ ((3 : ℝ) / 2) ≤ (4 : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hm hm4 (by norm_num)
    have he : 1 ≤ Real.exp (c * (4 : ℝ) ^ ((3 : ℝ) / 2)) *
        Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith only [hmp, hc])
    calc
      _ ≤ 1 := MeasureTheory.measureReal_le_one
      _ ≤ Real.exp (c * (4 : ℝ) ^ ((3 : ℝ) / 2)) *
          Real.exp (-c * m ^ ((3 : ℝ) / 2)) := he
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hKi, hKp])
        (Real.exp_pos _).le
  -- At zero duration the strict event is empty.
  by_cases hh0 : h = 0
  · subst h
    simp only [add_zero, mul_zero, Real.sqrt_zero, sub_self, abs_zero,
      lt_self_iff_false, Set.ofPred_false, MeasureTheory.measureReal_empty]
    positivity
  have hm4' : 4 ≤ m := le_of_lt (lt_of_not_ge hm4)
  let t : ℝ≥0 := Real.toNNReal (Real.exp u)
  let d : ℝ≥0 := Real.toNNReal (Real.exp u * (Real.exp h - 1))
  have ht : (t : ℝ) = Real.exp u := Real.coe_toNNReal _ (Real.exp_pos _).le
  have htpos : 0 < t := by exact_mod_cast (ht ▸ Real.exp_pos u)
  obtain ⟨hd0, hdscale⟩ := brownian_log_time_duration_bound N u h hN hh hscale
  have hd : (d : ℝ) = Real.exp u * (Real.exp h - 1) := Real.coe_toNNReal _ hd0
  have htd : t + d = Real.toNNReal (Real.exp (u + h)) := by
    apply NNReal.eq
    rw [NNReal.coe_add, ht, hd, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.exp_add]
    ring
  let S := Real.sqrt (N ^ ((1 : ℝ) / 3) * h)
  let a := N ^ ((1 : ℝ) / 6) * Real.exp (-h / 2) / Real.sqrt (Real.exp u)
  let b := N ^ ((1 : ℝ) / 6) / Real.sqrt (Real.exp u)
  let R := Real.sqrt (Real.exp u) * N ^ (-(1 : ℝ) / 6)
  let Y := fun g => shortExitBulkValue n 0 (t + d) zero_le g -
    shortExitBulkValue n 0 t zero_le g - (d : ℝ) * Real.sqrt (N / (t : ℝ))
  let Z := fun g => shortExitBulkValue n 0 t zero_le g - 2 * Real.sqrt (N * (t : ℝ))
  let X := fun v g => N ^ ((1 : ℝ) / 6) *
    (Real.exp (-v / 2) * shortExitBulkValue n 0 (Real.toNNReal (Real.exp v)) zero_le g -
      2 * Real.sqrt N)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hbr : b * R = 1 := by
    dsimp [b, R]
    have htne := ne_of_gt (Real.sqrt_pos.mpr (Real.exp_pos u))
    have hpow : N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6) = 1 := by
      rw [← Real.rpow_add hNp]; norm_num
    field_simp
    simpa only [neg_div] using hpow
  have hx (g) : X u g = b * Z g := by
    have he : Real.exp (-u / 2) = (Real.sqrt (Real.exp u))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
    dsimp only [X, b, Z]
    rw [ht, Real.sqrt_mul hNp.le, he]
    have htne := ne_of_gt (Real.sqrt_pos.mpr (Real.exp_pos u))
    field_simp
    ring
  obtain ⟨hascale, hbscale, hrem⟩ := brownian_log_time_scales N (Real.exp u) h
    hN (Real.exp_pos u) hh hscale
  change a * Real.sqrt (Real.exp u * (Real.exp h - 1)) ≤ 2 * S at hascale
  rw [← hd] at hascale
  have hdecomp (g) : X (u + h) g - X u g = a * Y g +
      (Real.exp (-h / 2) - 1) * X u g +
      N ^ ((2 : ℝ) / 3) * (Real.exp (h / 2) + Real.exp (-h / 2) - 2) := by
    dsimp [X, a, Y]
    rw [htd, ht, hd]
    exact brownian_log_time_increment_decomposition N u h _ _ hNp
  -- Outside the two reduced-threshold events the triangle inequality closes.
  have hsplit : {g | m * S < |X (u + h) g - X u g|} ⊆
      {g | (m / 8) * Real.sqrt (d : ℝ) < |Y g|} ∪
      {g | (m / 8) * R ≤ |Z g|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hg ⊢
    by_contra hn
    obtain ⟨hyi, hzi⟩ := not_or.mp hn
    have hy : |Y g| ≤ (m / 8) * Real.sqrt (d : ℝ) := le_of_not_gt hyi
    have hz : |Z g| ≤ (m / 8) * R := (lt_of_not_ge hzi).le
    have hxb : |X u g| ≤ m / 8 := by
      rw [hx, abs_mul, abs_of_nonneg hb0]
      calc
        _ ≤ b * ((m / 8) * R) := mul_le_mul_of_nonneg_left hz hb0
        _ = m / 8 := by rw [mul_left_comm, hbr, mul_one]
    have hyb : a * |Y g| ≤ (m / 4) * S := by
      calc
        _ ≤ a * ((m / 8) * Real.sqrt (d : ℝ)) := mul_le_mul_of_nonneg_left hy ha0
        _ = (m / 8) * (a * Real.sqrt (d : ℝ)) := by ring
        _ ≤ (m / 8) * (2 * S) := mul_le_mul_of_nonneg_left hascale (by positivity)
        _ = _ := by ring
    have hpb : |Real.exp (-h / 2) - 1| * |X u g| ≤ (m / 8) * S := by
      calc
        _ ≤ |Real.exp (-h / 2) - 1| * (m / 8) :=
          mul_le_mul_of_nonneg_left hxb (abs_nonneg _)
        _ ≤ S * (m / 8) := mul_le_mul_of_nonneg_right hbscale (by positivity)
        _ = _ := by ring
    have hbound : |X (u + h) g - X u g| ≤ (m / 4) * S + (m / 8) * S + S := by
      rw [hdecomp]
      calc
        _ ≤ |a * Y g| + |(Real.exp (-h / 2) - 1) * X u g| +
            |N ^ ((2 : ℝ) / 3) * (Real.exp (h / 2) + Real.exp (-h / 2) - 2)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by
          have hya : |a * Y g| = a * |Y g| := by rw [abs_mul, abs_of_nonneg ha0]
          have hpa : |(Real.exp (-h / 2) - 1) * X u g| =
              |Real.exp (-h / 2) - 1| * |X u g| := abs_mul _ _
          have hra : |N ^ ((2 : ℝ) / 3) * (Real.exp (h / 2) + Real.exp (-h / 2) - 2)| =
              N ^ ((2 : ℝ) / 3) * |Real.exp (h / 2) + Real.exp (-h / 2) - 2| := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hNp.le _)]
          rw [hya, hpa, hra]
          exact add_le_add (add_le_add hyb hpb) hrem
    have hs : 0 ≤ (m - 4) * S := mul_nonneg (sub_nonneg.mpr hm4') hS0
    nlinarith only [hg, hbound, hs, hS0]
  have hinc := hi n P hB hind t d htpos (by simpa only [ht, hd] using hdscale) (m / 8)
    (by positivity)
  have hpoint := hp n t htpos P hB hind (m / 8) (by positivity)
  change ν.real {g | (m / 8) * Real.sqrt (d : ℝ) < |Y g|} ≤ _ at hinc
  change ν.real {g | (m / 8) * (Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6)) ≤ |Z g|} ≤ _ at hpoint
  have hR : Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6) = R := by rw [ht]
  rw [hR] at hpoint
  -- The smaller of the endpoint exponents works for both reduced thresholds.
  have he (q : ℝ) (hq : min ci cp ≤ q) :
      Real.exp (-q * (m / 8) ^ ((3 : ℝ) / 2)) ≤
        Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
    apply Real.exp_le_exp.mpr
    rw [Real.div_rpow hm (by norm_num)]
    dsimp [c]
    have hpow : 0 ≤ m ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hm _
    have hden : 0 < (8 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hq hpow
    calc
      _ = -(q * m ^ ((3 : ℝ) / 2)) / (8 : ℝ) ^ ((3 : ℝ) / 2) := by ring
      _ ≤ -(min ci cp * m ^ ((3 : ℝ) / 2)) / (8 : ℝ) ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_right (neg_le_neg hmul) hden.le
      _ = _ := by ring
  change ν.real {g | m * S < |X (u + h) g - X u g|} ≤ _
  calc
    _ ≤ ν.real (_ ∪ _) := MeasureTheory.measureReal_mono hsplit
    _ ≤ _ + _ := MeasureTheory.measureReal_union_le _ _
    _ ≤ Ki * Real.exp (-ci * (m / 8) ^ ((3 : ℝ) / 2)) +
        Kp * Real.exp (-cp * (m / 8) ^ ((3 : ℝ) / 2)) := add_le_add hinc hpoint
    _ ≤ (Ki + Kp) * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
      have hei := mul_le_mul_of_nonneg_left (he ci (min_le_left _ _)) hKi.le
      have hep := mul_le_mul_of_nonneg_left (he cp (min_le_right _ _)) hKp.le
      nlinarith only [hei, hep]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [Real.exp_pos (c * (4 : ℝ) ^
      ((3 : ℝ) / 2))]) (Real.exp_pos _).le

end PathLaws.DL
end
