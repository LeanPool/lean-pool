/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicCellTail
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.SquareDyadicBilinear

/-! Square edge tails and bounds on the dyadic interpolant increments of DV Lemma 3.3. -/

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- A strict horizontal or vertical edge event at the corrected logarithmic threshold,
corresponding to DOV `L:levy-est`. The second index includes both boundary lines. -/
def squareDyadicEdgeEvent {Ω : Type*} (F : ℝ × ℝ → Ω → ℝ)
    (m : ℝ) (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1)) : Set Ω :=
  {ω | m * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(k : ℝ) / 2) <
    if d.val = 0 then
      |F (((i.val + 1 : ℕ) : ℝ) / 2 ^ k, (j.val : ℝ) / 2 ^ k) ω -
        F ((i.val : ℝ) / 2 ^ k, (j.val : ℝ) / 2 ^ k) ω|
    else
      |F ((j.val : ℝ) / 2 ^ k, ((i.val + 1 : ℕ) : ℝ) / 2 ^ k) ω -
        F ((j.val : ℝ) / 2 ^ k, (i.val : ℝ) / 2 ^ k) ω|}

/-- The countable union of the actual square-grid edge events is measurable when
point evaluations are measurable, as required in DOV `L:levy-est`. -/
theorem measurableSet_squareDyadicEdgeEvent_union {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ × ℝ → Ω → ℝ) (m : ℝ)
    (hmeas : ∀ x, x.1 ∈ Set.Icc (0 : ℝ) 1 → x.2 ∈ Set.Icc (0 : ℝ) 1 →
      Measurable (F x)) :
    MeasurableSet (⋃ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k))
      (j : Fin (2 ^ k + 1)), squareDyadicEdgeEvent F m k d i j) := by
  -- Fin bounds put the varying coordinate and the boundary-line coordinate in [0,1].
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro d
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  unfold squareDyadicEdgeEvent
  have hi : i.val < 2 ^ k := i.isLt
  have hj : j.val < 2 ^ k + 1 := j.isLt
  have hstep : i.val + 1 ≤ 2 ^ k := by omega
  have hcoord (n : ℕ) (hn : n ≤ 2 ^ k) :
      (n : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      exact_mod_cast hn
  have hjcoord : (j.val : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 := by
    apply hcoord
    omega
  have hicoord : (i.val : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    hcoord _ (Nat.le_of_lt hi)
  have hnext : ((i.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    hcoord _ hstep
  split
  · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hmeas _ hnext hjcoord).sub (hmeas _ hicoord hjcoord)))
  · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hmeas _ hjcoord hnext).sub (hmeas _ hjcoord hicoord)))

/-- The corrected level multiplier changes the increment exponent to a linear
factor in the level, as in DOV `L:levy-est`. -/
theorem squareDyadic_threshold_rpow {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    (m * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      m ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) := by
  -- Multiply the two exponents at the nonnegative level factor.
  rw [Real.mul_rpow hm (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  norm_num

/-- There are at most `4 * 4^k` actual horizontal and vertical square-grid
edges at level `k`, the counting step in DOV `L:levy-est`. -/
theorem squareDyadic_edge_count (k : ℕ) :
    2 * (2 ^ k) * (2 ^ k + 1) ≤ 4 * 4 ^ k := by
  -- There are two orientations and `2^k + 1` grid lines per orientation.
  have h : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hp : 4 ^ k = 2 ^ k * 2 ^ k := by simpa using (Nat.mul_pow 2 2 k)
  rw [hp]
  nlinarith


/-- Finite subadditivity and the square edge count, in DOV `L:levy-est`. -/
theorem square_log_level_union {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ)
    (E : Fin 2 → Fin (2 ^ k) → Fin (2 ^ k + 1) → Set Ω) (β : ℝ) (hβ : 0 ≤ β)
    (hedges : ∀ d i j, μ.real (E d i j) ≤ β)
    (hcard : 2 * 2 ^ k * (2 ^ k + 1) ≤ 4 * 4 ^ k) :
    μ.real (⋃ d, ⋃ i, ⋃ j, E d i j) ≤ 4 * (4 : ℝ)^k * β := by
  -- Package all three edge indices into a single finite type.
  let F : Fin 2 × (Fin (2 ^ k) × Fin (2 ^ k + 1)) → Set Ω :=
    fun p => E p.1 p.2.1 p.2.2
  have hUnion :
      (⋃ d, ⋃ i, ⋃ j, E d i j) =
        ⋃ p : Fin 2 × (Fin (2 ^ k) × Fin (2 ^ k + 1)), F p := by
    ext x
    simp [F]
  -- Apply finite subadditivity to the product-indexed family.
  have hA_real :
      μ.real (⋃ p : Fin 2 × (Fin (2 ^ k) × Fin (2 ^ k + 1)), F p) ≤
        (Fintype.card (Fin 2 × (Fin (2 ^ k) × Fin (2 ^ k + 1))) : ℝ) * β := by
    calc
      _ ≤ ∑ p, μ.real (F p) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin 2 × (Fin (2 ^ k) × Fin (2 ^ k + 1)), β := by
        exact Finset.sum_le_sum fun p _ => hedges p.1 p.2.1 p.2.2
      _ = _ := by simp
  have hcard' :
      Fintype.card (Fin 2 × (Fin (2 ^ k) × Fin (2 ^ k + 1))) ≤ 4 * 4 ^ k := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc] using hcard
  have hcard_real :
      (Fintype.card (Fin 2 × (Fin (2 ^ k) × Fin (2 ^ k + 1))) : ℝ) ≤
        4 * (4 : ℝ) ^ k := by
    exact_mod_cast hcard'
  rw [hUnion]
  exact hA_real.trans (mul_le_mul_of_nonneg_right hcard_real hβ)

/-- A geometric series absorbs the edge count at large thresholds, in DOV `L:levy-est`. -/
theorem square_log_level_sum (K c m : ℝ) (hK : 0 ≤ K)
    (hlarge : Real.log 8 ≤ c * m ^ ((3 : ℝ) / 2)) :
    (Summable fun k : ℕ =>
      4 * (4 : ℝ)^k * K * Real.exp (-c * m ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1))) ∧
    (∑' k : ℕ, 4 * (4 : ℝ)^k * K *
      Real.exp (-c * m ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1))) ≤
      8 * K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  -- At a large threshold the level ratio is at most one half.
  let A : ℝ := c * m ^ ((3 : ℝ) / 2)
  let q : ℝ := 4 * Real.exp (-A)
  let B : ℝ := 4 * K * Real.exp (-A)
  have hA_log : Real.log 8 ≤ A := by
    simpa [A] using hlarge
  have hexp : Real.exp (-A) ≤ (1 : ℝ) / 8 := by
    calc
      Real.exp (-A) ≤ Real.exp (-Real.log 8) :=
        Real.exp_le_exp.mpr (neg_le_neg hA_log)
      _ = (1 : ℝ) / 8 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
        norm_num
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq_half : q ≤ (1 : ℝ) / 2 := by
    dsimp [q]
    calc
      4 * Real.exp (-A) ≤ 4 * ((1 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = (1 : ℝ) / 2 := by norm_num
  have hq1 : q < 1 := by
    linarith
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by norm_num) hK) (Real.exp_pos _).le
  have hgeom : Summable (fun k : ℕ => q ^ k) :=
    summable_geometric_of_norm_lt_one hq_norm
  have hexp_pow (k : ℕ) :
      Real.exp (-A * (k : ℝ)) = Real.exp (-A) ^ k := by
    rw [mul_comm, Real.exp_nat_mul]
  -- Factor the level terms into a geometric series.
  have hterm :
      (fun k : ℕ =>
        4 * (4 : ℝ) ^ k * K * Real.exp (-A * ((k : ℝ) + 1))) =
        (fun k : ℕ => B * q ^ k) := by
    funext k
    calc
      4 * (4 : ℝ) ^ k * K * Real.exp (-A * ((k : ℝ) + 1)) =
          (4 * K * Real.exp (-A)) *
            ((4 : ℝ) ^ k * Real.exp (-A * (k : ℝ))) := by
        rw [show -A * ((k : ℝ) + 1) = -A + -A * (k : ℝ) by ring,
          Real.exp_add]
        ring
      _ = B * q ^ k := by
        dsimp [B, q]
        rw [mul_pow, ← hexp_pow k]
  have hsA :
      Summable (fun k : ℕ =>
        4 * (4 : ℝ) ^ k * K * Real.exp (-A * ((k : ℝ) + 1))) := by
    rw [hterm]
    exact hgeom.mul_left B
  have htsum :
      (∑' k : ℕ, 4 * (4 : ℝ) ^ k * K *
        Real.exp (-A * ((k : ℝ) + 1))) = B * (1 - q)⁻¹ := by
    calc
      (∑' k : ℕ, 4 * (4 : ℝ) ^ k * K *
          Real.exp (-A * ((k : ℝ) + 1))) = ∑' k : ℕ, B * q ^ k := by
        rw [hterm]
      _ = B * (∑' k : ℕ, q ^ k) := by
        rw [tsum_mul_left]
      _ = B * (1 - q)⁻¹ := by
        rw [tsum_geometric_of_norm_lt_one hq_norm]
  have hden : 0 < 1 - q := by
    linarith
  have hinv : (1 - q)⁻¹ ≤ (2 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hden).2
    nlinarith [hq_half]
  have hbound :
      (∑' k : ℕ, 4 * (4 : ℝ) ^ k * K *
        Real.exp (-A * ((k : ℝ) + 1))) ≤ 8 * K * Real.exp (-A) := by
    rw [htsum]
    calc
      B * (1 - q)⁻¹ ≤ B * 2 := mul_le_mul_of_nonneg_left hinv hB0
      _ = 8 * K * Real.exp (-A) := by
        dsimp [B]
        ring
  constructor
  · simpa [A, neg_mul] using hsA
  · simpa [A, neg_mul] using hbound

/-- The literal square-grid bad event is measurable and has the corrected
stretched-exponential tail, by the edge union in DOV `L:levy-est`. -/
theorem squareDyadicEdgeEvent_tail (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℝ × ℝ → Ω → ℝ),
      (∀ x, x.1 ∈ Set.Icc (0 : ℝ) 1 → x.2 ∈ Set.Icc (0 : ℝ) 1 →
        Measurable (F x)) →
      (∀ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1))
        (r : ℝ), 0 ≤ r →
        μ.real {ω | r * (2 : ℝ) ^ (-(k : ℝ) / 2) <
          if d.val = 0 then
            |F (((i.val + 1 : ℕ) : ℝ) / 2 ^ k, (j.val : ℝ) / 2 ^ k) ω -
              F ((i.val : ℝ) / 2 ^ k, (j.val : ℝ) / 2 ^ k) ω|
          else
            |F ((j.val : ℝ) / 2 ^ k, ((i.val + 1 : ℕ) : ℝ) / 2 ^ k) ω -
              F ((j.val : ℝ) / 2 ^ k, (i.val : ℝ) / 2 ^ k) ω|} ≤
          K * Real.exp (-c * r ^ ((3 : ℝ) / 2))) →
      ∀ m : ℝ, 0 ≤ m →
        MeasurableSet (⋃ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k))
          (j : Fin (2 ^ k + 1)), squareDyadicEdgeEvent F m k d i j) ∧
        μ.real (⋃ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k))
          (j : Fin (2 ^ k + 1)), squareDyadicEdgeEvent F m k d i j) ≤
          A * Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by
  refine ⟨8 * K + 8, c, by positivity, hc, ?_⟩
  intro Ω _ μ _ F hmeas htail m hm
  constructor
  · exact measurableSet_squareDyadicEdgeEvent_union F m hmeas
  · -- The large-threshold level estimates form a geometric series.
    by_cases hlarge : Real.log 8 ≤ c * m ^ ((3 : ℝ) / 2)
    · let a : ℕ → ℝ := fun k => 4 * (4 : ℝ) ^ k * K *
          Real.exp (-c * m ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1))
      have hs := square_log_level_sum K c m hK.le hlarge
      have hlevel (k : ℕ) : μ.real (⋃ (d : Fin 2) (i : Fin (2 ^ k))
          (j : Fin (2 ^ k + 1)), squareDyadicEdgeEvent F m k d i j) ≤ a k := by
        have hedge (d : Fin 2) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1)) :
            μ.real (squareDyadicEdgeEvent F m k d i j) ≤
              K * Real.exp (-c * m ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1)) := by
          have ht := htail k d i j (m * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3))
            (mul_nonneg hm (Real.rpow_nonneg (by positivity) _))
          rw [squareDyadic_threshold_rpow hm] at ht
          simpa only [squareDyadicEdgeEvent, mul_assoc] using ht
        simpa only [a, mul_assoc] using square_log_level_union μ k
          (squareDyadicEdgeEvent F m k)
          (K * Real.exp (-c * m ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1)))
          (by positivity) hedge (squareDyadic_edge_count k)
      have hu := measureReal_iUnion_le_tsum_majorant μ
        (fun k => ⋃ (d : Fin 2) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1)),
          squareDyadicEdgeEvent F m k d i j) a
        (fun k => by dsimp [a]; positivity) hs.1 hlevel
      calc
        _ ≤ ∑' k, a k := hu
        _ ≤ 8 * K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := hs.2
        _ ≤ (8 * K + 8) * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
          nlinarith [Real.exp_pos (-c * m ^ ((3 : ℝ) / 2))]
    · -- For small thresholds total probability is at most one.
      have he : (1 : ℝ) / 8 ≤ Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
        calc
          (1 : ℝ) / 8 = Real.exp (-Real.log 8) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
            norm_num
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
      have hbound : 1 ≤ (8 * K + 8) * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
        nlinarith [mul_nonneg hK.le (Real.exp_pos (-c * m ^ ((3 : ℝ) / 2))).le]
      exact measureReal_le_one.trans hbound

open DL

private theorem squareDyadic_vertex_val (n i : ℕ) (hi : i ≤ squareDyadicSize n) :
    (squareDyadicVertex n i : ℝ) = (i : ℝ) / squareDyadicSize n := by
  have hi' : (i : ℝ) ≤ squareDyadicSize n := by exact_mod_cast hi
  simp only [squareDyadicVertex, min_eq_left hi']

private theorem squareDyadic_size_pos (n : ℕ) : (0 : ℝ) < squareDyadicSize n := by
  simp only [squareDyadicSize, Nat.cast_pow, Nat.cast_ofNat]
  positivity

private theorem squareDyadic_scale_vertex (n i : ℕ) (hi : i ≤ squareDyadicSize n) :
    (squareDyadicSize n : ℝ) * (squareDyadicVertex n i : ℝ) = i := by
  rw [squareDyadic_vertex_val n i hi]
  field_simp [(squareDyadic_size_pos n).ne']

private theorem squareDyadic_cell_cover (n : ℕ) (x : SquareUnitInterval) :
    ∃ i : ℕ, i < squareDyadicSize n ∧
      (i : ℝ) ≤ (squareDyadicSize n : ℝ) * x ∧ (squareDyadicSize n : ℝ) * x ≤ (i : ℝ) + 1 := by
  have hsize : squareDyadicMesh n + 1 = squareDyadicSize n := by
    have h : 0 < squareDyadicSize n := by exact_mod_cast squareDyadic_size_pos n
    unfold squareDyadicMesh
    omega
  obtain ⟨i, h₀, h₁⟩ := temporalGrid_cell_cover (squareDyadicMesh n) (squareDyadicNormalize n x)
    (squareDyadicNormalize n x).property.1 (squareDyadicNormalize n x).property.2
  exact ⟨i.val, hsize ▸ i.isLt, h₀, h₁⟩

private theorem squareDyadic_coarse_cell (n i : ℕ) (x : SquareUnitInterval)
    (h₀ : (i : ℝ) ≤ (squareDyadicSize (n + 1) : ℝ) * x)
    (h₁ : (squareDyadicSize (n + 1) : ℝ) * x ≤ (i : ℝ) + 1) :
    (↑(i / 2) : ℝ) ≤ (squareDyadicSize n : ℝ) * x ∧
      (squareDyadicSize n : ℝ) * x ≤ (↑(i / 2) : ℝ) + 1 := by
  -- Fine cells with indices 2j and 2j+1 both lie in coarse cell j.
  have hsize : (squareDyadicSize (n + 1) : ℝ) = 2 * squareDyadicSize n := by
    simp only [squareDyadicSize, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hl : (2 : ℝ) * ↑(i / 2) ≤ i := by exact_mod_cast (show 2 * (i / 2) ≤ i by omega)
  have hu : (i : ℝ) + 1 ≤ 2 * (↑(i / 2) + 1) := by
    exact_mod_cast (show i + 1 ≤ 2 * (i / 2 + 1) by omega)
  rw [hsize, mul_assoc] at h₀ h₁
  constructor <;> linarith only [h₀, h₁, hl, hu]

private def squareCoordinateLine (vertical : Bool) (y x : SquareUnitInterval) : SquareUnit :=
  if vertical then (y, x) else (x, y)

private theorem squareDyadicInterpolant_line_affine (n : ℕ) (H : SquareUnit → ℝ)
    (vertical : Bool) (y : SquareUnitInterval) (i : ℕ) :
    ∃ a b : ℝ, ∀ x : SquareUnitInterval, (i : ℝ) ≤ (squareDyadicSize n : ℝ) * x →
      (squareDyadicSize n : ℝ) * x ≤ (i : ℝ) + 1 →
      squareDyadicInterpolant n H (squareCoordinateLine vertical y x) = a * (x : ℝ) + b := by
  -- Fix the transverse coordinate in the bilinear cell formula.
  obtain ⟨j, _, hj₀, hj₁⟩ := squareDyadic_cell_cover n y
  let v := (squareDyadicSize n : ℝ) * (y : ℝ) - j
  cases vertical
  · let P (u : ℝ) := temporalGridBilinear
      (H (squareDyadicVertex n i, squareDyadicVertex n j))
      (H (squareDyadicVertex n (i + 1), squareDyadicVertex n j))
      (H (squareDyadicVertex n i, squareDyadicVertex n (j + 1)))
      (H (squareDyadicVertex n (i + 1), squareDyadicVertex n (j + 1))) u v
    refine ⟨(P 1 - P 0) * squareDyadicSize n, P 0 - (P 1 - P 0) * i, ?_⟩
    intro x h₀ h₁
    change squareDyadicInterpolant n H (x, y) = _
    rw [squareDyadicInterpolant_eq_cell n H (x, y) i j h₀ h₁ hj₀ hj₁]
    dsimp [P, v, temporalGridBilinear]
    ring
  · let P (u : ℝ) := temporalGridBilinear
      (H (squareDyadicVertex n j, squareDyadicVertex n i))
      (H (squareDyadicVertex n (j + 1), squareDyadicVertex n i))
      (H (squareDyadicVertex n j, squareDyadicVertex n (i + 1)))
      (H (squareDyadicVertex n (j + 1), squareDyadicVertex n (i + 1))) v u
    refine ⟨(P 1 - P 0) * squareDyadicSize n, P 0 - (P 1 - P 0) * i, ?_⟩
    intro x h₀ h₁
    change squareDyadicInterpolant n H (y, x) = _
    rw [squareDyadicInterpolant_eq_cell n H (y, x) j i hj₀ hj₁ h₀ h₁]
    dsimp [P, v, temporalGridBilinear]
    ring

private theorem squareDyadicIncrement_line_affine (n : ℕ) (H : SquareUnit → ℝ)
    (vertical : Bool) (y : SquareUnitInterval) (i : ℕ) :
    ∃ a b : ℝ, ∀ x : SquareUnitInterval, (i : ℝ) ≤ (squareDyadicSize n : ℝ) * x →
      (squareDyadicSize n : ℝ) * x ≤ (i : ℝ) + 1 →
      squareDyadicIncrement n H (squareCoordinateLine vertical y x) = a * (x : ℝ) + b := by
  obtain ⟨a, b, hfine⟩ := squareDyadicInterpolant_line_affine n H vertical y i
  cases n with
  | zero =>
    -- The level minus one interpolant is constant.
    refine ⟨a, b - H (⟨0, by norm_num⟩, ⟨0, by norm_num⟩), ?_⟩
    intro x hx₀ hx₁
    change squareDyadicInterpolant 0 H (squareCoordinateLine vertical y x) -
      H (⟨0, by norm_num⟩, ⟨0, by norm_num⟩) = _
    rw [hfine x hx₀ hx₁]
    ring
  | succ n =>
    -- Restrict the coarse bilinear polynomial to the fine cell and subtract.
    obtain ⟨c, d, hcoarse⟩ := squareDyadicInterpolant_line_affine n H vertical y (i / 2)
    refine ⟨a - c, b - d, ?_⟩
    intro x hx₀ hx₁
    obtain ⟨hc₀, hc₁⟩ := squareDyadic_coarse_cell n i x hx₀ hx₁
    change squareDyadicInterpolant (n + 1) H (squareCoordinateLine vertical y x) -
      squareDyadicInterpolant n H (squareCoordinateLine vertical y x) = _
    rw [hfine x hx₀ hx₁, hcoarse x hc₀ hc₁]
    ring

private theorem squareDyadic_line_sub_le (n : ℕ) (f : SquareUnitInterval → ℝ) (L : ℝ)
    (hcell : ∀ (i : ℕ), i < squareDyadicSize n → ∀ x z : SquareUnitInterval,
      (i : ℝ) ≤ (squareDyadicSize n : ℝ) * x →
      (squareDyadicSize n : ℝ) * z ≤ (i : ℝ) + 1 → (x : ℝ) ≤ z →
      |f z - f x| ≤ L * ((z : ℝ) - x))
    (x z : SquareUnitInterval) (hxz : (x : ℝ) ≤ z) :
    |f z - f x| ≤ L * ((z : ℝ) - x) := by
  -- Traverse the cells from the right, putting a cut at each crossed vertex.
  obtain ⟨j, hj, hz₀, hz₁⟩ := squareDyadic_cell_cover n z
  induction j generalizing z with
  | zero =>
    exact hcell 0 hj x z (by simpa using mul_nonneg (squareDyadic_size_pos n).le x.property.1) hz₁
      hxz
  | succ j ih =>
    by_cases hx₀ : (↑(j + 1) : ℝ) ≤ (squareDyadicSize n : ℝ) * x
    · exact hcell (j + 1) hj x z hx₀ hz₁ hxz
    · let w := squareDyadicVertex n (j + 1)
      have hw : (squareDyadicSize n : ℝ) * (w : ℝ) = (↑(j + 1) : ℝ) :=
        squareDyadic_scale_vertex n (j + 1) hj.le
      have hxw : (x : ℝ) ≤ w := (mul_le_mul_iff_right₀ (squareDyadic_size_pos n)).mp
        (by rw [hw]; exact le_of_not_ge hx₀)
      have hwz : (w : ℝ) ≤ z := (mul_le_mul_iff_right₀ (squareDyadic_size_pos n)).mp
        (by rw [hw]; exact hz₀)
      have hleft := ih w hxw (by omega) (by rw [hw]; push_cast; linarith)
        (by rw [hw, Nat.cast_add, Nat.cast_one])
      have hright := hcell (j + 1) hj w z hw.ge hz₁ hwz
      -- The two piece lengths add to the original coordinate displacement.
      linarith only [abs_sub_le (f z) (f w) (f x), hleft, hright]

/-- The coordinate increment estimate in DV Lemma 3.3, equation (26), with
the factor two from bounding the slope by the two endpoint absolute values. -/
theorem squareDyadicIncrement_coordinate_bound (n : ℕ) (H : SquareUnit → ℝ)
    (x z y : SquareUnitInterval) :
    let G := squareDyadicIncrement n H
    |G (z, y) - G (x, y)| ≤
      2 * (squareDyadicSize n : ℝ) * ‖G‖ * |(z : ℝ) - x| ∧
    |G (y, z) - G (y, x)| ≤
      2 * (squareDyadicSize n : ℝ) * ‖G‖ * |(z : ℝ) - x| := by
  let G := squareDyadicIncrement n H
  have hline (vertical : Bool) (x z : SquareUnitInterval) (hxz : (x : ℝ) ≤ z) :
      |G (squareCoordinateLine vertical y z) - G (squareCoordinateLine vertical y x)| ≤
        2 * (squareDyadicSize n : ℝ) * ‖G‖ * ((z : ℝ) - x) := by
    apply squareDyadic_line_sub_le n _ _ _ x z hxz
    intro i hi u v hu hv huv
    obtain ⟨a, b, ha⟩ := squareDyadicIncrement_line_affine n H vertical y i
    let lo := squareDyadicVertex n i
    let hiVertex := squareDyadicVertex n (i + 1)
    have hlo := squareDyadic_scale_vertex n i hi.le
    have hhi := squareDyadic_scale_vertex n (i + 1) (by omega : i + 1 ≤ squareDyadicSize n)
    change (squareDyadicSize n : ℝ) * (lo : ℝ) = i at hlo
    change (squareDyadicSize n : ℝ) * (hiVertex : ℝ) = _ at hhi
    rw [Nat.cast_add, Nat.cast_one] at hhi
    have hwidth : ((hiVertex : ℝ) - lo) * squareDyadicSize n = 1 := by
      linarith only [hlo, hhi]
    have hends : (G (squareCoordinateLine vertical y hiVertex) -
        G (squareCoordinateLine vertical y lo)) * squareDyadicSize n = a := by
      rw [ha hiVertex (by linarith only [hhi]) hhi.le, ha lo hlo.ge (by linarith only [hlo])]
      linear_combination a * hwidth
    -- The slope is the endpoint difference divided by the fine mesh width.
    have habs (p : SquareUnit) : |G p| ≤ ‖G‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm G p
    have hslope : |a| ≤ 2 * (squareDyadicSize n : ℝ) * ‖G‖ := by
      rw [← hends, abs_mul, abs_of_pos (squareDyadic_size_pos n)]
      have h := (abs_sub _ _).trans (add_le_add
        (habs (squareCoordinateLine vertical y hiVertex)) (habs (squareCoordinateLine vertical y
          lo)))
      linarith only [mul_le_mul_of_nonneg_right h (squareDyadic_size_pos n).le]
    have horder := mul_le_mul_of_nonneg_left huv (squareDyadic_size_pos n).le
    change |G (squareCoordinateLine vertical y v) - G (squareCoordinateLine vertical y u)| ≤ _
    rw [ha v (hu.trans horder) hv, ha u hu (horder.trans hv),
      show a * (v : ℝ) + b - (a * (u : ℝ) + b) = a * ((v : ℝ) - u) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr huv)
  have hboth (vertical : Bool) :
      |G (squareCoordinateLine vertical y z) - G (squareCoordinateLine vertical y x)| ≤
        2 * (squareDyadicSize n : ℝ) * ‖G‖ * |(z : ℝ) - x| := by
    rcases le_total (x : ℝ) (z : ℝ) with hxz | hzx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxz)]
      exact hline vertical x z hxz
    · rw [abs_sub_comm (z : ℝ), abs_of_nonneg (sub_nonneg.mpr hzx), abs_sub_comm]
      exact hline vertical z x hzx
  exact ⟨hboth false, hboth true⟩

/-- The common-cell bound in DV Lemma 3.3, equation (28), on the complement of
the corrected square edge event of DOV `L:levy-est`. -/
theorem squareDyadicIncrement_norm_le_of_not_mem {Ω : Type*} (F : ℝ × ℝ → Ω → ℝ)
    (m : ℝ) (hm : 0 ≤ m) (ω : Ω)
    (hω : ω ∉ ⋃ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k))
      (j : Fin (2 ^ k + 1)), squareDyadicEdgeEvent F m k d i j) (n : ℕ) :
    ‖squareDyadicIncrement n (fun p => F (p.1, p.2) ω)‖ ≤
      4 * (m * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(n : ℝ) / 2)) := by
  let H : SquareUnit → ℝ := fun p => F (p.1, p.2) ω
  let T (k : ℕ) := m * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(k : ℝ) / 2)
  have hT (k : ℕ) : 0 ≤ T k := by dsimp [T]; positivity
  -- The accepted interpolants use the same vertices as the square events.
  have hedge (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1)) :
      ω ∉ squareDyadicEdgeEvent F m k d i j := by
    intro he
    exact hω (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨d,
      Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, he⟩⟩⟩⟩)
  have hvertex (k i : ℕ) (hi : i ≤ squareDyadicSize k) :
      (squareDyadicVertex k i : ℝ) = (i : ℝ) / (2 : ℝ) ^ k := by
    rw [squareDyadic_vertex_val k i hi, squareDyadicSize, Nat.cast_pow, Nat.cast_ofNat]
  have hx (k a b : ℕ) (ha : a < squareDyadicSize k) (hb : b ≤ squareDyadicSize k) :
      |H (squareDyadicVertex k (a + 1), squareDyadicVertex k b) -
        H (squareDyadicVertex k a, squareDyadicVertex k b)| ≤ T k := by
    have he := hedge k 0 ⟨a, ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩
    simpa [squareDyadicEdgeEvent, H, T, hvertex k (a + 1) (Nat.succ_le_of_lt ha),
      hvertex k a ha.le, hvertex k b hb] using he
  have hy (k a b : ℕ) (ha : a ≤ squareDyadicSize k) (hb : b < squareDyadicSize k) :
      |H (squareDyadicVertex k a, squareDyadicVertex k (b + 1)) -
        H (squareDyadicVertex k a, squareDyadicVertex k b)| ≤ T k := by
    have he := hedge k 1 ⟨b, hb⟩ ⟨a, Nat.lt_succ_of_le ha⟩
    simpa [squareDyadicEdgeEvent, H, T, hvertex k (b + 1) (Nat.succ_le_of_lt hb),
      hvertex k b hb.le, hvertex k a ha] using he
  -- Apply the accepted common-cell estimate, including its separate base case.
  change ‖squareDyadicIncrement n H‖ ≤ 4 * T n
  cases n with
  | zero =>
    exact (squareDyadicIncrement_zero_norm H (T 0) (hT 0) (hx 0) (hy 0)).trans
      (by linarith only [hT 0])
  | succ n =>
    exact squareDyadicIncrement_succ_norm n H (T (n + 1)) (hT _) (hx _) (hy _)

/-- The fine-level weights in DV Lemma 3.3, equation (27), sum to at most a
universal multiple of the weight at the split, with the corrected power two-thirds. -/
theorem squareDyadic_weighted_sum_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (m : ℝ), 0 ≤ m → ∀ k n : ℕ,
      (∑ j ∈ Finset.range n, 2 * (m * (((k + j + 1 : ℕ) : ℝ) + 1) ^ ((2 : ℝ) / 3) *
        (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2))) ≤
      M * m * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  let q : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 2)
  let v : ℕ → ℝ := fun j => ((j : ℝ) + 2) * q ^ j
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  -- A linear polynomial times q^j is summable by the geometric series.
  have hv : Summable v := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hqn
    have h₂ := (summable_geometric_of_norm_lt_one hqn).mul_left (2 : ℝ)
    have h := h₁.add h₂
    convert h using 1; ext j; simp [v, pow_one]; ring
  have hv0 (j : ℕ) : 0 ≤ v j := by dsimp [v]; positivity
  refine ⟨2 * ∑' j, v j + 1, by positivity, ?_⟩
  intro m hm k n
  let S : ℝ := m * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(k : ℝ) / 2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  -- Split the level exponent and bound the shifted polynomial factor.
  have hterm (j : ℕ) :
      2 * (m * (((k + j + 1 : ℕ) : ℝ) + 1) ^ ((2 : ℝ) / 3) *
        (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2)) ≤ 2 * S * v j := by
    have hp : (((k + j + 1 : ℕ) : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤
        ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * ((j : ℝ) + 2) := by
      have hi : ((k + j + 1 : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) * ((j : ℝ) + 2) := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((k + j + 1 : ℕ) : ℝ) + 1) hi (by
        norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2)] at hr
      exact hr.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le (by have := Nat.cast_nonneg (α := ℝ) j; linarith) (by
          norm_num)) (by positivity))
    have hpow : (2 : ℝ) ^ (-((k + j + 1 : ℕ) : ℝ) / 2) ≤
        (2 : ℝ) ^ (-(k : ℝ) / 2) * q ^ j := by
      have he : -((k + j + 1 : ℕ) : ℝ) / 2 = -(k : ℝ) / 2 + (-(1 : ℝ) / 2) * j + (-(1 : ℝ) / 2)
        := by push_cast; ring
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul_natCast (by norm_num : (0 : ℝ)
          ≤ 2)]
      change (2 : ℝ) ^ (-(k : ℝ) / 2) * q ^ j * q ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) * q ^ j
      nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(k : ℝ) / 2))
        (pow_nonneg hq0 j)]
    dsimp [S, v]
    have := mul_le_mul hp hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by positivity : 0
      ≤ ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * ((j : ℝ) + 2))
    nlinarith [mul_nonneg hm (sub_nonneg.mpr this)]
  have hfinite : (∑ j ∈ Finset.range n, v j) ≤ ∑' j, v j :=
    hv.sum_le_tsum (Finset.range n) (fun j _ => hv0 j)
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2 * S * v j := Finset.sum_le_sum fun j _ => hterm j
    _ = 2 * S * ∑ j ∈ Finset.range n, v j := by rw [Finset.mul_sum]
    _ ≤ 2 * S * ∑' j, v j := mul_le_mul_of_nonneg_left hfinite (by positivity)
    _ ≤ (2 * ∑' j, v j + 1) * m * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      dsimp [S] at *
      nlinarith

end PathLaws
end
