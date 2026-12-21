/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.SquareDyadicLogModulus

/-! Uniform probability bounds for anisotropic positive edges. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PathLaws

/-- The spatial counterpart of `squareDyadic_threshold_rpow`: the square of the
level-normalized threshold has a linear level factor, as in DV Lemma 3.3,
equations (29)–(30), used by DOV Proposition 10.5 via `L:levy-est`. -/
theorem positiveEdge_spatial_threshold_sq {m : ℝ} (n : ℕ) :
    (m * ((n : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ 2 =
      m ^ 2 * ((n : ℝ) + 1) := by
  -- Squaring the half-power recovers the level factor.
  rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]

/-- The geometric level estimate for the mixed edge tails in DV Lemma 3.3,
equations (29)–(30), in the `L:levy-est` application of DOV Proposition 10.5.
The comparison with the supplied list count, finite union bound, and measurable
supremum witness are Lean's explicit implementation of that argument. -/
theorem positiveEdge_level_term (G a x : ℝ) (hG : 0 ≤ G) (hx : 1 ≤ x)
    (ha : G * Real.log 2 + 1 ≤ a) (n : ℕ) :
    (2 : ℝ) ^ (G * (n : ℝ)) * Real.exp (-a * x * ((n : ℝ) + 1)) ≤
      Real.exp (-a * x) * Real.exp (-(n : ℝ)) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ha0 : 0 ≤ a := by nlinarith [mul_nonneg hG hlog]
  have hax : a ≥ G * Real.log 2 + 1 := ha
  have hmul : a ≤ a * x := by nlinarith
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (show 0 ≤ a * x - (G * Real.log 2 + 1) by linarith) hn]

/-- The level-count estimate in the mixed edge-tail argument of DV Lemma 3.3,
equations (29)–(30), as used by DOV Proposition 10.5 through `L:levy-est`.
The finite union and supplied-list count comparison are explicit Lean steps. -/
theorem positiveEdge_level_sum (G a x : ℝ) (hG : 0 ≤ G) (hx : 1 ≤ x)
    (ha : G * Real.log 2 + 1 ≤ a) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (G * (n : ℝ)) *
      Real.exp (-a * x * ((n : ℝ) + 1))) ∧
    (∑' n : ℕ, (2 : ℝ) ^ (G * (n : ℝ)) *
      Real.exp (-a * x * ((n : ℝ) + 1))) ≤
      Real.exp (-a * x) * (1 - Real.exp (-1))⁻¹ := by
  let q : ℝ := Real.exp (-1)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    exact (Real.exp_lt_one_iff).2 (by norm_num)
  have hqn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hgeom : Summable (fun n : ℕ => Real.exp (-a * x) * q ^ n) :=
    (summable_geometric_of_norm_lt_one hqn).mul_left _
  have hmajor (n : ℕ) : (2 : ℝ) ^ (G * (n : ℝ)) *
      Real.exp (-a * x * ((n : ℝ) + 1)) ≤ Real.exp (-a * x) * q ^ n := by
    have he : Real.exp (-(n : ℝ)) = q ^ n := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [← he]
    exact positiveEdge_level_term G a x hG hx ha n
  have hs : Summable (fun n : ℕ => (2 : ℝ) ^ (G * (n : ℝ)) *
      Real.exp (-a * x * ((n : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hmajor hgeom
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, Real.exp (-a * x) * q ^ n :=
      Summable.tsum_le_tsum hmajor hs hgeom
    _ = Real.exp (-a * x) * (1 - Real.exp (-1))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hqn]

/-- Finite subadditivity for a level union of mixed edges, in the argument of
DV Lemma 3.3, equations (29)–(30), applied through `L:levy-est` in DOV
Proposition 10.5. Lean supplies the finite-list count comparison explicitly. -/
theorem positiveEdge_level_union {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (events : E → Set Ω) (N b : ℝ) (hb : 0 ≤ b)
    (hcard : (Fintype.card E : ℝ) ≤ N)
    (htail : ∀ e, μ.real (events e) ≤ b) :
    μ.real (⋃ e, events e) ≤ N * b := by
  calc
    _ ≤ ∑ e, μ.real (events e) := MeasureTheory.measureReal_iUnion_fintype_le _
    _ ≤ ∑ _e : E, b := Finset.sum_le_sum fun e _ => htail e
    _ = (Fintype.card E : ℝ) * b := by simp
    _ ≤ N * b := mul_le_mul_of_nonneg_right hcard hb

/-- The mixed positive-edge estimate from DV Lemma 3.3, equations (29)–(30),
used in DOV Proposition 10.5 as the application of its cited `L:levy-est`,
with the exponents of `P:mod-land`.
One measurable real constant controls the normalized increments on all levels at once
and has a stretched-exponential tail. -/
theorem positiveEdge_random_constant (c d G : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hG : 0 ≤ G) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : ℕ → Type*) [∀ n, Fintype (E n)]
        (spatial : ∀ n, E n → Bool) (length : ∀ n, E n → ℝ)
        (increment : ∀ n, E n → Ω → ℝ) (B : ℝ), 1 ≤ B →
        (∀ n, (Fintype.card (E n) : ℝ) ≤ B * (2 : ℝ) ^ (G * (n : ℝ))) →
        (∀ n e, 0 < length n e) →
        (∀ n e, Measurable (increment n e)) →
        (∀ n e ω, 0 ≤ increment n e ω) →
        (∀ n e (u : ℝ), 0 < u →
          μ.real {ω | u < increment n e ω /
            (length n e) ^ (if spatial n e then (1 : ℝ) / 2 else (1 : ℝ) / 3)} ≤
            c * Real.exp (-d * u ^ (if spatial n e then (2 : ℝ) else (3 : ℝ) / 2))) →
        ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 0 ≤ A ω) ∧
          (∀ᵐ ω ∂μ, ∀ n e, increment n e ω /
            (length n e) ^ (if spatial n e then (1 : ℝ) / 2 else (1 : ℝ) / 3) ≤
              A ω * ((n : ℝ) + 1) ^ (1 / (if spatial n e then (2 : ℝ) else (3 : ℝ) / 2))) ∧
          ∀ m : ℝ, 0 < m →
            μ.real {ω | m < A ω} ≤ C * B * Real.exp (-D * m ^ ((3 : ℝ) / 2)) := by
  -- Choose the scale before the probability space or the edge lists.
  let L := max 1 ((G * Real.log 2 + 1) / d)
  let a := d * L ^ ((3 : ℝ) / 2)
  let K := c * (1 - Real.exp (-1))⁻¹
  let C := max K (Real.exp a)
  have hL : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have ha : G * Real.log 2 + 1 ≤ a := by
    have hscale : G * Real.log 2 + 1 ≤ d * L := by
      rw [mul_comm d L]
      exact (div_le_iff₀ hd).mp (le_max_right 1 _)
    have hpower : L ≤ L ^ ((3 : ℝ) / 2) := by
      calc
        L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    exact hscale.trans (mul_le_mul_of_nonneg_left hpower hd.le)
  have hapos : 0 < a := mul_pos hd (Real.rpow_pos_of_pos hLpos _)
  have hC : 0 < C := (Real.exp_pos a).trans_le (le_max_right _ _)
  refine ⟨C, d, hC, hd, ?_⟩
  intro Ω _ μ _ E _ spatial length increment B hB hcard hlength hmeas hnonneg htail
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let β (n : ℕ) (e : E n) : ℝ := if spatial n e then 2 else 3 / 2
  let weight (n : ℕ) (e : E n) : ℝ := ((n : ℝ) + 1) ^ (1 / β n e)
  let normalized (n : ℕ) (e : E n) (ω : Ω) : ℝ :=
    increment n e ω / (length n e) ^ (if spatial n e then (1 : ℝ) / 2 else (1 : ℝ) / 3)
  have hweight (n : ℕ) (e : E n) : 0 < weight n e :=
    Real.rpow_pos_of_pos (by positivity) _
  -- Divide by both the physical mesh power and the scaled level multiplier.
  let q (p : Σ n, E n) (ω : Ω) : ℝ :=
    normalized p.1 p.2 ω / (L * weight p.1 p.2)
  let S (ω : Ω) : ℝ≥0∞ := ⨆ p : Σ n, E n, ENNReal.ofReal (q p ω)
  have hS : Measurable S := by
    apply Measurable.iSup
    intro p
    exact (((hmeas p.1 p.2).div_const _).div_const _).ennreal_ofReal
  let event (m : ℝ) (n : ℕ) (e : E n) : Set Ω := {ω | m < q ⟨n, e⟩ ω}
  -- Strict exceedance of the supremum is witnessed by an individual edge.
  have hS_event (m : ℝ) (hm : 0 ≤ m) :
      {ω | ENNReal.ofReal m < S ω} = ⋃ n, ⋃ e, event m n e := by
    rw [Set.iUnion_sigma']
    ext ω
    simp only [S, Set.mem_ofPred_eq, lt_iSup_iff, Set.mem_iUnion, event,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm]
  -- Both tail exponents give the same linear level factor at their respective weights.
  have hedge (m : ℝ) (hm : 1 ≤ m) (n : ℕ) (e : E n) :
      μ.real (event m n e) ≤ c * Real.exp (-a * m ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1)) := by
    have hLm : 1 ≤ L * m := one_le_mul_of_one_le_of_one_le hL hm
    have hLmpos : 0 < L * m := zero_lt_one.trans_le hLm
    have hevent : event m n e = {ω | (L * m) * weight n e < normalized n e ω} := by
      ext ω
      change m < normalized n e ω / (L * weight n e) ↔
        (L * m) * weight n e < normalized n e ω
      rw [lt_div_iff₀ (mul_pos hLpos (hweight n e)), mul_left_comm m L, ← mul_assoc]
    have hthreshold :
        ((L * m) * weight n e) ^ β n e = (L * m) ^ β n e * ((n : ℝ) + 1) := by
      cases h : spatial n e with
      | false =>
        have hrecip : 1 / ((3 : ℝ) / 2) = 2 / 3 := by norm_num
        simpa only [weight, β, h, Bool.false_eq_true, ite_false, hrecip] using
          squareDyadic_threshold_rpow hLmpos.le n
      | true =>
        simpa only [weight, β, h, ite_true, Real.rpow_two] using
          (positiveEdge_spatial_threshold_sq (m := L * m) n)
    have hβ : (3 : ℝ) / 2 ≤ β n e := by
      cases h : spatial n e <;> norm_num [β, h]
    have hpower : (L * m) ^ ((3 : ℝ) / 2) ≤ (L * m) ^ β n e :=
      Real.rpow_le_rpow_of_exponent_le hLm hβ
    have hdecay :
        a * m ^ ((3 : ℝ) / 2) ≤ d * (L * m) ^ β n e := by
      dsimp [a]
      rw [mul_assoc, ← Real.mul_rpow hLpos.le (zero_le_one.trans hm)]
      exact mul_le_mul_of_nonneg_left hpower hd.le
    rw [hevent]
    calc
      _ ≤ c * Real.exp (-d * (((L * m) * weight n e) ^ β n e)) :=
        htail n e _ (mul_pos hLmpos (hweight n e))
      _ ≤ _ := by
        rw [hthreshold, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by simpa only [neg_mul] using neg_le_neg hdecay)
            (by positivity))) hc.le
  -- Sum over the edges at each level, then apply the geometric level bound.
  have hlarge (m : ℝ) (hm : 1 ≤ m) :
      μ.real {ω | ENNReal.ofReal m < S ω} ≤
        K * B * Real.exp (-a * m ^ ((3 : ℝ) / 2)) := by
    have hx : 1 ≤ m ^ ((3 : ℝ) / 2) := Real.one_le_rpow hm (by norm_num)
    obtain ⟨hs, hsum⟩ := positiveEdge_level_sum G a _ hG hx ha
    let term (n : ℕ) := (2 : ℝ) ^ (G * (n : ℝ)) *
      Real.exp (-a * m ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1))
    have hlevel (n : ℕ) : μ.real (⋃ e, event m n e) ≤ (B * c) * term n := by
      calc
        _ ≤ (B * (2 : ℝ) ^ (G * (n : ℝ))) *
            (c * Real.exp (-a * m ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1))) :=
          positiveEdge_level_union μ (event m n) _ _ (by positivity) (hcard n) (hedge m hm n)
        _ = _ := by dsimp [term]; ring
    rw [hS_event m (zero_le_one.trans hm)]
    calc
      _ ≤ ∑' n, (B * c) * term n :=
        measureReal_iUnion_le_tsum_majorant μ (fun n => ⋃ e, event m n e) _
          (fun n => by dsimp [term]; positivity) (hs.mul_left _) hlevel
      _ ≤ (B * c) * (Real.exp (-a * m ^ ((3 : ℝ) / 2)) * (1 - Real.exp (-1))⁻¹) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hB0 hc.le)
      _ = _ := by dsimp [K]; ring
  -- Infinite values exceed every finite threshold, whose tail bound tends to zero.
  have hnull : μ {ω | S ω = ⊤} = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    apply le_antisymm ?_ (by positivity)
    have hexp := Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop (by norm_num : 0 < (3 : ℝ) / 2)).const_mul_atTop_of_neg
        (neg_neg_of_pos hapos))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [mul_zero] using hexp.const_mul (K * B))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
    calc
      _ ≤ μ.real {ω | ENNReal.ofReal m < S ω} := by
        refine measureReal_mono ?_ (measure_ne_top μ _)
        intro ω hω
        change ENNReal.ofReal m < S ω
        rw [show S ω = ⊤ from hω]
        exact ENNReal.ofReal_lt_top
      _ ≤ _ := hlarge m hm
  -- Convert to a finite real constant and recover every edge bound on the same event.
  refine ⟨fun ω => L * (S ω).toReal, measurable_const.mul hS.ennreal_toReal,
    fun _ => mul_nonneg hLpos.le ENNReal.toReal_nonneg, ?_, ?_⟩
  · have hfinite : ∀ᵐ ω ∂μ, S ω ≠ ⊤ := ae_iff.mpr (by simpa only [not_not] using hnull)
    filter_upwards [hfinite] with ω hω
    intro n e
    have hq : 0 ≤ q ⟨n, e⟩ ω :=
      div_nonneg (div_nonneg (hnonneg n e ω) (Real.rpow_nonneg (hlength n e).le _))
        (mul_pos hLpos (hweight n e)).le
    have hle := ENNReal.toReal_mono hω
      (le_iSup (fun p => ENNReal.ofReal (q p ω)) (⟨n, e⟩ : Σ n, E n))
    rw [ENNReal.toReal_ofReal hq] at hle
    change normalized n e ω ≤ (L * (S ω).toReal) * weight n e
    calc
      _ ≤ (S ω).toReal * (L * weight n e) :=
        (div_le_iff₀ (mul_pos hLpos (hweight n e))).mp hle
      _ = _ := by ac_rfl
  · intro m hm
    by_cases hlarge_m : L ≤ m
    · -- Undo the fixed rescaling in the tail exponent.
      have ht : 1 ≤ m / L := (le_div_iff₀ hLpos).mpr (by simpa only [one_mul] using hlarge_m)
      have hsubset : {ω | m < L * (S ω).toReal} ⊆ {ω | ENNReal.ofReal (m / L) < S ω} := by
        intro ω hω
        change m < L * (S ω).toReal at hω
        have hlt : m / L < (S ω).toReal :=
          (div_lt_iff₀ hLpos).mpr (by simpa only [mul_comm] using hω)
        have hlt' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg hm.le hLpos.le)).mpr hlt
        exact hlt'.trans_le ENNReal.ofReal_toReal_le
      have hrescale : a * (m / L) ^ ((3 : ℝ) / 2) = d * m ^ ((3 : ℝ) / 2) := by
        dsimp [a]
        rw [mul_assoc, ← Real.mul_rpow hLpos.le (div_nonneg hm.le hLpos.le),
          mul_div_cancel₀ _ hLpos.ne']
      calc
        _ ≤ μ.real {ω | ENNReal.ofReal (m / L) < S ω} := measureReal_mono hsubset
        _ ≤ K * B * Real.exp (-a * (m / L) ^ ((3 : ℝ) / 2)) := hlarge _ ht
        _ ≤ _ := by
          rw [neg_mul, hrescale, ← neg_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0) (Real.exp_pos _).le
    · -- Below the rescaling threshold the probability is at most one.
      have hdecay : d * m ^ ((3 : ℝ) / 2) ≤ a :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hm.le (le_of_not_ge hlarge_m) (by norm_num)) hd.le
      calc
        _ ≤ 1 := measureReal_le_one
        _ ≤ Real.exp a * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          simpa only [neg_mul, ← sub_eq_add_neg] using sub_nonneg.mpr hdecay
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_mul_of_one_le_right hC.le hB)) (Real.exp_pos _).le

/-- The four direction grids in the application of DOV Proposition 10.5 to
`P:mod-land` share one edge-control constant. Each direction may have its own
spatial/temporal classifier on each edge. The disjoint union of their supplied
lists compares its count by a factor of four, giving the same factor-four tail
prefactor. The mixed edge estimate comes from DV Lemma 3.3, equations (29)–(30),
applied through DOV's cited `L:levy-est`; the finite count comparison, finite
union, geometric level comparison, and measurable witness are supplied
explicitly by Lean for the given edge lists. -/
theorem positiveEdge_random_constant_four_directions (c d G : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hG : 0 ≤ G) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : Fin 4 → ℕ → Type*) [∀ j n, Fintype (E j n)]
        (spatial : ∀ j n, E j n → Bool) (length : ∀ j n, E j n → ℝ)
        (increment : ∀ j n, E j n → Ω → ℝ) (B : ℝ), 1 ≤ B →
        (∀ j n, (Fintype.card (E j n) : ℝ) ≤ B * (2 : ℝ) ^ (G * (n : ℝ))) →
        (∀ j n e, 0 < length j n e) →
        (∀ j n e, Measurable (increment j n e)) →
        (∀ j n e ω, 0 ≤ increment j n e ω) →
        (∀ j n e (u : ℝ), 0 < u →
          μ.real {ω | u < increment j n e ω /
            (length j n e) ^ (if spatial j n e then (1 : ℝ) / 2 else (1 : ℝ) / 3)} ≤
            c * Real.exp (-d * u ^ (if spatial j n e then (2 : ℝ) else (3 : ℝ) / 2))) →
        ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 0 ≤ A ω) ∧
          (∀ᵐ ω ∂μ, ∀ j n e, increment j n e ω /
            (length j n e) ^ (if spatial j n e then (1 : ℝ) / 2 else (1 : ℝ) / 3) ≤
              A ω * ((n : ℝ) + 1) ^ (1 / (if spatial j n e then (2 : ℝ) else (3 : ℝ) / 2))) ∧
          ∀ m : ℝ, 0 < m →
            μ.real {ω | m < A ω} ≤ (4 * C) * B * Real.exp (-D * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C, D, hC, hD, hshared⟩ := positiveEdge_random_constant c d G hc hd hG
  refine ⟨C, D, hC, hD, ?_⟩
  intro Ω _ μ _ E _ spatial length increment B hB hcard hlength hmeas hnonneg htail
  -- Pool the edges at each level without changing their mesh lengths or increments.
  have hcombined (n : ℕ) :
      (Fintype.card (Σ j, E j n) : ℝ) ≤ (4 * B) * (2 : ℝ) ^ (G * (n : ℝ)) := by
    calc
      _ = ∑ j : Fin 4, (Fintype.card (E j n) : ℝ) := by rw [Fintype.card_sigma, Nat.cast_sum]
      _ ≤ ∑ _j : Fin 4, B * (2 : ℝ) ^ (G * (n : ℝ)) :=
        Finset.sum_le_sum fun j _ => hcard j n
      _ = _ := by simp [mul_assoc]
  have hBcombined : 1 ≤ 4 * B := by linarith only [hB]
  obtain ⟨A, hA, hA0, hbound, hAtail⟩ :=
    hshared μ (fun n => Σ j, E j n) (fun n e => spatial e.1 n e.2)
      (fun n e => length e.1 n e.2) (fun n e => increment e.1 n e.2) (4 * B)
      hBcombined hcombined (fun n e => hlength e.1 n e.2) (fun n e => hmeas e.1 n e.2)
      (fun n e => hnonneg e.1 n e.2) (fun n e => htail e.1 n e.2)
  refine ⟨A, hA, hA0, ?_, ?_⟩
  · filter_upwards [hbound] with ω hω
    intro j n e
    exact hω n ⟨j, e⟩
  · intro m hm
    simpa only [← mul_assoc, mul_comm C 4] using hAtail m hm

end PathLaws
end
