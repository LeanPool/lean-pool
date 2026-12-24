/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryPreliminaryIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopClockTails

/-! # DV airy top long increments -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws.DL
open BrownianBridgeGibbs

/-- The chord event in Dauvergne–Virág Lemma 6.1, equation (54), is bounded
using the approved `detrended_clock_top_tails` input, whose 3/2-exponent
estimate formalizes DV Lemma 5.1(iii). After centering the two clocks at zero,
the split gives `Zr ≤ −2x` or `4x ≤ Z0`, where `x = b²/(128s²) > 0`.
These imply `Zr ≤ −x` or `x < Z0`, respectively, so the lower-tail and strict
upper-tail estimates in `detrended_clock_top_tails` apply at the common cutoff
`x`. -/
theorem dv_airy_top_chord_tail :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
        (Z0 Zr : Ω → ℕ → ℝ), Measurable Z0 → Measurable Zr →
      ∀ (b s : ℝ), 0 < b → 0 < s →
        (∀ (q N : ℕ) (rank : Fin 1 → Fin q → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 => (0 : ℝ)) rank hN) atTop
            (𝓝 ((P.map Z0).map (fun z (j : Fin (1 * q)) =>
              z (rank (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) - (0 : ℝ) ^ 2)))) →
        (∀ (q N : ℕ) (rank : Fin 1 → Fin q → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 => b / (8 * s)) rank hN) atTop
            (𝓝 ((P.map Zr).map (fun z (j : Fin (1 * q)) =>
              z (rank (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) -
                (b / (8 * s)) ^ 2)))) →
        (P : Measure Ω).real {ω | b / 2 ≤ (s / (b / (8 * s))) *
          (Z0 ω 0 - (Zr ω 0 - (b / (8 * s)) ^ 2))} ≤
          C * Real.exp (-d * (b ^ 2 / (128 * s ^ 2)) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, d, hC, hd, ht⟩ := detrended_clock_top_tails
  refine ⟨2 * C, d, by positivity, hd, ?_⟩
  intro Ω _ P Z0 Zr hZ0 hZr b s hb hs hP0 hPr
  let x := b ^ 2 / (128 * s ^ 2)
  have hx : 0 < x := by dsimp [x]; positivity
  let U : Set (ℕ → ℝ) := {z | x < z 0}
  let D : Set (ℕ → ℝ) := {z | z 0 ≤ -x}
  have hU : MeasurableSet U := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hD : MeasurableSet D := measurableSet_le (measurable_pi_apply 0) measurable_const
  -- Transfer each one-clock estimate to the common path law.
  have hu := (ht 0 x (P.map Z0) hx.le hP0).1
  have hl := (ht (b / (8 * s)) x (P.map Zr) hx.le hPr).2
  have hu' : (P : Measure Ω).real (Z0 ⁻¹' U) ≤ C * Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
    rw [measureReal_def, ← Measure.map_apply hZ0 hU, ← ProbabilityMeasure.toMeasure_map]
    exact hu
  have hl' : (P : Measure Ω).real (Zr ⁻¹' D) ≤ C * Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
    rw [measureReal_def, ← Measure.map_apply hZr hD, ← ProbabilityMeasure.toMeasure_map]
    exact hl
  -- Equation (54) places the event in the union of these two tails.
  calc
    _ ≤ (P : Measure Ω).real (Z0 ⁻¹' U ∪ Zr ⁻¹' D) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      have h := dv_airy_chord_event_inclusion b s (Z0 ω 0)
        (Zr ω 0 - (b / (8 * s)) ^ 2) 0 hb hs hω
      simp only [zero_add, sub_add_cancel, neg_zero, zero_sub] at h
      rcases h with h | h
      · right
        change Zr ω 0 ≤ -x
        dsimp [x]
        have heq : b ^ 2 / (64 * s ^ 2) = 2 * (b ^ 2 / (128 * s ^ 2)) := by ring
        linarith [show 0 ≤ b ^ 2 / (128 * s ^ 2) by positivity]
      · left
        change x < Z0 ω 0
        dsimp [x]
        have heq : b ^ 2 / (32 * s ^ 2) = 4 * (b ^ 2 / (128 * s ^ 2)) := by ring
        linarith [show 0 < b ^ 2 / (128 * s ^ 2) by positivity]
    _ ≤ (P : Measure Ω).real (Z0 ⁻¹' U) + (P : Measure Ω).real (Zr ⁻¹' D) :=
      measureReal_union_le _ _
    _ ≤ (2 * C) * Real.exp (-d * x ^ (3 / 2 : ℝ)) := by nlinarith [hu', hl']

/-- Average the fixed-fiber wall comparison `physical_wall_initial_lower_tail`
in DV Lemma 6.1 over the exterior law from `melon_limit_topBlock_gibbs`. -/
theorem dv_airy_top_initial_wall_tail
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => L i t))
    (m : ℕ) {b s r : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (hsr : s < r) :
    (P : Measure LineEnsemble).real {L |
      b / 2 < L m 0 + (L m r - L m 0) * s / r - L m s} ≤
      2 * Real.exp (2 * (m + 1 : ℝ) - (b / (2 * Real.sqrt s)) ^ 2 / 32) := by
  exact dv_airy_initial_wall_tail Q hpad P hQ hstrict m hb hs hsr

/-- The chord and wall estimates combine for the top-line downward excursion,
as in Dauvergne–Virág Lemma 6.1, equation (54). Both clock readouts refer to
the same padded path law. -/
theorem dv_airy_top_origin_chord_wall_tail :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto Q atTop (𝓝 P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k q N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin q → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun L (i : Fin (k * q)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (b s : ℝ), 0 < b → 0 < s → s < b / (8 * s) →
        (P : Measure LineEnsemble).real {L | b < L 0 0 - L 0 s} ≤
          C * Real.exp (-d * (b ^ 2 / (128 * s ^ 2)) ^ (3 / 2 : ℝ)) +
          2 * Real.exp (2 - (b / (2 * Real.sqrt s)) ^ 2 / 32) := by
  obtain ⟨C, d, hC, hd, hc⟩ := dv_airy_top_chord_tail
  refine ⟨C, d, hC, hd, ?_⟩
  intro Q hpad P hQ hstrict hrect b s hb hs hsr
  let r := b / (8 * s)
  let Z (a : ℝ) (L : LineEnsemble) (j : ℕ) := L j a + a ^ 2
  have hZ (a : ℝ) : Measurable (Z a) := Measurable.of_eval fun j =>
    ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply j)).add measurable_const
  let G : Set LineEnsemble := {L | b / 2 ≤ (s / r) * (L 0 0 - L 0 r)}
  let W : Set LineEnsemble := {L | b / 2 < L 0 0 + (L 0 r - L 0 0) * s / r - L 0 s}
  -- The singleton readouts transfer the chord estimate to the actual law.
  have hG : (P : Measure LineEnsemble).real G ≤
      C * Real.exp (-d * (b ^ 2 / (128 * s ^ 2)) ^ (3 / 2 : ℝ)) := by
    have h := hc P (Z 0) (Z r) (hZ 0) (hZ r) b s hb hs
      (actual_padded_singleton_clock_readout P hrect 0)
      (actual_padded_singleton_clock_readout P hrect r)
    simpa only [G, Z, r, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      add_sub_cancel_right] using h
  -- The Gibbs comparison controls the excursion beneath the chord.
  have hW : (P : Measure LineEnsemble).real W ≤
      2 * Real.exp (2 - (b / (2 * Real.sqrt s)) ^ 2 / 32) := by
    simpa only [W, Nat.cast_zero, zero_add, mul_one] using
      dv_airy_top_initial_wall_tail Q hpad P hQ hstrict 0 hb.le hs hsr
  calc
    _ ≤ (P : Measure LineEnsemble).real (G ∪ W) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro L hL
      exact dv_airy_initial_chord_split b s r (L 0 0) (L 0 s) (L 0 r) hL
    _ ≤ (P : Measure LineEnsemble).real G + (P : Measure LineEnsemble).real W :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add hG hW

private theorem rpow_three_halves_eq (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = (Real.sqrt x) ^ 3 := by
  rw [Real.rpow_div_two_eq_sqrt _ hx, show (3 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]

private theorem top_large_increment_scales {s v : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hlarge : 7 * s ^ (3 / 2 : ℝ) < v) :
    let b := v * Real.sqrt s + s ^ 2
    s < b / (8 * s) ∧
    7 / (128 : ℝ) ^ (3 / 2 : ℝ) * v ^ 2 ≤
      (b ^ 2 / (128 * s ^ 2)) ^ (3 / 2 : ℝ) ∧
    v ^ 2 / 128 ≤ (b / (2 * Real.sqrt s)) ^ 2 / 32 := by
  dsimp only
  let b := v * Real.sqrt s + s ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hrsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  rw [rpow_three_halves_eq s hs.le] at hlarge
  change s < b / (8 * s) ∧ _ ∧ _
  -- The large-deviation cutoff puts the right pin beyond the interior clock.
  have hpin := mul_lt_mul_of_pos_right hlarge hr
  have hfour : Real.sqrt s ^ 3 * Real.sqrt s = s ^ 2 := by
    rw [show Real.sqrt s ^ 3 * Real.sqrt s = (Real.sqrt s ^ 2) ^ 2 by ring, hrsq]
  have hsr : s < b / (8 * s) := by
    apply (lt_div_iff₀ (show 0 < 8 * s by positivity)).2
    rw [mul_assoc, hfour] at hpin
    dsimp [b]
    linarith only [hpin]
  -- The chord exponent is cubic in b/s and the wall exponent is quadratic in b/√s.
  have hratio : v / Real.sqrt s ≤ b / s := by
    apply (le_div_iff₀ hs).2
    calc
      v / Real.sqrt s * s = v * Real.sqrt s := by
        apply (div_mul_eq_mul_div _ _ _).trans
        apply (div_eq_iff hr.ne').2
        rw [mul_assoc, ← sq, hrsq]
      _ ≤ b := le_add_of_nonneg_right (sq_nonneg s)
  have hcubic := pow_le_pow_left₀ (by positivity : 0 ≤ v / Real.sqrt s) hratio 3
  have hlarge' : 7 * v ^ 2 < (v / Real.sqrt s) ^ 3 := by
    rw [div_pow, lt_div_iff₀ (by positivity : 0 < Real.sqrt s ^ 3)]
    calc
      7 * v ^ 2 * Real.sqrt s ^ 3 = (7 * Real.sqrt s ^ 3) * v ^ 2 := by ring
      _ < v * v ^ 2 := mul_lt_mul_of_pos_right hlarge (by positivity)
      _ = v ^ 3 := by ring
  refine ⟨hsr, ?_, ?_⟩
  · change _ ≤ (b ^ 2 / (128 * s ^ 2)) ^ (3 / 2 : ℝ)
    rw [show b ^ 2 / (128 * s ^ 2) = (b / s) ^ 2 / 128 by field_simp,
      Real.div_rpow (by positivity) (by norm_num) (3 / 2 : ℝ),
      rpow_three_halves_eq ((b / s) ^ 2) (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hlarge'.le.trans hcubic) (by positivity)
  · have hwall : v / 2 ≤ b / (2 * Real.sqrt s) := by
      apply (le_div_iff₀ (show 0 < 2 * Real.sqrt s by positivity)).2
      dsimp [b]
      linarith only [sq_nonneg s]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ v / 2) hwall 2
    nlinarith only [hsq]

private theorem top_small_increment_scale {s v : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hsmall : v ≤ 7 * s ^ (3 / 2 : ℝ)) :
    (1 / Real.sqrt 56) * v ^ 2 ≤ (v * Real.sqrt s / 2) ^ (3 / 2 : ℝ) := by
  rw [rpow_three_halves_eq s hs.le] at hsmall
  let x := v * Real.sqrt s / 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  change _ ≤ x ^ (3 / 2 : ℝ)
  rw [rpow_three_halves_eq x hx]
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 56),
    show (Real.sqrt x ^ 3) ^ 2 = (Real.sqrt x ^ 2) ^ 3 by ring, Real.sq_sqrt hx]
  have h := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ v ^ 3 by positivity)
  dsimp [x]
  calc
    _ = (v * v ^ 3) / 56 := by ring
    _ ≤ (7 * Real.sqrt s ^ 3 * v ^ 3) / 56 := by gcongr
    _ = _ := by ring

private theorem top_increment_exp_sum {C K d e v : ℝ}
    (hde : e ≤ d) :
    C * Real.exp (K - d * v ^ 2) ≤ Real.exp (C + K - e * v ^ 2) := by
  have hce : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  calc
    _ ≤ Real.exp C * Real.exp (K - d * v ^ 2) :=
      mul_le_mul_of_nonneg_right hce (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hde (sq_nonneg v)])

private theorem top_pair_union_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X Y : Ω → ℝ) (a B : ℝ)
    (hu : ∀ Z ∈ ({X, Y} : Set (Ω → ℝ)), μ.real {ω | a / 2 < Z ω} ≤ B)
    (hl : ∀ Z ∈ ({X, Y} : Set (Ω → ℝ)), μ.real {ω | Z ω ≤ -(a / 2)} ≤ B) :
    μ.real {ω | a < |X ω - Y ω|} ≤ 4 * B := by
  let U (Z : Ω → ℝ) := {ω | a / 2 < Z ω}
  let D (Z : Ω → ℝ) := {ω | Z ω ≤ -(a / 2)}
  have hcover : {ω | a < |X ω - Y ω|} ⊆ (U X ∪ D Y) ∪ (U Y ∪ D X) := by
    intro ω hω
    change a < |X ω - Y ω| at hω
    rcases lt_abs.mp hω with h | h
    · left
      by_cases hX : a / 2 < X ω
      · exact Or.inl hX
      · exact Or.inr (show Y ω ≤ -(a / 2) by linarith [le_of_not_gt hX])
    · right
      by_cases hY : a / 2 < Y ω
      · exact Or.inl hY
      · exact Or.inr (show X ω ≤ -(a / 2) by linarith [le_of_not_gt hY])
  calc
    _ ≤ μ.real ((U X ∪ D Y) ∪ (U Y ∪ D X)) :=
      measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ μ.real (U X ∪ D Y) + μ.real (U Y ∪ D X) := measureReal_union_le _ _
    _ ≤ (μ.real (U X) + μ.real (D Y)) + (μ.real (U Y) + μ.real (D X)) :=
      add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ ≤ _ := by
      have hUX := hu X (by simp)
      have hUY := hu Y (by simp)
      have hDX := hl X (by simp)
      have hDY := hl Y (by simp)
      change μ.real (U X) ≤ B at hUX
      change μ.real (U Y) ≤ B at hUY
      change μ.real (D X) ≤ B at hDX
      change μ.real (D Y) ≤ B at hDY
      linarith only [hUX, hUY, hDX, hDY]

/-- Dauvergne–Virág Lemma 6.1, equation (53), for the top line at every
positive duration on the same padded path law as `dv_airy_short_time_increment_tail`.
For long durations the two one-clock tails from `detrended_clock_top_tails`
control the large-deviation chord and the smaller-deviation endpoint union. -/
theorem dv_airy_top_increment_tail :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto Q atTop (𝓝 P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k q N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin q → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun L (i : Fin (k * q)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (t s v : ℝ), 0 < s → 0 < v →
        (P : Measure LineEnsemble).real {L |
          v * Real.sqrt s < |(L 0 t + t ^ 2) - (L 0 (t + s) + (t + s) ^ 2)|} ≤
          Real.exp (C - d * v ^ 2) := by
  obtain ⟨S, δ, hS, hδ, hshort⟩ := dv_airy_short_time_increment_tail
  obtain ⟨A, α, hA, hα, hchord⟩ := dv_airy_top_origin_chord_wall_tail
  obtain ⟨B, β, hB, hβ, htail⟩ := detrended_clock_top_tails
  let C := S + 2 * A + 4 + 4 * B + 2
  let d := min δ (min (1 / 128) (min (α * (7 / (128 : ℝ) ^ (3 / 2 : ℝ)))
    (β * (1 / Real.sqrt 56))))
  have hd : 0 < d := lt_min hδ (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hdδ : d ≤ δ := min_le_left _ _
  have hdwall : d ≤ 1 / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have hdchord : d ≤ α * (7 / (128 : ℝ) ^ (3 / 2 : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdclock : d ≤ β * (1 / Real.sqrt 56) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C, d, by dsimp [C]; positivity, hd, ?_⟩
  intro Q hpad P hQ hstrict hrect t s v hs hv
  by_cases hs1 : s < 1
  · -- The short-time estimate includes rank one on this very law.
    have h := hshort Q hpad P hQ hstrict hrect 1 t s v hs hs1 hv
    apply (show _ ≤ Real.exp (S - δ * v ^ 2) by simpa using h).trans
    apply Real.exp_le_exp.mpr
    dsimp only [C]
    linarith [mul_le_mul_of_nonneg_right hdδ (sq_nonneg v)]
  let a := v * Real.sqrt s
  let μ : Measure LineEnsemble := P
  let Z (u : ℝ) (L : LineEnsemble) (j : ℕ) := L j u + u ^ 2
  have hZ (u : ℝ) : Measurable (Z u) := Measurable.of_eval fun j =>
    ((ContinuousMap.measurable_eval u).comp (measurable_pi_apply j)).add_const _
  change μ.real {L | a < |Z t L 0 - Z (t + s) L 0|} ≤ _
  by_cases hlarge : 7 * s ^ (3 / 2 : ℝ) < v
  · let b := a + s ^ 2
    have hb : 0 < b := by dsimp [b, a]; positivity
    obtain ⟨hsr, hscale, hwall⟩ := top_large_increment_scales hs hv hlarge
    have hc := hchord Q hpad P hQ hstrict hrect b s hb hs hsr
    have hchordExp : -α * (b ^ 2 / (128 * s ^ 2)) ^ (3 / 2 : ℝ) ≤ -d * v ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hscale hα.le
      rw [← mul_assoc] at h
      linarith only [h, mul_le_mul_of_nonneg_right hdchord (sq_nonneg v)]
    have hwallExp : 2 - (b / (2 * Real.sqrt s)) ^ 2 / 32 ≤ 2 - d * v ^ 2 := by
      linarith only [hwall, mul_le_mul_of_nonneg_right hdwall (sq_nonneg v)]
    have hone : μ.real {L | b < L 0 0 - L 0 s} ≤ (A + 2) * Real.exp (2 - d * v ^ 2) := by
      apply hc.trans
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hchordExp])) hA.le)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hwallExp) (by norm_num))
    -- Stationarity and reflection send both strict tails to the downward origin event.
    let D (u : ℝ) (L : LineEnsemble) := Z u L 0 - Z (u + s) L 0
    have hD (u : ℝ) : Measurable (D u) :=
      ((measurable_pi_apply 0).comp (hZ u)).sub ((measurable_pi_apply 0).comp (hZ (u + s)))
    obtain ⟨hstation, hsymm⟩ := actual_centered_pair_increment_symmetries P hrect 0 t s hs
    have horigin : P.map (D t) = P.map (D 0) := by
      simpa only [D, Z, zero_add] using hstation
    have hreflect : P.map (D 0) = P.map (fun L => -D 0 L) := by
      simpa only [D, Z, zero_add] using hsymm
    have hpositive : μ.real (D t ⁻¹' Ioi a) = μ.real (D 0 ⁻¹' Ioi a) := by
      have h := congrArg (fun R : ProbabilityMeasure ℝ => (R : Measure ℝ).real (Ioi a)) horigin
      simpa only [measureReal_def, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (hD t) measurableSet_Ioi, Measure.map_apply (hD 0) measurableSet_Ioi]
          using h
    have hnegative : μ.real ((fun L => -D t L) ⁻¹' Ioi a) = μ.real (D 0 ⁻¹' Ioi a) := by
      have hmap : P.map (D t) = P.map (fun L => -D 0 L) := horigin.trans hreflect
      have h := congrArg (fun R : ProbabilityMeasure ℝ => (R : Measure ℝ).real (Iio (-a))) hmap
      have hneg : Measurable (fun L => -D 0 L) := (hD 0).neg
      rw [measureReal_def, measureReal_def, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map, Measure.map_apply (hD t) measurableSet_Iio,
        Measure.map_apply hneg measurableSet_Iio] at h
      have ht : D t ⁻¹' Iio (-a) = (fun L => -D t L) ⁻¹' Ioi a := by
        ext L
        change D t L < -a ↔ a < -D t L
        constructor <;> intro h <;> linarith only [h]
      have h0 : (fun L => -D 0 L) ⁻¹' Iio (-a) = D 0 ⁻¹' Ioi a := by
        ext L
        exact neg_lt_neg_iff
      rw [ht, h0] at h
      exact h
    have hevent : D 0 ⁻¹' Ioi a = {L | b < L 0 0 - L 0 s} := by
      ext L
      change (a < D 0 L) ↔ b < L 0 0 - L 0 s
      simp only [D, Z, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, b]
      constructor <;> intro h <;> linarith only [h]
    have hcover : {L | a < |D t L|} ⊆
        (D t ⁻¹' Ioi a) ∪ ((fun L => -D t L) ⁻¹' Ioi a) :=
      fun L hL => lt_abs.mp (show a < |D t L| from hL)
    calc
      _ ≤ μ.real ((D t ⁻¹' Ioi a) ∪ ((fun L => -D t L) ⁻¹' Ioi a)) :=
        measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ μ.real (D t ⁻¹' Ioi a) + μ.real ((fun L => -D t L) ⁻¹' Ioi a) :=
        measureReal_union_le _ _
      _ ≤ (2 * A + 4) * Real.exp (2 - d * v ^ 2) := by
        rw [hpositive, hnegative, hevent]
        linarith only [hone]
      _ ≤ Real.exp ((2 * A + 4) + 2 - d * v ^ 2) := top_increment_exp_sum le_rfl
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [C]; linarith)
  · -- Either sign of the endpoint difference forces a one-clock tail at a/2.
    have hx : 0 ≤ a / 2 := by dsimp [a]; positivity
    have hclock (u : ℝ) :
        μ.real {L | a / 2 < Z u L 0} ≤ B * Real.exp (-β * (a / 2) ^ (3 / 2 : ℝ)) ∧
        μ.real {L | Z u L 0 ≤ -(a / 2)} ≤ B * Real.exp (-β * (a / 2) ^ (3 / 2 : ℝ)) := by
      obtain ⟨hu, hl⟩ := htail u (a / 2) (P.map (Z u)) hx
        (actual_padded_singleton_clock_readout P hrect u)
      rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply (hZ u)
        (measurableSet_lt measurable_const (measurable_pi_apply 0))] at hu
      rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply (hZ u)
        (measurableSet_le (measurable_pi_apply 0) measurable_const)] at hl
      exact ⟨hu, hl⟩
    have hunion := top_pair_union_tail μ (fun L => Z t L 0) (fun L => Z (t + s) L 0) a
      (B * Real.exp (-β * (a / 2) ^ (3 / 2 : ℝ)))
      (by intro W hW; simp only [mem_insert_iff, mem_singleton_iff] at hW
          rcases hW with rfl | rfl
          exacts [(hclock t).1, (hclock (t + s)).1])
      (by intro W hW; simp only [mem_insert_iff, mem_singleton_iff] at hW
          rcases hW with rfl | rfl
          exacts [(hclock t).2, (hclock (t + s)).2])
    have hscale := top_small_increment_scale hs hv (le_of_not_gt hlarge)
    have hexp : -β * (a / 2) ^ (3 / 2 : ℝ) ≤ 0 - d * v ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hscale hβ.le
      rw [← mul_assoc] at h
      linarith only [h, mul_le_mul_of_nonneg_right hdclock (sq_nonneg v)]
    calc
      _ ≤ 4 * (B * Real.exp (-β * (a / 2) ^ (3 / 2 : ℝ))) := hunion
      _ ≤ (4 * B) * Real.exp (0 - d * v ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ ≤ Real.exp (4 * B + 0 - d * v ^ 2) := top_increment_exp_sum le_rfl
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [C]; linarith)

end PathLaws.DL
