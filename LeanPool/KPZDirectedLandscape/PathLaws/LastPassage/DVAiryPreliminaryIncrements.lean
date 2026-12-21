/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryIncrementChordTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryWallInitialIncrement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAirySameLawClockReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonLimitGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryPairIncrementSymmetries

/-! # DV airy preliminary increments -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws.DL
open BrownianBridgeGibbs

/-- The chord split in Dauvergne–Virág Lemma 6.1, equation (54): a strict
initial downward excursion forces either a large chord displacement or a strict
excursion below that chord. -/
theorem dv_airy_initial_chord_split (b s r L0 Ls Lr : ℝ) :
    b < L0 - Ls →
      b / 2 ≤ (s / r) * (L0 - Lr) ∨
        b / 2 < (L0 + (Lr - L0) * s / r) - Ls := by
  intro h
  by_contra hn
  push Not at hn
  have heq : (s / r) * (L0 - Lr) +
      ((L0 + (Lr - L0) * s / r) - Ls) = L0 - Ls := by ring
  linarith

/-- Average the fixed-fiber wall comparison in DV Lemma 6.1 over the exterior
law supplied by `melon_limit_topBlock_gibbs`. -/
theorem dv_airy_initial_wall_tail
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
  let T : ℝ≥0 := ⟨r, (hs.trans hsr).le⟩
  have hT : (0 : ℝ) < T := hs.trans hsr
  let u : Icc (0 : ℝ) (T : ℝ) := ⟨s, hs.le, hsr.le⟩
  let α := b / (2 * Real.sqrt s)
  have hα : 0 ≤ α := div_nonneg hb (by positivity)
  have hthreshold : α * Real.sqrt (u : ℝ) = b / 2 := by
    dsimp [α, u]
    field_simp [Real.sqrt_ne_zero'.mpr hs]
  let O := exteriorPathObservation 0 m 0 (T : ℝ)
  let Y := interiorRestriction 0 m 0 (T : ℝ)
  let j : Icc (0 : ℕ) (0 + m) := ⟨m, by simp⟩
  let xPin (o : ExteriorPathSpace 0 m 0 (T : ℝ)) := (o.1 j).1 ⟨0, le_rfl⟩
  let yPin (o : ExteriorPathSpace 0 m 0 (T : ℝ)) := (o.1 j).2 ⟨T, le_rfl⟩
  let E : Set (ExteriorPathSpace 0 m 0 (T : ℝ) ×
      (Fin (m + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ))) :=
    {p | b / 2 < xPin p.1 + (yPin p.1 - xPin p.1) * s / T - p.2 (Fin.last m) u}
  -- The event reads two exterior pins and one interior value.
  have hE : MeasurableSet E := by
    have hp : Measurable (fun o : ExteriorPathSpace 0 m 0 (T : ℝ) => o.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    have hx : Measurable xPin := (ContinuousMap.measurable_eval _).comp hp.fst
    have hy : Measurable yPin := (ContinuousMap.measurable_eval _).comp hp.snd
    have hz : Measurable (fun z : Fin (m + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
        z (Fin.last m) u) := (ContinuousMap.measurable_eval u).comp (measurable_pi_apply _)
    exact measurableSet_lt measurable_const
      (((hx.comp measurable_fst).add
        ((((hy.sub hx).comp measurable_fst).mul_const s).div_const (T : ℝ))).sub
          (hz.comp measurable_snd))
  have hO : Measurable O := measurable_exteriorPathObservation 0 m 0 (T : ℝ)
  have hY : Measurable Y := measurable_interiorRestriction 0 m 0 (T : ℝ)
  have hpre : (fun L => (O L, Y L)) ⁻¹' E =
      {L | b / 2 < L m 0 + (L m r - L m 0) * s / r - L m s} := by
    ext L
    change (b / 2 < L m 0 + (L m r - L m 0) * s / r - L (0 + m) s) ↔ _
    rw [Nat.zero_add]
    rfl
  obtain ⟨K, hK, hfiber, hjoint, _⟩ := melon_limit_topBlock_gibbs Q hpad P hQ hstrict m hT
  let := hK
  -- Pull the joint law and its exterior integral back to the actual path law.
  have havg : (P : Measure LineEnsemble) ((fun L => (O L, Y L)) ⁻¹' E) =
      ∫⁻ L, K (O L) (Prod.mk (O L) ⁻¹' E) ∂(P : Measure LineEnsemble) := by
    rw [← Measure.map_apply (hO.prodMk hY) hE,
      show (P : Measure LineEnsemble).map (fun L => (O L, Y L)) =
        ((P : Measure LineEnsemble).map O) ⊗ₘ K from hjoint,
      Measure.compProd_apply hE, lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hO]
  let M := 2 * Real.exp (2 * (m + 1 : ℝ) - α ^ 2 / 32)
  have hbound : ∀ᵐ L ∂(P : Measure LineEnsemble),
      K (O L) (Prod.mk (O L) ⁻¹' E) ≤ ENNReal.ofReal M := by
    filter_upwards [hstrict, hfiber] with L horder hL
    let x (i : Fin (m + 1)) := L i.val 0
    let y (i : Fin (m + 1)) := L i.val (T : ℝ)
    let w := (L (m + 1)).restrict (Icc (0 : ℝ) (T : ℝ))
    -- Strict ordering gives both pin orders and clearance above the lower path.
    have hx : StrictAnti x := fun _ _ hij => horder 0 hij
    have hy : StrictAnti y := fun _ _ hij => horder T hij
    have hxw (i : Fin (m + 1)) : w ⟨0, le_rfl, hT.le⟩ < x i := horder 0 i.isLt
    have hyw (i : Fin (m + 1)) : w ⟨T, hT.le, le_rfl⟩ < y i := horder T i.isLt
    -- The normalized Gibbs restriction is exactly the conditioned physical law.
    have hcond : K (O L) = ProbabilityTheory.cond
        (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
          (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
        {z | (∀ i t, w t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)} := hL.2
    have hsection : Prod.mk (O L) ⁻¹' E =
        {z | b / 2 < x (Fin.last m) + (y (Fin.last m) - x (Fin.last m)) *
          s / T - z (Fin.last m) u} := rfl
    rw [hcond, hsection]
    simpa only [hthreshold] using
      physical_wall_initial_lower_tail T hT w x y hx hy hxw hyw u α hα
  -- The bound is constant in the exterior, so averaging preserves it.
  rw [measureReal_def, ← hpre, havg]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ M)
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal M ∂(P : Measure LineEnsemble) := lintegral_mono_ae hbound
    _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]

/-- The one-sided origin estimate in Dauvergne–Virág Lemma 6.1 for the actual
padded path law. The two terms use `dv_airy_increment_chord_tail` for (54)
and `physical_wall_initial_lower_tail` for the excursion below the chord. -/
theorem dv_airy_origin_increment_tail :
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
        (k : ℕ+) (s v : ℝ), 0 < s → s < 1 → 0 < v →
        (P : Measure LineEnsemble).real {L |
          v * Real.sqrt s < L (k.val - 1) 0 - (L (k.val - 1) s + s ^ 2)} ≤
          Real.exp (C * (k.val : ℝ) - d * v ^ 2) := by
  obtain ⟨β, C, d, hβ, hC, hd, hchord⟩ := dv_airy_increment_chord_tail
  let D := min d (1 / 128 : ℝ)
  have hD : 0 < D := lt_min hd (by norm_num)
  let A := 49 + 64 * β
  have hA : 0 < A := by dsimp [A]; positivity
  let B := 2 + (C + 2) + D * A
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, D, hB, hD, ?_⟩
  intro Q hpad P hQ hstrict hrect k s v hs hs1 hv
  have hk : (1 : ℝ) ≤ k.val := by exact_mod_cast k.pos
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  -- The trivial probability bound covers both ineligible regimes, including equality.
  by_cases hsmall : v ≤ 7 * s * Real.sqrt s ∨ v ^ 2 ≤ 64 * β * (k.val : ℝ)
  · have hv2 : v ^ 2 ≤ A * (k.val : ℝ) := by
      rcases hsmall with hsmall | hsmall
      · have hscale : s * Real.sqrt s ≤ 1 := calc
          s * Real.sqrt s ≤ 1 * Real.sqrt s := mul_le_mul_of_nonneg_right hs1.le hsqrt.le
          _ ≤ 1 := by simpa only [one_mul] using Real.sqrt_le_one.mpr hs1.le
        have hv7 : v ≤ 7 := hsmall.trans (by nlinarith)
        have h49 : v ^ 2 ≤ 49 := by nlinarith
        exact h49.trans ((show 49 ≤ A by dsimp [A]; linarith).trans
          (le_mul_of_one_le_right hA.le hk))
      · exact hsmall.trans (mul_le_mul_of_nonneg_right
          (show 64 * β ≤ A by dsimp [A]; linarith) (by positivity))
    have hexp : 0 ≤ B * (k.val : ℝ) - D * v ^ 2 := by
      have hbudget : D * A ≤ B := by dsimp [B]; linarith
      have h := mul_le_mul_of_nonneg_left hv2 hD.le
      rw [← mul_assoc] at h
      exact sub_nonneg.mpr (h.trans (mul_le_mul_of_nonneg_right hbudget (by positivity)))
    exact measureReal_le_one.trans (Real.one_le_exp hexp)
  have hvlarge : 7 * s * Real.sqrt s < v :=
    lt_of_not_ge (fun h => hsmall (Or.inl h))
  have hrigid : 64 * β * (k.val : ℝ) < v ^ 2 :=
    lt_of_not_ge (fun h => hsmall (Or.inr h))
  let b := v * Real.sqrt s + s ^ 2
  let r := b / (8 * s)
  let m := k.val - 1
  have hm : m + 1 = k.val := Nat.sub_add_cancel k.pos
  have hb : 0 ≤ b := by dsimp [b]; positivity
  -- The large-v scale puts the observation time inside the resampling window.
  have hsr : s < r := by
    apply (lt_div_iff₀ (show 0 < 8 * s by positivity)).2
    have h := mul_lt_mul_of_pos_right hvlarge hsqrt
    have heq : 7 * s * Real.sqrt s * Real.sqrt s = 7 * s ^ 2 := by
      rw [mul_assoc (7 * s), ← sq, Real.sq_sqrt hs.le]
      ring
    rw [heq] at h
    dsimp [b]
    linarith
  let E : Set LineEnsemble := {L | b < L m 0 - L m s}
  let G : Set LineEnsemble := {L | b / 2 ≤ (s / r) * (L m 0 - L m r)}
  let W : Set LineEnsemble := {L | b / 2 < L m 0 + (L m r - L m 0) * s / r - L m s}
  -- Centering at the origin adds s² to the threshold for the raw difference.
  have horigin : {L : LineEnsemble |
      v * Real.sqrt s < L m 0 - (L m s + s ^ 2)} = E := by
    ext L
    change (v * Real.sqrt s < L m 0 - (L m s + s ^ 2)) ↔ b < L m 0 - L m s
    dsimp [b]
    constructor <;> intro h <;> linarith
  have hsplit : E ⊆ G ∪ W := fun L hL =>
    dv_airy_initial_chord_split b s r (L m 0) (L m s) (L m r) hL
  -- Apply (54) at the two physical clocks using the same P in both singleton readouts.
  let Z (a : ℝ) (L : LineEnsemble) (j : ℕ) := L j a + a ^ 2
  have hZ (a : ℝ) : Measurable (Z a) := Measurable.of_eval fun j =>
    ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply j)).add measurable_const
  have hG : (P : Measure LineEnsemble).real G ≤ C * Real.exp (-d * v ^ 2) := by
    have h := hchord P (Z 0) (Z r) (hZ 0) (hZ r) s v k hs hs1 hv hrigid
      (actual_padded_singleton_clock_readout P hrect 0)
      (actual_padded_singleton_clock_readout P hrect r)
    change (P : Measure LineEnsemble).real {L |
      b / 2 ≤ (s / r) * (Z 0 L m - (Z r L m - r ^ 2))} ≤ _ at h
    simpa only [G, Z, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, add_sub_cancel_right] using h
  -- The averaged wall budget has α = b/(2√s) ≥ v/2.
  let α := b / (2 * Real.sqrt s)
  have hα : v / 2 ≤ α := by
    apply (le_div_iff₀ (show 0 < 2 * Real.sqrt s by positivity)).2
    dsimp [b]
    nlinarith [sq_nonneg s]
  have hα2 : v ^ 2 / 4 ≤ α ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ v / 2)
      ((show 0 ≤ v / 2 by positivity).trans hα)).2 hα
    nlinarith
  have hmReal : (m : ℝ) + 1 = (k.val : ℝ) := by exact_mod_cast hm
  have hW : (P : Measure LineEnsemble).real W ≤
      2 * Real.exp (2 * (k.val : ℝ) - D * v ^ 2) := by
    apply (dv_airy_initial_wall_tail Q hpad P hQ hstrict m hb hs hsr).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hrate : D ≤ 1 / 128 := min_le_right _ _
    change 2 * ((m : ℝ) + 1) - α ^ 2 / 32 ≤ 2 * (k.val : ℝ) - D * v ^ 2
    rw [hmReal]
    nlinarith [mul_le_mul_of_nonneg_right hrate (sq_nonneg v)]
  have hG' : C * Real.exp (-d * v ^ 2) ≤ C * Real.exp (2 * (k.val : ℝ) - D * v ^ 2) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have hrate : D ≤ d := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hrate (sq_nonneg v), show (0 : ℝ) ≤ k.val by positivity]
  -- Sum the two terms and absorb their prefactors using the positive rank.
  rw [horigin]
  calc
    _ ≤ (P : Measure LineEnsemble).real (G ∪ W) := measureReal_mono hsplit (measure_ne_top _ _)
    _ ≤ (P : Measure LineEnsemble).real G + (P : Measure LineEnsemble).real W :=
      measureReal_union_le _ _
    _ ≤ (C + 2) * Real.exp (2 * (k.val : ℝ) - D * v ^ 2) := by
      rw [add_mul]
      exact add_le_add (hG.trans hG') hW
    _ ≤ Real.exp (B * (k.val : ℝ) - D * v ^ 2) := by
      have hprefactor : C + 2 ≤ Real.exp (C + 2) := by linarith [Real.add_one_le_exp (C + 2)]
      have hrank : C + 2 ≤ (C + 2 + D * A) * (k.val : ℝ) :=
        (show C + 2 ≤ C + 2 + D * A by linarith [mul_nonneg hD.le hA.le]).trans
          (le_mul_of_one_le_right (by positivity) hk)
      apply (mul_le_mul_of_nonneg_right hprefactor (Real.exp_pos _).le).trans
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [B]
      linarith

/-- Dauvergne–Virág Lemma 6.1, equation (53), for short times on the actual
padded Airy path law. The same-law stationarity and reflection in
`actual_centered_pair_increment_symmetries` reduce both strict tails to
`dv_airy_origin_increment_tail`. -/
theorem dv_airy_short_time_increment_tail :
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
        (k : ℕ+) (t s v : ℝ), 0 < s → s < 1 → 0 < v →
        (P : Measure LineEnsemble).real {L |
          v * Real.sqrt s < |(L (k.val - 1) t + t ^ 2) -
            (L (k.val - 1) (t + s) + (t + s) ^ 2)|} ≤
          Real.exp (C * (k.val : ℝ) - d * v ^ 2) := by
  obtain ⟨C, d, hC, hd, htail⟩ := dv_airy_origin_increment_tail
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + Real.log 2, d, add_pos_of_pos_of_nonneg hC hlog, hd, ?_⟩
  intro Q hpad P hQ hstrict hrect k t s v hs hs1 hv
  let a := v * Real.sqrt s
  let j := k.val - 1
  let D (u : ℝ) (L : LineEnsemble) :=
    (L j u + u ^ 2) - (L j (u + s) + (u + s) ^ 2)
  let μ : Measure LineEnsemble := P
  have hD (u : ℝ) : Measurable (D u) :=
    (((ContinuousMap.measurable_eval u).comp (measurable_pi_apply j)).add_const _).sub
      (((ContinuousMap.measurable_eval (u + s)).comp (measurable_pi_apply j)).add_const _)
  -- Stationarity identifies the increment law on [t, t+s] with its law at zero.
  obtain ⟨hstation, hsymm⟩ := actual_centered_pair_increment_symmetries P hrect j t s hs
  have hstation' : P.map (D t) = P.map (D 0) := by
    simpa only [D, zero_add] using hstation
  have htranslate (S : Set ℝ) (hS : MeasurableSet S) :
      μ.real (D t ⁻¹' S) = μ.real (D 0 ⁻¹' S) := by
    have h := congrArg (fun R : ProbabilityMeasure ℝ => (R : Measure ℝ).real S) hstation'
    simpa only [measureReal_def, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (hD t) hS, Measure.map_apply (hD 0) hS] using h
  -- Reflection followed by the shift from [-s, 0] reverses the origin increment.
  have hreflect : μ.real (D 0 ⁻¹' Ioi a) =
      μ.real ((fun L => -D 0 L) ⁻¹' Ioi a) := by
    have hsymm' : P.map (D 0) = P.map (fun L => -D 0 L) := by
      simpa only [D, zero_add] using hsymm
    have hneg : Measurable (fun L => -D 0 L) := (hD 0).neg
    have h := congrArg (fun R : ProbabilityMeasure ℝ => (R : Measure ℝ).real (Ioi a)) hsymm'
    simpa only [measureReal_def, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (hD 0) measurableSet_Ioi, Measure.map_apply hneg measurableSet_Ioi] using h
  have hflip : D 0 ⁻¹' Iio (-a) = (fun L => -D 0 L) ⁻¹' Ioi a := by
    ext L
    change (D 0 L < -a) ↔ a < -D 0 L
    constructor <;> intro h <;> linarith only [h]
  -- The two strict tails therefore use the same one-sided origin estimate.
  have horigin : μ.real (D 0 ⁻¹' Ioi a) ≤ Real.exp (C * (k.val : ℝ) - d * v ^ 2) := by
    change μ.real {L | a < D 0 L} ≤ _
    simpa only [D, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      htail Q hpad P hQ hstrict hrect k s v hs hs1 hv
  have hupper : μ.real (D t ⁻¹' Ioi a) ≤ Real.exp (C * (k.val : ℝ) - d * v ^ 2) := by
    rw [htranslate _ measurableSet_Ioi]
    exact horigin
  have hlower : μ.real (D t ⁻¹' Iio (-a)) ≤ Real.exp (C * (k.val : ℝ) - d * v ^ 2) := by
    rw [htranslate _ measurableSet_Iio, hflip, ← hreflect]
    exact horigin
  have hcover : {L | a < |D t L|} ⊆ (D t ⁻¹' Ioi a) ∪ (D t ⁻¹' Iio (-a)) := by
    intro L hL
    change a < |D t L| at hL
    rcases lt_abs.mp hL with hL | hL
    · exact Or.inl hL
    · right
      change D t L < -a
      linarith only [hL]
  -- Sum the strict tails and absorb the factor two using the positive rank.
  change μ.real {L | a < |D t L|} ≤ _
  calc
    _ ≤ μ.real ((D t ⁻¹' Ioi a) ∪ (D t ⁻¹' Iio (-a))) :=
      measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ μ.real (D t ⁻¹' Ioi a) + μ.real (D t ⁻¹' Iio (-a)) := measureReal_union_le _ _
    _ ≤ Real.exp (C * (k.val : ℝ) - d * v ^ 2) +
        Real.exp (C * (k.val : ℝ) - d * v ^ 2) := add_le_add hupper hlower
    _ = Real.exp (Real.log 2 + (C * (k.val : ℝ) - d * v ^ 2)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), two_mul]
    _ ≤ Real.exp ((C + Real.log 2) * (k.val : ℝ) - d * v ^ 2) := by
      have hk : (1 : ℝ) ≤ k.val := by exact_mod_cast k.pos
      have hlogrank := le_mul_of_one_le_right hlog hk
      apply Real.exp_le_exp.mpr
      rw [add_mul]
      linarith only [hlogrank]

end PathLaws.DL
