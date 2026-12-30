/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Brownian continuum fixed slab limit -/

@[expose] public section

open Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

/-- The integer gap divided by the natural scale tends to the physical gap,
by `brownian_fixed_slab_length_tendsto` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_gap_ratio_tendsto (t s : ℝ) :
    Tendsto (fun n : ℕ => (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) / n))
      atTop (𝓝 (s - t)) := by
  -- Rewrite the integer difference as the two floored time ratios.
  simpa only [Int.cast_sub, sub_div, mul_comm s, mul_comm t] using
    brownian_fixed_slab_length_tendsto t s

/-- The natural-scale integer gap tends to infinity, by
`brownian_fixed_slab_length_eventually_pos` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_gap_tendsto (t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ => (⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ).toNat)
      atTop atTop := by
  -- The positive limiting gap gives a linear lower bound on the row count.
  have hg : 0 < (s - t) / 2 := by linarith
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * ((s - t) / 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hg
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply tendsto_atTop_mono' _ _ hn
  filter_upwards [brownian_fixed_slab_length_eventually_pos t s hts,
    brownian_fixed_slab_rows_eventually_pos t s hts,
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_gt_atTop
      0] with n hL hd hnpos
  have hcast : (0 : ℤ) ≤ ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ := by omega
  have hreal : (n : ℝ) * ((s - t) / 2) ≤
      ((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) := by
    rw [Int.cast_sub, mul_comm s, mul_comm t]
    have hh := mul_le_mul_of_nonneg_left hL hnpos.le
    field_simp at hh
    linarith
  have hc : (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ).toNat : ℕ) : ℝ) =
      ((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hcast
  rw [hc]
  exact hreal

/-- The fixed-slab fluctuation multiplier converges, by
`brownian_fixed_slab_gap_ratio_tendsto` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_multiplier_tendsto (t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ =>
      ((((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) / n) ^ ((1 : ℝ) / 3)))
      atTop (𝓝 ((s - t) ^ ((1 : ℝ) / 3))) := by
  -- The positive limiting length permits continuity of the real power.
  exact (brownian_fixed_slab_gap_ratio_tendsto t s).rpow_const
    (Or.inl (ne_of_gt (sub_pos.mpr hts)))

/-- The signed center correction in the fixed-slab law vanishes, by
`brownian_fixed_slab_center_error_tendsto` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_signed_center_tendsto (t s : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) *
      ((s - t) - (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) / n)))
      atTop (𝓝 0) := by
  -- Reverse the sign of the accepted floor center error.
  convert (brownian_fixed_slab_center_error_tendsto t s).neg using 1
  · funext n
    push_cast
    rw [sub_div, mul_comm s, mul_comm t]
    ring
  · simp only [neg_zero]

/-- Finite joint evaluation with a multiplier and center is continuous, by
`continuous_eval` (DOV `D:directed-landscape`). -/
theorem brownian_fixed_slab_joint_evaluation_continuous (m : ℕ) :
    Continuous (fun p : C(ℝ × ℝ, ℝ) × ((Fin m → ℝ × ℝ) × ℝ × ℝ) =>
      fun i => p.2.2.1 * p.1 (p.2.1 i) - p.2.2.2) := by
  -- Evaluate the continuous field jointly at every moving point.
  apply continuous_pi
  intro i
  have he : Continuous (fun p : C(ℝ × ℝ, ℝ) × ((Fin m → ℝ × ℝ) × ℝ × ℝ) =>
      p.1 (p.2.1 i)) :=
    continuous_eval.comp (continuous_fst.prodMk
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  exact ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul he).sub
    (continuous_snd.comp (continuous_snd.comp continuous_snd))

/-- A deterministic parameter converging in its topology can be paired with a
weakly converging field, by `ProbabilityMeasure.continuous_prod` and
`continuous_diracProba` (DOV `D:directed-landscape`). -/
theorem brownian_fixed_slab_pair_deterministic
    {E F Ω Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [PseudoMetrizableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [PseudoMetrizableSpace F]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure Ω') [MeasureTheory.IsProbabilityMeasure ν]
    (U : ℕ → Ω → E) (V : Ω' → E) (p : ℕ → F) (q : F)
    (hU : MeasureTheory.TendstoInDistribution U atTop V (fun _ => μ) ν)
    (hp : Tendsto p atTop (𝓝 q)) :
    MeasureTheory.TendstoInDistribution (fun n ω => (U n ω, p n)) atTop
      (fun ω => (V ω, q)) (fun _ => μ) ν := by
  -- Pair each field law with the corresponding deterministic Dirac law.
  refine ⟨fun n => (hU.forall_aemeasurable n).prodMk aemeasurable_const,
    hU.aemeasurable_limit.prodMk aemeasurable_const, ?_⟩
  have hprod := MeasureTheory.ProbabilityMeasure.continuous_prod.tendsto _ |>.comp
    (hU.tendsto.prodMk_nhds (MeasureTheory.continuous_diracProba.tendsto q |>.comp hp))
  have he (W : Ω → E) (hW : AEMeasurable W μ) (a : F) :
      (⟨μ.map (fun ω => (W ω, a)), inferInstance⟩ : ProbabilityMeasure (E × F)) =
        ProbabilityMeasure.prod (⟨μ.map W, inferInstance⟩ : ProbabilityMeasure E)
          (diracProba a) := by
    apply Subtype.ext
    change μ.map (fun ω => (W ω, a)) = (μ.map W).prod (Measure.dirac a)
    rw [Measure.prod_dirac, AEMeasurable.map_map_of_aemeasurable]
    · rfl
    · exact (continuous_id.prodMk continuous_const).measurable.aemeasurable
    · exact hW
  simp only [Function.comp_def] at hprod
  have hu : (fun n => ProbabilityMeasure.prod
      (⟨μ.map (U n), inferInstance⟩ : ProbabilityMeasure E) (diracProba (p n))) =
      (fun n => (⟨μ.map (fun ω => (U n ω, p n)), inferInstance⟩ :
        ProbabilityMeasure (E × F))) := by
    funext n
    exact (he (U n) (hU.forall_aemeasurable n) (p n)).symm
  have hv : (⟨ν.map (fun ω => (V ω, q)), inferInstance⟩ :
      ProbabilityMeasure (E × F)) = ProbabilityMeasure.prod
      (⟨ν.map V, inferInstance⟩ : ProbabilityMeasure E) (diracProba q) := by
    apply Subtype.ext
    change ν.map (fun ω => (V ω, q)) = (ν.map V).prod (Measure.dirac q)
    rw [Measure.prod_dirac, AEMeasurable.map_map_of_aemeasurable]
    · rfl
    · exact (continuous_id.prodMk continuous_const).measurable.aemeasurable
    · exact hU.aemeasurable_limit
  change Tendsto (fun n => ProbabilityMeasure.prod
    (⟨μ.map (U n), inferInstance⟩ : ProbabilityMeasure E) (diracProba (p n))) atTop
    (𝓝 (ProbabilityMeasure.prod
      (⟨ν.map V, inferInstance⟩ : ProbabilityMeasure E) (diracProba q))) at hprod
  rw [hu, ← hv] at hprod
  exact hprod

/-- Finite evaluations at converging points, with converging multiplier and
center, converge in law by `brownian_fixed_slab_pair_deterministic` and
`brownian_fixed_slab_joint_evaluation_continuous` (DOV `D:directed-landscape`). -/
theorem brownian_fixed_slab_moving_evaluation_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (U : ℕ → Ω → C(ℝ × ℝ, ℝ)) (V : Ω' → C(ℝ × ℝ, ℝ))
    (m : ℕ) (p : ℕ → (Fin m → ℝ × ℝ) × ℝ × ℝ)
    (q : (Fin m → ℝ × ℝ) × ℝ × ℝ)
    (hU : TendstoInDistribution U atTop V (fun _ => μ) ν)
    (hp : Tendsto p atTop (𝓝 q)) :
    TendstoInDistribution (fun n ω i => (p n).2.1 * U n ω ((p n).1 i) - (p n).2.2)
      atTop (fun ω i => q.2.1 * V ω (q.1 i) - q.2.2) (fun _ => μ) ν := by
  -- Pair the field with its deterministic parameters and apply joint evaluation.
  exact (brownian_fixed_slab_pair_deterministic μ ν U V p q hU hp).continuous_comp
    (brownian_fixed_slab_joint_evaluation_continuous m)

/-- The actual transformed points, multiplier and center in
`brownian_fixed_slab_finite_law` converge jointly (DOV `D:directed-landscape`). -/
theorem brownian_fixed_slab_parameters_tendsto {m : ℕ} (x y : Fin m → ℝ)
    (t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ =>
      let d : ℤ := ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋
      let L : ℝ := (d : ℝ) / n
      (fun i => (x i * L ^ (-(2 : ℝ) / 3),
        y i * L ^ (-(2 : ℝ) / 3) + ((s - t) / L - 1) *
          (d : ℝ) ^ ((1 : ℝ) / 3) / 2),
        L ^ ((1 : ℝ) / 3), (n : ℝ) ^ ((2 : ℝ) / 3) * ((s - t) - L)))
      atTop (𝓝 (fun i => (x i * (s - t) ^ (-(2 : ℝ) / 3),
        y i * (s - t) ^ (-(2 : ℝ) / 3)), (s - t) ^ ((1 : ℝ) / 3), 0)) := by
  -- The two transformed coordinates converge separately at every finite index.
  have hp : Tendsto (fun n : ℕ => fun i =>
      (x i * (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) / n) ^ (-(2 : ℝ) / 3),
      y i * (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) / n) ^ (-(2 : ℝ) / 3) +
        ((s - t) / (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) / n) - 1) *
          ((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) ^ ((1 : ℝ) / 3) / 2))
      atTop (𝓝 (fun i => (x i * (s - t) ^ (-(2 : ℝ) / 3),
        y i * (s - t) ^ (-(2 : ℝ) / 3)))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply Tendsto.prodMk_nhds
    · simpa only [Int.cast_sub, sub_div, mul_comm s, mul_comm t] using
        brownian_fixed_slab_initial_tendsto (x i) t s hts
    · simpa only [Int.cast_sub, sub_div, mul_comm s, mul_comm t] using
        brownian_fixed_slab_terminal_tendsto (y i) t s hts
  -- Combine the coordinates with the multiplier and signed center limits.
  exact hp.prodMk_nhds ((brownian_fixed_slab_multiplier_tendsto t s hts).prodMk_nhds
    (brownian_fixed_slab_signed_center_tendsto t s))

/-- The finite fixed-slab readout converges whenever the literal unit readouts
have continuous realizations converging weakly, by
`brownian_fixed_slab_finite_law_eventually` and
`brownian_fixed_slab_moving_evaluation_limit` (DOV `D:directed-landscape`). -/
theorem brownian_fixed_slab_marginal_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ)
    (hind : iIndepFun B μ)
    (U : ℕ → Ω → C(ℝ × ℝ, ℝ)) (V : Ω' → C(ℝ × ℝ, ℝ))
    (hU : TendstoInDistribution U atTop V (fun _ => μ) ν)
    (hread : ∀ (k : ℕ) (hk : 1 ≤ k) (a b : ℝ)
      (ho : 0 + 2 * a * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤
        1 + 2 * b * (k : ℝ) ^ (-(1 : ℝ) / 3)) (ω : Ω),
      U k ω (a, b) = brownianPublicContinuumReadout B k a b 0 1
        (by exact_mod_cast hk) (by norm_num)
        (by simp only [one_mul, zero_mul, Int.floor_natCast, Int.floor_zero]; omega) ho ω)
    {m : ℕ} (x y : Fin m → ℝ) (t s : ℝ) (hts : t < s)
    (Z : ℕ → Ω → Fin m → ℝ) (hZ : ∀ n, AEMeasurable (Z n) μ)
    (hZread : ∀ (n : ℕ) (hn : 1 ≤ (n : ℝ))
      (hd : 0 ≤ ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋)
      (ho : ∀ i, t + 2 * x i * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        s + 2 * y i * (n : ℝ) ^ (-(1 : ℝ) / 3)) (ω : Ω) (i : Fin m),
      Z n ω i = brownianPublicContinuumReadout B n (x i) (y i) t s hn hts
        (by omega) (ho i) ω) :
    TendstoInDistribution Z atTop
      (fun ω i => (s - t) ^ ((1 : ℝ) / 3) *
        V ω (x i * (s - t) ^ (-(2 : ℝ) / 3), y i * (s - t) ^ (-(2 : ℝ) / 3)))
      (fun _ => μ) ν := by
  -- Reindex the unit fields by the diverging integer gap.
  let d : ℕ → ℤ := fun n => ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋
  let L : ℕ → ℝ := fun n => (d n : ℝ) / n
  let p : ℕ → (Fin m → ℝ × ℝ) × ℝ × ℝ := fun n =>
    (fun i => (x i * L n ^ (-(2 : ℝ) / 3), y i * L n ^ (-(2 : ℝ) / 3) +
      ((s - t) / L n - 1) * (d n : ℝ) ^ ((1 : ℝ) / 3) / 2),
      L n ^ ((1 : ℝ) / 3), (n : ℝ) ^ ((2 : ℝ) / 3) * ((s - t) - L n))
  have hsub : TendstoInDistribution (fun n => U (d n).toNat) atTop V (fun _ => μ) ν :=
    ⟨fun n => hU.forall_aemeasurable _, hU.aemeasurable_limit,
      hU.tendsto.comp (brownian_fixed_slab_gap_tendsto t s hts)⟩
  have hp : Tendsto p atTop (𝓝 (fun i => (x i * (s - t) ^ (-(2 : ℝ) / 3),
      y i * (s - t) ^ (-(2 : ℝ) / 3)), (s - t) ^ ((1 : ℝ) / 3), 0)) :=
    brownian_fixed_slab_parameters_tendsto x y t s hts
  have hmove := brownian_fixed_slab_moving_evaluation_limit μ ν _ V m p _ hsub hp
  simp only [sub_zero] at hmove
  -- Use the finite law on one eventual event and the literal unit-field agreement.
  refine ⟨hZ, ?_, ?_⟩
  · exact hmove.aemeasurable_limit
  · apply hmove.tendsto.congr'
    filter_upwards [brownian_fixed_slab_finite_law_eventually μ B hB hind x y t s hts] with n h
    obtain ⟨hn, hd, ho, hlaw⟩ := h
    apply Subtype.ext
    symm
    change μ.map (Z n) = _
    have hzn : Z n = fun ω i => brownianPublicContinuumReadout B n (x i) (y i) t s
        hn hts (by omega) (ho i) ω := by
      funext ω i
      exact hZread n hn (by omega) ho ω i
    rw [hzn, hlaw]
    congr 1
    funext ω i
    have hk : 1 ≤ (d n).toNat := by
      have := Int.toNat_le_toNat hd
      simpa only [Int.toNat_one] using this
    have hcast : (((d n).toNat : ℕ) : ℝ) = (d n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ d n)
    have horder := brownian_fixed_slab_unit_order n (x i) (y i) t s hn hd (ho i)
    have huorder : 0 + 2 * ((p n).1 i).1 * ((d n).toNat : ℝ) ^ (-(1 : ℝ) / 3) ≤
        1 + 2 * ((p n).1 i).2 * ((d n).toNat : ℝ) ^ (-(1 : ℝ) / 3) := by
      simpa only [p, L, d, hcast] using horder
    have hu := hread (d n).toNat hk ((p n).1 i).1 ((p n).1 i).2 huorder ω
    simpa only [p, L, d, hcast] using congrArg
      (fun z : ℝ => L n ^ ((1 : ℝ) / 3) * z -
        (n : ℝ) ^ ((2 : ℝ) / 3) * ((s - t) - L n)) hu.symm

end PathLaws.DL
