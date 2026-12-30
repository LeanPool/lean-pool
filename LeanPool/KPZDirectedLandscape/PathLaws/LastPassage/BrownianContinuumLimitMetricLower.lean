/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumMetricComposition
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFiniteDistributions

/-! # Brownian continuum limit metric lower -/

@[expose] public section

namespace PathLaws.DL

/-- The literal child readouts at an admissible seam are bounded by the full
readout, by `brownian_integer_row_composition` and DOV `E:last-pass`. -/
theorem brownian_continuum_child_sum_le {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (n x z y t r s : ℝ)
    (hn : 1 ≤ n) (htr : t < r) (hrs : r < s)
    (hrow₁ : -⌊r * n⌋ < -⌊t * n⌋)
    (hrow₂ : -⌊s * n⌋ < -⌊r * n⌋)
    (hleft : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
      r + 2 * z * n ^ (-(1 : ℝ) / 3))
    (hright : r + 2 * z * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y * n ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianPublicContinuumReadout B n x z t r hn htr hrow₁.le hleft ω +
      brownianPublicContinuumReadout B n z y r s hn hrs hrow₂.le hright ω ≤
    brownianPublicContinuumReadout B n x y t s hn (htr.trans hrs)
      (le_trans hrow₂.le hrow₁.le) (le_trans hleft hright) ω := by
  let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
  let Z := r + 2 * z * n ^ (-(1 : ℝ) / 3)
  let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
  let xy : TimeInterval := ⟨(A, Y), le_trans hleft hright⟩
  let seam : Set.Icc A Y := ⟨Z, hleft, hright⟩
  -- Apply the common-row bound at the physical seam.
  have hcut := (brownian_integer_row_composition B ω (-⌊t * n⌋) (-⌊r * n⌋)
    (-⌊s * n⌋) hrow₁.le hrow₂ A Y (le_trans hleft hright)).1 seam
  -- The two centers telescope, and the scale is positive.
  have hp : 0 ≤ n ^ ((1 : ℝ) / 6) :=
    (Real.rpow_pos_of_pos (by linarith : 0 < n) _).le
  have hc := brownian_continuum_centers_add n t r s A Z Y
  dsimp [brownianPublicContinuumReadout, xy, seam, A, Z, Y,
    TimeInterval.leftOfSeam, TimeInterval.rightOfSeam] at *
  nlinarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right hcut
    (Real.sqrt n * ((s - t) + ((s + 2 * y * n ^ (-(1 : ℝ) / 3)) -
      (t + 2 * x * n ^ (-(1 : ℝ) / 3)))))) hp, hc]


open Filter
open scoped Topology

/-- Fixed strictly ordered times eventually have distinct floored rows, by
`brownian_floor_time_error` (DOV `E:last-pass`). -/
theorem brownian_eventually_strict_floor_gap (t s : ℝ) (hts : t < s) :
    ∀ᶠ n : ℕ in atTop, -⌊s * (n : ℝ)⌋ < -⌊t * (n : ℝ)⌋ := by
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < s - t :=
    hinv.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hs hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  -- The floor error is smaller than the fixed time separation.
  have ht := (brownian_floor_time_error (n : ℝ) t hn0).1
  have hserr := (brownian_floor_time_error (n : ℝ) s hn0).2
  have hgap : (⌊(n : ℝ) * t⌋ : ℝ) < (⌊(n : ℝ) * s⌋ : ℝ) := by
    have h := mul_lt_mul_of_pos_right hs hn0
    have ht' := mul_nonneg ht hn0.le
    have hs' := mul_lt_mul_of_pos_right hserr hn0
    field_simp at h hs' ht'
    nlinarith only [h, ht', hs']
  have hi : ⌊(n : ℝ) * t⌋ < ⌊(n : ℝ) * s⌋ := by exact_mod_cast hgap
  simpa only [mul_comm] using (neg_lt_neg hi)


/-- After its threshold, each finite evaluation is the literal readout at the
original index, by `brownianSequenceContinuumEvaluation` (DOV §11). -/
theorem brownian_finite_continuum_evaluation_eq {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) {m : ℕ}
    (z : Fin m → {q : Fin 4 → ℝ // q 2 < q 3}) (j : Fin m) (n : ℕ)
    (hn : 1 ≤ (n : ℝ)) (hrow : -⌊(z j).val 3 * n⌋ ≤ -⌊(z j).val 2 * n⌋)
    (horder : (z j).val 2 + 2 * (z j).val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (z j).val 3 + 2 * (z j).val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3))
    (hstart : brownianSequenceStart (R₀ (finiteEvaluationRectangle (z j)))
      (a₀ (finiteEvaluationRectangle (z j))) (b₀ (finiteEvaluationRectangle (z j)))
      (c₀ (finiteEvaluationRectangle (z j))) (d₀ (finiteEvaluationRectangle (z j)))
      (hR₀ _) (hab₀ _) (hbc₀ _) (hcd₀ _) ≤ n) (ω : Ω) :
    brownianFiniteContinuumEvaluation W z n ω j =
      brownianPublicContinuumReadout W n ((z j).val 0) ((z j).val 1) ((z j).val 2) ((z j).val 3)
        hn (z j).property hrow horder ω := by
  -- Express the original index as the start plus its local offset.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hstart
  simp only [brownianFiniteContinuumEvaluation, ite_eq_left hstart,
    Nat.add_sub_cancel_left, brownianSequenceContinuumEvaluation, brownianSequenceIndex]


/-- Fixed endpoints are eventually physically ordered, by the vanishing
`n ^ (-(1 : ℝ) / 3)` scale in DOV `E:last-pass`. -/
theorem brownian_eventually_physical_order (x y t s : ℝ) (hts : t < s) :
    ∀ᶠ n : ℕ in atTop,
      t + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        s + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  -- The spatial corrections vanish at the common original index.
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hl : Tendsto (fun n : ℕ => t + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3))
      atTop (𝓝 t) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * x) atTop (𝓝 (2 * x))).mul hp)
    simpa only [mul_zero, add_zero] using hh
  have hr : Tendsto (fun n : ℕ => s + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3))
      atTop (𝓝 s) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * y) atTop (𝓝 (2 * y))).mul hp)
    simpa only [mul_zero, add_zero] using hh
  -- Strict time separation survives both vanishing perturbations.
  exact (Filter.Tendsto.eventually_lt hl hr hts).mono (fun _ h => h.le)


/-- The three literal finite evaluations obey the composition lower bound
at every sufficiently large original index, by `brownian_continuum_child_sum_le`
(DOV `E:last-pass`). -/
theorem brownian_finite_evaluation_child_sum_eventually {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (x z y t r s : ℝ) (htr : t < r) (hrs : r < s) :
    let q : Fin 3 → {p : Fin 4 → ℝ // p 2 < p 3} :=
      ![⟨![x, z, t, r], htr⟩, ⟨![z, y, r, s], hrs⟩,
        ⟨![x, y, t, s], htr.trans hrs⟩]
    ∀ᶠ n : ℕ in atTop, ∀ ω : Ω,
      brownianFiniteContinuumEvaluation W q n ω 0 +
        brownianFiniteContinuumEvaluation W q n ω 1 ≤
          brownianFiniteContinuumEvaluation W q n ω 2 := by
  dsimp only
  let q : Fin 3 → {p : Fin 4 → ℝ // p 2 < p 3} :=
    ![⟨![x, z, t, r], htr⟩, ⟨![z, y, r, s], hrs⟩,
      ⟨![x, y, t, s], htr.trans hrs⟩]
  let start (j : Fin 3) := brownianSequenceStart (R₀ (finiteEvaluationRectangle (q j)))
    (a₀ (finiteEvaluationRectangle (q j))) (b₀ (finiteEvaluationRectangle (q j)))
    (c₀ (finiteEvaluationRectangle (q j))) (d₀ (finiteEvaluationRectangle (q j)))
    (hR₀ _) (hab₀ _) (hbc₀ _) (hcd₀ _)
  -- All three rectangle thresholds hold simultaneously.
  have hstarts : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 3, start j ≤ n := by
    exact Filter.eventually_all.mpr (fun j => eventually_ge_atTop (start j))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    brownian_eventually_strict_floor_gap t r htr,
    brownian_eventually_strict_floor_gap r s hrs,
    brownian_eventually_physical_order x z t r htr,
    brownian_eventually_physical_order z y r s hrs, hstarts] with n hn hrow₁ hrow₂ hl hr hs ω
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hfull := le_trans hl hr
  have he0 := brownian_finite_continuum_evaluation_eq W q 0 n hn' hrow₁.le hl (hs 0) ω
  have he1 := brownian_finite_continuum_evaluation_eq W q 1 n hn' hrow₂.le hr (hs 1) ω
  have he2 := brownian_finite_continuum_evaluation_eq W q 2 n hn'
    (le_trans hrow₂.le hrow₁.le) hfull (hs 2) ω
  -- Replace each unpadded coordinate by its readout and apply finite composition.
  change brownianFiniteContinuumEvaluation W q n ω 0 +
    brownianFiniteContinuumEvaluation W q n ω 1 ≤
      brownianFiniteContinuumEvaluation W q n ω 2
  rw [he0, he1, he2]
  exact brownian_continuum_child_sum_le W n x z y t r s hn' htr hrs hrow₁ hrow₂ hl hr ω


open MeasureTheory ProbabilityTheory Set

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- For each fixed triple, the accepted finite-distribution certificate transfers
finite composition to the same global law, by closed-set portmanteau (DOV §11). -/
theorem brownian_limit_child_sum_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (P : ProbabilityMeasure C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → {p : Fin 4 → ℝ // p 2 < p 3}),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) P.toMeasure)
    (x z y t r s : ℝ) (htr : t < r) (hrs : r < s) :
    ∀ᵐ g ∂P.toMeasure,
      g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
        g ⟨![x, y, t, s], htr.trans hrs⟩ := by
  let q : Fin 3 → {p : Fin 4 → ℝ // p 2 < p 3} :=
    ![⟨![x, z, t, r], htr⟩, ⟨![z, y, r, s], hrs⟩,
      ⟨![x, y, t, s], htr.trans hrs⟩]
  let C : Set (Fin 3 → ℝ) := {v | v 0 + v 1 ≤ v 2}
  let Q : ℕ → ProbabilityMeasure (Fin 3 → ℝ) := fun n =>
    ⟨μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      brownianFiniteContinuumEvaluation W q (φ n) ω), inferInstance⟩
  let R : ProbabilityMeasure (Fin 3 → ℝ) :=
    ⟨P.toMeasure.map (fun g => fun j => g (q j)), inferInstance⟩
  -- The coordinate inequality defines a closed half-space.
  have hC : IsClosed C := isClosed_le ((continuous_apply 0).add (continuous_apply 1))
    (continuous_apply 2)
  have ht : Tendsto Q atTop (𝓝 R) := (hlim 3 q).tendsto
  -- All prelimit vectors enter this half-space at the same sufficiently large index.
  have hevent : ∀ᶠ n in atTop, (Q n : Measure (Fin 3 → ℝ)) C = 1 := by
    have he := hφ.tendsto_atTop.eventually
      (brownian_finite_evaluation_child_sum_eventually W x z y t r s htr hrs)
    filter_upwards [he] with n hn
    change μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      brownianFiniteContinuumEvaluation W q (φ n) ω) C = 1
    rw [Measure.map_apply_of_aemeasurable ((hlim 3 q).forall_aemeasurable n) hC.measurableSet]
    have hu : (fun ω : NullMeasurableSpace Ω μ =>
        brownianFiniteContinuumEvaluation W q (φ n) ω) ⁻¹' C = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      exact hn ω
    rw [hu, measure_univ]
  have hs : atTop.limsup (fun n => (Q n : Measure (Fin 3 → ℝ)) C) = 1 := by
    rw [Filter.limsup_congr hevent, limsup_const]
  have hmass : (R : Measure (Fin 3 → ℝ)) C = 1 :=
    le_antisymm prob_le_one (hs ▸ R.limsup_measure_closed_le_of_tendsto ht hC)
  change P.toMeasure.map (fun g => fun j => g (q j)) C = 1 at hmass
  rw [Measure.map_apply_of_aemeasurable (hlim 3 q).aemeasurable_limit hC.measurableSet] at hmass
  have hae := (mem_ae_iff_prob_eq_one₀
    ((hlim 3 q).aemeasurable_limit.nullMeasurableSet_preimage hC.measurableSet)).mpr hmass
  filter_upwards [hae] with g hg
  simpa only [q, C, Set.mem_preimage, Set.mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one] using hg


/-- The fixed-triple conclusions hold on one event for all rational
coordinates, by `brownian_limit_child_sum_ae` and countability (DOV §11). -/
theorem brownian_limit_rational_child_sum_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (P : ProbabilityMeasure C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → {p : Fin 4 → ℝ // p 2 < p 3}),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) P.toMeasure) :
    ∀ᵐ g ∂P.toMeasure, ∀ (x z y t r s : ℚ) (htr : (t : ℝ) < r) (hrs : (r : ℝ) < s),
      g ⟨![(x : ℝ), (z : ℝ), (t : ℝ), (r : ℝ)], htr⟩ +
        g ⟨![(z : ℝ), (y : ℝ), (r : ℝ), (s : ℝ)], hrs⟩ ≤
      g ⟨![(x : ℝ), (y : ℝ), (t : ℝ), (s : ℝ)], htr.trans hrs⟩ := by
  -- Intersect the countably many fixed-coordinate full-measure events.
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro z
  apply ae_all_iff.mpr
  intro y
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro s
  by_cases htr : (t : ℝ) < r
  · by_cases hrs : (r : ℝ) < s
    · filter_upwards [brownian_limit_child_sum_ae μ W P φ hφ hlim x z y t r s htr hrs] with g hg
      intro _ _
      exact hg
    · exact Filter.Eventually.of_forall (fun _ _ h => (hrs h).elim)
  · exact Filter.Eventually.of_forall (fun _ h _ => (htr h).elim)


private theorem tendsto_strict_point (u v a b : ℕ → ℝ) (x y t s : ℝ)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (ha : Tendsto a atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 s))
    (hab : ∀ n, a n < b n) (hts : t < s) :
    Tendsto (fun n => (⟨![u n, v n, a n, b n], hab n⟩ :
      {p : Fin 4 → ℝ // p 2 < p 3})) atTop (𝓝 ⟨![x, y, t, s], hts⟩) := by
  -- Convergence in the strict-time subtype is coordinatewise convergence.
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact ha
  · exact hb

/-- Continuity extends the rational DOV §11 child-sum inequality to real
coordinates with strict time order. -/
theorem brownian_child_sum_of_rational
    (g : C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ))
    (hg : ∀ (x z y t r s : ℚ) (htr : (t : ℝ) < r) (hrs : (r : ℝ) < s),
      g ⟨![(x : ℝ), (z : ℝ), (t : ℝ), (r : ℝ)], htr⟩ +
        g ⟨![(z : ℝ), (y : ℝ), (r : ℝ), (s : ℝ)], hrs⟩ ≤
      g ⟨![(x : ℝ), (y : ℝ), (t : ℝ), (s : ℝ)], htr.trans hrs⟩)
    (x z y t r s : ℝ) (htr : t < r) (hrs : r < s) :
    g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
      g ⟨![x, y, t, s], htr.trans hrs⟩ := by
  -- Choose rational sequences converging to the six coordinates.
  obtain ⟨X, _, _, hX⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨Z, _, _, hZ⟩ := Real.exists_seq_rat_strictMono_tendsto z
  obtain ⟨Y, _, _, hY⟩ := Real.exists_seq_rat_strictMono_tendsto y
  obtain ⟨T, _, _, hT⟩ := Real.exists_seq_rat_strictMono_tendsto t
  obtain ⟨R, _, _, hR⟩ := Real.exists_seq_rat_strictMono_tendsto r
  obtain ⟨S, _, _, hS⟩ := Real.exists_seq_rat_strictMono_tendsto s
  -- Strict order holds after a common shift of the sequences.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hT.eventually_lt hR htr).and (hR.eventually_lt hS hrs))
  have hn : Tendsto (fun n : ℕ => N + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  have hX := hX.comp hn
  have hZ := hZ.comp hn
  have hY := hY.comp hn
  have hT := hT.comp hn
  have hR := hR.comp hn
  have hS := hS.comp hn
  have htr' (n : ℕ) : (T (N + n) : ℝ) < R (N + n) := (hN (N + n) (Nat.le_add_right N n)).1
  have hrs' (n : ℕ) : (R (N + n) : ℝ) < S (N + n) := (hN (N + n) (Nat.le_add_right N n)).2
  let a (n : ℕ) : {p : Fin 4 → ℝ // p 2 < p 3} :=
    ⟨![(X (N+n) : ℝ), (Z (N+n) : ℝ), (T (N+n) : ℝ), (R (N+n) : ℝ)], htr' n⟩
  let b (n : ℕ) : {p : Fin 4 → ℝ // p 2 < p 3} :=
    ⟨![(Z (N+n) : ℝ), (Y (N+n) : ℝ), (R (N+n) : ℝ), (S (N+n) : ℝ)], hrs' n⟩
  let c (n : ℕ) : {p : Fin 4 → ℝ // p 2 < p 3} :=
    ⟨![(X (N+n) : ℝ), (Y (N+n) : ℝ), (T (N+n) : ℝ), (S (N+n) : ℝ)], (htr' n).trans (hrs' n)⟩
  -- The three strict-time points converge coordinatewise.
  have ha : Tendsto a atTop (𝓝 ⟨![x, z, t, r], htr⟩) :=
    tendsto_strict_point _ _ _ _ x z t r hX hZ hT hR htr' htr
  have hb : Tendsto b atTop (𝓝 ⟨![z, y, r, s], hrs⟩) :=
    tendsto_strict_point _ _ _ _ z y r s hZ hY hR hS hrs' hrs
  have hc : Tendsto c atTop (𝓝 ⟨![x, y, t, s], htr.trans hrs⟩) :=
    tendsto_strict_point _ _ _ _ x y t s hX hY hT hS
      (fun n => (htr' n).trans (hrs' n)) (htr.trans hrs)
  -- Continuity transfers the rational inequalities to their limits.
  have hga : Tendsto (fun n => g (a n)) atTop (𝓝 (g ⟨![x, z, t, r], htr⟩)) :=
    (g.continuous.tendsto _).comp ha
  have hgb : Tendsto (fun n => g (b n)) atTop (𝓝 (g ⟨![z, y, r, s], hrs⟩)) :=
    (g.continuous.tendsto _).comp hb
  have hgc : Tendsto (fun n => g (c n)) atTop (𝓝 (g ⟨![x, y, t, s], htr.trans hrs⟩)) :=
    (g.continuous.tendsto _).comp hc
  apply le_of_tendsto_of_tendsto (hga.add hgb) hgc
  filter_upwards with n
  exact hg (X (N+n)) (Z (N+n)) (Y (N+n))
    (T (N+n)) (R (N+n)) (S (N+n)) (htr' n) (hrs' n)


/-- The common global law in `brownian_continuum_finite_distributions_subseq`
satisfies the DOV §11 lower metric-composition inequality simultaneously for
all real coordinates, including the bound on the child-sum supremum. -/
theorem brownian_limit_metric_composition_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (P : ProbabilityMeasure C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → {p : Fin 4 → ℝ // p 2 < p 3}),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) P.toMeasure) :
    ∀ᵐ g ∂P.toMeasure, ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (∀ z : ℝ, g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
        g ⟨![x, y, t, s], htr.trans hrs⟩) ∧
      BddAbove (Set.range (fun z : ℝ =>
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩)) ∧
      sSup (Set.range (fun z : ℝ =>
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩)) ≤
        g ⟨![x, y, t, s], htr.trans hrs⟩ := by
  -- The rational full-measure event extends simultaneously to all real coordinates.
  filter_upwards [brownian_limit_rational_child_sum_ae μ W P φ hφ hlim] with g hg
  intro x y t r s htr hrs
  have hbound (z : ℝ) : g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
      g ⟨![x, y, t, s], htr.trans hrs⟩ :=
    brownian_child_sum_of_rational g hg x z y t r s htr hrs
  -- Each child sum has the full evaluation as an upper bound; zero supplies a seam.
  refine ⟨hbound, ⟨g ⟨![x, y, t, s], htr.trans hrs⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hbound z
  · apply csSup_le ⟨_, Set.mem_range_self (0 : ℝ)⟩
    rintro _ ⟨z, rfl⟩
    exact hbound z

end PathLaws.DL
