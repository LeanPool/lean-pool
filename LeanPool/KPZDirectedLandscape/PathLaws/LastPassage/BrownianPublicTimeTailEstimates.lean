/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicIncrementSplit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceMaxEvent
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicLongModulusEstimates
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicShortSlice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicLongGlobal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicLongModulus
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicSeamTail
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.FiniteMeshLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport

/-! # Brownian public time tail estimates -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The strict event for the centered full increment is null measurable, by
`measurable_lastPassage_profiles` and
`IsTwoSidedBrownianReal.aemeasurable_and_zero_provider`. -/
theorem brownian_public_time_increment_event_nullMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (n H r A Y C : ℝ) (hAC : A ≤ C) (a d : ℕ) (ℓ : ℤ) (m : ℝ) :
    NullMeasurableSet {ω | m * r ^ ((1 : ℝ) / 6) <
      |n ^ ((1 : ℝ) / 6) *
        (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
          ⟨(A, C), hAC⟩ - Real.sqrt n * (H + r + C - A)) -
       n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B ⟨a + 1, by omega⟩ ℓ A (Y - A).toNNReal ω -
          Real.sqrt n * (H + ((Y - A).toNNReal : ℝ)))|} μ := by
  -- Finite tuples of Brownian paths are almost everywhere measurable.
  have hrows : ∀ i, AEMeasurable (B i) μ :=
    fun i => (hB i).aemeasurable_and_zero_provider.1
  have hfull : AEMeasurable (fun ω =>
      lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
        ⟨(A, C), hAC⟩) μ :=
    (measurable_lastPassage_profiles _).comp_aemeasurable
      (AEMeasurable.of_eval fun i => hrows _)
  have hprefix : AEMeasurable (fun ω =>
      prefixSliceValue B ⟨a + 1, by omega⟩ ℓ A (Y - A).toNNReal ω) μ :=
    (measurable_lastPassage_profiles _).comp_aemeasurable
      (AEMeasurable.of_eval fun i => hrows _)
  -- Algebra and the strict inequality preserve null measurability.
  exact nullMeasurableSet_lt aemeasurable_const
    (continuous_abs.measurable.comp_aemeasurable ((aemeasurable_const.mul (hfull.sub
      aemeasurable_const)).sub
      (aemeasurable_const.mul (hprefix.sub aemeasurable_const))))

/-- A finite injective restriction of the Brownian rows supplies the model law
required by `last_passage_model_law_provider`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_public_reference_model_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (hind : iIndepFun B μ) (n : ℕ) :
    ∃ P : Measure (StationaryOCY.LastPassageModel n), IsProbabilityMeasure P ∧
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) ∧
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n => M.val i) P := by
  classical
  -- Restrict to distinct original rows and choose a measurable version of the tuple.
  let rows : Ω → StationaryOCY.Environment n := fun ω i => B (i.val : ℤ) ω
  have hrows : AEMeasurable rows μ := AEMeasurable.of_eval
    (fun i => (hB (i.val : ℤ)).aemeasurable_and_zero_provider.1)
  let T := hrows.mk rows
  have hT : Measurable T := hrows.measurable_mk
  have hTeq : rows =ᵐ[μ] T := hrows.ae_eq_mk
  let Q := μ.map T
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2
    inferInstance
  -- Push the Brownian coordinate laws through that version.
  have hQB : ∀ i, IsTwoSidedBrownianReal (fun e : StationaryOCY.Environment n => e i) Q := by
    intro i
    apply (hB (i.val : ℤ)).of_identDistrib
    refine ⟨(hB (i.val : ℤ)).aemeasurable_and_zero_provider.1,
      (measurable_pi_apply i).aemeasurable, ?_⟩
    rw [Measure.map_map (measurable_pi_apply i) hT]
    apply Measure.map_congr
    filter_upwards [hTeq] with ω hω
    exact congrFun hω i
  -- Injective reindexing preserves independence of the restricted rows.
  have hQI : iIndepFun (fun i (e : StationaryOCY.Environment n) => e i) Q := by
    apply (StationaryOCY.BLPP.independent_map_iff μ hT _ (fun i => measurable_pi_apply i)).1
    apply (hind.precomp (g := fun i : Fin (n + 1) => (i.val : ℤ)) (by
      intro i j hij; apply Fin.ext; exact Int.ofNat_inj.mp hij)).congr
    intro i
    filter_upwards [hTeq] with ω hω
    exact congrFun hω i
  -- Lift the finite environment law to the last-passage domain and transfer it back.
  obtain ⟨P, ⟨hP, hmap⟩, _⟩ := StationaryOCY.last_passage_model_law_provider n Q hQB
  let : IsProbabilityMeasure P := hP
  refine ⟨P, hP, ?_, ?_⟩
  · intro i
    apply (hQB i).of_identDistrib
    refine ⟨(measurable_pi_apply i).aemeasurable,
      ((measurable_pi_apply i).comp measurable_subtype_coe).aemeasurable, ?_⟩
    rw [← hmap, Measure.map_map (measurable_pi_apply i) measurable_subtype_coe]
    rfl
  · have hi := (StationaryOCY.BLPP.independent_map_iff P measurable_subtype_coe
      (fun i (e : StationaryOCY.Environment n) => e i) (fun i => measurable_pi_apply i)).2
    rw [hmap] at hi
    exact hi hQI

/-- The local modulus exponent becomes the localization exponent under the
scale choice in `runs/DL-PUBLIC-SLICE-447/spec.md`, Both regimes. -/
theorem brownian_public_time_local_exponent (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (a * r ^ ((1 : ℝ) / 6)) ^ ((3 : ℝ) / 2) *
      (a * r ^ ((1 : ℝ) / 3)) ^ (-(3 : ℝ) / 4) = a ^ ((3 : ℝ) / 4) := by
  -- Expand each positive product and combine the powers of a and r.
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg hr.le _),
    Real.mul_rpow ha.le (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
  norm_num only [show (1 : ℝ) / 6 * (3 / 2) = 1 / 4 by norm_num,
    show (1 : ℝ) / 3 * (-(3 / 4)) = -(1 / 4) by norm_num]
  rw [show (3 : ℝ) / 2 = 3 / 4 + 3 / 4 by norm_num, Real.rpow_add ha,
    Real.rpow_neg ha.le, Real.rpow_neg hr.le]
  have ha0 : a ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
  have hr0 : r ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp

/-- In the large-window regime, the global exponent dominates the desired
three-quarter exponent; see `runs/DL-PUBLIC-SLICE-447/spec.md`, Both regimes. -/
theorem brownian_public_time_global_exponent (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hlarge : 1 < a * r ^ ((1 : ℝ) / 3)) :
    a ^ ((3 : ℝ) / 4) ≤ (a * r ^ ((1 : ℝ) / 6)) ^ ((3 : ℝ) / 2) := by
  -- Raising the large-window condition to three quarters gives the extra factor.
  have hfactor := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hlarge.le
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [Real.one_rpow, Real.mul_rpow ha.le (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le] at hfactor
  norm_num only [show (1 : ℝ) / 3 * (3 / 4) = 1 / 4 by norm_num] at hfactor
  -- Factor the global exponent as a^(3/4) times that factor.
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  norm_num only [show (1 : ℝ) / 6 * (3 / 2) = 1 / 4 by norm_num]
  rw [show (3 : ℝ) / 2 = 3 / 4 + 3 / 4 by norm_num, Real.rpow_add ha]
  nlinarith [Real.rpow_nonneg ha.le ((3 : ℝ) / 4)]

/-- The terminal interval contains the intermediate endpoint and has duration
at most `6 * b`, by `brownian_public_long_window_duration_lower`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`, Coordinates and Both regimes. -/
theorem brownian_public_terminal_time_geometry (b n H r x y : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hH : 1 / b ≤ H) (hr : 0 ≤ r)
    (hHr : H + r ≤ 2 * b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)) :
    0 < H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) ∧
    0 < H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) ∧
    H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) ≤ 6 * b := by
  -- The local-window estimate gives a positive intermediate duration.
  have hlower := brownian_public_long_window_duration_lower b n H x y 0 y
    hb (by linarith) hH hx hy (by norm_num) (by simp) hscale
  have hpos : 0 < 1 / (2 * b) := by positivity
  have hfirst : 0 < H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) := lt_of_lt_of_le hpos hlower
  refine ⟨hfirst, by linarith, ?_⟩
  -- The scale condition bounds the displacement, while H ≥ 1/b bounds 1/(2b).
  have hp : 0 ≤ n ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (by linarith : 0 ≤ n) _
  have hxy : y - x ≤ 2 * b := by
    have h₁ := (abs_le.mp hx).1
    have h₂ := (abs_le.mp hy).2
    linarith
  have hshift : 2 * (y - x) * n ^ (-(1 : ℝ) / 3) ≤ 1 / (2 * b) := by
    have hmul := mul_nonneg (show 0 ≤ 2 * b + 1 - (y - x) by linarith) hp
    nlinarith
  have hhalf : 1 / (2 * b) ≤ b := by
    have heq : 1 / b = 2 * (1 / (2 * b)) := by field_simp
    linarith
  linarith

/-- The spatial inverse used by `brownian_greatest_cut_spatial_localization`
recovers the cut duration in the long-prefix modulus coordinate. -/
theorem brownian_public_terminal_cut_coordinate (n H x A z : ℝ) (hn : 0 < n) :
    H + 2 * ((x + n ^ ((1 : ℝ) / 3) * (z - A - H) / 2) - x) *
      n ^ (-(1 : ℝ) / 3) = z - A := by
  -- The positive and negative cube roots cancel in the affine change of coordinates.
  have hp : n ^ ((1 : ℝ) / 3) * n ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hn]
    norm_num
  linear_combination (z - A - H) * hp

/-- The lower tail of the exact terminal-time increment follows from the
shared-suffix anchor in `brownian_public_time_increment_split` and the lower
event of `brownian_public_short_slice_tail`. The shared seam row is retained;
see `runs/DL-PUBLIC-SLICE-447/spec.md`, Both regimes. -/
theorem brownian_public_terminal_time_increment_lower_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n H r A Y C : ℝ) (hn : 1 ≤ n), 0 < H →
    ∀ (hr : 1 / n ≤ r), r ≤ 2 * b →
    ∀ (a d : ℕ), (a : ℝ) = n * H → ((d + 1 : ℕ) : ℝ) = n * r →
    ∀ (ℓ j : ℤ), ℓ = j + (a + d + 1 : ℕ) →
    ∀ (hAY : A ≤ Y) (hC : C = Y + r),
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
    (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ m : ℝ, 0 ≤ m →
    let Δ := fun ω => n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
        ⟨(A, C), by
          have hnpos : 0 < n := by linarith
          have : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
          linarith⟩ - Real.sqrt n * (H + r + C - A)) -
      n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B ⟨a + 1, by omega⟩ ℓ A (Y - A).toNNReal ω -
          Real.sqrt n * (H + ((Y - A).toNNReal : ℝ)))
    μ.real {ω | Δ ω < -K * (1 + m) * r ^ ((1 : ℝ) / 6)} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  -- Fix the short-suffix constants before all grid and sample parameters.
  obtain ⟨K, c, hK, hc, hshort⟩ := brownian_public_short_slice_tail b hb
  refine ⟨K, c, hK, hc, ?_⟩
  intro n H r A Y C hn hH hr hrb a d ha hd ℓ j hℓ hAY hC Ω _ μ _ B hB hind m hm
  have hnpos : 0 < n := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
  let q : ℕ+ := ⟨d + 2, by omega⟩
  have hq : (q.val : ℝ) = n * r + 1 := by
    dsimp [q]
    push_cast at hd ⊢
    linarith
  -- Produce the reference model from finite independent Brownian rows.
  obtain ⟨P, hPprob, hP, hPi⟩ := brownian_public_reference_model_law μ B hB hind q.val
  let : IsProbabilityMeasure P := hPprob
  obtain ⟨_, Gl, _, _, _, _, hmass, hlower⟩ :=
    hshort n r hn hr hrb q hq μ B hB hind j C P hP hPi m hm
  -- On the short lower good event, the literal common-row split bounds Δ below.
  refine (measureReal_mono ?_).trans hmass
  intro ω hω
  change ω ∉ Gl
  intro hgood
  have hsplit := (brownian_public_time_increment_split B n H r hn hH hrpos
    a d ha hd ℓ j hℓ A Y C hAY hC ω).1
  have hanchor := hlower ω hgood
  have hrr : (r.toNNReal : ℝ) = r := by simp [Real.toNNReal_of_nonneg hrpos.le]
  dsimp only at hsplit
  rw [hrr] at hsplit
  exact (not_lt_of_ge (hanchor.trans hsplit)) hω

/-- The large-window upper deviation follows from the common-row split,
`brownian_public_short_slice_tail`, and `brownian_public_long_slice_global_tail`. -/
theorem brownian_public_terminal_time_increment_global_upper_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c L : ℝ, 0 < K ∧ 0 < c ∧ 0 < L ∧
    ∀ (n H r x y A : ℝ) (hn : 1 ≤ n) (hH : 1 / b ≤ H) (hr : 1 / n ≤ r) (hHr : H + r ≤ 2 * b),
    ∀ (hx : |x| ≤ b) (hy : |y| ≤ b),
    ∀ (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)),
    ∀ (a d : ℕ), (a : ℝ) = n * H → ((d + 1 : ℕ) : ℝ) = n * r →
    ∀ (ℓ j : ℤ), ℓ = j + (a + d + 1 : ℕ) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
    (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ m : ℝ, 1 ≤ m → 1 < m * r ^ ((1 : ℝ) / 3) →
    let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
    let C := Y + r
    let Δ := fun ω => n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
        ⟨(A, C), by
          have hnpos : 0 < n := by linarith
          have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
          have hg := brownian_public_terminal_time_geometry b n H r x y hb hn
            hH hrpos.le hHr hx hy hscale
          dsimp [C, Y]
          linarith [hg.1]⟩ - Real.sqrt n * (H + r + C - A)) -
      n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B ⟨a + 1, by omega⟩ ℓ A (Y - A).toNNReal ω -
          Real.sqrt n * (H + ((Y - A).toNNReal : ℝ)))
    μ.real {ω | L * (1 + m) * r ^ ((1 : ℝ) / 6) < Δ ω} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  -- Select the two provider constants before any grid parameters.
  obtain ⟨Ks, cs, hKs, hcs, hshort⟩ := brownian_public_short_slice_tail b hb
  obtain ⟨Kg, cg, hKg, hcg, hglobal⟩ := brownian_public_long_slice_global_tail b hb
  refine ⟨Ks + Kg, min cs cg, Ks + 1, by positivity, lt_min hcs hcg, by positivity, ?_⟩
  intro n H r x y A hn hH hr hHr hx hy hscale a d ha hd ℓ j hℓ Ω _ μ _ B hB hind m hm hlarge
  have hnpos : 0 < n := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
  have hHpos : 0 < H := lt_of_lt_of_le (one_div_pos.mpr hb) hH
  have hHup : H ≤ 2 * b := by linarith
  have hrup : r ≤ 2 * b := by linarith
  obtain ⟨hYpos, _, hD⟩ := brownian_public_terminal_time_geometry b n H r x y hb hn hH hrpos.le hHr
    hx hy hscale
  let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  let C := Y + r
  have hAY : A ≤ Y := by dsimp [Y]; linarith
  have hAC : A ≤ C := by dsimp [C]; linarith
  let p : ℕ+ := ⟨a + 1, by omega⟩
  let q : ℕ+ := ⟨d + 2, by omega⟩
  have hp : (p.val : ℝ) = n * H + 1 := by dsimp [p]; push_cast; linarith
  have hq : (q.val : ℝ) = n * r + 1 := by dsimp [q]; push_cast at hd ⊢; linarith
  obtain ⟨Pp, hPp0, hPp, hPpi⟩ := brownian_public_reference_model_law μ B hB hind p.val
  obtain ⟨Pq, hPq0, hPq, hPqi⟩ := brownian_public_reference_model_law μ B hB hind q.val
  let : IsProbabilityMeasure Pp := hPp0
  let : IsProbabilityMeasure Pq := hPq0
  -- The short suffix is controlled simultaneously in its duration.
  obtain ⟨Gu, _, hGu, _, hGuProb, hGuBound, _, _⟩ :=
    hshort n r hn hr hrup q hq μ B hB hind j C Pq hPq hPqi m (by linarith)
  let u := m * r ^ ((1 : ℝ) / 6)
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨E, hE, hEProb, hEBound⟩ :=
    hglobal n H x y hn hH hHup hx hy hscale p hp μ B hB hind ℓ A Pp hPp hPpi u hu
  have hpow : m ^ ((3 : ℝ) / 4) ≤ u ^ ((3 : ℝ) / 2) :=
    brownian_public_time_global_exponent m r (by linarith) hrpos hlarge
  have hexps : Real.exp (-cs * m ^ ((3 : ℝ) / 4)) ≤
      Real.exp (-(min cs cg) * m ^ ((3 : ℝ) / 4)) := by
    apply Real.exp_le_exp.mpr
    have := min_le_left cs cg
    nlinarith only [this, Real.rpow_nonneg (show 0 ≤ m by linarith) ((3 : ℝ) / 4)]
  have hexpg : Real.exp (-cg * u ^ ((3 : ℝ) / 2)) ≤
      Real.exp (-(min cs cg) * m ^ ((3 : ℝ) / 4)) := by
    apply Real.exp_le_exp.mpr
    have := min_le_right cs cg
    nlinarith only [this, hcg, hpow, Real.rpow_nonneg (show 0 ≤ m by linarith) ((3 : ℝ) / 4)]
  -- A greatest common cut gives an exact split; the two good events bound its pieces.
  calc
    μ.real {ω | (Ks + 1) * (1 + m) * r ^ ((1 : ℝ) / 6) <
      n ^ ((1 : ℝ) / 6) *
        (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
          ⟨(A, C), hAC⟩ - Real.sqrt n * (H + r + C - A)) -
      n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B p ℓ A (Y - A).toNNReal ω -
          Real.sqrt n * (H + ((Y - A).toNNReal : ℝ)))} ≤ μ.real (Guᶜ ∪ E) := by
        apply measureReal_mono _ (measure_ne_top μ _)
        intro ω hω
        by_contra hnot
        have hgood : ω ∈ Gu := by by_contra h; exact hnot (Or.inl h)
        have hgoodE : ω ∉ E := fun h => hnot (Or.inr h)
        obtain ⟨_, hsplit, z, hz, _⟩ := brownian_public_time_increment_split B n H r hn hHpos hrpos
          a d ha hd ℓ j hℓ A Y C hAY rfl ω
        have heq := hsplit z hz
        have hs := hGuBound ω hgood (C - z.val).toNNReal
        have ht : ((z.val - A).toNNReal : ℝ) ≤ 6 * b := by
          rw [Real.toNNReal_of_nonneg (sub_nonneg.mpr z.property.1)]
          dsimp [C, Y] at z hD ⊢
          linarith [z.property.2]
        have hg := hEBound ω hgoodE (z.val - A).toNNReal ht
        have hy : Y - A = H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) := by dsimp [Y]; ring
        rw [← hy] at hg
        have hynn : ((Y - A).toNNReal : ℝ) = Y - A := by simp [Real.toNNReal_of_nonneg
          (sub_nonneg.mpr hAY)]
        dsimp only at heq hω
        rw [hynn] at heq hω
        have hrpow : 0 ≤ r ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hrpos.le _
        dsimp only [u] at hg
        dsimp only [p, q] at hs hg hω
        have hthreshold : Ks * (1 + m) * r ^ ((1 : ℝ) / 6) + m * r ^ ((1 : ℝ) / 6) ≤ (Ks + 1) * (1 +
          m) * r ^ ((1 : ℝ) / 6) := by nlinarith only [hrpow]
        simp only [Set.mem_ofPred_eq] at hω
        linarith only [heq, hs, hg, hω, hthreshold]
    _ ≤ μ.real Guᶜ + μ.real E := measureReal_union_le _ _
    _ ≤ Ks * Real.exp (-(min cs cg) * m ^ ((3 : ℝ) / 4)) +
          Kg * Real.exp (-(min cs cg) * m ^ ((3 : ℝ) / 4)) := by
        gcongr
        · exact hGuProb.trans (mul_le_mul_of_nonneg_left hexps hKs.le)
        · exact hEProb.trans (mul_le_mul_of_nonneg_left hexpg hKg.le)
    _ = (Ks + Kg) * Real.exp (-(min cs cg) * m ^ ((3 : ℝ) / 4)) := by ring

/-- The small-window upper deviation follows from the common-row split,
`brownian_public_short_slice_tail`, localization, and the local modulus. -/
theorem brownian_public_terminal_time_increment_local_upper_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c L : ℝ, 0 < K ∧ 0 < c ∧ 0 < L ∧
    ∀ (n H r x y A : ℝ) (hn : 1 ≤ n) (hH : 1 / b ≤ H) (hr : 1 / n ≤ r) (hHr : H + r ≤ 2 * b),
    ∀ (hx : |x| ≤ b) (hy : |y| ≤ b),
    ∀ (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)),
    ∀ (a d : ℕ), (a : ℝ) = n * H → ((d + 1 : ℕ) : ℝ) = n * r →
    ∀ (ℓ j : ℤ), ℓ = j + (a + d + 1 : ℕ) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
    (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ m : ℝ, 1 ≤ m → m * r ^ ((1 : ℝ) / 3) ≤ 1 →
    let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
    let C := Y + r
    let Δ := fun ω => n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
        ⟨(A, C), by
          have hnpos : 0 < n := by linarith
          have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
          have hg := brownian_public_terminal_time_geometry b n H r x y hb hn
            hH hrpos.le hHr hx hy hscale
          dsimp [C, Y]
          linarith [hg.1]⟩ - Real.sqrt n * (H + r + C - A)) -
      n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B ⟨a + 1, by omega⟩ ℓ A (Y - A).toNNReal ω -
          Real.sqrt n * (H + ((Y - A).toNNReal : ℝ)))
    μ.real {ω | L * (1 + m) * r ^ ((1 : ℝ) / 6) < Δ ω} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  -- Fix the three provider constants before choosing the grid or random sample.
  obtain ⟨Ks, cs, hKs, hcs, hshort⟩ := brownian_public_short_slice_tail b hb
  obtain ⟨Kl, cl, hKl, hcl, hloc⟩ := brownian_greatest_cut_spatial_localization b hb
  obtain ⟨Km, cm, hKm, hcm, hmod⟩ := brownian_public_long_slice_local_modulus b hb
  let c := min cs (min cl cm)
  refine ⟨Ks + Kl + Km, c, Ks + 1, by positivity, lt_min hcs (lt_min hcl hcm), by positivity, ?_⟩
  intro n H r x y A hn hH hr hHr hx hy hscale a d ha hd ℓ j hℓ Ω _ μ _ B hB hind m hm hsmall
  have hnpos : 0 < n := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
  have hmpos : 0 < m := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le (one_div_pos.mpr hb) hH
  have hHup : H ≤ 2 * b := by linarith
  have hrup : r ≤ 2 * b := by linarith
  obtain ⟨hYpos, hDpos, _⟩ := brownian_public_terminal_time_geometry b n H r x y hb hn hH hrpos.le
    hHr hx hy hscale
  let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  let D : ℝ≥0 := ⟨H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3), hDpos.le⟩
  let C := A + D
  have hC : C = Y + r := by
    change A + (H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) = _
    dsimp [Y]
    ring
  have hAY : A ≤ Y := by dsimp [Y]; linarith
  have hAC : A ≤ C := le_add_of_nonneg_right D.coe_nonneg
  let p : ℕ+ := ⟨a + 1, by omega⟩
  let q : ℕ+ := ⟨d + 2, by omega⟩
  have hp : (p.val : ℝ) = n * H + 1 := by dsimp [p]; push_cast; linarith
  have hq : (q.val : ℝ) = n * r + 1 := by dsimp [q]; push_cast at hd ⊢; linarith
  obtain ⟨Pp, hPp0, hPp, hPpi⟩ := brownian_public_reference_model_law μ B hB hind p.val
  obtain ⟨Pr, hPr0, hPr, hPri⟩ := brownian_public_reference_model_law μ B hB hind (d + 1)
  obtain ⟨Pq, hPq0, hPq, hPqi⟩ := brownian_public_reference_model_law μ B hB hind q.val
  let : IsProbabilityMeasure Pp := hPp0
  let : IsProbabilityMeasure Pr := hPr0
  let : IsProbabilityMeasure Pq := hPq0
  obtain ⟨Gu, _, _, _, hGuProb, hGuBound, _, _⟩ :=
    hshort n r hn hr hrup q hq μ B hB hind j C Pq hPq hPqi m hmpos.le
  -- The localized greatest cut and the local modulus use the same spatial window.
  obtain ⟨El, _, hElProb, hElBound⟩ :=
    @hloc n H r x y hn hH hr hHr hx hy hDpos a d ha hd Ω _ μ inferInstance B hB hind ℓ j hℓ A Pp
      hPp0 hPp hPpi Pr hPr0 hPr hPri m hmpos
  let ε := m * r ^ ((1 : ℝ) / 3)
  let u := m * r ^ ((1 : ℝ) / 6)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨Em, _, hEmProb, hEmBound⟩ :=
    hmod n H x y p hn hH hHup hx hy hscale hp μ B hB hind ℓ A Pp hPp hPpi ε u hε hsmall hu
  have hexponent : u ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 4) = m ^ ((3 : ℝ) / 4) :=
    brownian_public_time_local_exponent m r hmpos hrpos
  have hrate : 0 ≤ m ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hmpos.le _
  have hsrate : Real.exp (-cs * m ^ ((3 : ℝ) / 4)) ≤ Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
    apply Real.exp_le_exp.mpr
    have := min_le_left cs (min cl cm)
    dsimp [c]
    nlinarith only [this, hrate]
  have hlrate : Real.exp (-cl * m ^ ((3 : ℝ) / 4)) ≤ Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
    apply Real.exp_le_exp.mpr
    have hh := (min_le_right cs (min cl cm)).trans (min_le_left cl cm)
    dsimp [c]
    nlinarith only [hh, hrate]
  have hmrate : Real.exp (-cm * u ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 4)) ≤ Real.exp (-c * m ^ ((3 :
    ℝ) / 4)) := by
    apply Real.exp_le_exp.mpr
    have hh := (min_le_right cs (min cl cm)).trans (min_le_right cl cm)
    dsimp [c]
    rw [show -cm * u ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 4) = -cm * (u ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ)
      / 4)) by ring, hexponent]
    nlinarith only [hh, hrate]
  -- Outside the three exceptional sets, the greatest common cut lies in the window.
  change μ.real {ω | (Ks + 1) * (1 + m) * r ^ ((1 : ℝ) / 6) <
    n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
        ⟨(A, Y + r), by linarith⟩ - Real.sqrt n * (H + r + (Y + r) - A)) -
    n ^ ((1 : ℝ) / 6) *
      (prefixSliceValue B p ℓ A (Y - A).toNNReal ω -
        Real.sqrt n * (H + ((Y - A).toNNReal : ℝ)))} ≤ _
  have hinterval : (⟨(A, Y + r), by linarith⟩ : TimeInterval) = ⟨(A, C), hAC⟩ := by
    apply Subtype.ext
    simp only [hC]
  rw [hinterval, ← hC]
  calc
    _ ≤ μ.real (Guᶜ ∪ El ∪ Em) := by
      apply measureReal_mono _ (measure_ne_top μ _)
      intro ω hω
      by_contra hnot
      have hgood : ω ∈ Gu := by by_contra h; exact hnot (Or.inl (Or.inl h))
      have hgoodl : ω ∉ El := fun h => hnot (Or.inl (Or.inr h))
      have hgoodm : ω ∉ Em := fun h => hnot (Or.inr h)
      obtain ⟨⟨z, hz, hgreat⟩, hwindow⟩ := hElBound ω hgoodl
      have hw := hwindow z hz hgreat
      obtain ⟨_, hsplit, _⟩ := brownian_public_time_increment_split B n H r hn hHpos hrpos
        a d ha hd ℓ j hℓ A Y C hAY hC ω
      have heq := hsplit z hz
      have hs := hGuBound ω hgood (C - z.val).toNNReal
      have hg := hEmBound ω hgoodm (x + n ^ ((1 : ℝ) / 3) * (z.val - A - H) / 2) hw
      rw [brownian_public_terminal_cut_coordinate n H x A z.val hnpos] at hg
      have hy : Y - A = H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) := by dsimp [Y]; ring
      rw [← hy] at hg
      have hynn : ((Y - A).toNNReal : ℝ) = Y - A := by simp [Real.toNNReal_of_nonneg (sub_nonneg.mpr
        hAY)]
      have hznn : ((z.val - A).toNNReal : ℝ) = z.val - A := by simp [Real.toNNReal_of_nonneg
        (sub_nonneg.mpr z.property.1)]
      rw [← hznn] at hg
      simp only [Real.toNNReal_coe] at hg
      dsimp only at heq hω
      rw [hynn] at heq hω
      dsimp only [u] at hg
      dsimp only [p, q] at hs hg hω
      have hg' := (abs_le.mp hg).2
      have hrpow : 0 ≤ r ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hrpos.le _
      have hthreshold : Ks * (1 + m) * r ^ ((1 : ℝ) / 6) + m * r ^ ((1 : ℝ) / 6) ≤ (Ks + 1) * (1 +
        m) * r ^ ((1 : ℝ) / 6) := by nlinarith only [hrpow]
      simp only [Set.mem_ofPred_eq] at hω
      linarith only [heq, hs, hg', hω, hthreshold]
    _ ≤ μ.real Guᶜ + μ.real El + μ.real Em := by
      have hh := add_le_add_right (measureReal_union_le (μ := μ) Guᶜ El) (μ.real Em)
      linarith [measureReal_union_le (μ := μ) (Guᶜ ∪ El) Em]
    _ ≤ Ks * Real.exp (-c * m ^ ((3 : ℝ) / 4)) + Kl * Real.exp (-c * m ^ ((3 : ℝ) / 4)) + Km *
      Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
      gcongr
      · exact hGuProb.trans (mul_le_mul_of_nonneg_left hsrate hKs.le)
      · exact hElProb.trans (mul_le_mul_of_nonneg_left hlrate hKl.le)
      · exact hEmProb.trans (mul_le_mul_of_nonneg_left hmrate hKm.le)
    _ = (Ks + Kl + Km) * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by ring


end PathLaws.DL
