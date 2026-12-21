/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumSeamLocalization
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitMetricLower
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridContinuumUniform

/-! # Brownian continuum limit metric upper -/

@[expose] public section

namespace PathLaws.DL

/-- A greatest physical cut gives an attaining spatial seam, by
`brownian_continuum_common_row_profiles` and the center identity in DOV `E:last-pass`. -/
theorem brownian_continuum_localized_cut_readout {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (ω : Ω) (n x y t u s : ℝ)
    (hn : 1 ≤ n) (htu : t < u) (hus : u < s)
    (hrow₁ : -⌊u * n⌋ < -⌊t * n⌋) (hrow₂ : -⌊s * n⌋ < -⌊u * n⌋)
    (hphysical : t + 2 * x * n ^ (-(1 : ℝ) / 3) <
      s + 2 * y * n ^ (-(1 : ℝ) / 3))
    (v : Set.Icc (t + 2 * x * n ^ (-(1 : ℝ) / 3))
      (s + 2 * y * n ^ (-(1 : ℝ) / 3)))
    (hcount : (-⌊t * n⌋ - -⌊u * n⌋).toNat +
      ((-⌊u * n⌋ - -⌊s * n⌋).toNat - 1) + 1 =
      (-⌊t * n⌋ - -⌊s * n⌋).toNat)
    (hcut :
      let a := (-⌊t * n⌋ - -⌊u * n⌋).toNat
      let d := (-⌊u * n⌋ - -⌊s * n⌋).toNat - 1
      let f : RowProfiles (a + d + 1) := fun i => W (-⌊t * n⌋ - i.val) ω
      let xy : TimeInterval := ⟨(t + 2 * x * n ^ (-(1 : ℝ) / 3), s + 2 * y * n ^ (-(1 : ℝ) / 3)),
        hphysical.le⟩
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam v) +
        lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam v) =
          lastPassage f xy) :
    ∃ z : ℝ, ∃ hl : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
        u + 2 * z * n ^ (-(1 : ℝ) / 3),
      ∃ hr : u + 2 * z * n ^ (-(1 : ℝ) / 3) ≤
        s + 2 * y * n ^ (-(1 : ℝ) / 3),
      z = (v.val - u) / (2 * n ^ (-(1 : ℝ) / 3)) ∧
      brownianPublicContinuumReadout W n x z t u hn htu hrow₁.le hl ω +
        brownianPublicContinuumReadout W n z y u s hn hus hrow₂.le hr ω =
      brownianPublicContinuumReadout W n x y t s hn (htu.trans hus)
        (le_trans hrow₂.le hrow₁.le) hphysical.le ω := by
  let a := (-⌊t * n⌋ - -⌊u * n⌋).toNat
  let d := (-⌊u * n⌋ - -⌊s * n⌋).toNat - 1
  have ha : ((a : ℕ) : ℤ) = -⌊t * n⌋ - -⌊u * n⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hd : d + 1 = (-⌊u * n⌋ - -⌊s * n⌋).toNat := by
    dsimp [d]
    have hp : 0 < (-⌊u * n⌋ - -⌊s * n⌋).toNat := by
      omega
    omega
  have hj : -⌊t * n⌋ - (a : ℤ) = -⌊u * n⌋ := by omega
  -- Identify the common-row restrictions with the literal child profiles.
  have hprofiles := brownian_continuum_common_row_profiles W ω a (d + 1)
    (-⌊t * n⌋) (-⌊u * n⌋) hj
  dsimp only at hprofiles hcut
  change
    lastPassage (prefixRows (a := a) (b := d + 1) (fun i => W (-⌊t * n⌋ - i.val) ω)) _ +
      lastPassage (commonRowSuffix (a := a) (b := d + 1)
        (fun i => W (-⌊t * n⌋ - i.val) ω)) _ = _ at hcut
  rw [hprofiles.1, hprofiles.2] at hcut
  have hcut' :
      lastPassage (fun i : Fin (a + 1) => W (-⌊t * n⌋ - i.val) ω)
          (TimeInterval.leftOfSeam (⟨(t + 2 * x * n ^ (-(1 : ℝ) / 3), s + 2 * y * n ^ (-(1 : ℝ) /
            3)), hphysical.le⟩ : TimeInterval) v) +
        lastPassage (fun i : Fin ((-⌊u * n⌋ - -⌊s * n⌋).toNat + 1) =>
          W (-⌊u * n⌋ - i.val) ω)
          (TimeInterval.rightOfSeam (⟨(t + 2 * x * n ^ (-(1 : ℝ) / 3), s + 2 * y * n ^ (-(1 : ℝ) /
            3)), hphysical.le⟩ : TimeInterval) v) =
      lastPassage (fun i : Fin ((-⌊t * n⌋ - -⌊s * n⌋).toNat + 1) =>
          W (-⌊t * n⌋ - i.val) ω) ⟨(t + 2 * x * n ^ (-(1 : ℝ) / 3), s + 2 * y * n ^ (-(1 : ℝ) / 3)),
            hphysical.le⟩ := by
    rw [← hd, ← hcount]
    exact hcut
  -- Invert the positive affine scaling and telescope the two centers.
  let z := (v.val - u) / (2 * n ^ (-(1 : ℝ) / 3))
  have hp : 0 < 2 * n ^ (-(1 : ℝ) / 3) := by
    have : 0 < n := by linarith
    positivity
  have hz : u + 2 * z * n ^ (-(1 : ℝ) / 3) = v.val := by
    dsimp [z]
    field_simp; ring
  have hl : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
      u + 2 * z * n ^ (-(1 : ℝ) / 3) := by rw [hz]; exact v.property.1
  have hr : u + 2 * z * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y * n ^ (-(1 : ℝ) / 3) := by rw [hz]; exact v.property.2
  refine ⟨z, hl, hr, rfl, ?_⟩
  have hc := brownian_continuum_centers_add n t u s
    (t + 2 * x * n ^ (-(1 : ℝ) / 3)) v.val
    (s + 2 * y * n ^ (-(1 : ℝ) / 3))
  dsimp only [brownianPublicContinuumReadout]
  simp only [hz]
  dsimp [brownianPublicContinuumReadout, TimeInterval.leftOfSeam,
    TimeInterval.rightOfSeam] at *
  rw [← hc, ← hcut']
  ring

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The greatest physical cut localized by `brownian_continuum_seam_localization`
attains the literal child sum in its deterministic spatial window. -/
theorem brownian_continuum_localized_attaining_seam
    (x y t u s : ℝ) (htu : t < u) (hus : u < s)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (hn : 1 ≤ (n : ℝ))
          (hrow₁ : -⌊u * (n : ℝ)⌋ < -⌊t * (n : ℝ)⌋)
          (hrow₂ : -⌊s * (n : ℝ)⌋ < -⌊u * (n : ℝ)⌋)
          (hphysical : t + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3) <
            s + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)),
        ∀ m : ℝ, 0 < m → ∃ E : Set Ω, NullMeasurableSet E μ ∧
          μ.real E ≤ C * Real.exp (-c * m ^ ((3 : ℝ) / 4)) ∧
          ∀ ω ∉ E, ∃ z : ℝ, |z| ≤ b + 1 + m * (2 * (2 * b + 2)) ^ ((1 : ℝ) / 3) ∧
            ∃ hl : t + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
              u + 2 * z * (n : ℝ) ^ (-(1 : ℝ) / 3),
            ∃ hr : u + 2 * z * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
              s + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3),
            brownianPublicContinuumReadout W n x z t u hn htu hrow₁.le hl ω +
              brownianPublicContinuumReadout W n z y u s hn hus hrow₂.le hr ω =
            brownianPublicContinuumReadout W n x y t s hn (htu.trans hus)
              (le_trans hrow₂.le hrow₁.le) hphysical.le ω := by
  -- Keep the localization constants and transport the eventual real-scale result.
  obtain ⟨b, C, c, hb, hC, hc, hloc⟩ :=
    brownian_continuum_seam_localization x y t u s htu hus μ W hW hind
  refine ⟨b, C, c, hb, hC, hc, ?_⟩
  have hlocN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop
    atTop).eventually hloc
  filter_upwards [hlocN, eventually_ge_atTop (1 : ℕ),
    brownian_eventually_strict_floor_gap t u htu,
    brownian_eventually_strict_floor_gap u s hus] with n hnloc hn hrow₁ hrow₂
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hphysical, hlocn⟩ := hnloc
  refine ⟨hnreal, hrow₁, hrow₂, hphysical, ?_⟩
  intro m hm
  obtain ⟨E, hE, hmass, hcount, hcut⟩ := hlocn m hm
  refine ⟨E, hE, hmass, ?_⟩
  intro ω hω
  obtain ⟨⟨v, hv, hgreat⟩, hbound⟩ := hcut ω hω
  -- The cut equality and the localization bound refer to this same greatest cut.
  have hvbound := hbound v hv hgreat
  obtain ⟨z, hl, hr, hz, heq⟩ := brownian_continuum_localized_cut_readout
    W ω n x y t u s hnreal htu hus hrow₁ hrow₂ hphysical v hcount hv
  exact ⟨z, by rw [hz]; exact hvbound, hl, hr, heq⟩

/-- The full-field Hölder bound and `brownianSequence_uniform_error` control
the change of literal continuum readouts on one rectangle (DOV §11). -/
theorem brownian_sequence_continuum_modulus {Ω : Type*}
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (W : ℤ → Ω → C(ℝ, ℝ)) (k : ℕ) (ω : Ω) (L : ℝ) (hL : 0 ≤ L)
    (hhold : ∀ p q, dist (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω p)
      (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω q) ≤
        L * dist p q ^ ((1 : ℝ) / 60))
    (p q : brownianPhysicalRectangle R a b c d) :
    |brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k p ω -
      brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k q ω| ≤
      2 * ((brownianSequenceIndex R a b c d hR hab hbc hcd k) ^ (-(1 : ℝ) / 3) +
        L * (max (1 / brownianSequenceIndex R a b c d hR hab hbc hcd k)
          ((brownianSequenceIndex R a b c d hR hab hbc hcd k) ^ (-(2 : ℝ)/3) / 2)) ^
            ((1 : ℝ)/60)) +
      L * dist (brownianSequenceInclusion R a b c d hR hab hbc hcd k p)
        (brownianSequenceInclusion R a b c d hR hab hbc hcd k q) ^ ((1 : ℝ)/60) := by
  -- Uniform approximation applies at both fixed physical points.
  have hp := brownianSequence_uniform_error R a b c d hR hab hbc hcd W k ω L hL hhold p
  have hq := brownianSequence_uniform_error R a b c d hR hab hbc hcd W k ω L hL hhold q
  -- The restricted interpolant is the full field evaluated at the inclusion.
  have hh := hhold (brownianSequenceInclusion R a b c d hR hab hbc hcd k p)
    (brownianSequenceInclusion R a b c d hR hab hbc hcd k q)
  change |brownianSequenceField R a b c d hR hab hbc hcd W k ω p -
      brownianSequenceField R a b c d hR hab hbc hcd W k ω q| ≤ _ at hh
  rw [abs_le] at hp hq hh ⊢
  constructor <;> linarith

/-- Every compact spatial window has a finite internal net, by
`IsCompact.finite_cover_balls`. -/
theorem brownian_compact_seam_finite_net (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset ℝ, T.Nonempty ∧ (∀ z ∈ T, z ∈ Set.Icc (-R) R) ∧
      ∀ z ∈ Set.Icc (-R) R, ∃ w ∈ T, dist z w < δ := by
  classical
  -- Choose a finite subcover whose centers lie in the window.
  obtain ⟨T, hsub, hfinite, hcover⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-R) R)).finite_cover_balls hδ
  refine ⟨hfinite.toFinset, ?_, ?_, ?_⟩
  · have hz : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
    obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp (hcover hz)
    exact ⟨w, hfinite.mem_toFinset.mpr hw⟩
  · intro z hz
    exact hsub (hfinite.mem_toFinset.mp hz)
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hcover hz)
    exact ⟨w, hfinite.mem_toFinset.mpr hw, by simpa only [Metric.mem_ball, dist_comm] using hzw⟩

/-- Past the rectangle threshold, the selected literal evaluation uses the
original scale, by `brownianSequenceContinuumEvaluation`. -/
theorem brownian_sequence_evaluation_at_original_scale {Ω : Type*}
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (W : ℤ → Ω → C(ℝ, ℝ)) (n : ℕ)
    (hnstart : brownianSequenceStart R a b c d hR hab hbc hcd ≤ n)
    (p : brownianPhysicalRectangle R a b c d)
    (hn : 1 ≤ (n : ℝ)) (hts : p.val 2 < p.val 3)
    (hrow : -⌊p.val 3 * (n : ℝ)⌋ ≤ -⌊p.val 2 * (n : ℝ)⌋)
    (horder : p.val 2 + 2 * p.val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      p.val 3 + 2 * p.val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W
      (n - brownianSequenceStart R a b c d hR hab hbc hcd) p ω =
    brownianPublicContinuumReadout W n (p.val 0) (p.val 1) (p.val 2) (p.val 3)
      hn hts hrow horder ω := by
  -- The offset index cancels the rectangle-specific starting index.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnstart
  -- Both sides are the same readout, with propositionally equal guards.
  simp only [Nat.add_sub_cancel_left, brownianSequenceContinuumEvaluation,
    brownianSequenceIndex]

/-- Along either child evaluation curve, the physical product distance is
the distance between seam coordinates, by `brownianSequenceInclusion_coordinates`. -/
theorem brownian_sequence_child_curve_distance
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (k : ℕ) (p q : brownianPhysicalRectangle R a b c d)
    (h : (p.val 0 = q.val 0 ∧ p.val 2 = q.val 2 ∧ p.val 3 = q.val 3) ∨
      (p.val 1 = q.val 1 ∧ p.val 2 = q.val 2 ∧ p.val 3 = q.val 3)) :
    dist (brownianSequenceInclusion R a b c d hR hab hbc hcd k p)
      (brownianSequenceInclusion R a b c d hR hab hbc hcd k q) =
      (if p.val 0 = q.val 0 then dist (p.val 1) (q.val 1) else dist (p.val 0) (q.val 0)) := by
  classical
  -- The fixed coordinates vanish from the nested product maximum.
  simp only [brownianSequenceInclusion, Prod.dist_eq, Subtype.dist_eq]
  change max (max (max (dist (p.val 0) (q.val 0)) (dist (p.val 1) (q.val 1)))
    (dist (p.val 2) (q.val 2))) (dist (p.val 3) (q.val 3)) = _
  rcases h with ⟨h0, h2, h3⟩ | ⟨h1, h2, h3⟩
  · simp only [h0, h2, h3, dist_self, ite_true]
    simp only [max_eq_right (dist_nonneg : 0 ≤ dist (p.val 1) (q.val 1)),
      max_eq_left (dist_nonneg : 0 ≤ dist (p.val 1) (q.val 1))]
  · by_cases h0 : p.val 0 = q.val 0
    · simp only [h0, h1, h2, h3, dist_self, ite_true, max_self]
    · simp only [h0, h1, h2, h3, dist_self, ite_false]
      simp only [max_eq_left (dist_nonneg : 0 ≤ dist (p.val 0) (q.val 0))]

/-- Every coordinate of a fixed finite vector eventually equals its literal
readout at the same original scale, by
`brownian_finite_continuum_evaluation_eq` (DOV §11). -/
theorem brownian_finite_vector_original_scale {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) {m : ℕ}
    (q : Fin m → {p : Fin 4 → ℝ // p 2 < p 3}) :
    ∀ᶠ n : ℕ in atTop, ∃ hn : 1 ≤ (n : ℝ), ∀ j : Fin m,
      ∃ hrow : -⌊(q j).val 3 * (n : ℝ)⌋ ≤ -⌊(q j).val 2 * (n : ℝ)⌋,
      ∃ horder : (q j).val 2 + 2 * (q j).val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (q j).val 3 + 2 * (q j).val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3),
      ∀ ω : Ω, brownianFiniteContinuumEvaluation W q n ω j =
        brownianPublicContinuumReadout W n ((q j).val 0) ((q j).val 1)
          ((q j).val 2) ((q j).val 3) hn (q j).property hrow horder ω := by
  -- Each canonical rectangle threshold holds eventually at the original index.
  have hcoordinate (j : Fin m) : ∀ᶠ n : ℕ in atTop,
      ∃ hrow : -⌊(q j).val 3 * (n : ℝ)⌋ ≤ -⌊(q j).val 2 * (n : ℝ)⌋,
      ∃ horder : (q j).val 2 + 2 * (q j).val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (q j).val 3 + 2 * (q j).val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3),
      ∀ hn : 1 ≤ (n : ℝ), ∀ ω : Ω,
        brownianFiniteContinuumEvaluation W q n ω j =
          brownianPublicContinuumReadout W n ((q j).val 0) ((q j).val 1)
            ((q j).val 2) ((q j).val 3) hn (q j).property hrow horder ω := by
    filter_upwards [brownian_eventually_strict_floor_gap _ _ (q j).property,
      brownian_eventually_physical_order _ _ _ _ (q j).property,
      eventually_ge_atTop (brownianSequenceStart (R₀ (finiteEvaluationRectangle (q j)))
        (a₀ _) (b₀ _) (c₀ _) (d₀ _) (hR₀ _) (hab₀ _) (hbc₀ _) (hcd₀ _))]
      with n hrow horder hstart
    exact ⟨hrow.le, horder, fun hn ω =>
      brownian_finite_continuum_evaluation_eq W q j n hn hrow.le horder hstart ω⟩
  -- Intersect finitely many coordinate events before choosing any sample.
  filter_upwards [Filter.eventually_all.mpr hcoordinate,
    eventually_ge_atTop (1 : ℕ)] with n hcoords hn
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨hnreal, fun j => ?_⟩
  obtain ⟨hrow, horder, heq⟩ := hcoords j
  exact ⟨hrow, horder, heq hnreal⟩

/-- The finite-net upper event is a finite union of closed linear inequalities,
with the parent followed by the two child blocks, as used in DOV §11. -/
theorem brownian_finite_net_upper_isClosed (m : ℕ) (ε : ℝ) :
    IsClosed {v : Fin (m + m + 1) → ℝ | ∃ j : Fin m,
      v 0 ≤ v (Fin.castAdd m j).succ + v (Fin.natAdd m j).succ + ε} := by
  -- Each net point gives a closed half-space in the full joint vector.
  have hclosed (j : Fin m) : IsClosed {v : Fin (m + m + 1) → ℝ |
      v 0 ≤ v (Fin.castAdd m j).succ + v (Fin.natAdd m j).succ + ε} :=
    isClosed_le (continuous_apply 0)
      (((continuous_apply (Fin.castAdd m j).succ).add
        (continuous_apply (Fin.natAdd m j).succ)).add continuous_const)
  -- The existential quantifier ranges over the fixed finite net.
  convert isClosed_iUnion_of_finite hclosed using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]

/-- The finite-net upper event is measurable on the completed sample, by
`measurable_brownianFiniteContinuumEvaluation` and
`brownian_finite_net_upper_isClosed` (DOV §11). -/
theorem measurable_brownian_finite_net_upper_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (m n : ℕ)
    (q : Fin (m + m + 1) → {p : Fin 4 → ℝ // p 2 < p 3}) (ε : ℝ) :
    @MeasurableSet (NullMeasurableSpace Ω μ) _
      {ω | ∃ j : Fin m,
        brownianFiniteContinuumEvaluation W q n ω 0 ≤
          brownianFiniteContinuumEvaluation W q n ω (Fin.castAdd m j).succ +
          brownianFiniteContinuumEvaluation W q n ω (Fin.natAdd m j).succ + ε} := by
  -- Pull the single closed event back through the accepted joint evaluation.
  exact (measurable_brownianFiniteContinuumEvaluation μ W hW q n)
    (brownian_finite_net_upper_isClosed m ε).measurableSet

/-- The localization tail in `brownian_continuum_localized_attaining_seam`
can be made smaller than any positive budget (DOV §11). -/
theorem brownian_localization_tail_small (C c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ m : ℝ, 0 < m ∧ C * Real.exp (-c * m ^ ((3 : ℝ) / 4)) < η := by
  -- The positive power diverges, and the negative exponential tends to zero.
  have hp : Tendsto (fun m : ℝ => m ^ ((3 : ℝ) / 4)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have he : Tendsto (fun m : ℝ => Real.exp (-c * m ^ ((3 : ℝ) / 4)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).mpr hp)
  have hsmall : ∀ᶠ m : ℝ in atTop, C * Real.exp (-c * m ^ ((3 : ℝ) / 4)) < η := by
    have h := he.const_mul C
    simp only [mul_zero] at h
    exact h.eventually (eventually_lt_nhds hη)
  -- Choose a positive parameter after the tail threshold.
  obtain ⟨m, hm, hbound⟩ := (hsmall.and (eventually_gt_atTop (0 : ℝ))).exists
  exact ⟨m, hbound, hm⟩

/-- The two rectangle mesh errors vanish together at the original scale, as in
`brownianSequence_continuum_uniform_tendsto` (DOV §11). -/
theorem brownian_two_mesh_errors_tendsto (L₁ L₂ : ℝ) :
    Tendsto (fun n : ℕ =>
      2 * ((n : ℝ) ^ (-(1 : ℝ) / 3) + L₁ *
        (max (1 / (n : ℝ)) ((n : ℝ) ^ (-(2 : ℝ) / 3) / 2)) ^ ((1 : ℝ) / 60)) +
      2 * ((n : ℝ) ^ (-(1 : ℝ) / 3) + L₂ *
        (max (1 / (n : ℝ)) ((n : ℝ) ^ (-(2 : ℝ) / 3) / 2)) ^ ((1 : ℝ) / 60)))
      atTop (𝓝 0) := by
  -- Both inverse powers and the temporal mesh tend to zero.
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hp₁ : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  have hp₂ : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp hn
  have hm : Tendsto (fun n : ℕ => max (1 / (n : ℝ))
      ((n : ℝ) ^ (-(2 : ℝ) / 3) / 2)) atTop (𝓝 0) := by
    simpa only [zero_div, max_self] using hi.max (hp₂.div_const 2)
  -- The Hölder power is continuous at zero, so both errors vanish.
  have hmp : Tendsto (fun n : ℕ => (max (1 / (n : ℝ))
      ((n : ℝ) ^ (-(2 : ℝ) / 3) / 2)) ^ ((1 : ℝ) / 60)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 : ℝ) / 60 ≠ 0), Function.comp_def] using
      (Real.continuous_rpow_const (show (0 : ℝ) ≤ 1 / 60 by norm_num)).continuousAt.tendsto.comp hm
  simpa only [mul_zero, add_zero] using
    ((hp₁.add (hmp.const_mul L₁)).const_mul 2).add
      ((hp₁.add (hmp.const_mul L₂)).const_mul 2)

/-- A localized attaining seam and the two rectangle Hölder tails give the
finite-vector lower mass estimate used in DOV §11. The radius is fixed before
choosing the approximation tolerance. -/
theorem brownian_finite_net_upper_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (x y t u s η : ℝ) (htu : t < u) (hus : u < s) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (w : Fin m → ℝ), (∀ j, w j ∈ Set.Icc (-R) R) ∧
        let q : Fin (m + m + 1) → {p : Fin 4 → ℝ // p 2 < p 3} :=
          Fin.cons (α := fun _ => {p : Fin 4 → ℝ // p 2 < p 3}) (⟨![x, y, t, s], htu.trans hus⟩ :
          {p : Fin 4 → ℝ // p 2 < p 3})
          (Fin.append (fun j => ⟨![x, w j, t, u], htu⟩)
            (fun j => ⟨![w j, y, u, s], hus⟩))
        ∀ᶠ n : ℕ in atTop,
          μ.completion {ω | ¬ ∃ j : Fin m,
            brownianFiniteContinuumEvaluation W q n ω 0 ≤
              brownianFiniteContinuumEvaluation W q n ω (Fin.castAdd m j).succ +
              brownianFiniteContinuumEvaluation W q n ω (Fin.natAdd m j).succ + ε}
            ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
  classical
  -- Fix the localization window at this exceptional-mass budget.
  obtain ⟨b, C, c, hb, _, hc, hloc⟩ :=
    brownian_continuum_localized_attaining_seam x y t u s htu hus μ W hW hind
  obtain ⟨M, hM, htail⟩ := brownian_localization_tail_small C c η hc hη
  let R := |x| + |y| + (b + 1 + M * (2 * (2 * b + 2)) ^ ((1 : ℝ)/3))
  have hrad : 0 ≤ b + 1 + M * (2 * (2 * b + 2)) ^ ((1 : ℝ)/3) := by positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hx : |x| ≤ R := by dsimp [R]; linarith [abs_nonneg y]
  have hy : |y| ≤ R := by dsimp [R]; linarith [abs_nonneg x]
  refine ⟨R, hR, fun ε hε => ?_⟩
  obtain ⟨L₁, hL₁, ht₁⟩ := brownianSequence_full_holder_tail
    R t t u u hR le_rfl htu le_rfl μ W hW hind η hη
  obtain ⟨L₂, hL₂, ht₂⟩ := brownianSequence_full_holder_tail
    R u u s s hR le_rfl hus le_rfl μ W hW hind η hη
  -- Choose one deterministic net small enough for both modulus bounds.
  have hcont : ContinuousAt (fun d : ℝ => (L₁ + L₂) * d ^ ((1 : ℝ)/60)) 0 :=
    continuousAt_const.mul (Real.continuous_rpow_const (by norm_num)).continuousAt
  obtain ⟨d, hd, hdsmall⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  let δ := d / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : (L₁ + L₂) * δ ^ ((1 : ℝ)/60) < ε / 2 := by
    have hdδ : dist δ 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      dsimp [δ]
      linarith
    have hh := hdsmall hdδ
    simpa only [Real.zero_rpow (by norm_num : (1 : ℝ)/60 ≠ 0), mul_zero,
      Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (L₁+L₂)*δ^((1:ℝ)/60))] using hh
  obtain ⟨T, _, hT, hnet⟩ := brownian_compact_seam_finite_net R δ hR hδ
  let m := T.card
  let w : Fin m → ℝ := fun j => (T.equivFin.symm j).val
  have hw (j : Fin m) : w j ∈ Set.Icc (-R) R := hT _ (T.equivFin.symm j).property
  let q : Fin (m + m + 1) → {p : Fin 4 → ℝ // p 2 < p 3} :=
    Fin.cons (α := fun _ => {p : Fin 4 → ℝ // p 2 < p 3}) (⟨![x, y, t, s], htu.trans hus⟩ : {p : Fin
      4 → ℝ // p 2 < p 3})
    (Fin.append (fun j : Fin m => ⟨![x, w j, t, u], htu⟩)
      (fun j : Fin m => ⟨![w j, y, u, s], hus⟩))
  let start₁ := brownianSequenceStart R t t u u hR le_rfl htu le_rfl
  let start₂ := brownianSequenceStart R u u s s hR le_rfl hus le_rfl
  let p₁ (z : ℝ) (hz : z ∈ Set.Icc (-R) R) : brownianPhysicalRectangle R t t u u :=
    ⟨![x,z,t,u], by
      constructor <;> intro i <;> fin_cases i <;>
        dsimp <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, hz.1, hz.2]⟩
  let p₂ (z : ℝ) (hz : z ∈ Set.Icc (-R) R) : brownianPhysicalRectangle R u u s s :=
    ⟨![z,y,u,s], by
      constructor <;> intro i <;> fin_cases i <;>
        dsimp <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2, hz.1, hz.2]⟩
  have hmesh := (brownian_two_mesh_errors_tendsto L₁ L₂).eventually
    (eventually_lt_nhds (show (0 : ℝ) < ε/2 by positivity))
  refine ⟨m, w, hw, ?_⟩
  filter_upwards [hloc, brownian_finite_vector_original_scale W q,
    eventually_ge_atTop start₁, eventually_ge_atTop start₂, hmesh]
    with n hnloc hvec hs₁ hs₂ herr
  obtain ⟨hn, hrow₁, hrow₂, hphysical, hseam⟩ := hnloc
  obtain ⟨E, _, hE, hatt⟩ := hseam M hM
  let H₁ : Set (NullMeasurableSpace Ω μ) := {ω | ∃ p q,
    L₁ * dist p q ^ ((1 : ℝ)/60) <
      dist (brownianSequenceFullField R t t u u hR le_rfl htu le_rfl W (n-start₁) ω p)
        (brownianSequenceFullField R t t u u hR le_rfl htu le_rfl W (n-start₁) ω q)}
  let H₂ : Set (NullMeasurableSpace Ω μ) := {ω | ∃ p q,
    L₂ * dist p q ^ ((1 : ℝ)/60) <
      dist (brownianSequenceFullField R u u s s hR le_rfl hus le_rfl W (n-start₂) ω p)
        (brownianSequenceFullField R u u s s hR le_rfl hus le_rfl W (n-start₂) ω q)}
  -- Outside the three bad sets, use the exact attaining seam and its net point.
  have hgood (ω : NullMeasurableSpace Ω μ) (he : ω ∉ E) (hh₁ : ω ∉ H₁) (hh₂ : ω ∉ H₂) :
      ∃ j : Fin m, brownianFiniteContinuumEvaluation W q n ω 0 ≤
        brownianFiniteContinuumEvaluation W q n ω (Fin.castAdd m j).succ +
        brownianFiniteContinuumEvaluation W q n ω (Fin.natAdd m j).succ + ε := by
    obtain ⟨z, hz, hl, hr, heq⟩ := hatt ω he
    have hzR : z ∈ Set.Icc (-R) R := abs_le.mp (by
      dsimp [R]; linarith [abs_nonneg x, abs_nonneg y] : |z| ≤ R)
    obtain ⟨v, hv, hzv⟩ := hnet z hzR
    let j : Fin m := T.equivFin ⟨v,hv⟩
    have hwj : w j = v := congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨v,hv⟩)
    have hdj : dist z (w j) < δ := by rw [hwj]; exact hzv
    have hh₁' : ∀ p q, dist
        (brownianSequenceFullField R t t u u hR le_rfl htu le_rfl W (n-start₁) ω p)
        (brownianSequenceFullField R t t u u hR le_rfl htu le_rfl W (n-start₁) ω q) ≤
        L₁ * dist p q ^ ((1 : ℝ)/60) := fun p q => le_of_not_gt (fun h => hh₁ ⟨p,q,h⟩)
    have hh₂' : ∀ p q, dist
        (brownianSequenceFullField R u u s s hR le_rfl hus le_rfl W (n-start₂) ω p)
        (brownianSequenceFullField R u u s s hR le_rfl hus le_rfl W (n-start₂) ω q) ≤
        L₂ * dist p q ^ ((1 : ℝ)/60) := fun p q => le_of_not_gt (fun h => hh₂ ⟨p,q,h⟩)
    have hmod₁ := brownian_sequence_continuum_modulus R t t u u hR le_rfl htu le_rfl
      W (n-start₁) ω L₁ hL₁ hh₁' (p₁ z hzR) (p₁ (w j) (hw j))
    have hmod₂ := brownian_sequence_continuum_modulus R u u s s hR le_rfl hus le_rfl
      W (n-start₂) ω L₂ hL₂ hh₂' (p₂ z hzR) (p₂ (w j) (hw j))
    -- Identify both rectangle readouts and all vector coordinates at original n.
    have hi₁ : brownianSequenceIndex R t t u u hR le_rfl htu le_rfl (n-start₁) = n := by
      rw [brownianSequenceIndex_eq, Nat.add_sub_of_le hs₁]
    have hi₂ : brownianSequenceIndex R u u s s hR le_rfl hus le_rfl (n-start₂) = n := by
      rw [brownianSequenceIndex_eq, Nat.add_sub_of_le hs₂]
    obtain ⟨_, hvcoords⟩ := hvec
    obtain ⟨_, _, hv0⟩ := hvcoords 0
    obtain ⟨hjl, hjlo, hvl⟩ := hvcoords (Fin.castAdd m j).succ
    obtain ⟨hjr, hjro, hvr⟩ := hvcoords (Fin.natAdd m j).succ
    simp only [q, Fin.cons_zero, Fin.cons_succ,
      Fin.append_left, Fin.append_right] at hv0 hvl hvr hjl hjlo hjr hjro
    have hd₁ := brownian_sequence_child_curve_distance R t t u u hR le_rfl htu le_rfl
      (n-start₁) (p₁ z hzR) (p₁ (w j) (hw j)) (Or.inl ⟨rfl,rfl,rfl⟩)
    have hd₂ := brownian_sequence_child_curve_distance R u u s s hR le_rfl hus le_rfl
      (n-start₂) (p₂ z hzR) (p₂ (w j) (hw j)) (Or.inr ⟨rfl,rfl,rfl⟩)
    simp only [p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true] at hd₁ hd₂
    have hd₂' : dist
        (brownianSequenceInclusion R u u s s hR le_rfl hus le_rfl (n-start₂) (p₂ z hzR))
        (brownianSequenceInclusion R u u s s hR le_rfl hus le_rfl (n-start₂) (p₂ (w j) (hw j)))
          = dist z (w j) := by
      have he : (if z = w j then dist y y else dist z (w j)) = dist z (w j) := by
        split_ifs with h
        · simp only [h, dist_self]
        · rfl
      exact hd₂.trans he
    rw [hd₁] at hmod₁
    rw [hd₂'] at hmod₂
    rw [brownian_sequence_evaluation_at_original_scale R t t u u hR le_rfl htu le_rfl W n hs₁
      (p₁ z hzR) hn htu hrow₁.le hl ω,
      brownian_sequence_evaluation_at_original_scale R t t u u hR le_rfl htu le_rfl W n hs₁
      (p₁ (w j) (hw j)) hn htu hjl hjlo ω, hi₁] at hmod₁
    rw [brownian_sequence_evaluation_at_original_scale R u u s s hR le_rfl hus le_rfl W n hs₂
      (p₂ z hzR) hn hus hrow₂.le hr ω,
      brownian_sequence_evaluation_at_original_scale R u u s s hR le_rfl hus le_rfl W n hs₂
      (p₂ (w j) (hw j)) hn hus hjr hjro ω, hi₂] at hmod₂
    have hp := Real.rpow_le_rpow (dist_nonneg : 0 ≤ dist z (w j)) hdj.le (by norm_num : (0 : ℝ)
      ≤ 1/60)
    refine ⟨j, ?_⟩
    rw [hv0 ω, hvl ω, hvr ω]
    have hlb := (abs_le.mp hmod₁).2
    have hrb := (abs_le.mp hmod₂).2
    dsimp only [p₁, p₂] at hlb hrb
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hlb hrb ⊢
    linarith only [hlb, hrb, heq, herr, hsmall,
      mul_le_mul_of_nonneg_left hp hL₁, mul_le_mul_of_nonneg_left hp hL₂]
  -- Containment gives the completed-measure union bound; E has finite mass.
  have hsub : {ω | ¬ ∃ j : Fin m, brownianFiniteContinuumEvaluation W q n ω 0 ≤
      brownianFiniteContinuumEvaluation W q n ω (Fin.castAdd m j).succ +
      brownianFiniteContinuumEvaluation W q n ω (Fin.natAdd m j).succ + ε} ⊆ (E ∪ H₁) ∪ H₂ := by
    intro ω hω
    by_contra h
    exact hω (hgood ω (fun he => h (Or.inl (Or.inl he)))
      (fun hh => h (Or.inl (Or.inr hh))) (fun hh => h (Or.inr hh)))
  have hEmass : μ.completion E ≤ ENNReal.ofReal η := by
    rw [measureReal_def] at hE
    rw [Measure.completion_apply, ← ENNReal.ofReal_toReal (measure_ne_top μ E)]
    exact ENNReal.ofReal_le_ofReal (hE.trans htail.le)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hEmass (ht₁ (n-start₁))))
      (ht₂ (n-start₂))))

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by change μ Set.univ = 1; exact measure_univ⟩

/-- Closed-set portmanteau transfers `brownian_finite_net_upper_mass` along the
same finite-distribution certificate, as in DOV §11. -/
theorem brownian_limit_finite_net_upper_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (q : Fin m → {p : Fin 4 → ℝ // p 2 < p 3}),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W q (φ n) ω)
        atTop (fun g : C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ) => fun j => g (q j))
        (fun _ => μ.completion) P.toMeasure)
    (x y t u s η : ℝ) (htu : t < u) (hus : u < s) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (w : Fin m → ℝ), (∀ j, w j ∈ Set.Icc (-R) R) ∧
        P.toMeasure {g | ¬ ∃ j : Fin m, g ⟨![x,y,t,s], htu.trans hus⟩ ≤
          g ⟨![x,w j,t,u], htu⟩ + g ⟨![w j,y,u,s], hus⟩ + ε} ≤
            ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
  obtain ⟨R, hR, hmass⟩ := brownian_finite_net_upper_mass μ W hW hind x y t u s η htu hus hη
  refine ⟨R, hR, fun ε hε => ?_⟩
  obtain ⟨m, w, hw, he⟩ := hmass ε hε
  let q : Fin (m+m+1) → {p : Fin 4 → ℝ // p 2 < p 3} :=
    Fin.cons (α := fun _ => {p : Fin 4 → ℝ // p 2 < p 3}) ⟨![x,y,t,s], htu.trans hus⟩
      (Fin.append (fun j : Fin m => ⟨![x,w j,t,u], htu⟩) (fun j => ⟨![w j,y,u,s], hus⟩))
  let D : Set (Fin (m+m+1) → ℝ) := {v | ∃ j : Fin m,
    v 0 ≤ v (Fin.castAdd m j).succ + v (Fin.natAdd m j).succ + ε}
  let B := ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η
  let Q : ℕ → ProbabilityMeasure (Fin (m+m+1) → ℝ) := fun n =>
    ⟨μ.completion.map (fun ω : NullMeasurableSpace Ω μ => brownianFiniteContinuumEvaluation W q (φ
      n) ω), inferInstance⟩
  let V : ProbabilityMeasure (Fin (m+m+1) → ℝ) :=
    ⟨P.toMeasure.map (fun g => fun j => g (q j)), inferInstance⟩
  have hD : IsClosed D := brownian_finite_net_upper_isClosed m ε
  -- The eventual complement bound is a lower bound on the mass of D.
  have hlow : ∀ᶠ n in atTop, 1 - B ≤ (Q n : Measure _) D := by
    filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
    have hm := measurable_brownian_finite_net_upper_event μ W hW m (φ n) q ε
    have hc : μ.completion ((fun ω => brownianFiniteContinuumEvaluation W q (φ n) ω) ⁻¹' D)ᶜ ≤ B
      := hn
    have ht := measure_add_measure_compl (μ := μ.completion) hm
    rw [measure_univ] at ht
    change 1 - B ≤ μ.completion.map (fun ω : NullMeasurableSpace Ω μ
      => brownianFiniteContinuumEvaluation W q (φ n) ω) D
    rw [Measure.map_apply_of_aemeasurable ((hlim _ q).forall_aemeasurable n) hD.measurableSet,
      tsub_le_iff_right]
    exact ht.symm.le.trans (add_le_add le_rfl hc)
  -- The closed-set inequality keeps this lower mass bound at the limit.
  have hv : 1 - B ≤ (V : Measure _) D :=
    (le_limsup_of_frequently_le hlow.frequently).trans
      (V.limsup_measure_closed_le_of_tendsto (hlim _ q).tendsto hD)
  change 1 - B ≤ P.toMeasure.map (fun g => fun j => g (q j)) D at hv
  rw [Measure.map_apply_of_aemeasurable (hlim _ q).aemeasurable_limit hD.measurableSet] at hv
  have hm := (hlim _ q).aemeasurable_limit.nullMeasurableSet_preimage hD.measurableSet
  have hc : P.toMeasure ((fun g => fun j => g (q j)) ⁻¹' D)ᶜ ≤ B := by
    rw [measure_compl₀ hm (measure_ne_top _ _), measure_univ, tsub_le_iff_right]
    simpa only [add_comm] using (tsub_le_iff_right.mp hv)
  refine ⟨m, w, hw, ?_⟩
  change P.toMeasure {g | ¬ ∃ j : Fin m, g (q 0) ≤
    g (q (Fin.castAdd m j).succ) + g (q (Fin.natAdd m j).succ) + ε} ≤ B at hc
  simpa only [q, Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right] using hc

end PathLaws.DL
