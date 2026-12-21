/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridContinuumEvaluation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridTightness
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Brownian temporal grid continuum uniform -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PathLaws.DL

/-- Coordinatewise projection onto four closed intervals, using `Set.projIcc`. -/
noncomputable def fourIntervalProjection (l u : Fin 4 → ℝ) (h : ∀ i, l i ≤ u i)
    (x : Fin 4 → ℝ) :
    ((Set.Icc (l 0) (u 0) × Set.Icc (l 1) (u 1)) × Set.Icc (l 2) (u 2)) ×
      Set.Icc (l 3) (u 3) :=
  (((Set.projIcc _ _ (h 0) (x 0), Set.projIcc _ _ (h 1) (x 1)),
    Set.projIcc _ _ (h 2) (x 2)), Set.projIcc _ _ (h 3) (x 3))

/-- The coordinate projection is 1-Lipschitz, by `LipschitzWith.projIcc`. -/
theorem fourIntervalProjection_lipschitz (l u : Fin 4 → ℝ) (h : ∀ i, l i ≤ u i) :
    LipschitzWith 1 (fourIntervalProjection l u h) := by
  -- Bound each projected coordinate by the ambient sup distance.
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hi (i : Fin 4) : dist (Set.projIcc _ _ (h i) (x i))
      (Set.projIcc _ _ (h i) (y i)) ≤ dist x y := by
    calc
      _ ≤ dist (x i) (y i) := by simpa using (LipschitzWith.projIcc (h i)).dist_le_mul (x i) (y i)
      _ ≤ dist x y := dist_le_pi_dist x y i
  simpa only [fourIntervalProjection, Prod.dist_eq, NNReal.coe_one, one_mul, max_le_iff] using
    ⟨⟨⟨hi 0, hi 1⟩, hi 2⟩, hi 3⟩

/-- Projection fixes all four coordinates already in their intervals, by
`Set.projIcc_of_mem`. -/
theorem fourIntervalProjection_fixes (l u : Fin 4 → ℝ) (h : ∀ i, l i ≤ u i)
    (p : ((Set.Icc (l 0) (u 0) × Set.Icc (l 1) (u 1)) × Set.Icc (l 2) (u 2)) ×
      Set.Icc (l 3) (u 3)) :
    fourIntervalProjection l u h ![(p.1.1.1 : ℝ), (p.1.1.2 : ℝ), (p.1.2 : ℝ), (p.2 : ℝ)] = p := by
  -- Each interval projection fixes its own subtype point.
  simp [fourIntervalProjection, Set.projIcc_of_mem]

/-- A 1-Lipschitz continuous precomposition transfers increment moments,
using `continuousMap_precomp_increment_moment`. -/
theorem lipschitz_precomp_increment_moment {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] (r : C(X, Y)) (hr : LipschitzWith 1 r)
    (μ : Measure C(Y, ℝ)) (A p q : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : ∀ x y : Y, ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ p) ∂μ ≤
      ENNReal.ofReal (A * dist x y ^ q)) (x y : X) :
    ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ p)
      ∂(μ.map (fun f : C(Y, ℝ) => f.comp r)) ≤ ENNReal.ofReal (A * dist x y ^ q) := by
  -- Push the moment integral through continuous precomposition.
  rw [continuousMap_precomp_increment_moment r μ x y p hp]
  -- The retraction cannot increase the distance between the two arguments.
  refine (hm (r x) (r y)).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.rpow_le_rpow dist_nonneg _ hq
  simpa only [NNReal.coe_one, one_mul] using hr.dist_le_mul x y


/-- The fixed four-dimensional box used to extend the interval-product fields. -/
def fourCoordinateBox (M : ℝ) : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (-M) M)

/-- Project the fixed box onto four closed intervals, using
`fourIntervalProjection_lipschitz` for continuity. -/
noncomputable def fourIntervalBoxRetraction (M : ℝ) (l u : Fin 4 → ℝ)
    (h : ∀ i, l i ≤ u i) :
    C(fourCoordinateBox M,
      ((Set.Icc (l 0) (u 0) × Set.Icc (l 1) (u 1)) × Set.Icc (l 2) (u 2)) ×
        Set.Icc (l 3) (u 3)) :=
  ⟨fun x => fourIntervalProjection l u h x.1,
    (fourIntervalProjection_lipschitz l u h).continuous.comp continuous_subtype_val⟩

/-- The fixed-box retraction is 1-Lipschitz, by `fourIntervalProjection_lipschitz`. -/
theorem fourIntervalBoxRetraction_lipschitz (M : ℝ) (l u : Fin 4 → ℝ)
    (h : ∀ i, l i ≤ u i) : LipschitzWith 1 (fourIntervalBoxRetraction M l u h) := by
  -- Restriction of a 1-Lipschitz map to a subtype remains 1-Lipschitz.
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (fourIntervalProjection l u h x.val) (fourIntervalProjection l u h y.val) ≤ (1 : ℝ) *
    dist x y
  have hx := (fourIntervalProjection_lipschitz l u h).dist_le_mul x.val y.val
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using hx

/-- The four coordinates of an interval-product point embed in the fixed box,
when each interval is contained in that box. -/
def fourIntervalBoxInclusion (M : ℝ) (l u : Fin 4 → ℝ)
    (hl : ∀ i, -M ≤ l i) (hu : ∀ i, u i ≤ M)
    (p : ((Set.Icc (l 0) (u 0) × Set.Icc (l 1) (u 1)) × Set.Icc (l 2) (u 2)) ×
      Set.Icc (l 3) (u 3)) : fourCoordinateBox M := by
  -- The endpoints bound each coordinate of the product point.
  refine ⟨![(p.1.1.1 : ℝ), (p.1.1.2 : ℝ), (p.1.2 : ℝ), (p.2 : ℝ)], ?_⟩
  simp only [fourCoordinateBox, Set.mem_pi, Set.mem_univ, true_implies]
  intro i
  fin_cases i
  · exact ⟨(hl _).trans p.1.1.1.property.1, p.1.1.1.property.2.trans (hu _)⟩
  · exact ⟨(hl _).trans p.1.1.2.property.1, p.1.1.2.property.2.trans (hu _)⟩
  · exact ⟨(hl _).trans p.1.2.property.1, p.1.2.property.2.trans (hu _)⟩
  · exact ⟨(hl _).trans p.2.property.1, p.2.property.2.trans (hu _)⟩

/-- Projection after the coordinate inclusion is the identity, by
`fourIntervalProjection_fixes`. -/
theorem fourIntervalBoxRetraction_inclusion (M : ℝ) (l u : Fin 4 → ℝ)
    (h : ∀ i, l i ≤ u i) (hl : ∀ i, -M ≤ l i) (hu : ∀ i, u i ≤ M)
    (p : ((Set.Icc (l 0) (u 0) × Set.Icc (l 1) (u 1)) × Set.Icc (l 2) (u 2)) ×
      Set.Icc (l 3) (u 3)) :
    fourIntervalBoxRetraction M l u h (fourIntervalBoxInclusion M l u hl hu p) = p := by
  -- Projection fixes each of the included coordinates.
  exact fourIntervalProjection_fixes l u h p


/-- Coordinate inclusion is isometric for the fourfold sup metric, by
`dist_pi_le_iff` and the product metric formula. -/
theorem fourIntervalBoxInclusion_isometry (M : ℝ) (l u : Fin 4 → ℝ)
    (hl : ∀ i, -M ≤ l i) (hu : ∀ i, u i ≤ M) :
    Isometry (fourIntervalBoxInclusion M l u hl hu) := by
  -- Compare the product metric with the four coordinate distances.
  apply isometry_iff_dist_eq.mpr
  intro p q
  have h : ∀ i, l i ≤ u i := by
    intro i
    fin_cases i
    · exact p.1.1.1.property.1.trans p.1.1.1.property.2
    · exact p.1.1.2.property.1.trans p.1.1.2.property.2
    · exact p.1.2.property.1.trans p.1.2.property.2
    · exact p.2.property.1.trans p.2.property.2
  apply le_antisymm
  · change dist (![ (p.1.1.1 : ℝ), (p.1.1.2 : ℝ), (p.1.2 : ℝ), (p.2 : ℝ)] : Fin 4 → ℝ)
        ![(q.1.1.1 : ℝ), (q.1.1.2 : ℝ), (q.1.2 : ℝ), (q.2 : ℝ)] ≤ dist p q
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    fin_cases i
    · change dist (p.1.1.1 : ℝ) q.1.1.1 ≤ _
      exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    · change dist (p.1.1.2 : ℝ) q.1.1.2 ≤ _
      exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    · change dist (p.1.2 : ℝ) q.1.2 ≤ _
      exact (le_max_right _ _).trans (le_max_left _ _)
    · change dist (p.2 : ℝ) q.2 ≤ _
      exact le_max_right _ _
  -- The 1-Lipschitz left inverse gives the reverse inequality.
  · have hp := (fourIntervalBoxRetraction_lipschitz M l u h).dist_le_mul
      (fourIntervalBoxInclusion M l u hl hu p) (fourIntervalBoxInclusion M l u hl hu q)
    rw [fourIntervalBoxRetraction_inclusion, fourIntervalBoxRetraction_inclusion] at hp
    simpa only [NNReal.coe_one, one_mul] using hp


/-- The selected mesh endpoints lie in the same radius as every grid vertex,
by `brownianSequence_guards`. -/
theorem brownianSequence_full_mesh_endpoints (R a b c d : ℝ)
    (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (k : ℕ) :
    let B := brownianSequenceRadius R a b c d hR hab hbc hcd
    let n := brownianSequenceIndex R a b c d hR hab hbc hcd k
    let N := brownianSequenceLeftCount R a b c d hR hab hbc hcd k
    let M := brownianSequenceRightCount R a b c d hR hab hbc hcd k
    (-B ≤ (⌊n*a⌋ : ℝ)/n) ∧
    (⌊n*a⌋ : ℝ)/n + (1/n) * ((N : ℝ)+1) ≤ B ∧
    -B ≤ (⌊n*c⌋ : ℝ)/n ∧
    (⌊n*c⌋ : ℝ)/n + (1/n) * ((M : ℝ)+1) ≤ B := by
  -- The first and last mesh vertices are included in the sequence guards.
  dsimp only
  let g := brownianSequence_guards R a b c d hR hab hbc hcd k
  have hleft := g.2.1 ⟨0, by omega⟩
  have hright := g.2.1 ⟨brownianSequenceLeftCount R a b c d hR hab hbc hcd k + 1, by omega⟩
  have hleft' := g.2.2.1 ⟨0, by omega⟩
  have hright' := g.2.2.1 ⟨brownianSequenceRightCount R a b c d hR hab hbc hcd k + 1, by omega⟩
  simp only [Nat.cast_zero, zero_div, add_zero] at hleft hleft'
  refine ⟨hleft.1, ?_, hleft'.1, ?_⟩
  · convert hright.2 using 1; push_cast; ring
  · convert hright'.2 using 1; push_cast; ring


section SequenceBox
variable (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
local notation "B" => brownianSequenceRadius R a b c d hR hab hbc hcd
local notation "n[" k "]" => brownianSequenceIndex R a b c d hR hab hbc hcd k
local notation "N[" k "]" => brownianSequenceLeftCount R a b c d hR hab hbc hcd k
local notation "M[" k "]" => brownianSequenceRightCount R a b c d hR hab hbc hcd k

/-- The four lower endpoints of the selected full mesh, from `brownianSequence_guards`. -/
noncomputable def brownianSequenceBoxLower (k : ℕ) : Fin 4 → ℝ :=
  ![-B, -B, (⌊n[k]*a⌋ : ℝ)/n[k], (⌊n[k]*c⌋ : ℝ)/n[k]]

/-- The four upper endpoints of the selected full mesh, from `brownianSequence_guards`. -/
noncomputable def brownianSequenceBoxUpper (k : ℕ) : Fin 4 → ℝ :=
  ![B, B, (⌊n[k]*a⌋ : ℝ)/n[k] + (1/n[k])*((N[k] : ℝ)+1),
    (⌊n[k]*c⌋ : ℝ)/n[k] + (1/n[k])*((M[k] : ℝ)+1)]

/-- The selected mesh intervals are nonempty and lie in the fixed radius box,
by `brownianSequence_full_mesh_endpoints`. -/
theorem brownianSequence_box_bounds (k : ℕ) :
    (∀ i, brownianSequenceBoxLower R a b c d hR hab hbc hcd k i ≤
      brownianSequenceBoxUpper R a b c d hR hab hbc hcd k i) ∧
    (∀ i, -B ≤ brownianSequenceBoxLower R a b c d hR hab hbc hcd k i) ∧
    (∀ i, brownianSequenceBoxUpper R a b c d hR hab hbc hcd k i ≤ B) := by
  -- Positivity of the mesh and the radius orders the four intervals.
  have hn := (brownianSequence_guards R a b c d hR hab hbc hcd k).1
  have hb := (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1
  have he := brownianSequence_full_mesh_endpoints R a b c d hR hab hbc hcd k
  dsimp only at he
  simp only [one_div] at he
  constructor
  · intro i
    fin_cases i
    · change -B ≤ B
      linarith
    · change -B ≤ B
      linarith
    · change _ ≤ _ + (1 / n[k]) * ((N[k] : ℝ) + 1)
      exact le_add_of_nonneg_right (by positivity)
    · change _ ≤ _ + (1 / n[k]) * ((M[k] : ℝ) + 1)
      exact le_add_of_nonneg_right (by positivity)
  constructor
  · intro i
    fin_cases i <;> simp [brownianSequenceBoxLower] <;> linarith [he.1, he.2.2.1]
  · intro i
    fin_cases i <;> simp [brownianSequenceBoxUpper] <;> linarith [he.2.1, he.2.2.2]


/-- Retraction from the fixed radius box to the full selected mesh, using
`fourIntervalBoxRetraction` and `brownianSequence_box_bounds`. -/
noncomputable def brownianSequenceFullRetraction (k : ℕ) :
    C(fourCoordinateBox B,
      (BrownianGridBox B × TemporalGridPhysicalInterval N[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) (1/n[k])) ×
        TemporalGridPhysicalInterval M[k] ((⌊n[k]*c⌋ : ℝ)/n[k]) (1/n[k])) := by
  -- The interval endpoints are exactly those of the physical field domain.
  exact fourIntervalBoxRetraction B (brownianSequenceBoxLower R a b c d hR hab hbc hcd k)
    (brownianSequenceBoxUpper R a b c d hR hab hbc hcd k)
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).1

/-- The full-mesh retraction is 1-Lipschitz, by `fourIntervalBoxRetraction_lipschitz`. -/
theorem brownianSequenceFullRetraction_lipschitz (k : ℕ) :
    LipschitzWith 1 (brownianSequenceFullRetraction R a b c d hR hab hbc hcd k) := by
  -- The coordinatewise projection has the same product metric as the field.
  exact fourIntervalBoxRetraction_lipschitz B (brownianSequenceBoxLower R a b c d hR hab hbc hcd k)
    (brownianSequenceBoxUpper R a b c d hR hab hbc hcd k)
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).1


/-- The actual full interpolating field on the selected mesh, using
`brownianTemporalGridContinuousMap` and `brownianSequence_guards`. -/
noncomputable def brownianSequenceFullField {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ) (ω : Ω) :
    C((BrownianGridBox B × TemporalGridPhysicalInterval N[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) (1/n[k])) ×
      TemporalGridPhysicalInterval M[k] ((⌊n[k]*c⌋ : ℝ)/n[k]) (1/n[k]), ℝ) := by
  let g := brownianSequence_guards R a b c d hR hab hbc hcd k
  have hn : 0 < n[k] := by linarith [g.1]
  exact brownianTemporalGridContinuousMap W B n[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) ((⌊n[k]*c⌋ : ℝ)/n[k])
    (-⌊n[k]*a⌋) (-⌊n[k]*c⌋) N[k] M[k]
    (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 g.1 g.2.2.2.2
    (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2)
    (brownian_floor_interval_mesh a b n[k] hab hn).2.2
    (brownian_floor_interval_mesh c d n[k] hcd hn).2.2 ω

/-- The full selected field extended to the common box via
`brownianSequenceFullRetraction`. -/
noncomputable def brownianSequenceBoxField {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ) (ω : Ω) : C(fourCoordinateBox B, ℝ) :=
  (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω).comp
    (brownianSequenceFullRetraction R a b c d hR hab hbc hcd k)

/-- The fixed box is compact by `isCompact_univ_pi`. -/
theorem isCompact_fourCoordinateBox (M : ℝ) : IsCompact (fourCoordinateBox M) := by
  -- It is a finite product of compact closed intervals.
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

/-- The selected full-field laws have a common thirtieth moment bound after
extension, by `brownian_temporal_grid_field_law_mixed_moment` and
`lipschitz_precomp_increment_moment`. -/
theorem brownianSequence_box_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (x y : fourCoordinateBox B),
      ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (30 : ℝ)) ∂
        ((μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
          brownianSequenceFullField R a b c d hR hab hbc hcd W k ω)).map
            (fun f => f.comp (brownianSequenceFullRetraction R a b c d hR hab hbc hcd k))) ≤
        ENNReal.ofReal (A * dist x y ^ (5 : ℝ)) := by
  let : CompactSpace (fourCoordinateBox B) := isCompact_iff_compactSpace.mp
    (isCompact_fourCoordinateBox B)
  -- Choose the mixed-moment constant before the mesh index.
  obtain ⟨A, hA, hm⟩ := brownian_temporal_grid_field_law_mixed_moment B
    (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 30 (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro k x y
  let g := brownianSequence_guards R a b c d hR hab hbc hcd k
  have hn : 0 < n[k] := by linarith [g.1]
  -- The selected mesh satisfies each guard of the full-field moment theorem.
  have hm' := hm n[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) ((⌊n[k]*c⌋ : ℝ)/n[k])
    (-⌊n[k]*a⌋) (-⌊n[k]*c⌋) N[k] M[k] g.1 g.2.2.2.2
    (fun i => abs_le.mpr (g.2.1 i)) (fun j => abs_le.mpr (g.2.2.1 j))
    (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2)
    (brownian_floor_interval_mesh a b n[k] hab hn).2.2
    (brownian_floor_interval_mesh c d n[k] hcd hn).2.2 μ W hW hind
  apply lipschitz_precomp_increment_moment _ (brownianSequenceFullRetraction_lipschitz R a b c d hR
    hab hbc hcd k)
    _ A 30 5 hA.le (by norm_num) (by norm_num) _ x y
  intro p q
  simpa only [brownianSequenceFullField, show (30 : ℝ)/6 = 5 by norm_num] using hm' p q


/-- The extended selected full fields have a common Hölder tail on the fixed
box, by `brownianSequence_box_moment` and
`uniform_holder_tails_of_increment_moments` (DOV §11). -/
theorem brownianSequence_box_holder_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ,
      ((μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
          brownianSequenceFullField R a b c d hR hab hbc hcd W k ω)).map
            (fun f => f.comp (brownianSequenceFullRetraction R a b c d hR hab hbc hcd k)))
      {f | ∃ x y, L * dist x y ^ ((1 : ℝ)/60) < dist (f x) (f y)} ≤ ENNReal.ofReal ε := by
  let : CompactSpace (fourCoordinateBox B) := isCompact_iff_compactSpace.mp
    (isCompact_fourCoordinateBox B)
  have hb := (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1
  -- The common box supplies the covering bound with exponent four.
  have hbox : ∀ x ∈ fourCoordinateBox B, ∀ i, |x i| ≤ B := by
    intro x hx i
    exact abs_le.mpr (hx i (Set.mem_univ i))
  obtain ⟨_, hcover⟩ := four_dimensional_box_coveringNumber_le (fourCoordinateBox B) B hb hbox
  obtain ⟨A, hA, hm⟩ := brownianSequence_box_moment R a b c d hR hab hbc hcd μ W hW hind
  -- Apply Kolmogorov–Chentsov once to the family of extended laws.
  exact uniform_holder_tails_of_increment_moments ((4*B)^4) 4 30 5 A (by positivity)
    (by norm_num) (by norm_num) (by norm_num) hA hcover
    (fun k : ℕ => (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      brownianSequenceFullField R a b c d hR hab hbc hcd W k ω)).map
        (fun f => f.comp (brownianSequenceFullRetraction R a b c d hR hab hbc hcd k)))
    hm (1/60) (by norm_num) ε hε


/-- The full selected mesh embeds in the fixed box, by `brownianSequence_box_bounds`. -/
noncomputable def brownianSequenceFullInclusion (k : ℕ)
    (p : (BrownianGridBox B ×
        TemporalGridPhysicalInterval N[k] ((⌊n[k] * a⌋ : ℝ) / n[k]) (1 / n[k])) ×
      TemporalGridPhysicalInterval M[k] ((⌊n[k] * c⌋ : ℝ) / n[k]) (1 / n[k])) :
    fourCoordinateBox B :=
  fourIntervalBoxInclusion B (brownianSequenceBoxLower R a b c d hR hab hbc hcd k)
    (brownianSequenceBoxUpper R a b c d hR hab hbc hcd k)
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).2.1
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).2.2 p

/-- The selected full mesh embeds isometrically, by `fourIntervalBoxInclusion_isometry`. -/
theorem brownianSequenceFullInclusion_isometry (k : ℕ) :
    Isometry (brownianSequenceFullInclusion R a b c d hR hab hbc hcd k) := by
  -- The inclusion preserves the maximum of the four coordinate distances.
  exact fourIntervalBoxInclusion_isometry B (brownianSequenceBoxLower R a b c d hR hab hbc hcd k)
    (brownianSequenceBoxUpper R a b c d hR hab hbc hcd k)
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).2.1
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).2.2

/-- Retraction fixes the included full mesh, by `fourIntervalBoxRetraction_inclusion`. -/
theorem brownianSequenceFullRetraction_inclusion (k : ℕ)
    (p : (BrownianGridBox B ×
        TemporalGridPhysicalInterval N[k] ((⌊n[k] * a⌋ : ℝ) / n[k]) (1 / n[k])) ×
      TemporalGridPhysicalInterval M[k] ((⌊n[k] * c⌋ : ℝ) / n[k]) (1 / n[k])) :
    brownianSequenceFullRetraction R a b c d hR hab hbc hcd k
      (brownianSequenceFullInclusion R a b c d hR hab hbc hcd k p) = p := by
  -- Each coordinate belongs to its corresponding interval.
  exact fourIntervalBoxRetraction_inclusion B (brownianSequenceBoxLower R a b c d hR hab hbc hcd k)
    (brownianSequenceBoxUpper R a b c d hR hab hbc hcd k)
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).1
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).2.1
    (brownianSequence_box_bounds R a b c d hR hab hbc hcd k).2.2 p

/-- The full selected field is measurable on the completed sample, by
`measurable_brownianTemporalGridContinuousMap`. -/
theorem measurable_brownianSequenceFullField {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (k : ℕ) :
    Measurable (fun ω : NullMeasurableSpace Ω μ => brownianSequenceFullField R a b c d hR hab hbc
      hcd W k ω) := by
  -- The chosen guards are those of the accepted full-field map.
  exact measurable_brownianTemporalGridContinuousMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ hW

/-- The bad Hölder event is open: `continuous_eval_const` makes evaluations
continuous, `isOpen_lt` makes each strict-increment event open, and
`isOpen_iUnion` combines these events over both evaluation points. -/
theorem isOpen_badHolder {X : Type*} [MetricSpace X] (L α : ℝ) :
    IsOpen {f : C(X, ℝ) | ∃ x y, L * dist x y ^ α < dist (f x) (f y)} := by
  -- It is the union of the open strict-increment events over all pairs.
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun x => isOpen_iUnion fun y =>
    isOpen_lt continuous_const ((continuous_eval_const x).dist (continuous_eval_const y))


/-- The full selected fields have a common completed-sample Hölder tail, by
`brownianSequence_box_holder_tail` and the isometric mesh inclusion (DOV §11). -/
theorem brownianSequence_full_holder_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ,
      μ.completion {ω | ∃ p q,
        L * dist p q ^ ((1 : ℝ)/60) <
          dist (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω p)
            (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω q)} ≤ ENNReal.ofReal ε := by
  let : CompactSpace (fourCoordinateBox B) := isCompact_iff_compactSpace.mp
    (isCompact_fourCoordinateBox B)
  obtain ⟨L, hL, ht⟩ := brownianSequence_box_holder_tail R a b c d hR hab hbc hcd μ W hW hind ε hε
  refine ⟨L, hL, fun k => ?_⟩
  let r := brownianSequenceFullRetraction R a b c d hR hab hbc hcd k
  let F := fun ω : NullMeasurableSpace Ω μ => brownianSequenceFullField R a b c d hR hab hbc hcd W k
    ω
  let S : Set C(fourCoordinateBox B, ℝ) := {f | ∃ x y, L * dist x y ^ ((1 : ℝ)/60) < dist (f x) (f
    y)}
  have hS : MeasurableSet S := (isOpen_badHolder L (1/60)).measurableSet
  have hpre : Measurable (fun (f : C(_, ℝ)) => f.comp r) := (ContinuousMap.continuous_precomp
    r).measurable
  have hF : Measurable F := measurable_brownianSequenceFullField R a b c d hR hab hbc hcd μ W hW k
  -- Pull back the open bad Hölder set through both measurable maps.
  have htail := ht k
  change ((μ.completion.map F).map (fun f => f.comp r)) S ≤ _ at htail
  rw [Measure.map_apply hpre hS, Measure.map_apply hF (hpre hS)] at htail
  apply (measure_mono ?_).trans htail
  intro ω hω
  obtain ⟨p, q, hpq⟩ := hω
  -- The inclusion is an isometry and the retraction fixes both endpoints.
  refine ⟨brownianSequenceFullInclusion R a b c d hR hab hbc hcd k p,
    brownianSequenceFullInclusion R a b c d hR hab hbc hcd k q, ?_⟩
  change L * dist (brownianSequenceFullInclusion R a b c d hR hab hbc hcd k p)
    (brownianSequenceFullInclusion R a b c d hR hab hbc hcd k q) ^ ((1 : ℝ)/60) <
    dist (F ω (r (brownianSequenceFullInclusion R a b c d hR hab hbc hcd k p)))
      (F ω (r (brownianSequenceFullInclusion R a b c d hR hab hbc hcd k q)))
  rw [(brownianSequenceFullInclusion_isometry R a b c d hR hab hbc hcd k).dist_eq,
    brownianSequenceFullRetraction_inclusion, brownianSequenceFullRetraction_inclusion]
  exact hpq


/-- A full-field Hölder bound controls the literal continuum discrepancy
uniformly, by `brownian_continuum_interpolant_error` (DOV §11). -/
theorem brownianSequence_uniform_error {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ) (ω : Ω) (L : ℝ) (hL : 0 ≤ L)
    (hhold : ∀ p q, dist (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω p)
      (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω q) ≤
        L * dist p q ^ ((1 : ℝ) / 60))
    (z : brownianPhysicalRectangle R a b c d) :
    |brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω -
      brownianSequenceField R a b c d hR hab hbc hcd W k ω z| ≤
      n[k] ^ (-(1 : ℝ)/3) + L * (max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2)) ^ ((1 : ℝ)/60) := by
  let g := brownianSequence_guards R a b c d hR hab hbc hcd k
  have hz := rectangle_coordinates R a b c d z
  -- Instantiate the pathwise bound on the selected guarded floor mesh.
  have h := brownian_continuum_interpolant_error W a b c d R B n[k] L (1/60) hab hcd hR
    (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).2 g.1 hL (by norm_num) g.2.2.2.2
    (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2) ω
  have hh : ∀ p q, |brownianSequenceFullField R a b c d hR hab hbc hcd W k ω p -
      brownianSequenceFullField R a b c d hR hab hbc hcd W k ω q| ≤ L * dist p q ^ ((1 : ℝ)/60)
        := by
    intro p q
    simpa only [Real.dist_eq] using hhold p q
  obtain ⟨hts, hrows, horder, herr⟩ := h hh (z.val 0) (z.val 1) (z.val 2) (z.val 3)
    hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  -- The selected readout and inclusion are the same guarded expressions.
  exact herr


/-- The literal continuum readout converges uniformly in outer probability to
the selected interpolant on the physical rectangle, by
`brownianSequence_full_holder_tail` and `brownianSequence_uniform_error` (DOV §11). -/
theorem brownianSequence_continuum_uniform_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun k : ℕ => μ.completion {ω | ∃ z : brownianPhysicalRectangle R a b c d,
      ε < |brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω -
        brownianSequenceField R a b c d hR hab hbc hcd W k ω z|}) Filter.atTop (nhds 0) := by
  -- The selected indices diverge, so both spatial and temporal mesh sizes vanish.
  have hindex : Filter.Tendsto (fun k : ℕ => n[k]) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    rw [brownianSequenceIndex_eq]
    exact_mod_cast Nat.le_add_left k _
  have hinv : Filter.Tendsto (fun k : ℕ => 1/n[k]) Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hindex
  have hpow1 : Filter.Tendsto (fun k : ℕ => n[k] ^ (-(1 : ℝ)/3)) Filter.atTop (nhds 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp hindex
  have hpow2 : Filter.Tendsto (fun k : ℕ => n[k] ^ (-(2 : ℝ)/3)) Filter.atTop (nhds 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp hindex
  have hmesh : Filter.Tendsto (fun k : ℕ => max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2))
      Filter.atTop (nhds 0) := by
    simpa only [zero_div, max_self] using hinv.max (hpow2.div_const 2)
  have hmeshpow : Filter.Tendsto
      (fun k : ℕ => (max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2)) ^ ((1 : ℝ)/60))
      Filter.atTop (nhds 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 : ℝ)/60 ≠ 0), Function.comp_def] using
      (Real.continuous_rpow_const (show (0 : ℝ) ≤ 1/60 by norm_num)).continuousAt.tendsto.comp hmesh
  -- Choose the Hölder cutoff for an arbitrary positive exceptional mass.
  apply tendsto_order.2
  constructor
  · intro ρ hρ
    exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ ρ) hρ).elim
  · intro ρ hρ
    obtain ⟨δ, hδ, hδρ⟩ := exists_pos_real_ofReal_le ρ hρ
    obtain ⟨L, hL, htail⟩ := brownianSequence_full_holder_tail R a b c d hR hab hbc hcd μ W hW hind
      (δ/2) (by linarith)
    have hbound : Filter.Tendsto (fun k : ℕ => n[k] ^ (-(1 : ℝ)/3) +
        L * (max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2)) ^ ((1 : ℝ)/60)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using hpow1.add (hmeshpow.const_mul L)
    have hsmall := hbound.eventually (eventually_lt_nhds hε)
    filter_upwards [hsmall] with k hk
    -- A bad discrepancy forces the completed-sample bad Hölder event.
    have hsub : {ω | ∃ z : brownianPhysicalRectangle R a b c d,
        ε < |brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω -
          brownianSequenceField R a b c d hR hab hbc hcd W k ω z|} ⊆
        {ω | ∃ p q, L * dist p q ^ ((1 : ℝ)/60) <
          dist (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω p)
            (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω q)} := by
      intro ω hω
      by_contra hn
      have hh : ∀ p q, dist (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω p)
          (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω q) ≤ L * dist p q ^ ((1 : ℝ)/60)
            := by
        intro p q
        exact le_of_not_gt (fun h => hn ⟨p, q, h⟩)
      obtain ⟨z, hz⟩ := hω
      have he := brownianSequence_uniform_error R a b c d hR hab hbc hcd W k ω L hL hh z
      linarith
    calc
      _ ≤ μ.completion {ω | ∃ p q, L * dist p q ^ ((1 : ℝ)/60) <
        dist (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω p)
          (brownianSequenceFullField R a b c d hR hab hbc hcd W k ω q)} := measure_mono hsub
      _ ≤ ENNReal.ofReal (δ/2) := htail k
      _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith)
      _ ≤ ρ := hδρ

end SequenceBox
end PathLaws.DL
