/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridInterpolation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Brownian temporal grid continuous -/

@[expose] public section

namespace PathLaws.DL

/-- The normalized mesh cells cover the closed interval, including its last vertex;
this is the finite-cell domain used by `temporalGridAffine` (DOV §11). -/
theorem temporalGrid_cell_cover (N : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (htN : t ≤ (N : ℝ) + 1) :
    ∃ i : Fin (N + 1), (i.val : ℝ) ≤ t ∧ t ≤ (i.val : ℝ) + 1 := by
  -- Clamp the floor at the final cell, so the last vertex is included.
  let i := min ⌊t⌋₊ N
  have hi : i ≤ N := min_le_right _ _
  refine ⟨⟨i, by omega⟩, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast min_le_left ⌊t⌋₊ N) (Nat.floor_le ht0)
  · by_cases h : ⌊t⌋₊ ≤ N
    · have hf := (Nat.lt_floor_add_one t).le
      simpa [i, min_eq_left h] using hf
    · have hf : N ≤ ⌊t⌋₊ := by omega
      simpa [i, min_eq_right hf] using htN

end PathLaws.DL

namespace PathLaws.DL

/-- Two normalized mesh cells can overlap only at a common endpoint, and
`temporalGridAffine` gives the same value from either cell (DOV §11). -/
theorem temporalGridAffine_agree_on_cells (f : ℕ → ℝ) (i j : ℕ) (t : ℝ)
    (hi0 : (i : ℝ) ≤ t) (hi1 : t ≤ (i : ℝ) + 1)
    (hj0 : (j : ℝ) ≤ t) (hj1 : t ≤ (j : ℝ) + 1) :
    temporalGridAffine (f i) (f (i + 1)) (t - i) =
      temporalGridAffine (f j) (f (j + 1)) (t - j) := by
  -- Equal cells are immediate; distinct overlapping cells are adjacent.
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hjle : j ≤ i + 1 := by
      have h : (j : ℝ) ≤ (i + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast h
    have hj : j = i + 1 := by omega
    subst j
    have ht : t = (i : ℝ) + 1 := by push_cast at hj0; linarith
    rw [ht]
    simp [temporalGridAffine]
  · rfl
  · have hile : i ≤ j + 1 := by
      have h : (i : ℝ) ≤ (j + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast h
    have hi : i = j + 1 := by omega
    subst i
    have ht : t = (j : ℝ) + 1 := by push_cast at hi0; linarith
    rw [ht]
    simp [temporalGridAffine]

end PathLaws.DL

namespace PathLaws.DL

/-- The normalized closed time interval for a mesh with `N + 1` cells. -/
abbrev TemporalGridInterval (N : ℕ) := Set.Icc (0 : ℝ) ((N : ℝ) + 1)

/-- A cell containing a normalized time, chosen using `temporalGrid_cell_cover`. -/
noncomputable def temporalGridCell (N : ℕ) (t : TemporalGridInterval N) : Fin (N + 1) :=
  Classical.choose (temporalGrid_cell_cover N t t.property.1 t.property.2)

/-- Interpolation on a normalized mesh using the values at its vertices. -/
noncomputable def temporalGridLinear {Z : Type*} (N : ℕ) (f : ℕ → Z → ℝ)
    (p : Z × TemporalGridInterval N) : ℝ :=
  let i := (temporalGridCell N p.2).val
  temporalGridAffine (f i p.1) (f (i + 1) p.1) ((p.2 : ℝ) - i)

/-- The interpolation `temporalGridLinear` agrees with every cell containing
its argument, including shared endpoints (DOV §11). -/
theorem temporalGridLinear_eq_cell {Z : Type*} (N : ℕ) (f : ℕ → Z → ℝ)
    (z : Z) (t : TemporalGridInterval N) (i : ℕ) (hi0 : (i : ℝ) ≤ t)
    (hi1 : (t : ℝ) ≤ (i : ℝ) + 1) :
    temporalGridLinear N f (z, t) =
      temporalGridAffine (f i z) (f (i + 1) z) ((t : ℝ) - i) := by
  -- The selected cell contains the time, and neighboring formulas agree.
  have h := Classical.choose_spec (temporalGrid_cell_cover N t t.property.1 t.property.2)
  exact temporalGridAffine_agree_on_cells (fun j => f j z) _ i t h.1 h.2 hi0 hi1

/-- Continuous vertex profiles glue to a jointly continuous normalized mesh
interpolation, using `temporalGridAffine_agree_on_cells` (DOV §11). -/
theorem continuous_temporalGridLinear {Z : Type*} [TopologicalSpace Z]
    (N : ℕ) (f : ℕ → Z → ℝ) (hf : ∀ i, i ≤ N + 1 → Continuous (f i)) :
    Continuous (temporalGridLinear N f) := by
  -- Cover the product by finitely many closed mesh cells.
  let cell : Fin (N + 1) → Set (Z × TemporalGridInterval N) :=
    fun i => {p | (i.val : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ (i.val : ℝ) + 1}
  apply (locallyFinite_of_finite cell).continuous
  · apply Set.eq_univ_of_forall
    intro p
    obtain ⟨i, hi⟩ := temporalGrid_cell_cover N p.2 p.2.property.1 p.2.property.2
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro i
    exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  · intro i
    -- On each cell the global function equals its explicit continuous formula.
    have hc : Continuous (fun p : Z × TemporalGridInterval N =>
        temporalGridAffine (f i.val p.1) (f (i.val + 1) p.1) ((p.2 : ℝ) - i.val)) := by
      have h0 : Continuous (f i.val) := hf i.val (by omega)
      have h1 : Continuous (f (i.val + 1)) := hf (i.val + 1) (by omega)
      simp only [temporalGridAffine, smul_eq_mul]
      fun_prop
    apply hc.continuousOn.congr
    intro p hp
    exact temporalGridLinear_eq_cell N f p.1 p.2 i.val hp.1 hp.2

end PathLaws.DL

namespace PathLaws.DL

/-- Bilinear interpolation on the product of two normalized closed meshes. -/
noncomputable def temporalGridField {Z : Type*} (N M : ℕ) (f : ℕ → ℕ → Z → ℝ)
    (p : (Z × TemporalGridInterval N) × TemporalGridInterval M) : ℝ :=
  temporalGridLinear M (fun j q => temporalGridLinear N (fun i => f i j) q) p

/-- The two applications of `continuous_temporalGridLinear` make the field
jointly continuous in its parameter and both times (DOV §11). -/
theorem continuous_temporalGridField {Z : Type*} [TopologicalSpace Z]
    (N M : ℕ) (f : ℕ → ℕ → Z → ℝ) (hf : ∀ i j, i ≤ N + 1 → j ≤ M + 1 → Continuous (f i j)) :
    Continuous (temporalGridField N M f) := by
  -- First glue in the first time coordinate, then in the second.
  unfold temporalGridField
  apply continuous_temporalGridLinear
  intro j hj
  exact continuous_temporalGridLinear N (fun i => f i j) (fun i hi => hf i j hi hj)

/-- On every pair of closed cells, `temporalGridField` is exactly the accepted
`temporalGridBilinear` formula, including shared edges (DOV §11). -/
theorem temporalGridField_eq_cell {Z : Type*} (N M : ℕ) (f : ℕ → ℕ → Z → ℝ)
    (z : Z) (s : TemporalGridInterval N) (t : TemporalGridInterval M) (i j : ℕ)
    (hi0 : (i : ℝ) ≤ s) (hi1 : (s : ℝ) ≤ (i : ℝ) + 1)
    (hj0 : (j : ℝ) ≤ t) (hj1 : (t : ℝ) ≤ (j : ℝ) + 1) :
    temporalGridField N M f ((z, s), t) =
      temporalGridBilinear (f i j z) (f (i + 1) j z)
        (f i (j + 1) z) (f (i + 1) (j + 1) z) ((s : ℝ) - i) ((t : ℝ) - j) := by
  -- Evaluate each one-dimensional interpolant on the requested cell.
  rw [temporalGridField, temporalGridLinear_eq_cell M _ (z, s) t j hj0 hj1,
    temporalGridLinear_eq_cell N _ z s i hi0 hi1,
    temporalGridLinear_eq_cell N _ z s i hi0 hi1]
  simp only [temporalGridAffine, temporalGridBilinear, smul_eq_mul]
  ring

end PathLaws.DL

namespace PathLaws.DL

/-- For fixed space and time coordinates, measurable vertex values give a
measurable field evaluation via `temporalGridField_eq_cell` (DOV §11). -/
theorem measurable_temporalGridField_eval {Ω Z : Type*} [MeasurableSpace Ω]
    (N M : ℕ) (f : Ω → ℕ → ℕ → Z → ℝ) (z : Z)
    (s : TemporalGridInterval N) (t : TemporalGridInterval M)
    (hf : ∀ i j, i ≤ N + 1 → j ≤ M + 1 → Measurable (fun ω => f ω i j z)) :
    Measurable (fun ω => temporalGridField N M (f ω) ((z, s), t)) := by
  -- Choose cells once, independently of the random sample.
  obtain ⟨i, hi0, hi1⟩ := temporalGrid_cell_cover N s s.property.1 s.property.2
  obtain ⟨j, hj0, hj1⟩ := temporalGrid_cell_cover M t t.property.1 t.property.2
  have heq : (fun ω => temporalGridField N M (f ω) ((z, s), t)) =
      (fun ω => temporalGridBilinear (f ω i j z) (f ω (i.val + 1) j z)
        (f ω i (j.val + 1) z) (f ω (i.val + 1) (j.val + 1) z)
        ((s : ℝ) - i.val) ((t : ℝ) - j.val)) := by
    funext ω
    exact temporalGridField_eq_cell N M (f ω) z s t i j hi0 hi1 hj0 hj1
  rw [heq]
  exact measurable_temporalGridBilinear _ _ _ _ _ _ (hf _ _ (by omega) (by omega)) (hf _ _ (by
    omega) (by omega))
    (hf _ _ (by omega) (by omega)) (hf _ _ (by omega) (by omega))

end PathLaws.DL

namespace PathLaws.DL

/-- The jointly continuous field `temporalGridField` as a continuous map. -/
noncomputable def temporalGridContinuousMap {Z : Type*} [TopologicalSpace Z]
    (N M : ℕ) (f : ℕ → ℕ → Z → ℝ) (hf : ∀ i j, i ≤ N + 1 → j ≤ M + 1 → Continuous (f i j)) :
    C((Z × TemporalGridInterval N) × TemporalGridInterval M, ℝ) :=
  ⟨temporalGridField N M f, continuous_temporalGridField N M f hf⟩

/-- Measurable vertex evaluations induce a measurable random continuous map,
by `measurable_temporalGridField_eval` and `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_temporalGridContinuousMap {Ω Z : Type*} [MeasurableSpace Ω]
    [MetricSpace Z] [CompactSpace Z] (N M : ℕ) (f : Ω → ℕ → ℕ → Z → ℝ)
    (hc : ∀ ω i j, i ≤ N + 1 → j ≤ M + 1 → Continuous (f ω i j))
    (hm : ∀ z i j, i ≤ N + 1 → j ≤ M + 1 → Measurable (fun ω => f ω i j z)) :
    Measurable (fun ω => temporalGridContinuousMap N M (f ω) (hc ω)) := by
  -- The Borel structure on continuous maps is generated by evaluations.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact measurable_temporalGridField_eval N M f p.1.1 p.1.2 p.2 (hm p.1.1)

end PathLaws.DL

namespace PathLaws.DL

/-- The closed physical interval of a positive temporal mesh. -/
abbrev TemporalGridPhysicalInterval (N : ℕ) (base δ : ℝ) :=
  Set.Icc base (base + δ * ((N : ℝ) + 1))

/-- Affine normalization sends the physical interval into the normalized
interval used by `temporalGridField`. -/
noncomputable def temporalGridNormalize (N : ℕ) (base δ : ℝ) (hδ : 0 < δ)
    (t : TemporalGridPhysicalInterval N base δ) : TemporalGridInterval N :=
  ⟨((t : ℝ) - base) / δ, by
    -- Positive scaling preserves both endpoint inequalities.
    constructor
    · exact div_nonneg (sub_nonneg.mpr t.property.1) (le_of_lt hδ)
    · apply (div_le_iff₀ hδ).2
      linarith [t.property.2]⟩

/-- Normalization is continuous on the closed physical interval, as needed
for transport of `continuous_temporalGridField`. -/
theorem continuous_temporalGridNormalize (N : ℕ) (base δ : ℝ) (hδ : 0 < δ) :
    Continuous (temporalGridNormalize N base δ hδ) := by
  -- The underlying real map is an affine function with constant denominator.
  apply Continuous.subtype_mk
  fun_prop

/-- The field `temporalGridField` transported to a physical mesh of size δ. -/
noncomputable def temporalGridPhysicalField {Z : Type*} (N M : ℕ)
    (t₀ s₀ δ : ℝ) (hδ : 0 < δ) (f : ℕ → ℕ → Z → ℝ)
    (p : (Z × TemporalGridPhysicalInterval N t₀ δ) ×
      TemporalGridPhysicalInterval M s₀ δ) : ℝ :=
  temporalGridField N M f ((p.1.1, temporalGridNormalize N t₀ δ hδ p.1.2),
    temporalGridNormalize M s₀ δ hδ p.2)

/-- The physical-time field is jointly continuous by affine normalization and
`continuous_temporalGridField` (DOV §11). -/
theorem continuous_temporalGridPhysicalField {Z : Type*} [TopologicalSpace Z]
    (N M : ℕ) (t₀ s₀ δ : ℝ) (hδ : 0 < δ) (f : ℕ → ℕ → Z → ℝ)
    (hf : ∀ i j, i ≤ N + 1 → j ≤ M + 1 → Continuous (f i j)) :
    Continuous (temporalGridPhysicalField N M t₀ s₀ δ hδ f) := by
  -- Compose the normalized field with the two continuous time changes.
  apply (continuous_temporalGridField N M f hf).comp
  exact ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_temporalGridNormalize N t₀ δ hδ).comp
      (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_temporalGridNormalize M s₀ δ hδ).comp continuous_snd)

/-- Every physical cell has the same bilinear weights as its normalized image,
by `temporalGridField_eq_cell` (DOV §11). -/
theorem temporalGridPhysicalField_eq_cell {Z : Type*} (N M : ℕ)
    (t₀ s₀ δ : ℝ) (hδ : 0 < δ) (f : ℕ → ℕ → Z → ℝ) (z : Z)
    (t : TemporalGridPhysicalInterval N t₀ δ) (s : TemporalGridPhysicalInterval M s₀ δ)
    (i j : ℕ) (hi0 : t₀ + δ * i ≤ t) (hi1 : (t : ℝ) ≤ t₀ + δ * (i + 1))
    (hj0 : s₀ + δ * j ≤ s) (hj1 : (s : ℝ) ≤ s₀ + δ * (j + 1)) :
    temporalGridPhysicalField N M t₀ s₀ δ hδ f ((z, t), s) =
      temporalGridBilinear (f i j z) (f (i + 1) j z) (f i (j + 1) z)
        (f (i + 1) (j + 1) z) (((t : ℝ) - (t₀ + δ * i)) / δ)
          (((s : ℝ) - (s₀ + δ * j)) / δ) := by
  -- The physical cell inequalities are the normalized cell inequalities.
  have hi0' : (i : ℝ) ≤ (temporalGridNormalize N t₀ δ hδ t : ℝ) := by
    change (i : ℝ) ≤ ((t : ℝ) - t₀) / δ
    rw [le_div_iff₀ hδ]
    nlinarith only [hi0]
  have hi1' : (temporalGridNormalize N t₀ δ hδ t : ℝ) ≤ (i : ℝ) + 1 := by
    change ((t : ℝ) - t₀) / δ ≤ (i : ℝ) + 1
    rw [div_le_iff₀ hδ]
    nlinarith only [hi1]
  have hj0' : (j : ℝ) ≤ (temporalGridNormalize M s₀ δ hδ s : ℝ) := by
    change (j : ℝ) ≤ ((s : ℝ) - s₀) / δ
    rw [le_div_iff₀ hδ]
    nlinarith only [hj0]
  have hj1' : (temporalGridNormalize M s₀ δ hδ s : ℝ) ≤ (j : ℝ) + 1 := by
    change ((s : ℝ) - s₀) / δ ≤ (j : ℝ) + 1
    rw [div_le_iff₀ hδ]
    nlinarith only [hj1]
  -- Rewrite the normalized offsets as the physical cell fractions.
  rw [temporalGridPhysicalField, temporalGridField_eq_cell N M f z
    (temporalGridNormalize N t₀ δ hδ t) (temporalGridNormalize M s₀ δ hδ s)
    i j hi0' hi1' hj0' hj1']
  congr 1 <;> dsimp [temporalGridNormalize] <;> field_simp <;> ring

/-- The physical-time field as a continuous map, obtained from
`continuous_temporalGridPhysicalField`. -/
noncomputable def temporalGridPhysicalContinuousMap {Z : Type*} [TopologicalSpace Z]
    (N M : ℕ) (t₀ s₀ δ : ℝ) (hδ : 0 < δ) (f : ℕ → ℕ → Z → ℝ)
    (hf : ∀ i j, i ≤ N + 1 → j ≤ M + 1 → Continuous (f i j)) :
    C((Z × TemporalGridPhysicalInterval N t₀ δ) ×
      TemporalGridPhysicalInterval M s₀ δ, ℝ) :=
  ⟨temporalGridPhysicalField N M t₀ s₀ δ hδ f,
    continuous_temporalGridPhysicalField N M t₀ s₀ δ hδ f hf⟩

/-- Measurable vertex evaluations give a measurable random physical-time field,
by `measurable_temporalGridField_eval` and `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_temporalGridPhysicalContinuousMap {Ω Z : Type*} [MeasurableSpace Ω]
    [MetricSpace Z] [CompactSpace Z] (N M : ℕ) (t₀ s₀ δ : ℝ) (hδ : 0 < δ)
    (f : Ω → ℕ → ℕ → Z → ℝ)
    (hc : ∀ ω i j, i ≤ N + 1 → j ≤ M + 1 → Continuous (f ω i j))
    (hm : ∀ z i j, i ≤ N + 1 → j ≤ M + 1 → Measurable (fun ω => f ω i j z)) :
    Measurable (fun ω => temporalGridPhysicalContinuousMap N M t₀ s₀ δ hδ (f ω) (hc ω)) := by
  -- Evaluate at normalized coordinates and use the continuous-map Borel criterion.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact measurable_temporalGridField_eval N M f p.1.1
    (temporalGridNormalize N t₀ δ hδ p.1.2)
    (temporalGridNormalize M s₀ δ hδ p.2) (hm p.1.1)

end PathLaws.DL
