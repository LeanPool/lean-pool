/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetAdjacentSeamSet
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicSeamTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTimeTailEstimates

/-! # Airy sheet finite seam tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- An affine cut maximizes the adjacent slice sum exactly when it belongs to
`adjacentMaximizingSeams`; see `adjacent_cut_normalized_readout` and DOV L:metric. -/
theorem adjacent_seam_iff_slice_max {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (a b : ℕ) (A : ℝ) (D : ℝ≥0) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    let p : ℕ+ := ⟨a + 1, by omega⟩
    let q : ℕ+ := ⟨b + 1, by omega⟩
    let j : ℤ := -((a + b + 1 : ℕ) : ℤ)
    let f : RowProfiles (a + b + 1) := fun i => B (0 - (i.val : ℤ)) ω
    let xy : TimeInterval := ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩
    A + D * v ∈ adjacentMaximizingSeams a b f xy ↔
      ∀ w ∈ Set.Icc (0 : ℝ) 1,
        prefixSliceValue B p 0 A (D * w.toNNReal) ω +
          suffixSliceValue B q j (A + D) (D * (1 - w).toNNReal) ω ≤
        prefixSliceValue B p 0 A (D * v.toNNReal) ω +
          suffixSliceValue B q j (A + D) (D * (1 - v).toNNReal) ω := by
  dsimp only
  let j : ℤ := -((a + b + 1 : ℕ) : ℤ)
  have hj : (0 : ℤ) = j + (a + b + 1 : ℕ) := by simp only [j]; ring
  let f : RowProfiles (a + b + 1) := fun i => B (0 - (i.val : ℤ)) ω
  let xy : TimeInterval := ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩
  let z : Set.Icc A (A + D) := ⟨A + D * v, by nlinarith [D.coe_nonneg, hv.1],
    by nlinarith [D.coe_nonneg, hv.2]⟩
  -- The readout identifies each physical cut with its normalized slice value.
  have hr := adjacent_cut_normalized_readout B a b 0 j hj A D v hv ω
  dsimp only at hr
  change lastPassage (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) +
    lastPassage (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) = _ at hr
  -- Compare every cut with the full value and use an attained seam for the converse.
  constructor
  · rintro ⟨z', hz', hmax⟩ w hw
    have hz : z' = z := Subtype.ext hz'
    subst z'
    have hwread := adjacent_cut_normalized_readout B a b 0 j hj A D w hw ω
    dsimp only at hwread
    rw [← hwread, ← hr, hmax]
    exact adjacent_row_cut_le a b f xy _
  · intro hmax
    refine ⟨z, rfl, ?_⟩
    have hu := (adjacentMaximizingSeams_extrema a b f xy).1.1
    obtain ⟨zu, hzu, hzuval⟩ := hu
    let w : ℝ := (zu.val - A) / (D : ℝ)
    by_cases hD : D = 0
    · subst D
      have hz : zu = z := by
        apply Subtype.ext
        simp only [z, NNReal.coe_zero, zero_mul, add_zero]
        have h := zu.property.2
        change zu.val ≤ A + (0 : ℝ≥0) at h
        simp only [NNReal.coe_zero, add_zero] at h
        exact le_antisymm h zu.property.1
      simpa only [hz] using hzuval
    · have hDr : 0 < (D : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hD)
      have hw : w ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr zu.property.1) hDr.le,
        (div_le_one hDr).2 (by linarith [zu.property.2])⟩
      have huw : zu.val = A + (D : ℝ) * w := by dsimp [w]; field_simp; ring
      have hwread := adjacent_cut_normalized_readout B a b 0 j hj A D w hw ω
      dsimp only at hwread
      have heq : (⟨A + (D : ℝ) * w, by nlinarith [D.coe_nonneg, hw.1],
          by nlinarith [D.coe_nonneg, hw.2]⟩ : Set.Icc A (A + D)) = zu := Subtype.ext huw.symm
      rw [heq, hzuval] at hwread
      apply le_antisymm (adjacent_row_cut_le a b f xy z)
      rw [hr, hwread]
      exact hmax w hw

/-- The all-seam normalized event has the `brownian_slice_localization` tail,
using the actual independent Brownian rows (DOV P:geod-eqn). -/
theorem brownian_adjacent_seam_normalized_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (a b : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (A : ℝ) (D : ℝ≥0), 0 < D → ∀ m : ℝ, 0 < m →
      let p : ℕ+ := ⟨a + 1, by omega⟩
      let q : ℕ+ := ⟨b + 1, by omega⟩
      let N : ℝ := p.val + q.val
      let θ := (p.val : ℝ) / N
      let r := m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)
      let E := {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |v - θ| ∧
        A + D * v ∈ adjacentMaximizingSeams a b
          (fun i => B (0 - (i.val : ℤ)) ω)
          ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩}
      NullMeasurableSet E μ ∧ μ.real E ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  obtain ⟨K, c, hK, hc, hloc⟩ := brownian_slice_localization
  refine ⟨K, c, hK, hc, ?_⟩
  intro a b Ω _ μ _ B hB hind A D hD m hm
  let p : ℕ+ := ⟨a + 1, by omega⟩
  let q : ℕ+ := ⟨b + 1, by omega⟩
  let j : ℤ := -((a + b + 1 : ℕ) : ℤ)
  -- Supply reference laws for the two block sizes from the same Brownian model.
  obtain ⟨Pp, hPp, hPpB, hPpi⟩ := brownian_public_reference_model_law μ B hB hind p.val
  obtain ⟨Pq, hPq, hPqB, hPqi⟩ := brownian_public_reference_model_law μ B hB hind q.val
  let : IsProbabilityMeasure Pp := hPp
  let : IsProbabilityMeasure Pq := hPq
  have h := hloc p q μ B hB hind 0 j A (A + D) D hD Pp hPpB hPpi Pq hPqB hPqi m hm
  dsimp only at h ⊢
  let θ : ℝ := (p.val : ℝ) / (p.val + q.val)
  let r : ℝ := m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / ((p.val : ℝ) + q.val) ^ ((1 : ℝ) / 3)
  have he : {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |v - θ| ∧
      A + D * v ∈ adjacentMaximizingSeams a b (fun i => B (0 - (i.val : ℤ)) ω)
        ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩} =
    {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |v - θ| ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1,
        prefixSliceValue B p 0 A (D * w.toNNReal) ω +
          suffixSliceValue B q j (A + D) (D * (1 - w).toNNReal) ω ≤
        prefixSliceValue B p 0 A (D * v.toNNReal) ω +
          suffixSliceValue B q j (A + D) (D * (1 - v).toNNReal) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hf, hs⟩
      exact ⟨v, hv, hf, (adjacent_seam_iff_slice_max B a b A D v hv ω).mp hs⟩
    · rintro ⟨v, hv, hf, hs⟩
      exact ⟨v, hv, hf, (adjacent_seam_iff_slice_max B a b A D v hv ω).mpr hs⟩
  rw [he]
  exact h

/-- The affine change of variable identifies the physical and normalized seam
 events, including both interval endpoints (DOV P:geod-eqn). -/
theorem adjacent_seam_far_event_eq {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (a b : ℕ) (A : ℝ) (D : ℝ≥0) (hD : 0 < D) (θ r : ℝ) :
    {ω | ∃ U ∈ adjacentMaximizingSeams a b (fun i => B (0 - (i.val : ℤ)) ω)
        ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩,
      (D : ℝ) * r < |U - (A + D * θ)|} =
    {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |v - θ| ∧
      A + D * v ∈ adjacentMaximizingSeams a b (fun i => B (0 - (i.val : ℤ)) ω)
        ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩} := by
  have hDr : 0 < (D : ℝ) := hD
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, hU, hfar⟩
    obtain ⟨z, hz, hmax⟩ := hU
    -- Normalize a physical seam and preserve its weak endpoint bounds.
    let v : ℝ := (U - A) / D
    have hv : v ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · apply div_nonneg _ hDr.le
        linarith [z.property.1]
      · apply (div_le_one hDr).2
        linarith [z.property.2]
    have hUv : U = A + D * v := by dsimp [v]; field_simp; ring
    -- Positivity of the duration converts the absolute deviation exactly.
    have habs : |U - (A + D * θ)| = D * |v - θ| := by
      rw [hUv, show A + (D : ℝ) * v - (A + D * θ) = D * (v - θ) by ring,
        abs_mul, abs_of_pos hDr]
    refine ⟨v, hv, ?_, ?_⟩
    · rw [habs] at hfar
      nlinarith
    · rw [← hUv]
      exact ⟨z, hz, hmax⟩
  · rintro ⟨v, hv, hfar, hmax⟩
    refine ⟨A + D * v, hmax, ?_⟩
    rw [show A + (D : ℝ) * v - (A + D * θ) = D * (v - θ) by ring,
      abs_mul, abs_of_pos hDr]
    nlinarith

/-- Fixed-endpoint localization of every adjacent maximizing seam, obtained
from `brownian_slice_localization` by `adjacent_seam_far_event_eq` (DOV P:geod-eqn). -/
theorem brownian_adjacent_seam_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (a b : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (A : ℝ) (D : ℝ≥0), 0 < D → ∀ m : ℝ, 0 < m →
      let p : ℕ+ := ⟨a + 1, by omega⟩
      let q : ℕ+ := ⟨b + 1, by omega⟩
      let N : ℝ := p.val + q.val
      let θ := (p.val : ℝ) / N
      let r := m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)
      let E := {ω | ∃ U ∈ adjacentMaximizingSeams a b
          (fun i => B (0 - (i.val : ℤ)) ω)
          ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩,
        (D : ℝ) * r < |U - (A + D * θ)|}
      NullMeasurableSet E μ ∧ μ.real E ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_adjacent_seam_normalized_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro a b Ω _ μ _ B hB hind A D hD m hm
  have h := htail a b μ B hB hind A D hD m hm
  dsimp only at h ⊢
  rw [adjacent_seam_far_event_eq B a b A D hD]
  exact h

/-- DOV Proposition 9.2: on the literal admissible seam interval
`A ≤ θ + ε w ≤ C`, `disjoint_row_pair_affine` identifies the centered sum of
the two actual child sheets with the physical disjoint child sum times a
shared positive factor, plus a seam-independent centering. This preserves
every maximizer of that actual sum. The affine event transport below is the
singleton estimate in DOV line 2323, following
`brownian_adjacent_seam_tail`. -/
theorem brownian_adjacent_seam_rounded_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (a b : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (x z : ℝ), (hD : 0 < 1 + 2 * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) * (z - x)) →
      ∀ m : ℝ, 0 < m →
      let p : ℕ+ := ⟨a + 1, by omega⟩
      let q : ℕ+ := ⟨b + 1, by omega⟩
      let N : ℝ := p.val + q.val
      let θ : ℝ := p.val / N
      let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
      let A : ℝ := ε * x
      let C : ℝ := 1 + ε * z
      let D : ℝ := C - A
      let ρ : ℝ := D * m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2
      let E := {ω | ∃ w : ℝ, ρ < |w - ((1 - θ) * x + θ * z)| ∧
        θ + ε * w ∈ adjacentMaximizingSeams a b
          (fun i => B (0 - (i.val : ℤ)) ω)
          ⟨(A, C), by
            change A ≤ C
            have hn : N = (a + b + 2 : ℝ) := by dsimp [N, p, q]; push_cast; ring
            dsimp [A, C, ε]
            rw [hn]
            nlinarith [hD]⟩}
      NullMeasurableSet E μ ∧ μ.real E ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_adjacent_seam_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro a b Ω _ μ _ B hB hind x z hD m hm
  let p : ℕ+ := ⟨a + 1, by omega⟩
  let q : ℕ+ := ⟨b + 1, by omega⟩
  let N : ℝ := (p.val : ℝ) + q.val
  let θ : ℝ := (p.val : ℝ) / N
  let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
  let A : ℝ := ε * x
  let C : ℝ := 1 + ε * z
  let D : ℝ := C - A
  have hN : 0 < N := by dsimp [N, p, q]; positivity
  have hn : N = (a + b + 2 : ℝ) := by dsimp [N, p, q]; push_cast; ring
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεhalf : ε / 2 = 1 / N ^ ((1 : ℝ) / 3) := by
    dsimp [ε]
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring,
      Real.rpow_neg (le_of_lt hN) ((1 : ℝ) / 3)]
    ring
  have hthreshold :
      D * (m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)) =
        ε * (D * m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2) := by
    calc
      _ = D * m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) *
          (1 / N ^ ((1 : ℝ) / 3)) := by ring
      _ = _ := by rw [← hεhalf]; ring
  have hDpos : 0 < D := by
    dsimp [D, C, A]
    calc
      0 < 1 + 2 * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) * (z - x) := hD
      _ = 1 + ε * z - ε * x := by rw [← hn]; dsimp [ε]; ring
  let hDc : ℝ≥0 := ⟨D, le_of_lt hDpos⟩
  have hAC : A ≤ C := by dsimp [D] at hDpos; linarith
  have hevent :
      {ω | ∃ U ∈ adjacentMaximizingSeams a b
          (fun i => B (0 - (i.val : ℤ)) ω)
          ⟨(A, C), hAC⟩,
        D * (m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)) <
          |U - (A + D * θ)|} =
      {ω | ∃ w : ℝ, D * m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2 <
          |w - ((1 - θ) * x + θ * z)| ∧
        θ + ε * w ∈ adjacentMaximizingSeams a b
          (fun i => B (0 - (i.val : ℤ)) ω) ⟨(A, C), hAC⟩} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨U, hU, hfar⟩
      let w : ℝ := (U - θ) / ε
      have hwmap : U = θ + ε * w := by dsimp [w]; field_simp; ring
      have hcenter : U - (A + D * θ) = ε * (w - ((1 - θ) * x + θ * z)) := by
        dsimp [A, C, D] at *
        rw [hwmap]
        ring
      refine ⟨w, ?_, ?_⟩
      · rw [hcenter, abs_mul, abs_of_pos hε, hthreshold] at hfar
        exact lt_of_mul_lt_mul_left hfar (le_of_lt hε)
      · rw [hwmap] at hU
        exact hU
    · rintro ⟨w, hfar, hU⟩
      refine ⟨θ + ε * w, hU, ?_⟩
      have hcenter : θ + ε * w - (A + D * θ) = ε * (w - ((1 - θ) * x + θ * z)) := by
        dsimp [A, C, D]
        ring
      rw [hcenter, abs_mul, abs_of_pos hε, hthreshold]
      exact mul_lt_mul_of_pos_left hfar hε
  have hDc_coe : (hDc : ℝ) = D := rfl
  have hDcpos : 0 < hDc := NNReal.coe_pos.mp (by simpa [hDc_coe] using hDpos)
  have hphysical := htail a b μ B hB hind A hDc hDcpos m hm
  have hAD : A + D = C := by dsimp [D]; ring
  have hphysical' :
      NullMeasurableSet
        {ω | ∃ U ∈ adjacentMaximizingSeams a b
            (fun i => B (0 - (i.val : ℤ)) ω) ⟨(A, C), hAC⟩,
          D * (m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)) <
            |U - (A + D * θ)|} μ ∧
      μ.real {ω | ∃ U ∈ adjacentMaximizingSeams a b
          (fun i => B (0 - (i.val : ℤ)) ω) ⟨(A, C), hAC⟩,
        D * (m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)) <
          |U - (A + D * θ)|} ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
    simpa only [hDc_coe, hAD] using hphysical
  rw [hevent] at hphysical'
  exact hphysical'

end PathLaws.DL
end
