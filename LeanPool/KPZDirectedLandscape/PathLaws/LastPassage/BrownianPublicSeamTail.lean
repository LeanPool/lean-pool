/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteGreatestCut
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceLocalization
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceCoordinate

/-! # Brownian public seam tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The adjacent-row seam sum is bounded by the full last-passage value, by
`adjacent_row_le_common_row` and `lastPassage_common_row_le`. -/
theorem adjacent_row_cut_le (a d : ℕ) (f : RowProfiles (a + d + 1))
    (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2) :
    lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
      lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z) ≤
        lastPassage f xy := by
  -- Insert the common row, then apply the common-row composition bound.
  exact (adjacent_row_le_common_row a d f xy z).trans
    (lastPassage_common_row_le a (d + 1) f xy z)


/-- The prefix and adjacent suffix use the physical rows of the slice readouts;
see `prefixSliceValue`, `suffixSliceValue`, and `adjacentRowSuffix`. -/
theorem adjacent_cut_slice_readout {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (a d : ℕ) (ℓ j : ℤ) (hℓ : ℓ = j + (a + d + 1 : ℕ))
    (A C : ℝ) (hAC : A ≤ C) (z : Set.Icc A C) (ω : Ω) :
    let p : ℕ+ := ⟨a + 1, by omega⟩
    let q : ℕ+ := ⟨d + 1, by omega⟩
    let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
    let xy : TimeInterval := ⟨(A, C), hAC⟩
    lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
      lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z) =
    prefixSliceValue B p ℓ A ⟨z.val - A, sub_nonneg.mpr z.property.1⟩ ω +
      suffixSliceValue B q j C ⟨C - z.val, sub_nonneg.mpr z.property.2⟩ ω := by
  -- Identify the prefix rows and interval.
  dsimp only
  unfold prefixSliceValue suffixSliceValue
  congr 1
  · congr 1
    · apply Subtype.ext
      simp only [TimeInterval.leftOfSeam]
      congr 1
      change _ = A + (z.val - A)
      ring
  -- Reindex the adjacent suffix in reverse order and match its interval.
  · congr 1
    · funext i
      dsimp [adjacentRowSuffix]
      congr 1
      have hi := i.isLt
      push_cast at hℓ ⊢
      omega
    · apply Subtype.ext
      simp only [TimeInterval.rightOfSeam]
      congr 1
      change _ = C - (C - z.val)
      ring


/-- The affine parameter transfers each normalized slice value to the
adjacent-row cut, using `adjacent_cut_slice_readout`. -/
theorem adjacent_cut_normalized_readout {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (a d : ℕ) (ℓ j : ℤ) (hℓ : ℓ = j + (a + d + 1 : ℕ))
    (A : ℝ) (D : ℝ≥0) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    let p : ℕ+ := ⟨a + 1, by omega⟩
    let q : ℕ+ := ⟨d + 1, by omega⟩
    let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
    let xy : TimeInterval := ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩
    let z : Set.Icc A (A + D) := ⟨A + D * v, by nlinarith [D.coe_nonneg, hv.1],
      by nlinarith [D.coe_nonneg, hv.2]⟩
    lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
      lastPassage (adjacentRowSuffix (a := a) (b := d) f) (xy.rightOfSeam z) =
    prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
      suffixSliceValue B q j (A + D) (D * (1 - v).toNNReal) ω := by
  -- Apply the physical readout at the affine cut.
  let z : Set.Icc A (A + D) := ⟨A + D * v, by nlinarith [D.coe_nonneg, hv.1],
    by nlinarith [D.coe_nonneg, hv.2]⟩
  have h := adjacent_cut_slice_readout B a d ℓ j hℓ A (A + D)
    (le_add_of_nonneg_right D.coe_nonneg) z ω
  -- Both nonnegative durations agree, including the two endpoints.
  have hp : (⟨z.val - A, sub_nonneg.mpr z.property.1⟩ : ℝ≥0) = D * v.toNNReal := by
    apply Subtype.ext
    change A + (D : ℝ) * v - A = (D : ℝ) * (v.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hv.1]
    ring
  have hq : (⟨A + (D : ℝ) - z.val, sub_nonneg.mpr z.property.2⟩ : ℝ≥0) =
      D * (1 - v).toNNReal := by
    apply Subtype.ext
    change A + (D : ℝ) - (A + (D : ℝ) * v) =
      (D : ℝ) * ((1 - v).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hv.2)]
    ring
  rw [hp, hq] at h
  exact h


/-- The greatest common cut is represented by a maximizer of the normalized
adjacent slice sum, by `exists_greatest_common_and_adjacent_cut` and
`adjacent_cut_normalized_readout`. -/
theorem greatest_cut_normalized_maximizer {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (a d : ℕ) (ℓ j : ℤ) (hℓ : ℓ = j + (a + d + 1 : ℕ))
    (A : ℝ) (D : ℝ≥0) (hD : 0 < D) (ω : Ω) :
    let p : ℕ+ := ⟨a + 1, by omega⟩
    let q : ℕ+ := ⟨d + 1, by omega⟩
    let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
    let xy : TimeInterval := ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩
    ∃ z : Set.Icc A (A + D),
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
        lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
          lastPassage f xy ∧
      (∀ w : Set.Icc A (A + D),
        lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
          lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
            lastPassage f xy → w.val ≤ z.val) ∧
      ∃ v ∈ Set.Icc (0 : ℝ) 1, z.val = A + D * v ∧
        ∀ w ∈ Set.Icc (0 : ℝ) 1,
          prefixSliceValue B p ℓ A (D * w.toNNReal) ω +
            suffixSliceValue B q j (A + D) (D * (1 - w).toNNReal) ω ≤
          prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
            suffixSliceValue B q j (A + D) (D * (1 - v).toNNReal) ω := by
  dsimp only
  let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
  let xy : TimeInterval := ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩
  -- The finite theorem supplies the greatest common cut and an adjacent maximizer.
  obtain ⟨z, hz, hza, hgreat, _⟩ := exists_greatest_common_and_adjacent_cut a d f xy
  let v : ℝ := (z.val - A) / (D : ℝ)
  have hDr : 0 < (D : ℝ) := hD
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr z.property.1) hDr.le
    · apply (div_le_one hDr).2
      linarith [z.property.2]
  have hzv : z.val = A + (D : ℝ) * v := by
    dsimp [v]
    field_simp
    ring
  refine ⟨z, hz, hgreat, v, hv, hzv, ?_⟩
  intro w hw
  -- Every affine cut is bounded by the full value; the chosen cut attains it.
  let zw : Set.Icc A (A + D) := ⟨A + D * w, by nlinarith [D.coe_nonneg, hw.1],
    by nlinarith [D.coe_nonneg, hw.2]⟩
  have hreadw := adjacent_cut_normalized_readout B a d ℓ j hℓ A D w hw ω
  have hreadv := adjacent_cut_normalized_readout B a d ℓ j hℓ A D v hv ω
  have heq : (⟨A + (D : ℝ) * v, by nlinarith [D.coe_nonneg, hv.1],
      by nlinarith [D.coe_nonneg, hv.2]⟩ : Set.Icc A (A + D)) = z := by
    apply Subtype.ext
    exact hzv.symm
  dsimp only at hreadw hreadv
  rw [heq, hza] at hreadv
  rw [← hreadw, ← hreadv]
  exact adjacent_row_cut_le a d f xy zw


/-- Every greatest common-row maximizer has the normalized adjacent-maximizer
property, by `greatest_cut_normalized_maximizer` and antisymmetry. -/
theorem greatest_common_cut_normalized_maximizer {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (a d : ℕ) (ℓ j : ℤ)
    (hℓ : ℓ = j + (a + d + 1 : ℕ)) (A : ℝ) (D : ℝ≥0) (hD : 0 < D) (ω : Ω)
    (z : Set.Icc A (A + D)) :
    let p : ℕ+ := ⟨a + 1, by omega⟩
    let q : ℕ+ := ⟨d + 1, by omega⟩
    let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
    let xy : TimeInterval := ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩
    lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
      lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
        lastPassage f xy →
    (∀ w : Set.Icc A (A + D),
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
        lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
          lastPassage f xy → w.val ≤ z.val) →
    ∃ v ∈ Set.Icc (0 : ℝ) 1, z.val = A + D * v ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1,
        prefixSliceValue B p ℓ A (D * w.toNNReal) ω +
          suffixSliceValue B q j (A + D) (D * (1 - w).toNNReal) ω ≤
        prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
          suffixSliceValue B q j (A + D) (D * (1 - v).toNNReal) ω := by
  dsimp only
  intro hz hgreat
  -- Greatest maximizers coincide, so the normalized witness works for z too.
  obtain ⟨z', hz', hg', v, hv, hzv, hmax⟩ :=
    greatest_cut_normalized_maximizer B a d ℓ j hℓ A D hD ω
  have heq : z = z' := Subtype.ext (le_antisymm (hg' z hz) (hgreat z' hz'))
  exact ⟨v, hv, by simpa only [heq] using hzv, hmax⟩


/-- The all-maximizers event from `brownian_slice_localization` controls every
  greatest common cut, using `greatest_common_cut_normalized_maximizer`. -/
theorem brownian_greatest_cut_normalized_localization :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (a d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (ℓ j : ℤ), ℓ = j + (a + d + 1 : ℕ) →
    ∀ (A : ℝ) (D : ℝ≥0), 0 < D →
    ∀ (Pp : Measure (StationaryOCY.LastPassageModel (a + 1))) [IsProbabilityMeasure Pp],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Pp) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (a + 1) => M.val i) Pp →
    ∀ (Pq : Measure (StationaryOCY.LastPassageModel (d + 1))) [IsProbabilityMeasure Pq],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Pq) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (d + 1) => M.val i) Pq →
    ∀ m : ℝ, 0 < m →
      let p : ℕ+ := ⟨a + 1, by omega⟩
      let q : ℕ+ := ⟨d + 1, by omega⟩
      let N : ℝ := p.val + q.val
      let θ := (p.val : ℝ) / N
      ∃ E : Set Ω, NullMeasurableSet E μ ∧
        μ.real E ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) ∧
        ∀ ω ∉ E,
          let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
          let xy : TimeInterval := ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩
          (∃ z : Set.Icc A (A + D),
            lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
              lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
                lastPassage f xy ∧
            ∀ w : Set.Icc A (A + D),
              lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
                lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
                  lastPassage f xy → w.val ≤ z.val) ∧
          ∀ z : Set.Icc A (A + D),
            lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
              lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
                lastPassage f xy →
            (∀ w : Set.Icc A (A + D),
              lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
                lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
                  lastPassage f xy → w.val ≤ z.val) →
            ∃ v ∈ Set.Icc (0 : ℝ) 1, z.val = A + D * v ∧
              |v - θ| ≤ m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3) := by
  obtain ⟨K, c, hK, hc, hloc⟩ := brownian_slice_localization
  refine ⟨K, c, hK, hc, ?_⟩
  intro a d Ω _ μ _ B hB hind ℓ j hℓ A D hD Pp hpP hPp hPpi Pq hqP hPq hPqi m hm
  let p : ℕ+ := ⟨a + 1, by omega⟩
  let q : ℕ+ := ⟨d + 1, by omega⟩
  let N : ℝ := p.val + q.val
  let θ := (p.val : ℝ) / N
  let E : Set Ω := {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1,
    m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3) < |v - θ| ∧
    ∀ w ∈ Set.Icc (0 : ℝ) 1,
      prefixSliceValue B p ℓ A (D * w.toNNReal) ω +
        suffixSliceValue B q j (A + D) (D * (1 - w).toNNReal) ω ≤
      prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
        suffixSliceValue B q j (A + D) (D * (1 - v).toNNReal) ω}
  -- The accepted all-maximizer event is null measurable and has the tail bound.
  have hE := @hloc p q Ω _ μ _ B hB hind ℓ j A (A + D) D hD Pp hpP hPp hPpi
    Pq hqP hPq hPqi m hm
  refine ⟨E, hE.1, hE.2, ?_⟩
  intro ω hω
  -- The deterministic finite theorem supplies a greatest witness at every sample.
  obtain ⟨z, hz, hgreat, _, _, _, _⟩ :=
    greatest_cut_normalized_maximizer B a d ℓ j hℓ A D hD ω
  refine ⟨⟨z, hz, hgreat⟩, ?_⟩
  intro z' hz' hgreat'
  -- Every greatest witness gives a normalized maximizer outside the bad event.
  obtain ⟨v, hv, hzv, hmax⟩ :=
    greatest_common_cut_normalized_maximizer B a d ℓ j hℓ A D hD ω z' hz' hgreat'
  refine ⟨v, hv, hzv, ?_⟩
  exact le_of_not_gt (fun hfar => hω ⟨v, hv, hfar, hmax⟩)


/-- Spatial localization of greatest common-row cuts, from
`brownian_greatest_cut_normalized_localization` and
`brownian_slice_coordinate_localization`. -/
theorem brownian_greatest_cut_spatial_localization (b : ℝ) (hb : 0 < b) :
    ∃ Cb cb : ℝ, 0 < Cb ∧ 0 < cb ∧
    ∀ (n H r x y : ℝ), 1 ≤ n → 1 / b ≤ H → 1 / n ≤ r → H + r ≤ 2 * b →
      |x| ≤ b → |y| ≤ b →
    ∀ (hD : 0 < H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)),
    ∀ (a d : ℕ), (a : ℝ) = n * H → ((d + 1 : ℕ) : ℝ) = n * r →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (ℓ j : ℤ), ℓ = j + (a + d + 1 : ℕ) → ∀ (A : ℝ),
    ∀ (Pp : Measure (StationaryOCY.LastPassageModel (a + 1))) [IsProbabilityMeasure Pp],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Pp) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (a + 1) => M.val i) Pp →
    ∀ (Pq : Measure (StationaryOCY.LastPassageModel (d + 1))) [IsProbabilityMeasure Pq],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Pq) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (d + 1) => M.val i) Pq →
    ∀ m : ℝ, 0 < m →
      let D : ℝ≥0 := ⟨H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3), hD.le⟩
      ∃ E : Set Ω, NullMeasurableSet E μ ∧
        μ.real E ≤ Cb * Real.exp (-cb * m ^ ((3 : ℝ) / 4)) ∧
        ∀ ω ∉ E,
          let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
          let xy : TimeInterval := ⟨(A, A + D), le_add_of_nonneg_right D.coe_nonneg⟩
          (∃ z : Set.Icc A (A + D),
            lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
              lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
                lastPassage f xy ∧
            ∀ w : Set.Icc A (A + D),
              lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
                lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
                  lastPassage f xy → w.val ≤ z.val) ∧
          ∀ z : Set.Icc A (A + D),
            lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
              lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
                lastPassage f xy →
            (∀ w : Set.Icc A (A + D),
              lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
                lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
                  lastPassage f xy → w.val ≤ z.val) →
            |x + n ^ ((1 : ℝ) / 3) * (z.val - A - H) / 2 - y| ≤
              m * r ^ ((1 : ℝ) / 3) := by
  obtain ⟨L, hL, hcoord⟩ := brownian_slice_coordinate_localization b hb
  obtain ⟨K, c, hK, hc, hloc⟩ := brownian_greatest_cut_normalized_localization
  let T : ℝ := 2 * L
  let cb : ℝ := c / T ^ ((3 : ℝ) / 4)
  let Cb : ℝ := max K (Real.exp (cb * T ^ ((3 : ℝ) / 4)))
  have hT : 0 < T := by dsimp [T]; linarith
  have hcb : 0 < cb := div_pos hc (Real.rpow_pos_of_pos hT _)
  have hCb : 0 < Cb := lt_of_lt_of_le hK (le_max_left _ _)
  refine ⟨Cb, cb, hCb, hcb, ?_⟩
  intro n H r x y hn hH hr hHr hx hy hD a d ha hd Ω _ μ hμ B hB hind
    ℓ j hℓ A Pp hpP hPp hPpi Pq hqP hPq hPqi m hm
  let D : ℝ≥0 := ⟨H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3), hD.le⟩
  have hDp : 0 < D := hD
  -- For large m, the normalized radius is m/(2L).
  by_cases hmT : T ≤ m
  · let u : ℝ := m / T
    have hu : 0 < u := div_pos hm hT
    obtain ⟨E, hEm, hEt, hgood⟩ :=
      @hloc a d Ω _ μ hμ B hB hind ℓ j hℓ A D hDp Pp hpP hPp hPpi
        Pq hqP hPq hPqi u hu
    refine ⟨E, hEm, ?_, ?_⟩
    · -- Rescale the exponent by `(2L)^(3/4)`.
      have hpow : u ^ ((3 : ℝ) / 4) =
          m ^ ((3 : ℝ) / 4) / T ^ ((3 : ℝ) / 4) :=
        Real.div_rpow hm.le hT.le _
      have heq : -c * u ^ ((3 : ℝ) / 4) = -cb * m ^ ((3 : ℝ) / 4) := by
        rw [hpow]
        dsimp [cb]
        ring
      rw [heq] at hEt
      exact hEt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · intro ω hω
      obtain ⟨hex, hbound⟩ := hgood ω hω
      refine ⟨hex, ?_⟩
      intro z hz hgreat
      obtain ⟨v, hv, hzv, hvbound⟩ := hbound z hz hgreat
      -- Identify the row fraction with the coordinate theorem's fraction.
      have hN : ((a + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) = n * (H + r) + 1 := by
        have hd' : (d : ℝ) + 1 = n * r := by simpa only [Nat.cast_add, Nat.cast_one] using hd
        push_cast
        nlinarith [ha, hd']
      have hp : ((a + 1 : ℕ) : ℝ) = n * H + 1 := by push_cast; linarith [ha]
      have hc' := (hcoord n H r x y hn hH hr hHr hx hy hD).2.2 u v hu.le hv
      have hvbound' : |v - (n * H + 1) / (n * (H + r) + 1)| ≤
          u * (min ((n * H + 1) / (n * (H + r) + 1))
            (1 - (n * H + 1) / (n * (H + r) + 1))) ^ ((1 : ℝ) / 3) /
              (n * (H + r) + 1) ^ ((1 : ℝ) / 3) := by
        change |v - ((a + 1 : ℕ) : ℝ) /
          (((a + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ))| ≤
          u * (min (((a + 1 : ℕ) : ℝ) / (((a + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ)))
            (1 - ((a + 1 : ℕ) : ℝ) / (((a + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ)))) ^
            ((1 : ℝ) / 3) / (((a + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ)) ^
              ((1 : ℝ) / 3) at hvbound
        rw [hN, hp] at hvbound
        exact hvbound
      have hsp := hc' hvbound'
      have hnpos : 0 < n := by linarith
      have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
      have hroot : 0 ≤ r ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hrpos.le _
      have hscale : L * (u + 1) ≤ m := by
        dsimp [u, T] at *
        have hLpos : 0 < L := by linarith
        rw [div_eq_mul_inv]
        have hinv : L * (m * (2 * L)⁻¹) = m / 2 := by field_simp
        nlinarith [hinv]
      have hfinal := hsp.trans (mul_le_mul_of_nonneg_right hscale hroot)
      have heq : z.val - A - H =
          (H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) * v - H := by
        rw [hzv]
        change A + (H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) * v - A - H = _
        ring
      rw [heq]
      exact hfinal
  · -- For bounded m, the full space has probability at most one.
    refine ⟨Set.univ, MeasurableSet.univ.nullMeasurableSet, ?_, ?_⟩
    · have hmT' : m ≤ T := le_of_not_ge hmT
      have hp := Real.rpow_le_rpow hm.le hmT' (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have he : 1 ≤ Real.exp (cb * T ^ ((3 : ℝ) / 4)) *
          Real.exp (-cb * m ^ ((3 : ℝ) / 4)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith only [hp, hcb]
      exact measureReal_le_one.trans (he.trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.exp_pos _).le))
    · intro ω hω
      exact (hω (Set.mem_univ ω)).elim

end PathLaws.DL
end
