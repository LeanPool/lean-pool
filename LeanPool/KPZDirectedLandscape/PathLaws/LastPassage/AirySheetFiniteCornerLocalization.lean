/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetFiniteSeamTail

/-! # Airy sheet finite corner localization -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The corner comparison in `adjacentMaximizingSeams_corner_bound` transports
rounded seam windows across a square; see DOV Proposition 9.2. -/
theorem adjacent_seam_rounded_corner_bound (a b : ℕ)
    (f : RowProfiles (a + b + 1)) (θ ε k m : ℝ) (hε : 0 < ε)
    (hlo : ∀ w : ℝ, θ + ε * w ∈ adjacentMaximizingSeams a b f
      ⟨(ε * (-k), 1 + ε * (-k)), by linarith⟩ →
      w ∈ Set.Icc (-k - m / 2) (k + m / 2))
    (hhi : ∀ w : ℝ, θ + ε * w ∈ adjacentMaximizingSeams a b f
      ⟨(ε * k, 1 + ε * k), by linarith⟩ →
      w ∈ Set.Icc (-k - m / 2) (k + m / 2)) :
    ∀ x ∈ Set.Icc (-k) k, ∀ z ∈ Set.Icc (-k) k,
      ∀ h : ε * x ≤ 1 + ε * z, ∀ w : ℝ,
        θ + ε * w ∈ adjacentMaximizingSeams a b f ⟨(ε * x, 1 + ε * z), h⟩ →
        w ∈ Set.Icc (-k - m / 2) (k + m / 2) := by
  intro x hx z hz h w hw
  let lo : TimeInterval := ⟨(ε * (-k), 1 + ε * (-k)), by linarith⟩
  let hi : TimeInterval := ⟨(ε * k, 1 + ε * k), by linarith⟩
  let L : ℝ := (leastOptimizer f lo).val ⟨a, by omega⟩
  let U : ℝ := (greatestOptimizer f hi).val ⟨a, by omega⟩
  -- The extremal corner coordinates are maximizing seams.
  have hL := (adjacentMaximizingSeams_extrema a b f lo).1.1
  have hU := (adjacentMaximizingSeams_extrema a b f hi).2.1
  have hLid : θ + ε * ((L - θ) / ε) = L := by field_simp; ring
  have hUid : θ + ε * ((U - θ) / ε) = U := by field_simp; ring
  have hLwin := hlo ((L - θ) / ε) (by rw [hLid]; exact hL)
  have hUwin := hhi ((U - θ) / ε) (by rw [hUid]; exact hU)
  -- Monotonicity brackets the given seam by those corner coordinates.
  have hb := adjacentMaximizingSeams_corner_bound a b f lo
    ⟨(ε * x, 1 + ε * z), h⟩ hi
    (mul_le_mul_of_nonneg_left hx.1 hε.le)
    (by dsimp [lo]; nlinarith [mul_le_mul_of_nonneg_left hz.1 hε.le])
    (mul_le_mul_of_nonneg_left hx.2 hε.le)
    (by dsimp [hi]; nlinarith [mul_le_mul_of_nonneg_left hz.2 hε.le]) hw
  constructor
  · have ht := (le_div_iff₀ hε).mp hLwin.1
    nlinarith [hb.1]
  · have ht := (div_le_iff₀ hε).mp hUwin.2
    nlinarith [hb.2]

/-- DOV Proposition 9.2: the two `brownian_adjacent_seam_rounded_tail`
corner estimates localize every admissible seam on a square. -/
theorem brownian_adjacent_seam_rounded_corner_localization :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (a b : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ k : ℝ, 0 ≤ k → ∀ m : ℝ, 0 < m →
      let N : ℝ := (a + b + 2 : ℝ)
      let θ : ℝ := (a + 1 : ℝ) / N
      let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
      ∃ G : Set Ω, NullMeasurableSet G μ ∧
        μ.real Gᶜ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) ∧
        ∀ ω ∈ G, ∀ x ∈ Set.Icc (-k) k, ∀ z ∈ Set.Icc (-k) k,
          ∀ h : ε * x ≤ 1 + ε * z, ∀ w : ℝ,
            θ + ε * w ∈ adjacentMaximizingSeams a b
              (fun i => B (0 - (i.val : ℤ)) ω) ⟨(ε * x, 1 + ε * z), h⟩ →
            w ∈ Set.Icc (-k - m / 2) (k + m / 2) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_adjacent_seam_rounded_tail
  refine ⟨2 * K, c, by positivity, hc, ?_⟩
  intro a b Ω _ μ _ B hB hind k hk m hm
  dsimp only
  let N : ℝ := (a + b + 2 : ℝ)
  let θ : ℝ := (a + 1 : ℝ) / N
  let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
  have hN : 0 < N := by dsimp [N]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ, N]
    apply (div_le_one (by positivity)).2
    linarith [show (0 : ℝ) ≤ b by positivity]
  have hp : (min θ (1 - θ)) ^ ((1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one (le_min hθ (by linarith)) ((min_le_left _ _).trans hθ1) (by norm_num)
  have hρ : m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2 ≤ m / 2 := by
    nlinarith
  let E (t : ℝ) : Set Ω := {ω | ∃ w : ℝ,
    m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2 < |w - t| ∧
      θ + ε * w ∈ adjacentMaximizingSeams a b
        (fun i => B (0 - (i.val : ℤ)) ω)
        ⟨(ε * t, 1 + ε * t), by linarith⟩}
  -- Apply the two estimates at duration-one diagonal corners.
  have hdiag (t : ℝ) : NullMeasurableSet (E t) μ ∧
      μ.real (E t) ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
    have ht := htail a b μ B hB hind t t (by norm_num) m hm
    dsimp only [PNat.mk_coe] at ht
    have hn : ((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) = N := by
      dsimp [N]; push_cast; ring
    simp only [hn] at ht
    simp only [Nat.cast_add, Nat.cast_one] at ht
    change NullMeasurableSet {ω | ∃ w : ℝ,
      ((1 + ε * t) - ε * t) * m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2 <
        |w - ((1 - θ) * t + θ * t)| ∧
      θ + ε * w ∈ adjacentMaximizingSeams a b
        (fun i => B (0 - (i.val : ℤ)) ω)
        ⟨(ε * t, 1 + ε * t), by linarith⟩} μ ∧
      μ.real {ω | ∃ w : ℝ,
        ((1 + ε * t) - ε * t) * m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2 <
          |w - ((1 - θ) * t + θ * t)| ∧
        θ + ε * w ∈ adjacentMaximizingSeams a b
          (fun i => B (0 - (i.val : ℤ)) ω)
          ⟨(ε * t, 1 + ε * t), by linarith⟩} ≤ _ at ht
    have hd : (1 + ε * t) - ε * t = 1 := by ring
    have hcenter : (1 - θ) * t + θ * t = t := by ring
    simp only [hd, hcenter, one_mul] at ht
    exact ht
  have hminus' := hdiag (-k)
  have hplus' := hdiag k
  refine ⟨(E (-k) ∪ E k)ᶜ, (hminus'.1.union hplus'.1).compl, ?_, ?_⟩
  · simpa only [compl_compl] using
      (calc
        μ.real (E (-k) ∪ E k) ≤ μ.real (E (-k)) + μ.real (E k) := measureReal_union_le _ _
        _ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) +
            K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := add_le_add hminus'.2 hplus'.2
        _ = (2 * K) * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by ring)
  · intro ω hω
    apply adjacent_seam_rounded_corner_bound a b _ θ ε k m hε
    · intro w hw
      have hn : ω ∉ E (-k) := fun he => hω (Or.inl he)
      have hw' : |w - (-k)| ≤ m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2 :=
        le_of_not_gt (fun hf => hn ⟨w, hf, hw⟩)
      have := abs_le.mp (hw'.trans hρ)
      constructor <;> linarith
    · intro w hw
      have hn : ω ∉ E k := fun he => hω (Or.inr he)
      have hw' : |w - k| ≤ m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 2 :=
        le_of_not_gt (fun hf => hn ⟨w, hf, hw⟩)
      have := abs_le.mp (hw'.trans hρ)
      constructor <;> linarith

end PathLaws.DL

end
