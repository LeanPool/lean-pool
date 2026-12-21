/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReference
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceMaxEvent
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceNormalization
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceSeparation

/-! All-maximizer localization for adjacent Brownian slices. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- A row above both finite blocks is available for the marginal adapters in
`brownian_slice_reference_bounds`. -/
private theorem slice_unused_row (p q : ℕ+) (ℓ j : ℤ) :
    ∃ extra : ℤ, (∀ i : Fin p.val, extra ≠ ℓ - (i.val : ℤ)) ∧
      (∀ i : Fin q.val, extra ≠ j + (i.val : ℤ)) := by
  -- Choose an index strictly above the largest possible index in either block.
  refine ⟨max ℓ (j + q.val) + 1, ?_, ?_⟩
  · intro i h
    have hi : (0 : ℤ) ≤ i.val := by exact_mod_cast Nat.zero_le i.val
    have hh := le_max_left ℓ (j + q.val)
    omega
  · intro i h
    have hi : (i.val : ℤ) < q.val := by exact_mod_cast i.isLt
    have hh := le_max_right ℓ (j + q.val)
    omega

/-- The deterministic comparison uses `brownian_slice_normalization` and
`brownian_slice_strict_separation` to exclude a far maximizer. -/
private theorem slice_far_not_maximal (p q D b lam L v : ℝ) (f g : ℝ≥0 → ℝ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hD : 0 < D) (hb : 0 ≤ b) (hlam : 1 ≤ lam)
    (hphysical : ∀ (k β : ℝ) (h : ℝ≥0 → ℝ),
      ((k = p ∧ β = p / (p + q) ∧ h = f) ∨
       (k = q ∧ β = 1 - p / (p + q) ∧ h = g)) →
      let T := (D * β).toNNReal
      h 0 = 0 ∧
      h T ≥ 2 * Real.sqrt (k * (T : ℝ)) -
        Real.sqrt (T : ℝ) * k ^ (-(1 : ℝ) / 6) * lam ∧
      ∀ t : ℝ≥0, 0 < t →
        h t ≤ 2 * Real.sqrt (k * (t : ℝ)) +
          Real.sqrt (t : ℝ) * k ^ (-(1 : ℝ) / 6) *
            (lam + b * (Real.log (1 + k ^ ((1 : ℝ) / 3) *
              |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3)))
    (hsep : ∀ N θ v lam : ℝ, 1 ≤ N → 0 < θ → θ < 1 →
      v ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ N * min θ (1 - θ) → 1 ≤ lam →
      L * lam ^ 2 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| /
        (min θ (1 - θ)) ^ ((1 : ℝ) / 3) →
      (if v = 0 then 0 else θ ^ ((1 : ℝ) / 3) * Real.sqrt (v / θ) *
        (lam + b * (Real.log (1 + (N * θ) ^ ((1 : ℝ) / 3) *
          |Real.log (v / θ)|)) ^ ((2 : ℝ) / 3))) +
      (if 1 - v = 0 then 0 else (1 - θ) ^ ((1 : ℝ) / 3) *
        Real.sqrt ((1 - v) / (1 - θ)) *
        (lam + b * (Real.log (1 + (N * (1 - θ)) ^ ((1 : ℝ) / 3) *
          |Real.log ((1 - v) / (1 - θ))|)) ^ ((2 : ℝ) / 3))) + 2 * lam <
      N ^ ((2 : ℝ) / 3) * ((Real.sqrt v - Real.sqrt θ) ^ 2 +
        (Real.sqrt (1 - v) - Real.sqrt (1 - θ)) ^ 2))
    (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hfar : L * lam ^ 2 ≤ (p + q) ^ ((1 : ℝ) / 3) * |v - p / (p + q)| /
      (min (p / (p + q)) (1 - p / (p + q))) ^ ((1 : ℝ) / 3)) :
    f (D.toNNReal * v.toNNReal) + g (D.toNNReal * (1 - v).toNNReal) <
      f (D.toNNReal * (p / (p + q)).toNNReal) +
        g (D.toNNReal * (1 - p / (p + q)).toNNReal) := by
  -- The row counts supply the hypotheses of the separation theorem.
  obtain ⟨hN, hθ, hθ1, hscale⟩ := brownian_slice_row_guards p q hp hq
  have hs := hsep (p + q) (p / (p + q)) v lam hN hθ hθ1 hv hscale hlam hfar
  -- Normalize the two physical estimates and use strict separation.
  have hn := brownian_slice_normalization p q D b lam f g hp hq hD hb hlam hphysical v hv
  dsimp only at hn
  have hfactor : 0 < (p + q) ^ ((1 : ℝ) / 6) / Real.sqrt D := by
    exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.2 hD)
  have hneg : (p + q) ^ ((1 : ℝ) / 6) / Real.sqrt D *
      ((f (D.toNNReal * v.toNNReal) + g (D.toNNReal * (1 - v).toNNReal)) -
       (f (D.toNNReal * (p / (p + q)).toNNReal) +
        g (D.toNNReal * (1 - p / (p + q)).toNNReal))) < 0 := by
    linarith only [hn, hs]
  have hdiff : (f (D.toNNReal * v.toNNReal) + g (D.toNNReal * (1 - v).toNNReal)) -
      (f (D.toNNReal * (p / (p + q)).toNNReal) +
        g (D.toNNReal * (1 - p / (p + q)).toNNReal)) < 0 := by
    by_contra h
    exact (not_lt_of_ge (mul_nonneg hfactor.le (le_of_not_gt h))) hneg
  linarith only [hdiff]

/-- The radius conversion used with `brownian_slice_strict_separation` is
valid for every positive total count and fraction. -/
private theorem slice_radius_threshold (N η m x : ℝ) (hN : 0 < N) (hη : 0 < η)
    (hx : m * η ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3) < x) :
    m ≤ N ^ ((1 : ℝ) / 3) * x / η ^ ((1 : ℝ) / 3) := by
  -- Multiply by the two strictly positive cube-root scales.
  have hn := Real.rpow_pos_of_pos hN ((1 : ℝ) / 3)
  have he := Real.rpow_pos_of_pos hη ((1 : ℝ) / 3)
  apply (le_div_iff₀ he).2
  have hh := (div_lt_iff₀ hn).1 hx
  nlinarith only [hh]

/-- The reference events from `brownian_slice_reference_bounds` exclude every
maximizer beyond the quadratic separation radius. -/
private theorem slice_quadratic_tail :
    ∃ K c L : ℝ, 0 < K ∧ 0 < c ∧ 1 ≤ L ∧
    ∀ (p q : ℕ+) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (ℓ j : ℤ) (A C : ℝ) (D : ℝ≥0), 0 < D →
    ∀ (Pp : Measure (StationaryOCY.LastPassageModel p.val)) [IsProbabilityMeasure Pp],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Pp) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) Pp →
    ∀ (Pq : Measure (StationaryOCY.LastPassageModel q.val)) [IsProbabilityMeasure Pq],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Pq) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel q.val => M.val i) Pq →
    ∀ lam : ℝ, 1 ≤ lam →
      let N : ℝ := p.val + q.val
      let θ := (p.val : ℝ) / N
      let r := (L * lam ^ 2) * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) /
        N ^ ((1 : ℝ) / 3)
      μ.real {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |v - θ| ∧
        ∀ w ∈ Set.Icc (0 : ℝ) 1,
          prefixSliceValue B p ℓ A (D * w.toNNReal) ω +
            suffixSliceValue B q j C (D * (1 - w).toNNReal) ω ≤
          prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
            suffixSliceValue B q j C (D * (1 - v).toNNReal) ω} ≤
      K * Real.exp (-c * lam ^ ((3 : ℝ) / 2)) := by
  -- Fix both reference and separation witnesses before all slice parameters.
  obtain ⟨K, c, b, hK, hc, hb, href⟩ := brownian_slice_reference_bounds
  obtain ⟨L, hL, hsep⟩ := brownian_slice_strict_separation b hb.le
  refine ⟨2 * K, c, L, by positivity, hc, hL, ?_⟩
  intro p q Ω _ μ _ B hB hind ℓ j A C D hD Pp _ hPp hPpi Pq _ hPq hPqi lam hlam
  let N : ℝ := p.val + q.val
  let θ : ℝ := (p.val : ℝ) / N
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.pos
  have hq : (1 : ℝ) ≤ q.val := by exact_mod_cast q.pos
  obtain ⟨hN, hθ, hθ1, hscale⟩ := brownian_slice_row_guards _ _ hp hq
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hη : 0 < min θ (1 - θ) := lt_min hθ (by linarith)
  let Tp : ℝ≥0 := ((D : ℝ) * θ).toNNReal
  let Tq : ℝ≥0 := ((D : ℝ) * (1 - θ)).toNNReal
  have hTp : 0 < Tp := by
    apply NNReal.coe_pos.mp
    simp only [Tp]
    positivity
  have hTq : 0 < Tq := by
    apply NNReal.coe_pos.mp
    simp only [Tq]
    positivity
  obtain ⟨extra, hexp, hexq⟩ := slice_unused_row p q ℓ j
  -- The same extra row serves both marginal laws; no independence of events is used.
  obtain ⟨Gp, _, hGpt, hGp⟩ :=
    (href p Tp hTp μ B hB hind ℓ j extra A C Pp hPp hPpi lam hlam).1 hexp
  obtain ⟨Gq, _, hGqt, hGq⟩ :=
    (href q Tq hTq μ B hB hind ℓ j extra A C Pq hPq hPqi lam hlam).2 hexq
  have hsub : {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1,
      (L * lam ^ 2) * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3) < |v - θ| ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1,
        prefixSliceValue B p ℓ A (D * w.toNNReal) ω +
          suffixSliceValue B q j C (D * (1 - w).toNNReal) ω ≤
        prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
          suffixSliceValue B q j C (D * (1 - v).toNNReal) ω} ⊆ Gpᶜ ∪ Gqᶜ := by
    intro ω ⟨v, hv, hfar, hmax⟩
    by_contra hbad
    have hgood : ω ∈ Gp ∧ ω ∈ Gq := by
      simpa only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] using hbad
    have hωp : ω ∈ Gp := hgood.1
    have hωq : ω ∈ Gq := hgood.2
    -- Supply the physical anchor, upper barrier, and zero-duration facts.
    have hphysical : ∀ (k β : ℝ) (h : ℝ≥0 → ℝ),
        ((k = (p.val : ℝ) ∧ β = θ ∧ h = fun t => prefixSliceValue B p ℓ A t ω) ∨
         (k = (q.val : ℝ) ∧ β = 1 - θ ∧ h = fun t => suffixSliceValue B q j C t ω)) →
        let T := ((D : ℝ) * β).toNNReal
        h 0 = 0 ∧ h T ≥ 2 * Real.sqrt (k * (T : ℝ)) -
          Real.sqrt (T : ℝ) * k ^ (-(1 : ℝ) / 6) * lam ∧
        ∀ t : ℝ≥0, 0 < t → h t ≤ 2 * Real.sqrt (k * (t : ℝ)) +
          Real.sqrt (t : ℝ) * k ^ (-(1 : ℝ) / 6) *
            (lam + b * (Real.log (1 + k ^ ((1 : ℝ) / 3) *
              |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3)) := by
      intro k β h hh
      rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨prefixSliceValue_zero B p ℓ A ω, (hGp ω hωp).1, (hGp ω hωp).2⟩
      · exact ⟨suffixSliceValue_zero B q j C ω, (hGq ω hωq).1, (hGq ω hωq).2⟩
    have hr := slice_radius_threshold N (min θ (1 - θ)) (L * lam ^ 2) |v - θ|
      (by linarith) hη hfar
    have hlt := slice_far_not_maximal (p.val : ℝ) (q.val : ℝ) D b lam L v
      (fun t => prefixSliceValue B p ℓ A t ω) (fun t => suffixSliceValue B q j C t ω)
      hp hq hD' hb.le hlam hphysical hsep hv hr
    have hw := hmax θ ⟨hθ.le, hθ1.le⟩
    simp only [Real.toNNReal_coe] at hlt
    exact (not_lt_of_ge hw) hlt
  -- A union bound combines the two marginal failures.
  calc
    _ ≤ μ.real (Gpᶜ ∪ Gqᶜ) := measureReal_mono hsub
    _ ≤ μ.real Gpᶜ + μ.real Gqᶜ := measureReal_union_le _ _
    _ ≤ (2 * K) * Real.exp (-c * lam ^ ((3 : ℝ) / 2)) := by
      nlinarith only [hGpt, hGqt]

/-- All maximizers of the adjacent Brownian slice sum are localized, by
`brownian_slice_reference_bounds`, `brownian_slice_normalization`, and
`brownian_slice_strict_separation`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_localization :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (p q : ℕ+) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (ℓ j : ℤ) (A C : ℝ) (D : ℝ≥0), 0 < D →
    ∀ (Pp : Measure (StationaryOCY.LastPassageModel p.val)) [IsProbabilityMeasure Pp],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Pp) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) Pp →
    ∀ (Pq : Measure (StationaryOCY.LastPassageModel q.val)) [IsProbabilityMeasure Pq],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Pq) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel q.val => M.val i) Pq →
    ∀ m : ℝ, 0 < m →
      let N : ℝ := p.val + q.val
      let θ := (p.val : ℝ) / N
      let r := m * (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)
      let E := {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |v - θ| ∧
        ∀ w ∈ Set.Icc (0 : ℝ) 1,
          prefixSliceValue B p ℓ A (D * w.toNNReal) ω +
            suffixSliceValue B q j C (D * (1 - w).toNNReal) ω ≤
          prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
            suffixSliceValue B q j C (D * (1 - v).toNNReal) ω}
      NullMeasurableSet E μ ∧ μ.real E ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  obtain ⟨K, c, L, hK, hc, hL, htail⟩ := slice_quadratic_tail
  let d : ℝ := c / L ^ ((3 : ℝ) / 4)
  have hLp : 0 < L := by linarith
  have hd : 0 < d := div_pos hc (Real.rpow_pos_of_pos hLp _)
  refine ⟨max K (Real.exp (d * L ^ ((3 : ℝ) / 4))), d,
    lt_of_lt_of_le hK (le_max_left _ _), hd, ?_⟩
  intro p q Ω _ μ _ B hB hind ℓ j A C D hD Pp _ hPp hPpi Pq _ hPq hPqi m hm
  constructor
  · -- Measurability includes all maximizers and both endpoints.
    exact nullMeasurableSet_slice_max_far μ B
      (fun i => (hB i).aemeasurable_and_zero_provider.1) p q ℓ j A C _ _ D
  · -- For large m choose the barrier level whose quadratic radius is m.
    by_cases hmL : L ≤ m
    · let lam : ℝ := (m / L) ^ ((1 : ℝ) / 2)
      have hratio : 1 ≤ m / L := (le_div_iff₀ hLp).2 (by simpa using hmL)
      have hlam : 1 ≤ lam := by
        simpa only [lam, Real.one_rpow] using
          Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hratio (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hsq : L * lam ^ 2 = m := by
        have hnonneg : 0 ≤ m / L := (div_pos hm hLp).le
        have hpow : lam ^ 2 = m / L := by
          dsimp [lam]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
          norm_num
        rw [hpow]
        field_simp
      have hpow : lam ^ ((3 : ℝ) / 2) = m ^ ((3 : ℝ) / 4) / L ^ ((3 : ℝ) / 4) := by
        dsimp [lam]
        rw [← Real.rpow_mul (div_pos hm hLp).le]
        norm_num only [show (1 : ℝ) / 2 * (3 / 2) = 3 / 4 by norm_num]
        rw [Real.div_rpow hm.le hLp.le]
      have ht := htail p q μ B hB hind ℓ j A C D hD Pp hPp hPpi Pq hPq hPqi lam hlam
      dsimp only at ht ⊢
      rw [hsq, hpow] at ht
      have he : -c * (m ^ ((3 : ℝ) / 4) / L ^ ((3 : ℝ) / 4)) =
          -d * m ^ ((3 : ℝ) / 4) := by dsimp [d]; ring
      rw [he] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · -- For bounded m the probability bound one is absorbed into the prefactor.
      have hmL' : m ≤ L := le_of_not_ge hmL
      have hp := Real.rpow_le_rpow hm.le hmL' (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have he : 1 ≤ Real.exp (d * L ^ ((3 : ℝ) / 4)) *
          Real.exp (-d * m ^ ((3 : ℝ) / 4)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith only [hp, hd]
      exact measureReal_le_one.trans (he.trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.exp_pos _).le))

end PathLaws.DL
end
