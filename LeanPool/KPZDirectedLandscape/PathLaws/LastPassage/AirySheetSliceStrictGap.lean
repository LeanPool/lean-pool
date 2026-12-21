/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceNormalization
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceSeparation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReference
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicSeamTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointRowLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTimeTailEstimates

/-! Quantitative separation for adjacent Brownian slices. -/

@[expose] public section

namespace PathLaws.DL

/-- The physical bounds of `brownian_slice_normalization`, together with
`brownian_slice_strict_separation` at the next level, give a gap of two
in the common normalization, including zero-duration endpoints. -/
theorem brownian_slice_normalized_strict_gap (p q D b m : ℝ) (f g : NNReal → ℝ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hD : 0 < D) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hphysical : ∀ (k β : ℝ) (h : NNReal → ℝ),
      ((k = p ∧ β = p / (p + q) ∧ h = f) ∨
       (k = q ∧ β = 1 - p / (p + q) ∧ h = g)) →
      let T := (D * β).toNNReal
      h 0 = 0 ∧
      h T ≥ 2 * Real.sqrt (k * (T : ℝ)) -
        Real.sqrt (T : ℝ) * k ^ (-(1 : ℝ) / 6) * m ∧
      ∀ t : NNReal, 0 < t →
        h t ≤ 2 * Real.sqrt (k * (t : ℝ)) +
          Real.sqrt (t : ℝ) * k ^ (-(1 : ℝ) / 6) *
            (m + b * (Real.log (1 + k ^ ((1 : ℝ) / 3) *
              |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3)))
    (K : ℝ) (hK : ∀ N θ v lam : ℝ, 1 ≤ N → 0 < θ → θ < 1 →
      v ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ N * min θ (1 - θ) → 1 ≤ lam →
      K * lam ^ 2 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| /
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
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hfar : K * (m + 1) ^ 2 ≤ (p + q) ^ ((1 : ℝ) / 3) *
      |v - p / (p + q)| / (min (p / (p + q)) (1 - p / (p + q))) ^ ((1 : ℝ) / 3)) :
    ((p + q) ^ ((1 : ℝ) / 6) / Real.sqrt D) *
      ((f (D.toNNReal * v.toNNReal) + g (D.toNNReal * (1 - v).toNNReal)) -
       (f (D.toNNReal * (p / (p + q)).toNNReal) +
        g (D.toNNReal * (1 - p / (p + q)).toNNReal))) < -2 := by
  -- Normalize the physical estimates at level m.
  have hn := brownian_slice_normalization p q D b m f g hp hq hD hb hm hphysical v hv
  obtain ⟨hN, hθ, hθ1, hscale⟩ := brownian_slice_row_guards p q hp hq
  -- Separation at level m + 1 has the same two endpoint conventions.
  have hs := hK (p + q) (p / (p + q)) v (m + 1) hN hθ hθ1 hv hscale
    (by linarith) hfar
  -- Each barrier is monotone in the level, also when its duration is zero.
  have hmono (β u : ℝ) (hβ : 0 ≤ β) :
      (if u = 0 then 0 else β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) *
        (m + b * (Real.log (1 + ((p + q) * β) ^ ((1 : ℝ) / 3) *
          |Real.log (u / β)|)) ^ ((2 : ℝ) / 3))) ≤
      (if u = 0 then 0 else β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) *
        (m + 1 + b * (Real.log (1 + ((p + q) * β) ^ ((1 : ℝ) / 3) *
          |Real.log (u / β)|)) ^ ((2 : ℝ) / 3))) := by
    split_ifs
    · exact le_rfl
    · have hc : 0 ≤ β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) :=
        mul_nonneg (Real.rpow_nonneg hβ _) (Real.sqrt_nonneg _)
      nlinarith
  have h₁ := hmono (p / (p + q)) v hθ.le
  have h₂ := hmono (1 - p / (p + q)) (1 - v) (by linarith)
  dsimp only at hn
  linarith


open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The reference events of `brownian_slice_reference_bounds` yield a common
null-measurable good set on which `brownian_slice_normalized_strict_gap` holds
uniformly, including zero-duration endpoints. -/
theorem brownian_slice_strict_gap_good_set :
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
    ∀ m : ℝ, 1 ≤ m →
      let N : ℝ := p.val + q.val
      let θ := (p.val : ℝ) / N
      ∃ G : Set Ω, NullMeasurableSet G μ ∧
        μ.real Gᶜ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) ∧
        ∀ ω ∈ G, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          L * (m + 1) ^ 2 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| /
            (min θ (1 - θ)) ^ ((1 : ℝ) / 3) →
          (N ^ ((1 : ℝ) / 6) / Real.sqrt (D : ℝ)) *
            ((prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
              suffixSliceValue B q j C (D * (1 - v).toNNReal) ω) -
             (prefixSliceValue B p ℓ A (D * θ.toNNReal) ω +
              suffixSliceValue B q j C (D * (1 - θ).toNNReal) ω)) < -2 := by
  obtain ⟨K, c, b, hK, hc, hb, href⟩ := brownian_slice_reference_bounds
  obtain ⟨L, hL, hsep⟩ := brownian_slice_strict_separation b hb.le
  refine ⟨2 * K, c, L, by positivity, hc, hL, ?_⟩
  intro p q Ω _ μ _ B hB hind ℓ j A C D hD Pp _ hPp hPpi Pq _ hPq hPqi m hm
  let N : ℝ := p.val + q.val
  let θ : ℝ := (p.val : ℝ) / N
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.pos
  have hq : (1 : ℝ) ≤ q.val := by exact_mod_cast q.pos
  obtain ⟨_, hθ, hθ1, _⟩ := brownian_slice_row_guards _ _ hp hq
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  let Tp : ℝ≥0 := ((D : ℝ) * θ).toNNReal
  let Tq : ℝ≥0 := ((D : ℝ) * (1 - θ)).toNNReal
  have hTp : 0 < Tp := by apply NNReal.coe_pos.mp; simp only [Tp]; positivity
  have hTq : 0 < Tq := by apply NNReal.coe_pos.mp; simp only [Tq]; positivity
  -- An unused row permits both marginal law transfers.
  let extra : ℤ := max ℓ (j + q.val) + 1
  have hexp : ∀ i : Fin p.val, extra ≠ ℓ - (i.val : ℤ) := by
    intro i h
    have hi : (0 : ℤ) ≤ i.val := by exact_mod_cast Nat.zero_le i.val
    have hh := le_max_left ℓ (j + q.val)
    dsimp [extra] at h
    omega
  have hexq : ∀ i : Fin q.val, extra ≠ j + (i.val : ℤ) := by
    intro i h
    have hi : (i.val : ℤ) < q.val := by exact_mod_cast i.isLt
    have hh := le_max_right ℓ (j + q.val)
    dsimp [extra] at h
    omega
  obtain ⟨Gp, hGpm, hGpt, hGp⟩ :=
    (href p Tp hTp μ B hB hind ℓ j extra A C Pp hPp hPpi m hm).1 hexp
  obtain ⟨Gq, hGqm, hGqt, hGq⟩ :=
    (href q Tq hTq μ B hB hind ℓ j extra A C Pq hPq hPqi m hm).2 hexq
  refine ⟨Gp ∩ Gq, hGpm.inter hGqm, ?_, ?_⟩
  · -- The union bound needs no independence between the reference events.
    rw [Set.compl_inter]
    calc
      μ.real (Gpᶜ ∪ Gqᶜ) ≤ μ.real Gpᶜ + μ.real Gqᶜ := measureReal_union_le _ _
      _ ≤ (2 * K) * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by nlinarith only [hGpt, hGqt]
  · intro ω hω v hv hfar
    -- The reference bounds and the exact zero values form the physical input.
    have hphysical : ∀ (k β : ℝ) (h : ℝ≥0 → ℝ),
        ((k = (p.val : ℝ) ∧ β = θ ∧ h = fun t => prefixSliceValue B p ℓ A t ω) ∨
         (k = (q.val : ℝ) ∧ β = 1 - θ ∧ h = fun t => suffixSliceValue B q j C t ω)) →
        let T := ((D : ℝ) * β).toNNReal
        h 0 = 0 ∧ h T ≥ 2 * Real.sqrt (k * (T : ℝ)) -
          Real.sqrt (T : ℝ) * k ^ (-(1 : ℝ) / 6) * m ∧
        ∀ t : ℝ≥0, 0 < t → h t ≤ 2 * Real.sqrt (k * (t : ℝ)) +
          Real.sqrt (t : ℝ) * k ^ (-(1 : ℝ) / 6) *
            (m + b * (Real.log (1 + k ^ ((1 : ℝ) / 3) *
              |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3)) := by
      intro k β h hh
      rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨prefixSliceValue_zero B p ℓ A ω, (hGp ω hω.1).1, (hGp ω hω.1).2⟩
      · exact ⟨suffixSliceValue_zero B q j C ω, (hGq ω hω.2).1, (hGq ω hω.2).2⟩
    have hg := brownian_slice_normalized_strict_gap p.val q.val D b m
      (fun t => prefixSliceValue B p ℓ A t ω) (fun t => suffixSliceValue B q j C t ω)
      hp hq hD' hb.le hm hphysical L hsep v hv hfar
    simpa only [Real.toNNReal_coe] using hg

/-- On the diagonal in DOV Proposition 9.2, the field difference equals the
normalized difference of adjacent slices, by `disjoint_row_pair_affine_fields`
and `adjacent_cut_normalized_readout`. -/
theorem diagonal_field_slice_difference {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (a b : ℕ) (x w : ℝ) (ω : Ω)
    (hleft : 2 * x * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3))
    (hright : (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      1 + 2 * x * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3)) :
    let N : ℝ := a + b + 2
    let θ : ℝ := (a + 1) / N
    let ρ : ℝ := (b + 1) / N
    let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
    let p : ℕ+ := ⟨a + 1, by omega⟩
    let q : ℕ+ := ⟨b + 1, by omega⟩
    let j : ℤ := -((a + b + 1 : ℕ) : ℤ)
    let f : RowProfiles (a + b + 1) := fun i => B (0 - i.val) ω
    let Lrows := fun i => brownianAffinePath 0 θ (by positivity) (prefixRows (a := a) (b := b+1) f
      i)
    let Rrows := fun i => brownianAffinePath θ ρ (by positivity) (adjacentRowSuffix (a := a) (b
      := b) f i)
    let S := fun u => scaleField θ (preliminaryAirySheet Lrows) (x, u) +
      scaleField ρ (preliminaryAirySheet Rrows) (u, x)
    S w - S x = N ^ ((1 : ℝ) / 6) *
      ((prefixSliceValue B p 0 (ε * x) (1 * (θ + ε * (w - x)).toNNReal) ω +
        suffixSliceValue B q j (ε * x + 1) (1 * (1 - (θ + ε * (w - x))).toNNReal) ω) -
       (prefixSliceValue B p 0 (ε * x) (1 * θ.toNNReal) ω +
        suffixSliceValue B q j (ε * x + 1) (1 * (1 - θ).toNNReal) ω)) := by
  dsimp only
  let N : ℝ := a + b + 2
  let θ : ℝ := (a + 1) / N
  let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
  let A : ℝ := ε * x
  let v : ℝ := θ + ε * (w - x)
  let j : ℤ := -((a + b + 1 : ℕ) : ℤ)
  have hj : (0 : ℤ) = j + (a + b + 1 : ℕ) := by simp only [j]; ring
  -- The physical seam guards give a cut in the closed unit interval.
  have hN : 0 < N := by dsimp [N]; positivity
  have hθ : 0 < θ := by dsimp [θ, N]; positivity
  have hθ1 : θ < 1 := (div_lt_one₀ hN).2 (by dsimp [N]; linarith)
  have hcut : A + v = θ + ε * w := by dsimp [A, v]; ring
  have hA : A = 2 * x * N ^ (-(1 : ℝ) / 3) := by dsimp [A, ε]; ring
  have htime (u : ℝ) : θ + ε * u = θ + 2 * u * N ^ (-(1 : ℝ) / 3) := by
    dsimp [ε]
    ring
  have hwleft : A ≤ A + v := by rw [hcut, htime, hA]; exact hleft
  have hwright : A + v ≤ 1 + A := by rw [hcut, htime, hA]; exact hright
  have hv : v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hwleft], by linarith only [hwright]⟩
  have hc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.le, hθ1.le⟩
  have hleftx : 2 * x * N ^ (-(1 : ℝ) / 3) ≤ θ + 2 * x * N ^ (-(1 : ℝ) / 3) :=
    le_add_of_nonneg_left hθ.le
  have hrightx : θ + 2 * x * N ^ (-(1 : ℝ) / 3) ≤ 1 + 2 * x * N ^ (-(1 : ℝ) / 3) :=
    add_le_add_left hθ1.le _
  -- Match the typed intervals in the combined readout to the affine field intervals.
  let f : RowProfiles (a + b + 1) := fun i => B (0 - i.val) ω
  let p : ℕ+ := ⟨a + 1, by omega⟩
  let q : ℕ+ := ⟨b + 1, by omega⟩
  have hread (u s : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (hs : A + u = θ + 2 * s * N ^ (-(1 : ℝ) / 3))
      (hl : 2 * x * N ^ (-(1 : ℝ) / 3) ≤ θ + 2 * s * N ^ (-(1 : ℝ) / 3))
      (hr : θ + 2 * s * N ^ (-(1 : ℝ) / 3) ≤ 1 + 2 * x * N ^ (-(1 : ℝ) / 3)) :
      lastPassage (prefixRows (a := a) (b := b + 1) f)
        ⟨(2 * x * N ^ (-(1 : ℝ) / 3), θ + 2 * s * N ^ (-(1 : ℝ) / 3)), hl⟩ +
      lastPassage (adjacentRowSuffix (a := a) (b := b) f)
        ⟨(θ + 2 * s * N ^ (-(1 : ℝ) / 3), 1 + 2 * x * N ^ (-(1 : ℝ) / 3)), hr⟩ =
      prefixSliceValue B p 0 A (1 * u.toNNReal) ω +
        suffixSliceValue B q j (A + 1) (1 * (1 - u).toNNReal) ω := by
    let xy : TimeInterval := ⟨(A, A + 1), le_add_of_nonneg_right zero_le_one⟩
    let z : Set.Icc xy.val.1 xy.val.2 :=
      ⟨A + u, by simpa only [add_zero] using add_le_add_right hu.1 A,
        add_le_add_right hu.2 A⟩
    have hp : xy.leftOfSeam z =
        ⟨(2 * x * N ^ (-(1 : ℝ) / 3), θ + 2 * s * N ^ (-(1 : ℝ) / 3)), hl⟩ :=
      Subtype.ext (Prod.ext hA hs)
    have hq : xy.rightOfSeam z =
        ⟨(θ + 2 * s * N ^ (-(1 : ℝ) / 3), 1 + 2 * x * N ^ (-(1 : ℝ) / 3)), hr⟩ :=
      Subtype.ext (Prod.ext hs ((add_comm A 1).trans (congrArg (1 + ·) hA)))
    have h := adjacent_cut_normalized_readout B a b 0 j hj A 1 u hu ω
    simp only [NNReal.coe_one, one_mul] at h ⊢
    change lastPassage (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) +
      lastPassage (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) = _ at h
    rwa [hp, hq] at h
  -- Apply the pair identity at the seam and the anchor with the same endpoints.
  have hw := hread v w hv (hcut.trans (htime w)) hleft hright
  have hx := hread θ x hc (by rw [hA, add_comm]) hleftx hrightx
  have fw := disjoint_row_pair_affine_fields (a := a) (b := b) f x w x hleft hright
  have fx := disjoint_row_pair_affine_fields (a := a) (b := b) f x x x hleftx hrightx
  dsimp only at fw fx
  rw [← fw, ← fx, hw, hx]
  -- Both centering terms cancel in the difference.
  ring

/-- An auxiliary finite strengthening of the seam localization in DOV
Proposition 9.2 (lines 2315–2323). The comparison uses the diagonal seam `x`
as its anchor. The level-`m` bounds and level-`(m+1)` separation leave a
two-unit gap outside a row-uniform window for later closed-event transfer.
The failure bound is inherited from `brownian_slice_strict_gap_good_set`
via `diagonal_field_slice_difference`. -/
theorem brownian_diagonal_field_strict_gap_good_set :
    ∃ K c L : ℝ, 0 < K ∧ 0 < c ∧ 1 ≤ L ∧
    ∀ (a b : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (x m : ℝ), 1 ≤ m →
      let N : ℝ := a + b + 2
      let θ : ℝ := (a + 1) / N
      let ρ : ℝ := (b + 1) / N
      let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
      ∃ G : Set Ω, NullMeasurableSet G μ ∧
        μ.real Gᶜ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) ∧
        ∀ ω ∈ G,
          let f : RowProfiles (a + b + 1) := fun i => B (0 - i.val) ω
          let Lrows := fun i => brownianAffinePath 0 θ (by positivity)
            (prefixRows (a := a) (b := b + 1) f i)
          let Rrows := fun i => brownianAffinePath θ ρ (by positivity)
            (adjacentRowSuffix (a := a) (b := b) f i)
          let S := fun u => scaleField θ (preliminaryAirySheet Lrows) (x, u) +
            scaleField ρ (preliminaryAirySheet Rrows) (u, x)
          ∀ w : ℝ, ε * x ≤ θ + ε * w → θ + ε * w ≤ 1 + ε * x →
            L * (m + 1) ^ 2 < |w - x| → S w + 2 ≤ S x := by
  obtain ⟨K, c, L, hK, hc, hL, hgap⟩ := brownian_slice_strict_gap_good_set
  refine ⟨K, c, L, hK, hc, hL, ?_⟩
  intro a b Ω _ μ _ B hB hind x m hm
  let N : ℝ := a + b + 2
  let θ : ℝ := (a + 1) / N
  let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
  let A : ℝ := ε * x
  let p : ℕ+ := ⟨a + 1, by omega⟩
  let q : ℕ+ := ⟨b + 1, by omega⟩
  let j : ℤ := -((a + b + 1 : ℕ) : ℤ)
  -- Obtain the Brownian reference laws for the two literal row counts.
  obtain ⟨Pp, hPp, hPpB, hPpi⟩ := brownian_public_reference_model_law μ B hB hind (a + 1)
  obtain ⟨Pq, hPq, hPqB, hPqi⟩ := brownian_public_reference_model_law μ B hB hind (b + 1)
  obtain ⟨G, hGm, hGt, hG⟩ :=
    @hgap p q Ω _ μ inferInstance B hB hind 0 j A (A + 1) 1 one_pos
      Pp hPp hPpB hPpi Pq hPq hPqB hPqi m hm
  have hrows : (p.val : ℝ) + q.val = N := by
    change ((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) = (a : ℝ) + b + 2
    push_cast
    ring
  have hrowCenter : (p.val : ℝ) / ((p.val : ℝ) + q.val) = θ := by
    rw [hrows]
    change ((a + 1 : ℕ) : ℝ) / N = ((a : ℝ) + 1) / N
    rw [Nat.cast_add, Nat.cast_one]
  rw [hrowCenter, hrows] at hG
  refine ⟨G, hGm, hGt, ?_⟩
  intro ω hω
  dsimp only
  intro w hwleft hwright hfar
  change ε * x ≤ θ + ε * w at hwleft
  change θ + ε * w ≤ 1 + ε * x at hwright
  -- The closed physical interval corresponds to the closed unit interval.
  let v : ℝ := θ + ε * (w - x)
  have hcut : A + v = θ + ε * w := by dsimp [A, v]; ring
  have hl : A ≤ A + v := by rw [hcut]; exact hwleft
  have hr : A + v ≤ 1 + A := by rw [hcut]; exact hwright
  have hv : v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hl], by linarith only [hr]⟩
  -- The normalized distance is at least twice the displacement in field units.
  have hN : 0 < N := by dsimp [N]; positivity
  have hθ : 0 < θ := by dsimp [θ, N]; positivity
  have hθ1 : θ < 1 := (div_lt_one₀ hN).2 (by dsimp [N]; linarith)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hscale : N ^ ((1 : ℝ) / 3) * ε = 2 := by
    calc
      N ^ ((1 : ℝ) / 3) * ε =
          2 * (N ^ ((1 : ℝ) / 3) * N ^ (-(1 : ℝ) / 3)) := by dsimp [ε]; ring
      _ = 2 := by rw [← Real.rpow_add hN]; norm_num
  have habs : N ^ ((1 : ℝ) / 3) * |v - θ| = 2 * |w - x| := by
    have hd : v - θ = ε * (w - x) := by dsimp [v]; ring
    rw [hd, abs_mul, abs_of_pos hε, ← mul_assoc, hscale]
  have hmin : 0 < min θ (1 - θ) := lt_min hθ (sub_pos.mpr hθ1)
  have hden : 0 < (min θ (1 - θ)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hmin _
  have hden1 : (min θ (1 - θ)) ^ ((1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one hmin.le ((min_le_left _ _).trans hθ1.le) (by norm_num)
  have hwindow : L * (m + 1) ^ 2 ≤
      N ^ ((1 : ℝ) / 3) * |v - θ| / (min θ (1 - θ)) ^ ((1 : ℝ) / 3) := by
    calc
      L * (m + 1) ^ 2 ≤ 2 * |w - x| := by linarith only [hfar, abs_nonneg (w - x)]
      _ = N ^ ((1 : ℝ) / 3) * |v - θ| / 1 := by rw [div_one, habs]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden hden1
  -- The duration-one gap transfers to the diagonal field at the same anchor.
  have htime (u : ℝ) : ε * u = 2 * u * N ^ (-(1 : ℝ) / 3) := by dsimp [ε]; ring
  have hdiff := diagonal_field_slice_difference B a b x w ω
    (by simpa only [htime] using hwleft) (by simpa only [htime] using hwright)
  have hs := hG ω hω v hv hwindow
  dsimp only at hdiff
  simp only [NNReal.coe_one, Real.sqrt_one, div_one] at hs
  rw [← hdiff] at hs
  linarith only [hs]

end PathLaws.DL
end
