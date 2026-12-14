/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toru Tanaka, The-Anh Vu-Le
-/

/-
Modified from Toru Tanaka's MIT-licensed planar-opaque-set-bounds,
commit e8b63244eae652bdfc34d297c5c00a1f73c2118e.
The original copyright and permission notice follows.

MIT License

Copyright (c) 2026 Toru Tanaka

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module


public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import LeanPool.OpaqueSets.External.Tanaka.TrigBounds
public import LeanPool.OpaqueSets.External.Tanaka.ChallengeDefs

/-!
# Definitions for Planar Opaque Sets (Barriers)

This file defines planar opaque sets (barriers) on `E2 := EuclideanSpace ℝ (Fin 2)`.
Following the rectifiable-curve barrier framework of Kawamura–Moriyama–Otachi–Pach (2019),
Izumi (2016), Dumitrescu–Jiang (2014), and Kiderlen–Pausinger (2026), a `RectifiableBarrier K`
is a countable family of continuous curves `γ_n : [0, 1] → ℝ²` whose union intersects every
affine line meeting `K`, measured by its parametrized total Euclidean arc length
`B.length := ∑' n, eVariationOn (γ_n) (Icc 0 1) ∈ ℝ≥0∞` (finite or `⊤`; overlaps between curves
are counted with multiplicity, and if `B.length = ⊤` every finite lower bound holds trivially).

We also provide:
* `isOpaque_iff_affineLine`: equivalence between projection coverage `IsOpaque K B` and meeting
  every 1-dimensional affine line in `ℝ²` that intersects `K`.
* The three canonical planar convex bodies: `unitSquare`, `unitDisk`, and
  `unitEquilateralTriangle`.
* Finite segment lists `Seg` and the `AlmostOpaque K F η` abstraction used by the shared
  Crofton and crossing engine.
-/


@[expose] public section

namespace PlanarOpaqueSets

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

@[simp] lemma mkE2_zero (x y : ℝ) : (mkE2 x y) 0 = x := rfl
@[simp] lemma mkE2_one (x y : ℝ) : (mkE2 x y) 1 = y := rfl

lemma mkE2_eta (p : E2) : mkE2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

lemma norm_sq_eq (p : E2) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq (p q : E2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

lemma inner_eq (p q : E2) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Unit vector at angle `α`. -/
noncomputable def dirVec (α : ℝ) : E2 :=
  mkE2 (Real.cos α) (Real.sin α)

lemma norm_dirVec (α : ℝ) : ‖dirVec α‖ = 1 := by
  have hsq : ‖dirVec α‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp [dirVec, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (dirVec α)]

lemma proj_eq_inner (α : ℝ) (p : E2) : proj α p = inner ℝ p (dirVec α) := by
  rw [inner_eq, proj, dirVec, mkE2_zero, mkE2_one]

lemma proj_add (α : ℝ) (p q : E2) : proj α (p + q) = proj α p + proj α q := by
  simp only [proj, PiLp.add_apply]; ring

lemma proj_sub (α : ℝ) (p q : E2) : proj α (p - q) = proj α p - proj α q := by
  simp only [proj, PiLp.sub_apply]; ring

lemma proj_smul (α c : ℝ) (p : E2) : proj α (c • p) = c * proj α p := by
  simp only [proj, PiLp.smul_apply, smul_eq_mul]; ring

lemma abs_proj_le_norm (α : ℝ) (p : E2) : |proj α p| ≤ ‖p‖ := by
  rw [proj_eq_inner]
  calc
    |inner ℝ p (dirVec α)| ≤ ‖p‖ * ‖dirVec α‖ := abs_real_inner_le_norm p (dirVec α)
    _ = ‖p‖ := by rw [norm_dirVec, mul_one]

lemma abs_proj_sub_le (α β : ℝ) (p : E2) : |proj α p - proj β p| ≤ ‖p‖ * |α - β| := by
  have hdiff : proj α p - proj β p = inner ℝ p (dirVec α - dirVec β) := by
    rw [proj_eq_inner, proj_eq_inner, inner_sub_right]
  rw [hdiff]
  have hnorm : ‖dirVec α - dirVec β‖ ≤ |α - β| := by
    have hsq : ‖dirVec α - dirVec β‖ ^ 2 ≤ (α - β) ^ 2 := by
      rw [norm_sq_eq]
      have hc : (dirVec α - dirVec β) 0 = Real.cos α - Real.cos β := rfl
      have hs : (dirVec α - dirVec β) 1 = Real.sin α - Real.sin β := rfl
      rw [hc, hs]
      have htrig : (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
          4 * Real.sin ((α - β) / 2) ^ 2 := by
        have h1 : Real.cos α - Real.cos β =
            -2 * Real.sin ((α + β) / 2) * Real.sin ((α - β) / 2) :=
          Real.cos_sub_cos α β
        have h2 : Real.sin α - Real.sin β =
            2 * Real.sin ((α - β) / 2) * Real.cos ((α + β) / 2) :=
          Real.sin_sub_sin α β
        rw [h1, h2]
        have hcs := Real.sin_sq_add_cos_sq ((α + β) / 2)
        nlinarith
      rw [htrig]
      have hsin : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := by
        set u := (α - β) / 2
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu, abs_le]
          constructor
          · by_cases h1u : u ≤ 1
            · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith [Real.two_le_pi])]
            · linarith [Real.neg_one_le_sin u]
          · exact sin_le_self_of_nonneg hu
        · rw [abs_of_nonpos hu, abs_le]
          have hpos : 0 ≤ -u := by linarith
          have hle : Real.sin (-u) ≤ -u := sin_le_self_of_nonneg hpos
          rw [Real.sin_neg] at hle
          constructor
          · linarith
          · by_cases h1u : -u ≤ 1
            · have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [Real.two_le_pi])
              rw [Real.sin_neg] at hnn
              linarith
            · linarith [Real.sin_le_one u]
      have hsin2 : Real.sin ((α - β) / 2) ^ 2 ≤ ((α - β) / 2) ^ 2 := by
        nlinarith [sq_abs (Real.sin ((α - β) / 2)), sq_abs ((α - β) / 2),
          abs_nonneg (Real.sin ((α - β) / 2))]
      linarith
    have hnn : 0 ≤ ‖dirVec α - dirVec β‖ := norm_nonneg _
    nlinarith [sq_abs (α - β), abs_nonneg (α - β)]
  calc
    |inner ℝ p (dirVec α - dirVec β)| ≤ ‖p‖ * ‖dirVec α - dirVec β‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖p‖ * |α - β| := mul_le_mul_of_nonneg_left hnorm (norm_nonneg p)

lemma lipschitzWith_proj (p : E2) : LipschitzWith ‖p‖₊ (fun α => proj α p) := by
  refine LipschitzWith.of_dist_le_mul fun α β => ?_
  simpa [Real.dist_eq] using abs_proj_sub_le α β p

lemma continuous_proj (α : ℝ) : Continuous (proj α) := by
  unfold proj
  fun_prop

lemma isOpaque_iff_image_subset (K B : Set E2) :
    IsOpaque K B ↔ ∀ α : ℝ, proj α '' K ⊆ proj α '' B := by
  constructor
  · intro h α t ⟨p, hp, hpt⟩
    exact h α t ⟨p, hp, hpt⟩
  · intro h α t ⟨p, hp, hpt⟩
    exact h α ⟨p, hp, hpt⟩

lemma isOpaque_mono {K B₁ B₂ : Set E2} (h : IsOpaque K B₁) (hsub : B₁ ⊆ B₂) :
    IsOpaque K B₂ := by
  intro α t ⟨p, hp, hpt⟩
  obtain ⟨q, hq, hqt⟩ := h α t ⟨p, hp, hpt⟩
  exact ⟨q, hsub hq, hqt⟩

/-- Equivalence between `IsOpaque K B` and meeting every 1-dimensional affine subspace (line)
in `E2` that intersects `K`. -/
theorem isOpaque_iff_affineLine (K B : Set E2) :
    IsOpaque K B ↔
      ∀ (L : AffineSubspace ℝ E2), Module.finrank ℝ L.direction = 1 →
        (K ∩ (L : Set E2)).Nonempty → (B ∩ (L : Set E2)).Nonempty := by
  constructor
  · intro hOp L hdim ⟨p, hpK, hpL⟩
    have hne_dir : ∃ v ∈ L.direction, v ≠ 0 := by
      by_contra hall
      push Not at hall
      have hbot : L.direction = ⊥ := by
        ext v
        simp only [Submodule.mem_bot]
        exact ⟨hall v, fun hv => hv ▸ Submodule.zero_mem _⟩
      rw [hbot, finrank_bot] at hdim
      norm_num at hdim
    obtain ⟨v, hvL, hv0⟩ := hne_dir
    let n : E2 := mkE2 (-v 1) (v 0)
    have hn0 : n ≠ 0 := by
      intro h0
      apply hv0
      ext i
      fin_cases i
      · have := congrArg (fun x : E2 => x 1) h0
        simpa [n] using this
      · have := congrArg (fun x : E2 => x 0) h0
        simpa [n] using neg_eq_zero.mp this
    let z : ℂ := ⟨n 0, n 1⟩
    have hz0 : z ≠ 0 := by
      intro h0
      apply hn0
      ext i
      fin_cases i
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0
    let α : ℝ := Complex.arg z
    have hznorm : ‖z‖ = ‖n‖ := by
      have hsq : ‖z‖ ^ 2 = ‖n‖ ^ 2 := by
        rw [norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
        simp [z, sq]
      nlinarith [norm_nonneg z, norm_nonneg n]
    have hdir : n = ‖n‖ • dirVec α := by
      have hzpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      ext i
      fin_cases i
      · change n 0 = ‖n‖ * Real.cos α
        rw [← hznorm, Complex.cos_arg hz0]
        change z.re = ‖z‖ * (z.re / ‖z‖)
        field_simp [hzpos]
      · change n 1 = ‖n‖ * Real.sin α
        rw [← hznorm, Complex.sin_arg]
        change z.im = ‖z‖ * (z.im / ‖z‖)
        field_simp [hzpos]
    obtain ⟨q, hqB, hqproj⟩ := hOp α (proj α p) ⟨p, hpK, rfl⟩
    refine ⟨q, hqB, ?_⟩
    have hperp : inner ℝ (q - p) n = 0 := by
      rw [hdir, inner_smul_right, ← proj_eq_inner, proj_sub, hqproj, sub_self, mul_zero]
    have hdet : (q 0 - p 0) * (-v 1) + (q 1 - p 1) * (v 0) = 0 := by
      simpa [inner_eq, n, PiLp.sub_apply] using hperp
    have hcol : ∃ c : ℝ, q - p = c • v := by
      by_cases hv0_ne : v 0 ≠ 0
      · refine ⟨(q 0 - p 0) / v 0, ?_⟩
        ext i
        fin_cases i
        · change q 0 - p 0 = (q 0 - p 0) / v 0 * v 0
          field_simp [hv0_ne]
        · change q 1 - p 1 = (q 0 - p 0) / v 0 * v 1
          field_simp [hv0_ne]
          linarith
      · push Not at hv0_ne
        have hv1_ne : v 1 ≠ 0 := by
          intro hv1
          apply hv0
          ext i
          fin_cases i <;> assumption
        refine ⟨(q 1 - p 1) / v 1, ?_⟩
        ext i
        fin_cases i
        · change q 0 - p 0 = (q 1 - p 1) / v 1 * v 0
          rw [hv0_ne, mul_zero]
          have : (q 0 - p 0) * (-v 1) = 0 := by rw [hv0_ne, mul_zero, add_zero] at hdet; exact hdet
          rcases mul_eq_zero.mp this with hq0 | hv1'
          · exact hq0
          · exact absurd (neg_eq_zero.mp hv1') hv1_ne
        · change q 1 - p 1 = (q 1 - p 1) / v 1 * v 1
          field_simp [hv1_ne]
    obtain ⟨c, hc⟩ := hcol
    have hmem : q -ᵥ p ∈ L.direction := by
      rw [vsub_eq_sub, hc]
      exact L.direction.smul_mem c hvL
    exact AffineSubspace.vadd_mem_of_mem_direction hmem hpL |> fun h => by
      simpa [vsub_vadd] using h
  · intro hLine α t ⟨p, hpK, hpt⟩
    let d : E2 := mkE2 (-Real.sin α) (Real.cos α)
    have hd0 : d ≠ 0 := by
      intro h0
      have h1 : Real.cos α = 0 := by simpa [d] using congrArg (fun x : E2 => x 1) h0
      have h2 : Real.sin α = 0 := by
        have := congrArg (fun x : E2 => x 0) h0
        simpa [d] using neg_eq_zero.mp this
      have := Real.cos_sq_add_sin_sq α
      rw [h1, h2] at this
      norm_num at this
    let L : AffineSubspace ℝ E2 := AffineSubspace.mk' p (Submodule.span ℝ {d})
    have hdim : Module.finrank ℝ L.direction = 1 := by
      rw [AffineSubspace.direction_mk', finrank_span_singleton hd0]
    have hpL : p ∈ (L : Set E2) := AffineSubspace.self_mem_mk' p _
    obtain ⟨q, hqB, hqL⟩ := hLine L hdim ⟨p, hpK, hpL⟩
    refine ⟨q, hqB, ?_⟩
    have hvsub : q -ᵥ p ∈ Submodule.span ℝ {d} := by
      simpa [L, AffineSubspace.mem_mk'] using hqL
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvsub
    have hqeq : q = p + c • d := by
      have : q - p = c • d := by simpa [vsub_eq_sub] using hc.symm
      exact eq_add_of_sub_eq' (by simpa [add_comm] using this)
    rw [hqeq, proj_add, proj_smul, hpt]
    have hpd : proj α d = 0 := by simp [proj, d]; ring
    rw [hpd, mul_zero, add_zero]

/-! ## Line segments and almost-opaque finite segment lists -/

/-- A closed line segment in `E2` with endpoints `a` and `b`. -/
structure Seg where
  /-- The initial endpoint of the segment. -/
  a : E2
  /-- The terminal endpoint of the segment. -/
  b : E2

namespace Seg

/-- Euclidean length of a line segment. -/
noncomputable def len (s : Seg) : ℝ :=
  dist s.a s.b

lemma len_nonneg (s : Seg) : 0 ≤ s.len :=
  dist_nonneg

/-- Point set of the closed segment `[a, b]`. -/
def toSet (s : Seg) : Set E2 :=
  segment ℝ s.a s.b

/-- Direction angle `θ ∈ (-π, π]` of `b - a` via `Complex.arg`. -/
noncomputable def angle (s : Seg) : ℝ :=
  Complex.arg (⟨s.b 0 - s.a 0, s.b 1 - s.a 1⟩ : ℂ)

lemma diff_zero_eq_len_mul_cos (s : Seg) :
    s.b 0 - s.a 0 = s.len * Real.cos s.angle := by
  let z : ℂ := ⟨s.b 0 - s.a 0, s.b 1 - s.a 1⟩
  have hzlen : ‖z‖ = s.len := by
    have hsq : ‖z‖ ^ 2 = s.len ^ 2 := by
      rw [len, dist_comm, dist_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp [z, sq]
    nlinarith [norm_nonneg z, s.len_nonneg]
  by_cases hz : z = 0
  · have h0 : s.b 0 - s.a 0 = 0 := congrArg Complex.re hz
    have hlen0 : s.len = 0 := by rw [← hzlen, hz, norm_zero]
    rw [h0, hlen0, zero_mul]
  · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [← hzlen, angle, Complex.cos_arg hz]
    change z.re = ‖z‖ * (z.re / ‖z‖)
    field_simp [hzn]

lemma diff_one_eq_len_mul_sin (s : Seg) :
    s.b 1 - s.a 1 = s.len * Real.sin s.angle := by
  let z : ℂ := ⟨s.b 0 - s.a 0, s.b 1 - s.a 1⟩
  have hzlen : ‖z‖ = s.len := by
    have hsq : ‖z‖ ^ 2 = s.len ^ 2 := by
      rw [len, dist_comm, dist_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp [z, sq]
    nlinarith [norm_nonneg z, s.len_nonneg]
  by_cases hz : z = 0
  · have h1 : s.b 1 - s.a 1 = 0 := congrArg Complex.im hz
    have hlen0 : s.len = 0 := by rw [← hzlen, hz, norm_zero]
    rw [h1, hlen0, zero_mul]
  · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [← hzlen, angle, Complex.sin_arg]
    change z.im = ‖z‖ * (z.im / ‖z‖)
    field_simp [hzn]

lemma proj_sub_eq (s : Seg) (α : ℝ) :
    proj α s.b - proj α s.a = s.len * Real.cos (α - s.angle) := by
  have h : proj α s.b - proj α s.a =
      (s.b 0 - s.a 0) * Real.cos α + (s.b 1 - s.a 1) * Real.sin α := by
    simp only [proj]; ring
  rw [h, diff_zero_eq_len_mul_cos, diff_one_eq_len_mul_sin, Real.cos_sub]
  ring

/-- Projection of the segment onto direction `α`, as a closed real interval. -/
noncomputable def projInterval (s : Seg) (α : ℝ) : Set ℝ :=
  Set.Icc (min (proj α s.a) (proj α s.b)) (max (proj α s.a) (proj α s.b))

lemma proj_image_toSet (s : Seg) (α : ℝ) :
    proj α '' s.toSet = s.projInterval α := by
  ext t
  simp only [toSet, segment_eq_image, mem_image, projInterval, mem_Icc]
  constructor
  · rintro ⟨p, ⟨u, ⟨hu0, hu1⟩, rfl⟩, rfl⟩
    have hproj : proj α ((1 - u) • s.a + u • s.b) =
        (1 - u) * proj α s.a + u * proj α s.b := by
      rw [proj_add, proj_smul, proj_smul]
    rw [hproj]
    have h1u : 0 ≤ 1 - u := by linarith
    constructor
    · have ha : (1 - u) * min (proj α s.a) (proj α s.b) ≤ (1 - u) * proj α s.a :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) h1u
      have hb : u * min (proj α s.a) (proj α s.b) ≤ u * proj α s.b :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hu0
      linarith
    · have ha : (1 - u) * proj α s.a ≤ (1 - u) * max (proj α s.a) (proj α s.b) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1u
      have hb : u * proj α s.b ≤ u * max (proj α s.a) (proj α s.b) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hu0
      linarith
  · rintro ⟨hmin, hmax⟩
    by_cases hEq : proj α s.a = proj α s.b
    · refine ⟨s.a, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ?_⟩
      have h1 : proj α s.a ≤ t := by simpa [hEq] using hmin
      have h2 : t ≤ proj α s.a := by simpa [hEq] using hmax
      linarith
    · let u : ℝ := (t - proj α s.a) / (proj α s.b - proj α s.a)
      have hden : proj α s.b - proj α s.a ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne hEq with hlt | hgt
        · rw [min_eq_left hlt.le] at hmin
          rw [max_eq_right hlt.le] at hmax
          constructor
          · exact div_nonneg (sub_nonneg.mpr hmin) (sub_nonneg.mpr hlt.le)
          · rw [div_le_one (sub_pos.mpr hlt)]; linarith
        · rw [min_eq_right hgt.le] at hmin
          rw [max_eq_left hgt.le] at hmax
          constructor
          · exact div_nonneg_of_nonpos (sub_nonpos.mpr hmax) (sub_nonpos.mpr hgt.le)
          · rw [div_le_one_of_neg (sub_neg.mpr hgt)]; linarith
      refine ⟨(1 - u) • s.a + u • s.b, ⟨u, hu, rfl⟩, ?_⟩
      rw [proj_add, proj_smul, proj_smul]
      dsimp only [u]
      field_simp [hden]
      ring

/-- Length of the projection of `s` onto direction `α`. -/
noncomputable def projLen (s : Seg) (α : ℝ) : ℝ :=
  |proj α s.b - proj α s.a|

lemma projLen_eq (s : Seg) (α : ℝ) :
    s.projLen α = s.len * |Real.cos (α - s.angle)| := by
  rw [projLen, proj_sub_eq, abs_mul, abs_of_nonneg s.len_nonneg]

lemma projLen_nonneg (s : Seg) (α : ℝ) : 0 ≤ s.projLen α :=
  abs_nonneg _

lemma projLen_le_len (s : Seg) (α : ℝ) : s.projLen α ≤ s.len := by
  rw [projLen_eq]
  calc
    s.len * |Real.cos (α - s.angle)| ≤ s.len * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) s.len_nonneg
    _ = s.len := mul_one _

lemma volume_projInterval (s : Seg) (α : ℝ) :
    MeasureTheory.volume (s.projInterval α) = ENNReal.ofReal (s.projLen α) := by
  rw [projInterval, Real.volume_Icc, projLen]
  congr 1
  rcases le_total (proj α s.a) (proj α s.b) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring

end Seg

/-- Total Euclidean length of a finite list of segments. -/
noncomputable def totalLen (F : List Seg) : ℝ :=
  (F.map Seg.len).sum

lemma totalLen_nonneg (F : List Seg) : 0 ≤ totalLen F := by
  induction F with
  | nil => simp [totalLen]
  | cons s tl ih =>
    simp only [totalLen, List.map_cons, List.sum_cons] at ih ⊢
    linarith [s.len_nonneg]

lemma totalLen_append (F₁ F₂ : List Seg) :
    totalLen (F₁ ++ F₂) = totalLen F₁ + totalLen F₂ := by
  simp [totalLen]

/-- Union of projections of all segments in `F` at angle `α`. -/
noncomputable def unionProj (F : List Seg) (α : ℝ) : Set ℝ :=
  ⋃ s ∈ F, s.projInterval α

lemma unionProj_nil (α : ℝ) : unionProj [] α = ∅ := by
  simp [unionProj]

lemma unionProj_cons (s : Seg) (F : List Seg) (α : ℝ) :
    unionProj (s :: F) α = s.projInterval α ∪ unionProj F α := by
  ext x
  simp [unionProj]

lemma unionProj_append (F₁ F₂ : List Seg) (α : ℝ) :
    unionProj (F₁ ++ F₂) α = unionProj F₁ α ∪ unionProj F₂ α := by
  ext x
  simp [unionProj, or_and_right, exists_or]

lemma measurableSet_unionProj (F : List Seg) (α : ℝ) :
    MeasurableSet (unionProj F α) := by
  induction F with
  | nil =>
    rw [unionProj_nil]
    exact MeasurableSet.empty
  | cons s tl ih =>
    rw [unionProj_cons]
    exact measurableSet_Icc.union ih

/-- A finite list of segments `F` is `η`-almost opaque for `K` if at every projection angle `α`,
the uncovered part of `proj α '' K` has 1D Lebesgue measure at most `η`. -/
def AlmostOpaque (K : Set E2) (F : List Seg) (η : ℝ) : Prop :=
  ∀ α : ℝ, MeasureTheory.volume ((proj α '' K) \ unionProj F α) ≤ ENNReal.ofReal η

end PlanarOpaqueSets
