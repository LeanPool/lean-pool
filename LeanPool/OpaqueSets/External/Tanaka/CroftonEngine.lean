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


public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import LeanPool.OpaqueSets.External.Tanaka.Defs
public import LeanPool.OpaqueSets.External.Tanaka.TrigBounds

/-!
# Shared Crofton Integral, Segment-Splitting, and Exterior-Waste Engine

This module provides the shared geometric-measure machinery used by all three planar opaque-set
bounds (unit square, unit disk, and equilateral triangle):
* Exact segment splitting against closed half-planes and closed disks (`splitListHalfPlane`,
  `splitListDisk`, `splitListDisks`), preserving total length, projection union, any angular
  weight sum `∑ s.len * w s.angle`, and convex-set containment.
* `lintegral`-based Crofton integrals (`∫⁻ α in [0, π], |cos (α - θ)| = 2`) and strip-cover
  inequalities for `AlmostOpaque K F η`.
* Pointwise Fubini/Tonelli exterior-waste lemma (`lintegral_seg_inter_compact_le`): any segment
  whose open interior sees `K` under angle `≤ π - ζ` loses at least `2 * (1 - cos (ζ / 2)) * |s|`
  in its Crofton integral against `K`.
* Universal cone and disk viewing-angle lemmas (`missing_arc_of_cone_pair`,
  `missing_arc_of_outside_unitDisk`).
-/


@[expose] public section

namespace PlanarOpaqueSets

open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

/-! ## Exact segment splitting -/

/-- Weighted angular sum over a finite list of segments. -/
noncomputable def sumWeight (w : ℝ → ℝ) (F : List Seg) : ℝ :=
  (F.map fun s => s.len * w s.angle).sum

lemma sumWeight_nil (w : ℝ → ℝ) : sumWeight w [] = 0 := rfl

lemma sumWeight_cons (w : ℝ → ℝ) (s : Seg) (F : List Seg) :
    sumWeight w (s :: F) = s.len * w s.angle + sumWeight w F := rfl

lemma sumWeight_append (w : ℝ → ℝ) (F₁ F₂ : List Seg) :
    sumWeight w (F₁ ++ F₂) = sumWeight w F₁ + sumWeight w F₂ := by
  simp [sumWeight]

lemma sumWeight_one (F : List Seg) : sumWeight (fun _ => 1) F = totalLen F := by
  simp [sumWeight, totalLen]

lemma sumWeight_mono {w₁ w₂ : ℝ → ℝ} (F : List Seg) (h : ∀ θ, w₁ θ ≤ w₂ θ) :
    sumWeight w₁ F ≤ sumWeight w₂ F := by
  induction F with
  | nil => simp [sumWeight]
  | cons s tl ih =>
    simp only [sumWeight_cons]
    have hs : s.len * w₁ s.angle ≤ s.len * w₂ s.angle :=
      mul_le_mul_of_nonneg_left (h s.angle) s.len_nonneg
    linarith

lemma sumWeight_nonneg {w : ℝ → ℝ} (F : List Seg) (h : ∀ θ, 0 ≤ w θ) :
    0 ≤ sumWeight w F := by
  have := sumWeight_mono F h
  simpa [sumWeight] using this

lemma sumWeight_add (w₁ w₂ : ℝ → ℝ) (F : List Seg) :
    sumWeight (fun θ => w₁ θ + w₂ θ) F = sumWeight w₁ F + sumWeight w₂ F := by
  induction F with
  | nil => simp [sumWeight]
  | cons s tl ih =>
    simp only [sumWeight_cons, ih]
    ring

lemma sumWeight_const_mul (c : ℝ) (w : ℝ → ℝ) (F : List Seg) :
    sumWeight (fun θ => c * w θ) F = c * sumWeight w F := by
  induction F with
  | nil => simp [sumWeight]
  | cons s tl ih =>
    simp only [sumWeight_cons, ih]
    ring

lemma sumWeight_projLen (F : List Seg) (α : ℝ) :
    (F.map fun s => s.projLen α).sum = sumWeight (fun θ => |Real.cos (α - θ)|) F := by
  unfold sumWeight
  congr 1
  exact List.map_congr_left fun s _ => s.projLen_eq α

lemma measurable_seg_projLen (s : Seg) : Measurable (fun α => s.projLen α) := by
  have h : (fun α => s.projLen α) = fun α => s.len * |Real.cos (α - s.angle)| :=
    funext s.projLen_eq
  rw [h]
  fun_prop

/-- Linear interpolation along segment `s`. -/
noncomputable def Seg.pt (s : Seg) (t : ℝ) : E2 :=
  (1 - t) • s.a + t • s.b

lemma Seg.pt_zero (s : Seg) : s.pt 0 = s.a := by simp [Seg.pt]
lemma Seg.pt_one (s : Seg) : s.pt 1 = s.b := by simp [Seg.pt]

lemma Seg.pt_mem_toSet {s : Seg} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s.pt t ∈ s.toSet := by
  rw [Seg.toSet, segment_eq_image]
  exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

lemma Seg.pt_sub_pt (s : Seg) (t₁ t₂ : ℝ) :
    s.pt t₂ - s.pt t₁ = (t₂ - t₁) • (s.b - s.a) := by
  ext i
  simp only [Seg.pt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Subsegment of `s` from parameter `t₁` to `t₂`. -/
noncomputable def Seg.subseg (s : Seg) (t₁ t₂ : ℝ) : Seg :=
  ⟨s.pt t₁, s.pt t₂⟩

lemma Seg.subseg_len {s : Seg} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    (s.subseg t₁ t₂).len = (t₂ - t₁) * s.len := by
  rw [Seg.len, Seg.subseg, dist_comm, dist_eq_norm, Seg.pt_sub_pt, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h), Seg.len, dist_comm, dist_eq_norm]

lemma Seg.subseg_angle {s : Seg} {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    (s.subseg t₁ t₂).angle = s.angle := by
  unfold Seg.angle Seg.subseg
  have h0 : s.pt t₂ 0 - s.pt t₁ 0 = (t₂ - t₁) * (s.b 0 - s.a 0) := by
    have := congrArg (fun p : E2 => p 0) (s.pt_sub_pt t₁ t₂)
    simpa [PiLp.sub_apply, PiLp.smul_apply] using this
  have h1 : s.pt t₂ 1 - s.pt t₁ 1 = (t₂ - t₁) * (s.b 1 - s.a 1) := by
    have := congrArg (fun p : E2 => p 1) (s.pt_sub_pt t₁ t₂)
    simpa [PiLp.sub_apply, PiLp.smul_apply] using this
  have hz : (⟨s.pt t₂ 0 - s.pt t₁ 0, s.pt t₂ 1 - s.pt t₁ 1⟩ : ℂ) =
      ((t₂ - t₁ : ℝ) : ℂ) * (⟨s.b 0 - s.a 0, s.b 1 - s.a 1⟩ : ℂ) := by
    apply Complex.ext <;> simp [h0, h1]
  rw [hz, Complex.arg_ofReal_mul _ (sub_pos.mpr h)]

lemma Seg.subseg_toSet_subset {s : Seg} {t₁ t₂ : ℝ}
    (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1) :
    (s.subseg t₁ t₂).toSet ⊆ s.toSet := by
  intro p hp
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
  rw [Seg.toSet, segment_eq_image]
  refine ⟨(1 - u) * t₁ + u * t₂, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  ext i
  simp only [Seg.subseg, Seg.pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma Seg.subseg_pt {s : Seg} (t₁ t₂ u : ℝ) :
    (s.subseg t₁ t₂).pt u = s.pt ((1 - u) * t₁ + u * t₂) := by
  ext i
  simp only [Seg.subseg, Seg.pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma Seg.subseg_weight_add {s : Seg} (w : ℝ → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s.subseg 0 t).len * w (s.subseg 0 t).angle +
      (s.subseg t 1).len * w (s.subseg t 1).angle =
      s.len * w s.angle := by
  rw [s.subseg_len ht0, s.subseg_len ht1, sub_zero]
  rcases ht0.eq_or_lt with rfl | ht0_lt
  · simp only [zero_mul, sub_zero, one_mul, zero_add]
    rw [s.subseg_angle zero_lt_one]
  · rcases ht1.eq_or_lt with rfl | ht1_lt
    · simp only [one_mul, sub_self, zero_mul, add_zero]
      rw [s.subseg_angle zero_lt_one]
    · rw [s.subseg_angle ht0_lt, s.subseg_angle ht1_lt]
      ring

lemma Seg.subseg_union_toSet {s : Seg} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s.subseg 0 t).toSet ∪ (s.subseg t 1).toSet = s.toSet := by
  apply Set.Subset.antisymm
  · exact Set.union_subset (s.subseg_toSet_subset le_rfl ht0 ht1)
      (s.subseg_toSet_subset ht0 ht1 le_rfl)
  · intro p hp
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
    by_cases hut : u ≤ t
    · left
      rcases ht0.eq_or_lt with rfl | ht_pos
      · have hu_eq : u = 0 := le_antisymm hut hu0
        subst hu_eq
        simp only [sub_zero, one_smul, zero_smul, add_zero, Seg.subseg, Seg.pt_zero, Seg.toSet]
        exact left_mem_segment ℝ s.a s.a
      · rw [Seg.toSet, segment_eq_image]
        refine ⟨u / t, ⟨div_nonneg hu0 ht_pos.le, (div_le_one ht_pos).mpr hut⟩, ?_⟩
        ext i
        simp only [Seg.subseg, Seg.pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht_pos.ne']
        ring
    · right
      push Not at hut
      have h1t : 0 < 1 - t := by linarith
      rw [Seg.toSet, segment_eq_image]
      refine ⟨(u - t) / (1 - t), ⟨div_nonneg (by linarith) h1t.le,
        (div_le_one h1t).mpr (by linarith)⟩, ?_⟩
      ext i
      simp only [Seg.subseg, Seg.pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1t.ne']
      ring

lemma Seg.subseg_union_projInterval {s : Seg} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (α : ℝ) :
    (s.subseg 0 t).projInterval α ∪ (s.subseg t 1).projInterval α = s.projInterval α := by
  rw [← Seg.proj_image_toSet, ← Seg.proj_image_toSet, ← Seg.proj_image_toSet,
    ← Set.image_union, s.subseg_union_toSet ht0 ht1]

/-! ### Splitting a segment list by a closed half-plane `{p | inner ℝ p n ≤ c}` -/

/-- Split a single segment `s` into subsegments inside `{p | ⟪p, n⟫ ≤ c}` and strictly outside
on their open interior. -/
noncomputable def splitSegHalfPlane (n : E2) (c : ℝ) (s : Seg) : List Seg × List Seg :=
  let va := inner ℝ s.a n
  let vb := inner ℝ s.b n
  if va ≤ c ∧ vb ≤ c then ([s], [])
  else if c ≤ va ∧ c ≤ vb then ([], [s])
  else
    let t := (c - va) / (vb - va)
    if va ≤ c then ([s.subseg 0 t], [s.subseg t 1])
    else ([s.subseg t 1], [s.subseg 0 t])

/-- Split a list of segments by `{p | ⟪p, n⟫ ≤ c}`. -/
noncomputable def splitListHalfPlane (n : E2) (c : ℝ) : List Seg → List Seg × List Seg
  | [] => ([], [])
  | s :: tl =>
    let (a₁, b₁) := splitSegHalfPlane n c s
    let (a₂, b₂) := splitListHalfPlane n c tl
    (a₁ ++ a₂, b₁ ++ b₂)

lemma splitSegHalfPlane_spec (n : E2) (c : ℝ) (s : Seg) :
    let (F_in, F_out) := splitSegHalfPlane n c s
    (∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = s.len * w s.angle) ∧
    (∀ α : ℝ, unionProj F_in α ∪ unionProj F_out α = s.projInterval α) ∧
    (∀ s' ∈ F_in, s'.toSet ⊆ s.toSet ∧ ∀ p ∈ s'.toSet, inner ℝ p n ≤ c) ∧
    (∀ s' ∈ F_out, s'.toSet ⊆ s.toSet ∧
      (∀ p ∈ s'.toSet, c ≤ inner ℝ p n) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, c < inner ℝ (s'.pt u) n)) := by
  dsimp only [splitSegHalfPlane]
  set va := inner ℝ s.a n
  set vb := inner ℝ s.b n
  have hlin : ∀ u : ℝ, inner ℝ (s.pt u) n = (1 - u) * va + u * vb := fun u => by
    simp only [Seg.pt, va, vb, inner_add_left, real_inner_smul_left]
  split_ifs with h1 h2 h3
  · refine ⟨fun w => by simp [sumWeight], fun α => by simp [unionProj], ?_, ?_⟩
    · intro s' hs'
      rw [List.mem_singleton] at hs'; rw [hs']
      refine ⟨Subset.rfl, fun p hp => ?_⟩
      obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
      change inner ℝ (s.pt u) n ≤ c
      rw [hlin u]; nlinarith [h1.1, h1.2]
    · intro s' hs'; simp at hs'
  · refine ⟨fun w => by simp [sumWeight], fun α => by simp [unionProj], ?_, ?_⟩
    · intro s' hs'; simp at hs'
    · intro s' hs'
      rw [List.mem_singleton] at hs'; rw [hs']
      have hgt : c < va ∨ c < vb := by
        by_contra hle; push Not at hle; exact h1 hle
      refine ⟨Subset.rfl, fun p hp => ?_, fun u hu => ?_⟩
      · obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
        change c ≤ inner ℝ (s.pt u) n
        rw [hlin u]; nlinarith [h2.1, h2.2]
      · rw [hlin u]
        rcases hgt with hgt | hgt <;> nlinarith [h2.1, h2.2, hu.1, hu.2]
  · have hvb : c < vb := by
      by_contra hle; push Not at hle; exact h1 ⟨h3, hle⟩
    have hva_lt : va < c := by
      by_contra hle; push Not at hle; exact h2 ⟨hle, hvb.le⟩
    set t := (c - va) / (vb - va)
    have hden : 0 < vb - va := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have ht_val : inner ℝ (s.pt t) n = c := by
      rw [hlin t]; dsimp only [t]; field_simp [hden.ne']; ring
    refine ⟨fun w => by simpa [sumWeight] using s.subseg_weight_add w ht0 ht1,
      fun α => by simpa [unionProj] using s.subseg_union_projInterval ht0 ht1 α, ?_, ?_⟩
    · intro s' hs'
      rw [List.mem_singleton] at hs'; rw [hs']
      refine ⟨s.subseg_toSet_subset le_rfl ht0 ht1, fun p hp => ?_⟩
      obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
      change inner ℝ ((s.subseg 0 t).pt u) n ≤ c
      rw [Seg.subseg_pt, hlin]
      have hmid : (1 - ((1 - u) * 0 + u * t)) * va + ((1 - u) * 0 + u * t) * vb =
          (1 - u) * va + u * ((1 - t) * va + t * vb) := by ring
      rw [hmid, ← hlin t, ht_val]
      nlinarith
    · intro s' hs'
      rw [List.mem_singleton] at hs'; rw [hs']
      refine ⟨s.subseg_toSet_subset ht0 ht1 le_rfl, fun p hp => ?_, fun u hu => ?_⟩
      · obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
        change c ≤ inner ℝ ((s.subseg t 1).pt u) n
        rw [Seg.subseg_pt, hlin]
        have hmid : (1 - ((1 - u) * t + u * 1)) * va + ((1 - u) * t + u * 1) * vb =
            (1 - u) * ((1 - t) * va + t * vb) + u * vb := by ring
        rw [hmid, ← hlin t, ht_val]
        nlinarith
      · rw [Seg.subseg_pt, hlin]
        have hmid : (1 - ((1 - u) * t + u * 1)) * va + ((1 - u) * t + u * 1) * vb =
            (1 - u) * ((1 - t) * va + t * vb) + u * vb := by ring
        rw [hmid, ← hlin t, ht_val]
        nlinarith [hu.1, hu.2]
  · push Not at h3
    have hvb_lt : vb < c := by
      by_contra hle; push Not at hle; exact h2 ⟨h3.le, hle⟩
    set t := (c - va) / (vb - va)
    have hden : vb - va < 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one_of_neg hden).mpr (by linarith)
    have ht_val : inner ℝ (s.pt t) n = c := by
      rw [hlin t]; dsimp only [t]; field_simp [hden.ne]; ring
    refine ⟨fun w => by
        have := s.subseg_weight_add w ht0 ht1
        simp only [sumWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith,
      fun α => by
        have := s.subseg_union_projInterval ht0 ht1 α
        simpa [unionProj, Set.union_comm] using this, ?_, ?_⟩
    · intro s' hs'
      rw [List.mem_singleton] at hs'; rw [hs']
      refine ⟨s.subseg_toSet_subset ht0 ht1 le_rfl, fun p hp => ?_⟩
      obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
      change inner ℝ ((s.subseg t 1).pt u) n ≤ c
      rw [Seg.subseg_pt, hlin]
      have hmid : (1 - ((1 - u) * t + u * 1)) * va + ((1 - u) * t + u * 1) * vb =
          (1 - u) * ((1 - t) * va + t * vb) + u * vb := by ring
      rw [hmid, ← hlin t, ht_val]
      nlinarith
    · intro s' hs'
      rw [List.mem_singleton] at hs'; rw [hs']
      refine ⟨s.subseg_toSet_subset le_rfl ht0 ht1, fun p hp => ?_, fun u hu => ?_⟩
      · obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
        change c ≤ inner ℝ ((s.subseg 0 t).pt u) n
        rw [Seg.subseg_pt, hlin]
        have hmid : (1 - ((1 - u) * 0 + u * t)) * va + ((1 - u) * 0 + u * t) * vb =
            (1 - u) * va + u * ((1 - t) * va + t * vb) := by ring
        rw [hmid, ← hlin t, ht_val]
        nlinarith
      · rw [Seg.subseg_pt, hlin]
        have hmid : (1 - ((1 - u) * 0 + u * t)) * va + ((1 - u) * 0 + u * t) * vb =
            (1 - u) * va + u * ((1 - t) * va + t * vb) := by ring
        rw [hmid, ← hlin t, ht_val]
        nlinarith [hu.1, hu.2]

lemma splitListHalfPlane_spec (n : E2) (c : ℝ) (F : List Seg) :
    let (F_in, F_out) := splitListHalfPlane n c F
    (∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = sumWeight w F) ∧
    (∀ α : ℝ, unionProj F_in α ∪ unionProj F_out α = unionProj F α) ∧
    (∀ s' ∈ F_in, (∃ s ∈ F, s'.toSet ⊆ s.toSet) ∧ ∀ p ∈ s'.toSet, inner ℝ p n ≤ c) ∧
    (∀ s' ∈ F_out, (∃ s ∈ F, s'.toSet ⊆ s.toSet) ∧
      (∀ p ∈ s'.toSet, c ≤ inner ℝ p n) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, c < inner ℝ (s'.pt u) n)) := by
  induction F with
  | nil =>
    simp [splitListHalfPlane, sumWeight, unionProj]
  | cons s tl ih =>
    rcases h1 : splitSegHalfPlane n c s with ⟨a₁, b₁⟩
    rcases h2 : splitListHalfPlane n c tl with ⟨a₂, b₂⟩
    have hs := splitSegHalfPlane_spec n c s
    rw [h1] at hs
    rw [h2] at ih
    simp only [splitListHalfPlane, h1, h2]
    refine ⟨fun w => ?_, fun α => ?_, ?_, ?_⟩
    · rw [sumWeight_append, sumWeight_append, sumWeight_cons]
      linarith [hs.1 w, ih.1 w]
    · rw [unionProj_append, unionProj_append, unionProj_cons, ← hs.2.1 α, ← ih.2.1 α]
      ext x; simp only [Set.mem_union]; tauto
    · intro s' hs'
      rcases List.mem_append.mp hs' with h | h
      · obtain ⟨hsub, hle⟩ := hs.2.2.1 s' h
        exact ⟨⟨s, List.mem_cons_self, hsub⟩, hle⟩
      · obtain ⟨⟨s0, hs0, hsub⟩, hle⟩ := ih.2.2.1 s' h
        exact ⟨⟨s0, List.mem_cons_of_mem s hs0, hsub⟩, hle⟩
    · intro s' hs'
      rcases List.mem_append.mp hs' with h | h
      · obtain ⟨hsub, hge, hgt⟩ := hs.2.2.2 s' h
        exact ⟨⟨s, List.mem_cons_self, hsub⟩, hge, hgt⟩
      · obtain ⟨⟨s0, hs0, hsub⟩, hge, hgt⟩ := ih.2.2.2 s' h
        exact ⟨⟨s0, List.mem_cons_of_mem s hs0, hsub⟩, hge, hgt⟩

/-! ### Splitting a segment list by a closed disk `closedBall center r` -/

/-- Split a single segment `s` into subsegments inside `closedBall center r` and subsegments whose
open interior lies strictly outside `closedBall center r`. -/
noncomputable def splitSegDisk (center : E2) (r : ℝ) (s : Seg) : List Seg × List Seg :=
  let A := ‖s.b - s.a‖ ^ 2
  let B := 2 * inner ℝ (s.a - center) (s.b - s.a)
  let C := ‖s.a - center‖ ^ 2 - r ^ 2
  if A = 0 then
    if C ≤ 0 then ([s], []) else ([], [s])
  else
    let Δ := B ^ 2 - 4 * A * C
    if Δ < 0 then ([], [s])
    else if Δ = 0 then
      let t₀ := -B / (2 * A)
      if 0 < t₀ ∧ t₀ < 1 then ([], [s.subseg 0 t₀, s.subseg t₀ 1])
      else ([], [s])
    else
      let r₁ := (-B - Real.sqrt Δ) / (2 * A)
      let r₂ := (-B + Real.sqrt Δ) / (2 * A)
      let t₁ := max 0 (min 1 r₁)
      let t₂ := max 0 (min 1 r₂)
      (if t₁ < t₂ then [s.subseg t₁ t₂] else [],
       (if 0 < t₁ then [s.subseg 0 t₁] else []) ++ (if t₂ < 1 then [s.subseg t₂ 1] else []))

/-- Split a finite list of segments by `closedBall center r`. -/
noncomputable def splitListDisk (center : E2) (r : ℝ) : List Seg → List Seg × List Seg
  | [] => ([], [])
  | s :: tl =>
    let (a₁, b₁) := splitSegDisk center r s
    let (a₂, b₂) := splitListDisk center r tl
    (a₁ ++ a₂, b₁ ++ b₂)

private lemma split_segment_projection (s : Seg) {t₁ t₂ : ℝ}
    (ht1_0 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2_1 : t₂ ≤ 1) (α : ℝ) :
      (if 0 < t₁ then (s.subseg 0 t₁).projInterval α else ∅) ∪
    (if t₁ < t₂ then (s.subseg t₁ t₂).projInterval α else ∅) ∪
    (if t₂ < 1 then (s.subseg t₂ 1).projInterval α else ∅) = s.projInterval α := by
  have ht1_1 := ht12.trans ht2_1
  have ht2_0 := ht1_0.trans ht12
  apply Set.Subset.antisymm
  · refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · split_ifs
      · rw [← Seg.proj_image_toSet, ← Seg.proj_image_toSet]
        exact Set.image_mono (s.subseg_toSet_subset le_rfl ht1_0 ht1_1)
      · exact Set.empty_subset _
    · split_ifs
      · rw [← Seg.proj_image_toSet, ← Seg.proj_image_toSet]
        exact Set.image_mono (s.subseg_toSet_subset ht1_0 ht12 ht2_1)
      · exact Set.empty_subset _
    · split_ifs
      · rw [← Seg.proj_image_toSet, ← Seg.proj_image_toSet]
        exact Set.image_mono (s.subseg_toSet_subset ht2_0 ht2_1 le_rfl)
      · exact Set.empty_subset _
  · intro x hx
    rw [← Seg.proj_image_toSet] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
    change proj α (s.pt u) ∈ _
    by_cases h1 : u ≤ t₁
    · rcases ht1_0.eq_or_lt with ht1_z | ht1_pos
      · have hu0' : u = 0 := le_antisymm (by linarith) hu0
        subst hu0'
        by_cases h12 : t₁ < t₂
        · left; right; rw [ite_eq_left h12, ← Seg.proj_image_toSet]
          refine ⟨s.pt 0, ?_, rfl⟩
          have : s.pt 0 = (s.subseg t₁ t₂).pt 0 := by rw [Seg.subseg_pt]; simp [← ht1_z]
          rw [this]; exact (s.subseg t₁ t₂).pt_mem_toSet le_rfl zero_le_one
        · have ht2_z : t₂ = 0 := le_antisymm (by linarith) ht2_0
          right; rw [ite_eq_left (by linarith : t₂ < 1), ← Seg.proj_image_toSet]
          refine ⟨s.pt 0, ?_, rfl⟩
          have : s.pt 0 = (s.subseg t₂ 1).pt 0 := by rw [Seg.subseg_pt]; simp [ht2_z]
          rw [this]; exact (s.subseg t₂ 1).pt_mem_toSet le_rfl zero_le_one
      · left; left; rw [ite_eq_left ht1_pos, ← Seg.proj_image_toSet]
        refine ⟨s.pt u, ?_, rfl⟩
        have : s.pt u = (s.subseg 0 t₁).pt (u / t₁) := by
          rw [Seg.subseg_pt]; congr 1; field_simp [ht1_pos.ne']; ring
        rw [this]
        exact (s.subseg 0 t₁).pt_mem_toSet (div_nonneg hu0 ht1_pos.le)
          ((div_le_one ht1_pos).mpr h1)
    · push Not at h1
      by_cases h2 : u ≤ t₂
      · have h12 : t₁ < t₂ := lt_of_lt_of_le h1 h2
        left; right; rw [ite_eq_left h12, ← Seg.proj_image_toSet]
        refine ⟨s.pt u, ?_, rfl⟩
        have hden : 0 < t₂ - t₁ := sub_pos.mpr h12
        have : s.pt u = (s.subseg t₁ t₂).pt ((u - t₁) / (t₂ - t₁)) := by
          rw [Seg.subseg_pt]; congr 1; field_simp [hden.ne']; ring
        rw [this]
        exact (s.subseg t₁ t₂).pt_mem_toSet (div_nonneg (by linarith) hden.le)
          ((div_le_one hden).mpr (by linarith))
      · push Not at h2
        have h21 : t₂ < 1 := lt_of_lt_of_le h2 hu1
        right; rw [ite_eq_left h21, ← Seg.proj_image_toSet]
        refine ⟨s.pt u, ?_, rfl⟩
        have hden : 0 < 1 - t₂ := sub_pos.mpr h21
        have : s.pt u = (s.subseg t₂ 1).pt ((u - t₂) / (1 - t₂)) := by
          rw [Seg.subseg_pt]; congr 1; field_simp [hden.ne']; ring
        rw [this]
        exact (s.subseg t₂ 1).pt_mem_toSet (div_nonneg (by linarith) hden.le)
          ((div_le_one hden).mpr (by linarith))

private lemma split_between_roots (center : E2) {r : ℝ} (hr : 0 ≤ r) (s : Seg)
    {A r₁ r₂ : ℝ} (hApos : 0 < A) (hr12 : r₁ < r₂)
    (hsigned : ∀ t : ℝ, dist (s.pt t) center ^ 2 - r ^ 2 = A * (t - r₁) * (t - r₂)) :
    let t₁ := max 0 (min 1 r₁)
    let t₂ := max 0 (min 1 r₂)
    let F_in := if t₁ < t₂ then [s.subseg t₁ t₂] else []
    let F_out := (if 0 < t₁ then [s.subseg 0 t₁] else []) ++
      (if t₂ < 1 then [s.subseg t₂ 1] else [])
    (∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = s.len * w s.angle) ∧
    (∀ α : ℝ, unionProj F_in α ∪ unionProj F_out α = s.projInterval α) ∧
    (∀ s' ∈ F_in, s'.toSet ⊆ s.toSet ∧ ∀ p ∈ s'.toSet, dist p center ≤ r) ∧
    (∀ s' ∈ F_out, s'.toSet ⊆ s.toSet ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, r < dist (s'.pt u) center) := by
  have hle_iff : ∀ p : E2, dist p center ≤ r ↔ dist p center ^ 2 - r ^ 2 ≤ 0 := fun p ↦ by
    constructor <;> intro h <;> nlinarith [dist_nonneg (x := p) (y := center)]
  have hgt_iff : ∀ p : E2, r < dist p center ↔ 0 < dist p center ^ 2 - r ^ 2 := fun p ↦ by
    constructor <;> intro h <;> nlinarith [dist_nonneg (x := p) (y := center)]
  set t₁ := max 0 (min 1 r₁)
  set t₂ := max 0 (min 1 r₂)
  have ht1_0 : 0 ≤ t₁ := le_max_left _ _
  have ht1_1 : t₁ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have ht2_0 : 0 ≤ t₂ := le_max_left _ _
  have ht2_1 : t₂ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have ht12 : t₁ ≤ t₂ := max_le_max_left 0 (min_le_min_left 1 hr12.le)
  have hsub3_weight : ∀ w : ℝ → ℝ,
      (s.subseg 0 t₁).len * w (s.subseg 0 t₁).angle +
      (s.subseg t₁ t₂).len * w (s.subseg t₁ t₂).angle +
      (s.subseg t₂ 1).len * w (s.subseg t₂ 1).angle = s.len * w s.angle := fun w => by
    have hsplit1 := s.subseg_weight_add w ht1_0 ht1_1
    rcases ht1_1.eq_or_lt with ht1_eq | ht1_lt
    · have ht2_eq : t₂ = 1 := le_antisymm ht2_1 (ht1_eq ▸ ht12)
      rw [ht1_eq, ht2_eq]
      rw [s.subseg_len le_rfl, sub_self, zero_mul]
      simpa [ht1_eq, s.subseg_len le_rfl] using hsplit1
    · have h1t1 : 0 < 1 - t₁ := by linarith
      let u := (t₂ - t₁) / (1 - t₁)
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht12) h1t1.le
      have hu1 : u ≤ 1 := (div_le_one h1t1).mpr (by linarith)
      have hsplit2 := (s.subseg t₁ 1).subseg_weight_add w hu0 hu1
      have heq1 : (s.subseg t₁ 1).subseg 0 u = s.subseg t₁ t₂ := by
        change ({ a := (s.subseg t₁ 1).pt 0, b := (s.subseg t₁ 1).pt u } : Seg) =
          { a := s.pt t₁, b := s.pt t₂ }
        congr 1
        · rw [Seg.subseg_pt]; simp
        · rw [Seg.subseg_pt]; congr 1; dsimp only [u]; field_simp [h1t1.ne']; ring
      have heq2 : (s.subseg t₁ 1).subseg u 1 = s.subseg t₂ 1 := by
        change ({ a := (s.subseg t₁ 1).pt u, b := (s.subseg t₁ 1).pt 1 } : Seg) =
          { a := s.pt t₂, b := s.pt 1 }
        congr 1
        · rw [Seg.subseg_pt]; congr 1; dsimp only [u]; field_simp [h1t1.ne']; ring
        · rw [Seg.subseg_pt]; simp
      rw [heq1, heq2] at hsplit2
      linarith
  refine ⟨fun w => ?_, fun α => ?_, ?_, ?_⟩
  · rw [sumWeight_append]
    have hterm1 : sumWeight w (if 0 < t₁ then [s.subseg 0 t₁] else []) =
        (s.subseg 0 t₁).len * w (s.subseg 0 t₁).angle := by
      split_ifs with h
      · simp [sumWeight]
      · have h0 : t₁ = 0 := le_antisymm (not_lt.mp h) ht1_0
        rw [h0, s.subseg_len le_rfl]; simp [sumWeight]
    have hterm2 : sumWeight w (if t₁ < t₂ then [s.subseg t₁ t₂] else []) =
        (s.subseg t₁ t₂).len * w (s.subseg t₁ t₂).angle := by
      split_ifs with h
      · simp [sumWeight]
      · have h0 : t₁ = t₂ := le_antisymm ht12 (not_lt.mp h)
        rw [h0, s.subseg_len le_rfl]; simp [sumWeight]
    have hterm3 : sumWeight w (if t₂ < 1 then [s.subseg t₂ 1] else []) =
        (s.subseg t₂ 1).len * w (s.subseg t₂ 1).angle := by
      split_ifs with h
      · simp [sumWeight]
      · have h0 : t₂ = 1 := le_antisymm ht2_1 (not_lt.mp h)
        rw [h0, s.subseg_len le_rfl]; simp [sumWeight]
    rw [hterm1, hterm2, hterm3]
    linarith [hsub3_weight w]
  · rw [unionProj_append]
    have h1 : unionProj (if 0 < t₁ then [s.subseg 0 t₁] else []) α =
        if 0 < t₁ then (s.subseg 0 t₁).projInterval α else ∅ := by
      split_ifs <;> simp [unionProj]
    have h2 : unionProj (if t₁ < t₂ then [s.subseg t₁ t₂] else []) α =
        if t₁ < t₂ then (s.subseg t₁ t₂).projInterval α else ∅ := by
      split_ifs <;> simp [unionProj]
    have h3 : unionProj (if t₂ < 1 then [s.subseg t₂ 1] else []) α =
        if t₂ < 1 then (s.subseg t₂ 1).projInterval α else ∅ := by
      split_ifs <;> simp [unionProj]
    rw [h1, h2, h3, ← split_segment_projection s ht1_0 ht12 ht2_1 α]
    ext x; simp only [Set.mem_union]; tauto
  · intro s' hs'
    by_cases h12 : t₁ < t₂
    · rw [ite_eq_left h12, List.mem_singleton] at hs'; rw [hs']
      refine ⟨s.subseg_toSet_subset ht1_0 ht12 ht2_1, fun p hp => ?_⟩
      obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
      change dist ((s.subseg t₁ t₂).pt u) center ≤ r
      rw [hle_iff, Seg.subseg_pt, hsigned]
      set v := (1 - u) * t₁ + u * t₂
      have hv1 : t₁ ≤ v := by nlinarith
      have hv2 : v ≤ t₂ := by nlinarith
      have hr1_le : r₁ ≤ t₁ := by
        have : r₁ ≤ 1 := by
          by_contra hgt; push Not at hgt
          have ht1' : t₁ = 1 := by simp [t₁, min_eq_left hgt.le]
          linarith
        exact (min_eq_right this) ▸ le_max_right 0 (min 1 r₁)
      have ht2_le : t₂ ≤ r₂ := by
        have : 0 ≤ r₂ := by
          by_contra hlt; push Not at hlt
          have ht2' : t₂ = 0 := by simp [t₂, min_eq_right (by linarith : r₂ ≤ 1),
            max_eq_left hlt.le]
          linarith
        exact max_le this (min_le_right 1 r₂)
      have hmul : (v - r₁) * (v - r₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (by linarith)
      nlinarith
    · rw [ite_eq_right h12] at hs'; simp at hs'
  · intro s' hs'
    rcases List.mem_append.mp hs' with hL | hR
    · by_cases h01 : 0 < t₁
      · rw [ite_eq_left h01, List.mem_singleton] at hL; rw [hL]
        refine ⟨s.subseg_toSet_subset le_rfl ht1_0 ht1_1, fun u hu => ?_⟩
        rw [hgt_iff, Seg.subseg_pt, hsigned]
        set v := (1 - u) * 0 + u * t₁
        have hv_lt : v < t₁ := by nlinarith [hu.2]
        have ht1_le_r1 : t₁ ≤ r₁ := by
          have : t₁ = min 1 r₁ := max_eq_right (by
            by_contra hneg; push Not at hneg
            have : t₁ = 0 := max_eq_left hneg.le
            linarith)
          rw [this]; exact min_le_right _ _
        have h1 : v - r₁ < 0 := by linarith
        have h2 : v - r₂ < 0 := by linarith
        nlinarith [mul_pos_of_neg_of_neg h1 h2]
      · rw [ite_eq_right h01] at hL; simp at hL
    · by_cases h21 : t₂ < 1
      · rw [ite_eq_left h21, List.mem_singleton] at hR; rw [hR]
        refine ⟨s.subseg_toSet_subset ht2_0 ht2_1 le_rfl, fun u hu => ?_⟩
        rw [hgt_iff, Seg.subseg_pt, hsigned]
        set v := (1 - u) * t₂ + u * 1
        have hv_gt : t₂ < v := by nlinarith [hu.1]
        have hr2_le_t2 : r₂ ≤ t₂ := by
          have hlt1 : r₂ < 1 := by
            by_contra hge; push Not at hge
            have : t₂ = 1 := by simp [t₂, min_eq_left hge]
            linarith
          exact (min_eq_right hlt1.le) ▸ le_max_right 0 (min 1 r₂)
        have h1 : 0 < v - r₁ := by linarith
        have h2 : 0 < v - r₂ := by linarith
        nlinarith [mul_pos h1 h2]
      · rw [ite_eq_right h21] at hR; simp at hR

lemma splitSegDisk_spec (center : E2) {r : ℝ} (hr : 0 ≤ r) (s : Seg) :
    let (F_in, F_out) := splitSegDisk center r s
    (∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = s.len * w s.angle) ∧
    (∀ α : ℝ, unionProj F_in α ∪ unionProj F_out α = s.projInterval α) ∧
    (∀ s' ∈ F_in, s'.toSet ⊆ s.toSet ∧ ∀ p ∈ s'.toSet, dist p center ≤ r) ∧
    (∀ s' ∈ F_out, s'.toSet ⊆ s.toSet ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, r < dist (s'.pt u) center) := by
  dsimp only [splitSegDisk]
  set A := ‖s.b - s.a‖ ^ 2
  set B := 2 * inner ℝ (s.a - center) (s.b - s.a)
  set C := ‖s.a - center‖ ^ 2 - r ^ 2
  have hquad : ∀ t : ℝ, dist (s.pt t) center ^ 2 - r ^ 2 = A * t ^ 2 + B * t + C := fun t => by
    have hdiff : s.pt t - center = (s.a - center) + t • (s.b - s.a) := by
      ext i
      simp only [Seg.pt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, hdiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right]
    dsimp only [A, B, C]
    ring
  have hle_iff : ∀ p : E2, dist p center ≤ r ↔ dist p center ^ 2 - r ^ 2 ≤ 0 := fun p => by
    constructor <;> intro h <;> nlinarith [dist_nonneg (x := p) (y := center)]
  have hgt_iff : ∀ p : E2, r < dist p center ↔ 0 < dist p center ^ 2 - r ^ 2 := fun p => by
    constructor <;> intro h <;> nlinarith [dist_nonneg (x := p) (y := center)]
  by_cases hA : A = 0
  · rw [ite_eq_left hA]
    by_cases hC : C ≤ 0
    · rw [ite_eq_left hC]
      have hab : s.b = s.a := by
        have h0 : ‖s.b - s.a‖ = 0 := by nlinarith [norm_nonneg (s.b - s.a)]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hB : B = 0 := by simp [B, hab]
      refine ⟨fun w => by simp [sumWeight], fun α => by simp [unionProj], ?_, ?_⟩
      · intro s' hs'
        rw [List.mem_singleton] at hs'; rw [hs']
        refine ⟨Subset.rfl, fun p hp => ?_⟩
        obtain ⟨u, _, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
        change dist (s.pt u) center ≤ r
        rw [hle_iff, hquad u, hA, hB]
        linarith
      · intro s' hs'; simp at hs'
    · rw [ite_eq_right hC]
      push Not at hC
      have hab : s.b = s.a := by
        have h0 : ‖s.b - s.a‖ = 0 := by nlinarith [norm_nonneg (s.b - s.a)]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hB : B = 0 := by simp [B, hab]
      refine ⟨fun w => by simp [sumWeight], fun α => by simp [unionProj], ?_, ?_⟩
      · intro s' hs'; simp at hs'
      · intro s' hs'
        rw [List.mem_singleton] at hs'; rw [hs']
        refine ⟨Subset.rfl, fun u _ => ?_⟩
        rw [hgt_iff, hquad u, hA, hB]
        linarith
  · rw [ite_eq_right hA]
    have hApos : 0 < A := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hA)
    set Δ := B ^ 2 - 4 * A * C
    by_cases hΔneg : Δ < 0
    · rw [ite_eq_left hΔneg]
      refine ⟨fun w => by simp [sumWeight], fun α => by simp [unionProj], ?_, ?_⟩
      · intro s' hs'; simp at hs'
      · intro s' hs'
        rw [List.mem_singleton] at hs'; rw [hs']
        refine ⟨Subset.rfl, fun u _ => ?_⟩
        rw [hgt_iff, hquad u]
        have : 4 * A * (A * u ^ 2 + B * u + C) = (2 * A * u + B) ^ 2 - Δ := by
          dsimp only [Δ]; ring
        nlinarith [sq_nonneg (2 * A * u + B)]
    · rw [ite_eq_right hΔneg]
      by_cases hΔzero : Δ = 0
      · rw [ite_eq_left hΔzero]
        set t₀ := -B / (2 * A)
        have hqt : ∀ u : ℝ, A * u ^ 2 + B * u + C = A * (u - t₀) ^ 2 := fun u => by
          have hC_eq : C = B ^ 2 / (4 * A) := by
            have : 4 * A * C = B ^ 2 := by dsimp only [Δ] at hΔzero; linarith
            field_simp [hApos.ne']; linarith
          dsimp only [t₀]
          rw [hC_eq]; field_simp [hApos.ne']; ring
        by_cases ht0_in : 0 < t₀ ∧ t₀ < 1
        · rw [ite_eq_left ht0_in]
          refine ⟨fun w => ?_, fun α => ?_, ?_, ?_⟩
          · simpa [sumWeight] using s.subseg_weight_add w ht0_in.1.le ht0_in.2.le
          · simpa [unionProj] using s.subseg_union_projInterval ht0_in.1.le ht0_in.2.le α
          · intro s' hs'; simp at hs'
          · intro s' hs'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
            rcases hs' with hs' | hs'
            · rw [hs']
              refine ⟨s.subseg_toSet_subset le_rfl ht0_in.1.le ht0_in.2.le, fun u hu => ?_⟩
              rw [hgt_iff, Seg.subseg_pt, hquad, hqt]
              have hlt : (1 - u) * 0 + u * t₀ < t₀ := by nlinarith [hu.2, ht0_in.1]
              exact mul_pos hApos (sq_pos_of_ne_zero (by linarith))
            · rw [hs']
              refine ⟨s.subseg_toSet_subset ht0_in.1.le ht0_in.2.le le_rfl, fun u hu => ?_⟩
              rw [hgt_iff, Seg.subseg_pt, hquad, hqt]
              have hgt : t₀ < (1 - u) * t₀ + u * 1 := by nlinarith [hu.1, ht0_in.2]
              exact mul_pos hApos (sq_pos_of_ne_zero (by linarith))
        · rw [ite_eq_right ht0_in]
          refine ⟨fun w => by simp [sumWeight], fun α => by simp [unionProj], ?_, ?_⟩
          · intro s' hs'; simp at hs'
          · intro s' hs'
            rw [List.mem_singleton] at hs'; rw [hs']
            refine ⟨Subset.rfl, fun u hu => ?_⟩
            rw [hgt_iff, hquad u, hqt u]
            have hne : u ≠ t₀ := by
              intro hEq; subst hEq; exact ht0_in ⟨hu.1, hu.2⟩
            exact mul_pos hApos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      · rw [ite_eq_right hΔzero]
        have hΔpos : 0 < Δ := lt_of_le_of_ne (not_lt.mp hΔneg) (Ne.symm hΔzero)
        set r₁ := (-B - Real.sqrt Δ) / (2 * A)
        set r₂ := (-B + Real.sqrt Δ) / (2 * A)
        have hr12 : r₁ < r₂ := by
          dsimp only [r₁, r₂]
          have hsq : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔpos
          rw [div_lt_div_iff_of_pos_right (by linarith)]
          linarith
        have hfact : ∀ u : ℝ, A * u ^ 2 + B * u + C = A * (u - r₁) * (u - r₂) := fun u => by
          have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔpos.le
          have h2A : 2 * A ≠ 0 := by linarith
          have hr1_eq : 2 * A * r₁ = -B - Real.sqrt Δ := by
            dsimp only [r₁]; field_simp [h2A]
          have hr2_eq : 2 * A * r₂ = -B + Real.sqrt Δ := by
            dsimp only [r₂]; field_simp [h2A]
          have hmul : 4 * A * (A * (u - r₁) * (u - r₂)) = (2 * A * u - 2 * A * r₁) *
            (2 * A * u - 2 * A * r₂) := by
            ring
          have h4 : 4 * A * (A * u ^ 2 + B * u + C) = 4 * A * (A * (u - r₁) * (u - r₂)) := by
            rw [hmul, hr1_eq, hr2_eq]
            have hΔeq : Δ = B ^ 2 - 4 * A * C := rfl
            linear_combination hsq - hΔeq
          nlinarith
        exact split_between_roots center hr s hApos hr12 (fun t ↦ (hquad t).trans (hfact t))

lemma splitListDisk_spec (center : E2) {r : ℝ} (hr : 0 ≤ r) (F : List Seg) :
    let (F_in, F_out) := splitListDisk center r F
    (∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = sumWeight w F) ∧
    (∀ α : ℝ, unionProj F_in α ∪ unionProj F_out α = unionProj F α) ∧
    (∀ s' ∈ F_in, (∃ s ∈ F, s'.toSet ⊆ s.toSet) ∧ ∀ p ∈ s'.toSet, dist p center ≤ r) ∧
    (∀ s' ∈ F_out, (∃ s ∈ F, s'.toSet ⊆ s.toSet) ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, r < dist (s'.pt u) center) := by
  induction F with
  | nil => simp [splitListDisk, sumWeight, unionProj]
  | cons s tl ih =>
    rcases h1 : splitSegDisk center r s with ⟨a₁, b₁⟩
    rcases h2 : splitListDisk center r tl with ⟨a₂, b₂⟩
    have hs := splitSegDisk_spec center hr s
    rw [h1] at hs
    rw [h2] at ih
    simp only [splitListDisk, h1, h2]
    refine ⟨fun w => ?_, fun α => ?_, ?_, ?_⟩
    · rw [sumWeight_append, sumWeight_append, sumWeight_cons]
      linarith [hs.1 w, ih.1 w]
    · rw [unionProj_append, unionProj_append, unionProj_cons, ← hs.2.1 α, ← ih.2.1 α]
      ext x; simp only [Set.mem_union]; tauto
    · intro s' hs'
      rcases List.mem_append.mp hs' with h | h
      · obtain ⟨hsub, hle⟩ := hs.2.2.1 s' h
        exact ⟨⟨s, List.mem_cons_self, hsub⟩, hle⟩
      · obtain ⟨⟨s0, hs0, hsub⟩, hle⟩ := ih.2.2.1 s' h
        exact ⟨⟨s0, List.mem_cons_of_mem s hs0, hsub⟩, hle⟩
    · intro s' hs'
      rcases List.mem_append.mp hs' with h | h
      · obtain ⟨hsub, hgt⟩ := hs.2.2.2 s' h
        exact ⟨⟨s, List.mem_cons_self, hsub⟩, hgt⟩
      · obtain ⟨⟨s0, hs0, hsub⟩, hgt⟩ := ih.2.2.2 s' h
        exact ⟨⟨s0, List.mem_cons_of_mem s hs0, hsub⟩, hgt⟩

/-- Iteratively split `F` against a list of closed disks, producing `F_in` (contained in every
disk) and `F_out` (each segment has open interior strictly outside at least one disk). -/
noncomputable def splitListDisks : List (E2 × ℝ) → List Seg → List Seg × List Seg
  | [], F => (F, [])
  | (c, r) :: rest, F =>
    let (F₁, O₁) := splitListDisk c r F
    let (F_in, O₂) := splitListDisks rest F₁
    (F_in, O₁ ++ O₂)

lemma splitListDisks_spec (disks : List (E2 × ℝ)) (hdisks : ∀ d ∈ disks, 0 ≤ d.2) (F : List Seg) :
    let (F_in, F_out) := splitListDisks disks F
    (∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = sumWeight w F) ∧
    (∀ α : ℝ, unionProj F_in α ∪ unionProj F_out α = unionProj F α) ∧
    (∀ s' ∈ F_in, (∃ s ∈ F, s'.toSet ⊆ s.toSet) ∧
      ∀ d ∈ disks, ∀ p ∈ s'.toSet, dist p d.1 ≤ d.2) ∧
    (∀ s' ∈ F_out, (∃ s ∈ F, s'.toSet ⊆ s.toSet) ∧
      ∃ d ∈ disks, ∀ u ∈ Set.Ioo (0 : ℝ) 1, d.2 < dist (s'.pt u) d.1) := by
  induction disks generalizing F with
  | nil =>
    have h : ∀ s ∈ F, ∃ t ∈ F, s.toSet ⊆ t.toSet := fun s hs ↦ ⟨s, hs, Subset.rfl⟩
    simpa [splitListDisks, sumWeight, unionProj] using h
  | cons dr rest ih =>
    rcases dr with ⟨c, r⟩
    have hr : 0 ≤ r := hdisks (c, r) List.mem_cons_self
    have hrest : ∀ d ∈ rest, 0 ≤ d.2 := fun d hd => hdisks d (List.mem_cons_of_mem _ hd)
    rcases h1 : splitListDisk c r F with ⟨F₁, O₁⟩
    rcases h2 : splitListDisks rest F₁ with ⟨F_in, O₂⟩
    have hs1 := splitListDisk_spec c hr F
    rw [h1] at hs1
    have hs2 := ih hrest F₁
    rw [h2] at hs2
    simp only [splitListDisks, h1, h2]
    refine ⟨fun w => ?_, fun α => ?_, ?_, ?_⟩
    · rw [sumWeight_append]
      linarith [hs1.1 w, hs2.1 w]
    · rw [unionProj_append, ← hs1.2.1 α, ← hs2.2.1 α]
      ext x; simp only [Set.mem_union]; tauto
    · intro s' hs'
      obtain ⟨⟨s₁, hs₁, hsub2⟩, hrest_in⟩ := hs2.2.2.1 s' hs'
      obtain ⟨⟨s₀, hs₀, hsub1⟩, hc_in⟩ := hs1.2.2.1 s₁ hs₁
      refine ⟨⟨s₀, hs₀, hsub2.trans hsub1⟩, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd_rest
      · exact hc_in p (hsub2 hp)
      · exact hrest_in d hd_rest p hp
    · intro s' hs'
      rcases List.mem_append.mp hs' with hO₁ | hO₂
      · obtain ⟨⟨s₀, hs₀, hsub⟩, hgt⟩ := hs1.2.2.2 s' hO₁
        exact ⟨⟨s₀, hs₀, hsub⟩, (c, r), List.mem_cons_self, hgt⟩
      · obtain ⟨⟨s₁, hs₁, hsub2⟩, d, hd, hgt⟩ := hs2.2.2.2 s' hO₂
        obtain ⟨⟨s₀, hs₀, hsub1⟩, _⟩ := hs1.2.2.1 s₁ hs₁
        exact ⟨⟨s₀, hs₀, hsub2.trans hsub1⟩, d, List.mem_cons_of_mem _ hd, hgt⟩

/-! ## Exact Crofton `lintegral` identities and strip-cover bounds -/

lemma integral_abs_cos_sub (θ : ℝ) :
    ∫ α in (0 : ℝ)..Real.pi, |Real.cos (α - θ)| = 2 := by
  have hshift : ∫ α in (0 : ℝ)..Real.pi, |Real.cos (α - θ)| =
      ∫ u in (-θ)..(Real.pi - θ), |Real.cos u| := by
    simpa [sub_eq_add_neg] using
      intervalIntegral.integral_comp_sub_right (fun u => |Real.cos u|) θ (a := (0 : ℝ)) (b :=
        Real.pi)
  rw [hshift]
  have hper : Function.Periodic (fun u => |Real.cos u|) Real.pi := fun u => by
    simp [Real.cos_add_pi]
  have hpi : ∫ u in (-θ)..(Real.pi - θ), |Real.cos u| =
      ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| := by
    have h1 := Function.Periodic.intervalIntegral_add_eq hper (-θ) 0
    have heq : -θ + Real.pi = Real.pi - θ := by ring
    simpa [heq] using h1
  rw [hpi]
  have hcont : Continuous (fun u : ℝ => |Real.cos u|) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := Real.pi / 2) (c := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [← hsplit]
  have hpart1 : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| = 1 := by
    have hcongr : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| =
        ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by positivity)] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hpart2 : ∫ u in (Real.pi / 2)..Real.pi, |Real.cos u| = 1 := by
    have hcongr : ∫ u in (Real.pi / 2)..Real.pi, |Real.cos u| =
        ∫ u in (Real.pi / 2)..Real.pi, (-Real.cos u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      have hnp : Real.cos u ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2, Real.pi_pos])
      exact abs_of_nonpos hnp
    rw [hcongr, intervalIntegral.integral_neg, integral_cos, Real.sin_pi, Real.sin_pi_div_two]
    ring
  linarith

lemma lintegral_abs_cos_sub (θ : ℝ) :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal |Real.cos (α - θ)| = ENNReal.ofReal 2 := by
  have hIoc : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal |Real.cos (α - θ)| =
      ∫⁻ α in Set.Ioc (0 : ℝ) Real.pi, ENNReal.ofReal |Real.cos (α - θ)| :=
    setLIntegral_congr Ioc_ae_eq_Icc.symm
  rw [hIoc, ← ofReal_integral_eq_lintegral_ofReal
    ((Continuous.integrableOn_Ioc (by fun_prop))) (Filter.Eventually.of_forall fun _ =>
      abs_nonneg _)]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le, integral_abs_cos_sub θ]

lemma lintegral_seg_projLen (s : Seg) :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal (s.projLen α) = ENNReal.ofReal (2 * s.len) := by
  have heq : (fun α => ENNReal.ofReal (s.projLen α)) =
      fun α => ENNReal.ofReal s.len * ENNReal.ofReal |Real.cos (α - s.angle)| := by
    ext α
    rw [s.projLen_eq, ENNReal.ofReal_mul s.len_nonneg]
  rw [heq, lintegral_const_mul _ (by fun_prop), lintegral_abs_cos_sub,
    ← ENNReal.ofReal_mul s.len_nonneg, mul_comm]

lemma lintegral_unionProj_le (I : Set ℝ) (F : List Seg) :
    ∫⁻ α in I, MeasureTheory.volume (unionProj F α) ≤
      (F.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum := by
  induction F with
  | nil => simp [unionProj]
  | cons s tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hpt : ∀ α, MeasureTheory.volume (unionProj (s :: tl) α) ≤
        ENNReal.ofReal (s.projLen α) + MeasureTheory.volume (unionProj tl α) := fun α => by
      rw [unionProj_cons, ← Seg.volume_projInterval]
      exact measure_union_le _ _
    calc
      ∫⁻ α in I, MeasureTheory.volume (unionProj (s :: tl) α)
          ≤ ∫⁻ α in I, (ENNReal.ofReal (s.projLen α) + MeasureTheory.volume (unionProj tl α)) :=
        lintegral_mono hpt
      _ = (∫⁻ α in I, ENNReal.ofReal (s.projLen α)) + ∫⁻ α in I, MeasureTheory.volume
        (unionProj tl α) :=
        lintegral_add_left (ENNReal.measurable_ofReal.comp (measurable_seg_projLen s)) _
      _ ≤ (∫⁻ α in I, ENNReal.ofReal (s.projLen α)) +
            (tl.map fun t => ∫⁻ α in I, ENNReal.ofReal (t.projLen α)).sum := by gcongr

lemma sum_lintegral_seg_projLen_Icc (F : List Seg) :
    (F.map fun s => ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal (s.projLen α)).sum =
      ENNReal.ofReal (2 * totalLen F) := by
  induction F with
  | nil => simp [totalLen]
  | cons s tl ih =>
    have htl_nn : 0 ≤ (tl.map Seg.len).sum := totalLen_nonneg tl
    simp only [List.map_cons, List.sum_cons, totalLen] at ih ⊢
    rw [lintegral_seg_projLen, ih, ← ENNReal.ofReal_add (by linarith [s.len_nonneg])
      (by linarith)]
    congr 1; ring

/-- Strip-cover inequality for `AlmostOpaque K F η`: if `[u, v] ⊆ proj α '' K` and every segment
of `F_rest` has projection disjoint from `(u, v)`, then `F_reg` and `F_out` must cover `[u, v]`
up to measure `η`. -/
lemma strip_cover_of_almostOpaque {K : Set E2} {F F_reg F_out F_rest : List Seg} {η α u v : ℝ}
    (hop : AlmostOpaque K F η) (hη : 0 ≤ η) (_huv : u ≤ v)
    (hIcc : Set.Icc u v ⊆ proj α '' K)
    (hcov : unionProj F α ⊆ unionProj F_reg α ∪ unionProj F_out α ∪ unionProj F_rest α)
    (hdisj : ∀ s ∈ F_rest, Disjoint (s.projInterval α) (Set.Ioo u v)) :
    v - u - η ≤ (F_reg.map fun s => s.projLen α).sum + totalLen F_out := by
  have hsub : Set.Ioo u v ⊆
      ((proj α '' K) \ unionProj F α) ∪ unionProj F_reg α ∪ unionProj F_out α := by
    intro t ht
    by_cases htF : t ∈ unionProj F α
    · have h3 := hcov htF
      rcases h3 with (hreg | hout) | hrest
      · exact Or.inl (Or.inr hreg)
      · exact Or.inr hout
      · exfalso
        unfold unionProj at hrest
        rw [Set.mem_iUnion₂] at hrest
        obtain ⟨s, hs, hts⟩ := hrest
        exact Set.disjoint_left.mp (hdisj s hs) hts ht
    · exact Or.inl (Or.inl ⟨hIcc (Set.Ioo_subset_Icc_self ht), htF⟩)
  have hsum_nn : ∀ L : List Seg, 0 ≤ (L.map fun s => s.projLen α).sum := fun L => by
    induction L with
    | nil => simp
    | cons a b ih => simp only [List.map_cons, List.sum_cons]; linarith [a.projLen_nonneg α]
  have hvol_list : ∀ L : List Seg, MeasureTheory.volume (unionProj L α) ≤
      ENNReal.ofReal (L.map fun s => s.projLen α).sum := fun L => by
    induction L with
    | nil => simp [unionProj]
    | cons s tl ih =>
      rw [unionProj_cons]
      calc
        MeasureTheory.volume (s.projInterval α ∪ unionProj tl α)
            ≤ MeasureTheory.volume (s.projInterval α) + MeasureTheory.volume (unionProj tl α) :=
          measure_union_le _ _
        _ ≤ ENNReal.ofReal (s.projLen α) + ENNReal.ofReal (tl.map fun t => t.projLen α).sum := by
          rw [Seg.volume_projInterval]; gcongr
        _ = ENNReal.ofReal ((s :: tl).map fun t => t.projLen α).sum := by
          rw [← ENNReal.ofReal_add (s.projLen_nonneg α) (hsum_nn tl)]; simp
  have hout_le_all : ∀ L : List Seg, (L.map fun s => s.projLen α).sum ≤ totalLen L := fun L => by
    induction L with
    | nil => simp [totalLen]
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, totalLen] at ih ⊢
      linarith [s.projLen_le_len α]
  have hout_le : (F_out.map fun s => s.projLen α).sum ≤ totalLen F_out := hout_le_all F_out
  have hreg_nn : 0 ≤ (F_reg.map fun s => s.projLen α).sum := hsum_nn F_reg
  have hvol : ENNReal.ofReal (v - u) ≤
      ENNReal.ofReal (η + (F_reg.map fun s => s.projLen α).sum + totalLen F_out) := by
    calc
      ENNReal.ofReal (v - u) = MeasureTheory.volume (Set.Ioo u v) := (Real.volume_Ioo).symm
      _ ≤ MeasureTheory.volume (((proj α '' K) \ unionProj F α) ∪ unionProj F_reg α ∪ unionProj
        F_out α) :=
        measure_mono hsub
      _ ≤ MeasureTheory.volume (((proj α '' K) \ unionProj F α) ∪ unionProj F_reg α) +
            MeasureTheory.volume (unionProj F_out α) := measure_union_le _ _
      _ ≤ MeasureTheory.volume ((proj α '' K) \ unionProj F α) +
            MeasureTheory.volume (unionProj F_reg α) +
            MeasureTheory.volume (unionProj F_out α) := by
        gcongr; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal (F_reg.map fun s => s.projLen α).sum +
            ENNReal.ofReal (totalLen F_out) := by
        gcongr
        · exact hop α
        · exact hvol_list F_reg
        · exact (hvol_list F_out).trans (ENNReal.ofReal_le_ofReal hout_le)
      _ = ENNReal.ofReal (η + (F_reg.map fun s => s.projLen α).sum + totalLen F_out) := by
        rw [← ENNReal.ofReal_add hη hreg_nn,
          ← ENNReal.ofReal_add (by linarith) (totalLen_nonneg F_out)]
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [totalLen_nonneg F_out])).mp hvol
  linarith

/-- Base Crofton integral inequality for `AlmostOpaque K F η`: if `proj α '' K` has measure at
least `w α` on `[0, π]`, then `∫⁻ [0, π] w ≤ ∫⁻ [0, π] volume (proj α '' K ∩ unionProj F α) + π
  η`. -/
lemma almostOpaque_crofton_lower {K : Set E2} {F : List Seg} {η : ℝ}
    (hop : AlmostOpaque K F η) (hη : 0 ≤ η)
    {w : ℝ → ℝ} (hw : ∀ α ∈ Set.Icc (0 : ℝ) Real.pi,
      ENNReal.ofReal (w α) ≤ MeasureTheory.volume (proj α '' K)) :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal (w α) ≤
      (∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
        MeasureTheory.volume (proj α '' K ∩ unionProj F α)) +
      ENNReal.ofReal (Real.pi * η) := by
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) Real.pi,
      ENNReal.ofReal (w α) ≤
        MeasureTheory.volume (proj α '' K ∩ unionProj F α) + ENNReal.ofReal η := fun α hα => by
    calc
      ENNReal.ofReal (w α) ≤ MeasureTheory.volume (proj α '' K) := hw α hα
      _ ≤ MeasureTheory.volume ((proj α '' K ∩ unionProj F α) ∪ ((proj α '' K) \ unionProj F α)) :=
        measure_mono fun x hx => by
          by_cases h : x ∈ unionProj F α
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
      _ ≤ MeasureTheory.volume (proj α '' K ∩ unionProj F α) +
            MeasureTheory.volume ((proj α '' K) \ unionProj F α) := measure_union_le _ _
      _ ≤ MeasureTheory.volume (proj α '' K ∩ unionProj F α) + ENNReal.ofReal η := by
        gcongr; exact hop α
  calc
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal (w α)
        ≤ ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
            (MeasureTheory.volume (proj α '' K ∩ unionProj F α) + ENNReal.ofReal η) :=
      setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall hpt)
    _ = (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (proj α '' K ∩ unionProj F α)) +
          ∫⁻ _ in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal η :=
      lintegral_add_right _ measurable_const
    _ = (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (proj α '' K ∩ unionProj F α)) +
          ENNReal.ofReal (Real.pi * η) := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hη, mul_comm]

/-! ## Exterior waste lemma via Tonelli on `[0, π] × [0, 1]` -/

/-- The minimum integral of `|cos u|` over any interval of length `ζ ∈ [0, π]` is
`2 * (1 - cos (ζ / 2))`, attained when centered at `π / 2`. -/
lemma integral_abs_cos_Icc_ge {a ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζpi : ζ ≤ Real.pi) :
    2 * (1 - Real.cos (ζ / 2)) ≤ ∫ u in a..(a + ζ), |Real.cos u| := by
  have hper : Function.Periodic (fun u => |Real.cos u|) Real.pi := fun u => by
    simp [Real.cos_add_pi]
  let k : ℤ := ⌊a / Real.pi⌋
  let a' : ℝ := a - k * Real.pi
  have ha'0 : 0 ≤ a' := by
    have h1 : (k : ℝ) ≤ a / Real.pi := Int.floor_le _
    have h1' : (k : ℝ) * Real.pi ≤ a := (le_div_iff₀ Real.pi_pos).mp h1
    dsimp only [a']; linarith
  have ha'pi : a' < Real.pi := by
    have h2 : a / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2' : a < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h2
    dsimp only [a']; linarith
  have hshift : ∫ u in a..(a + ζ), |Real.cos u| = ∫ u in a'..(a' + ζ), |Real.cos u| := by
    have ha : a = a' + k * Real.pi := by dsimp only [a']; ring
    rw [ha]
    have hadd : a' + k * Real.pi + ζ = (a' + ζ) + k * Real.pi := by ring
    rw [hadd]
    have hsub := intervalIntegral.integral_comp_add_right (fun u => |Real.cos u|) (k * Real.pi)
      (a := a') (b := a' + ζ)
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact hper.int_mul k u
  rw [hshift]
  have hcalc_cos : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ Real.pi / 2 →
      ∫ u in x..y, |Real.cos u| = Real.sin y - Real.sin x := fun x y hx hxy hy => by
    have hcongr : ∫ u in x..y, |Real.cos u| = ∫ u in x..y, Real.cos u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hxy] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos],
        by linarith [hu.2]⟩)
    rw [hcongr, integral_cos]
  have hcalc_neg : ∀ x y : ℝ, Real.pi / 2 ≤ x → x ≤ y → y ≤ 3 * Real.pi / 2 →
      ∫ u in x..y, |Real.cos u| = Real.sin x - Real.sin y := fun x y hx hxy hy => by
    have hcongr : ∫ u in x..y, |Real.cos u| = ∫ u in x..y, (-Real.cos u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hxy] at hu
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hu.1])
        (by linarith [hu.2]))
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]; ring
  have hcalc_cos2 : ∀ x y : ℝ, 3 * Real.pi / 2 ≤ x → x ≤ y → y ≤ 2 * Real.pi →
      ∫ u in x..y, |Real.cos u| = Real.sin y - Real.sin x := fun x y hx hxy hy => by
    have hcongr : ∫ u in x..y, |Real.cos u| = ∫ u in x..y, Real.cos u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hxy] at hu
      have h1 : Real.cos u = Real.cos (u - 2 * Real.pi) := by
        rw [show u - 2 * Real.pi = u + (-1 : ℤ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      rw [h1]
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2,
        Real.pi_pos]⟩)
    rw [hcongr, integral_cos]
  have hcont : Continuous (fun u => |Real.cos u|) := by fun_prop
  have hcos_nn : 0 ≤ Real.cos (ζ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_le1 : Real.cos (ζ / 2) ≤ 1 := Real.cos_le_one _
  have hsin_nn : 0 ≤ Real.sin (ζ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  by_cases h1 : a' + ζ ≤ Real.pi / 2
  · rw [hcalc_cos a' (a' + ζ) ha'0 (by linarith) h1]
    have hdiff : Real.sin (a' + ζ) - Real.sin a' = 2 * Real.sin (ζ / 2) * Real.cos (a' + ζ / 2) :=
      by
      have := Real.sin_sub_sin (a' + ζ) a'
      have h1' : (a' + ζ - a') / 2 = ζ / 2 := by ring
      have h2' : (a' + ζ + a') / 2 = a' + ζ / 2 := by ring
      rw [h1', h2'] at this; exact this
    rw [hdiff]
    have hcos_ge : Real.cos (Real.pi / 2 - ζ / 2) ≤ Real.cos (a' + ζ / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_pi_div_two_sub] at hcos_ge
    have hstep : 2 * Real.sin (ζ / 2) ^ 2 ≤ 2 * Real.sin (ζ / 2) * Real.cos (a' + ζ / 2) :=
      by nlinarith
    have hcs := Real.sin_sq_add_cos_sq (ζ / 2)
    nlinarith
  · push Not at h1
    by_cases h2 : a' ≤ Real.pi / 2
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a' (Real.pi / 2)) (hcont.intervalIntegrable (Real.pi / 2)
          (a' + ζ))]
      rw [hcalc_cos a' (Real.pi / 2) ha'0 h2 le_rfl,
        hcalc_neg (Real.pi / 2) (a' + ζ) le_rfl h1.le (by linarith), Real.sin_pi_div_two]
      have hsum : Real.sin a' + Real.sin (a' + ζ) = 2 * Real.sin (a' + ζ / 2) * Real.cos
        (ζ / 2) := by
        have := Real.sin_add_sin (a' + ζ) a'
        have h1' : (a' + ζ + a') / 2 = a' + ζ / 2 := by ring
        have h2' : (a' + ζ - a') / 2 = ζ / 2 := by ring
        rw [h1', h2'] at this; linarith
      have hsin_le : Real.sin (a' + ζ / 2) ≤ 1 := Real.sin_le_one _
      nlinarith
    · push Not at h2
      by_cases h3 : a' + ζ ≤ 3 * Real.pi / 2
      · rw [hcalc_neg a' (a' + ζ) h2.le (by linarith) h3]
        have hdiff : Real.sin a' - Real.sin (a' + ζ) =
            2 * Real.sin (ζ / 2) * (-Real.cos (a' + ζ / 2)) := by
          have := Real.sin_sub_sin (a' + ζ) a'
          have h1' : (a' + ζ - a') / 2 = ζ / 2 := by ring
          have h2' : (a' + ζ + a') / 2 = a' + ζ / 2 := by ring
          rw [h1', h2'] at this; linarith
        rw [hdiff]
        have hnegcos : Real.sin (ζ / 2) ≤ -Real.cos (a' + ζ / 2) := by
          have hpi_sub : -Real.cos (a' + ζ / 2) = Real.cos |Real.pi - (a' + ζ / 2)| := by
            rw [Real.cos_abs, Real.cos_pi_sub]
          rw [hpi_sub, ← Real.cos_pi_div_two_sub]
          have habs_le : |Real.pi - (a' + ζ / 2)| ≤ Real.pi / 2 - ζ / 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, habs_le.trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith, by linarith⟩ habs_le
        have hcs := Real.sin_sq_add_cos_sq (ζ / 2)
        nlinarith
      · push Not at h3
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable a' (3 * Real.pi / 2))
          (hcont.intervalIntegrable (3 * Real.pi / 2) (a' + ζ))]
        rw [hcalc_neg a' (3 * Real.pi / 2) h2.le (by linarith) le_rfl,
          hcalc_cos2 (3 * Real.pi / 2) (a' + ζ) le_rfl h3.le (by linarith)]
        have hsin32 : Real.sin (3 * Real.pi / 2) = -1 := by
          have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
          rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
        rw [hsin32]
        have hsum : Real.sin a' + Real.sin (a' + ζ) = 2 * Real.sin (a' + ζ / 2) * Real.cos
          (ζ / 2) := by
          have := Real.sin_add_sin (a' + ζ) a'
          have h1' : (a' + ζ + a') / 2 = a' + ζ / 2 := by ring
          have h2' : (a' + ζ - a') / 2 = ζ / 2 := by ring
          rw [h1', h2'] at this; linarith
        have hsin_ge : -1 ≤ Real.sin (a' + ζ / 2) := Real.neg_one_le_sin _
        nlinarith

/-- Complementary upper bound: integrating `|cos (α - θ)|` over `[0, π]` minus any open arc
of length `ζ ∈ [0, π]` (modulo `π`) is at most `2 * cos (ζ / 2)`. -/
lemma lintegral_abs_cos_sub_avoiding_arc {θ α₀ ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζpi : ζ ≤ Real.pi)
    {S : Set ℝ} (hSm : MeasurableSet S)
    (hmiss : ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2), ∀ k : ℤ, α + k * Real.pi ∉ S) :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
        S.indicator (fun α => ENNReal.ofReal |Real.cos (α - θ)|) α ≤
      ENNReal.ofReal (2 * Real.cos (ζ / 2)) := by
  let a := α₀ - ζ / 2
  let Bad : Set ℝ := ⋃ k : ℤ, Set.Ioo (a + k * Real.pi) (a + ζ + k * Real.pi)
  have hBad_meas : MeasurableSet Bad := MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hS_disj : Disjoint S Bad := by
    rw [Set.disjoint_left]
    intro x hxS hxBad
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxBad
    have hmem : x - k * Real.pi ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2) := by
      dsimp only [a] at hxk
      exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
    have hback : (x - k * Real.pi) + k * Real.pi = x := by ring
    exact hmiss (x - k * Real.pi) hmem k (by rwa [hback])
  have hle_compl : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
      S.indicator (fun α => ENNReal.ofReal |Real.cos (α - θ)|) α ≤
      ∫⁻ α in (Set.Icc (0 : ℝ) Real.pi) \ Bad, ENNReal.ofReal |Real.cos (α - θ)| := by
    calc
      ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
          S.indicator (fun α => ENNReal.ofReal |Real.cos (α - θ)|) α
          = ∫⁻ α in Set.Icc (0 : ℝ) Real.pi ∩ S, ENNReal.ofReal |Real.cos (α - θ)| := by
        rw [lintegral_indicator hSm, Measure.restrict_restrict hSm, Set.inter_comm]
      _ ≤ ∫⁻ α in (Set.Icc (0 : ℝ) Real.pi) \ Bad, ENNReal.ofReal |Real.cos (α - θ)| := by
        refine lintegral_mono_set fun x ⟨hxI, hxS⟩ => ⟨hxI, Set.disjoint_left.mp hS_disj hxS⟩
  have hsplit : (∫⁻ α in (Set.Icc (0 : ℝ) Real.pi) \ Bad, ENNReal.ofReal |Real.cos (α - θ)|) +
      (∫⁻ α in Set.Icc (0 : ℝ) Real.pi ∩ Bad, ENNReal.ofReal |Real.cos (α - θ)|) =
      ENNReal.ofReal 2 := by
    rw [← lintegral_union (measurableSet_Icc.inter hBad_meas) disjoint_sdiff_inter,
      Set.sdiff_union_inter, lintegral_abs_cos_sub]
  have hbad_ge : ENNReal.ofReal (2 * (1 - Real.cos (ζ / 2))) ≤
      ∫⁻ α in Set.Icc (0 : ℝ) Real.pi ∩ Bad, ENNReal.ofReal |Real.cos (α - θ)| := by
    let m : ℤ := ⌊a / Real.pi⌋
    let a' : ℝ := a - m * Real.pi
    have ha'0 : 0 ≤ a' := by
      have h1 : (m : ℝ) * Real.pi ≤ a := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
      dsimp only [a']; linarith
    have ha'pi : a' < Real.pi := by
      have h2 : a < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
      dsimp only [a']; linarith
    have hIoo_ge : ENNReal.ofReal (2 * (1 - Real.cos (ζ / 2))) ≤
        ∫⁻ α in Set.Ioo a' (a' + ζ), ENNReal.ofReal |Real.cos (α - θ)| := by
      have hIoc : ∫⁻ α in Set.Ioo a' (a' + ζ), ENNReal.ofReal |Real.cos (α - θ)| =
          ∫⁻ α in Set.Ioc a' (a' + ζ), ENNReal.ofReal |Real.cos (α - θ)| :=
        setLIntegral_congr Ioo_ae_eq_Ioc
      rw [hIoc, ← ofReal_integral_eq_lintegral_ofReal
        (Continuous.integrableOn_Ioc (by fun_prop)) (Filter.Eventually.of_forall fun _ =>
          abs_nonneg _),
        ← intervalIntegral.integral_of_le (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub := intervalIntegral.integral_comp_sub_right (fun u => |Real.cos u|) θ
        (a := a') (b := a' + ζ)
      have heq : a' + ζ - θ = (a' - θ) + ζ := by ring
      rw [hsub, heq]
      exact integral_abs_cos_Icc_ge hζ0 hζpi
    refine hIoo_ge.trans ?_
    by_cases hwrap : a' + ζ ≤ Real.pi
    · refine lintegral_mono_set fun x hx => ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      refine Set.mem_iUnion.mpr ⟨-m, ?_⟩
      dsimp only [a'] at hx
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    · push Not at hwrap
      have h1 : Set.Ioo a' (a' + ζ) ⊆ Set.Ioo a' Real.pi ∪ Set.Ico Real.pi (a' + ζ) := fun x hx =>
        by
        by_cases hxp : x < Real.pi
        · exact Or.inl ⟨hx.1, hxp⟩
        · exact Or.inr ⟨not_lt.mp hxp, hx.2⟩
      have hL : Set.Ioo a' Real.pi ⊆ Set.Icc (0 : ℝ) Real.pi ∩ Bad := fun x hx =>
        ⟨⟨by linarith [hx.1], hx.2.le⟩, Set.mem_iUnion.mpr ⟨-m, by
          dsimp only [a'] at hx; exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith
            [hx.2]⟩⟩⟩
      have hR_set : Set.Ioo (0 : ℝ) (a' + ζ - Real.pi) ⊆ Set.Icc (0 : ℝ) Real.pi ∩ Bad :=
        fun x hx =>
        ⟨⟨hx.1.le, by linarith [hx.2]⟩, Set.mem_iUnion.mpr ⟨-(m + 1), by
          dsimp only [a'] at hx; exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith
            [hx.2]⟩⟩⟩
      have hdisj_LR : Disjoint (Set.Ioo a' Real.pi) (Set.Ioo (0 : ℝ) (a' + ζ - Real.pi)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.1, hx2.2]
      have htrans : ∫⁻ x in Set.Ico Real.pi (a' + ζ), ENNReal.ofReal |Real.cos (x - θ)| =
          ∫⁻ y in Set.Ioo (0 : ℝ) (a' + ζ - Real.pi), ENNReal.ofReal |Real.cos (y - θ)| := by
        rw [setLIntegral_congr (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc), setLIntegral_congr
          Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
            (Filter.Eventually.of_forall fun _ => abs_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
            (Filter.Eventually.of_forall fun _ => abs_nonneg _),
          ← intervalIntegral.integral_of_le (by linarith),
          ← intervalIntegral.integral_of_le (by linarith)]
        congr 1
        have hcomp := intervalIntegral.integral_comp_add_right (fun x => |Real.cos (x - θ)|) Real.pi
          (a := (0 : ℝ)) (b := a' + ζ - Real.pi)
        have hb : a' + ζ - Real.pi + Real.pi = a' + ζ := by ring
        rw [zero_add, hb] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun y _ => ?_
        have harg : y + Real.pi - θ = (y - θ) + Real.pi := by ring
        simp [harg, Real.cos_add_pi]
      calc
        ∫⁻ α in Set.Ioo a' (a' + ζ), ENNReal.ofReal |Real.cos (α - θ)|
            ≤ ∫⁻ α in Set.Ioo a' Real.pi ∪ Set.Ico Real.pi (a' + ζ), ENNReal.ofReal |Real.cos
              (α - θ)| :=
          lintegral_mono_set h1
        _ ≤ (∫⁻ α in Set.Ioo a' Real.pi, ENNReal.ofReal |Real.cos (α - θ)|) +
              (∫⁻ α in Set.Ico Real.pi (a' + ζ), ENNReal.ofReal |Real.cos (α - θ)|) :=
          lintegral_union_le _ _ _
        _ = (∫⁻ α in Set.Ioo a' Real.pi, ENNReal.ofReal |Real.cos (α - θ)|) +
              (∫⁻ α in Set.Ioo (0 : ℝ) (a' + ζ - Real.pi), ENNReal.ofReal |Real.cos (α - θ)|) := by
          rw [htrans]
        _ = ∫⁻ α in Set.Ioo a' Real.pi ∪ Set.Ioo (0 : ℝ) (a' + ζ - Real.pi),
              ENNReal.ofReal |Real.cos (α - θ)| :=
          (lintegral_union measurableSet_Ioo hdisj_LR).symm
        _ ≤ ∫⁻ α in Set.Icc (0 : ℝ) Real.pi ∩ Bad, ENNReal.ofReal |Real.cos (α - θ)| :=
          lintegral_mono_set (Set.union_subset hL hR_set)
  have hcos_nn : 0 ≤ 2 * Real.cos (ζ / 2) := by
    have := Real.cos_nonneg_of_mem_Icc (x := ζ / 2) ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith
  have hsub_nn : 0 ≤ 2 * (1 - Real.cos (ζ / 2)) := by
    have := Real.cos_le_one (ζ / 2); linarith
  have hsum_le : (∫⁻ α in (Set.Icc (0 : ℝ) Real.pi) \ Bad, ENNReal.ofReal |Real.cos (α - θ)|) +
      ENNReal.ofReal (2 * (1 - Real.cos (ζ / 2))) ≤
      ENNReal.ofReal (2 * Real.cos (ζ / 2)) + ENNReal.ofReal (2 * (1 - Real.cos (ζ / 2))) := by
    rw [← ENNReal.ofReal_add hcos_nn hsub_nn]
    have h2 : 2 * Real.cos (ζ / 2) + 2 * (1 - Real.cos (ζ / 2)) = 2 := by ring
    rw [h2, ← hsplit]
    gcongr
  have hfin : ENNReal.ofReal (2 * (1 - Real.cos (ζ / 2))) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact hle_compl.trans ((ENNReal.add_le_add_iff_right hfin).mp hsum_le)

/-- 1D affine change-of-variables for a segment's projection intersected with a measurable set `A`.
-/
lemma volume_projInterval_inter (s : Seg) (α : ℝ) {A : Set ℝ} (_hA : MeasurableSet A) :
    MeasureTheory.volume (s.projInterval α ∩ A) =
      ENNReal.ofReal (s.projLen α) *
        MeasureTheory.volume {u ∈ Set.Icc (0 : ℝ) 1 | proj α (s.pt u) ∈ A} := by
  have hlin : ∀ u : ℝ, proj α (s.pt u) = proj α s.a + (proj α s.b - proj α s.a) * u := fun u => by
    simp only [Seg.pt, proj_add, proj_smul]; ring
  set d := proj α s.b - proj α s.a
  by_cases hd : d = 0
  · have hlen0 : s.projLen α = 0 := by simp [Seg.projLen, d, hd]
    rw [hlen0, ENNReal.ofReal_zero, zero_mul]
    have hsub : s.projInterval α ∩ A ⊆ {proj α s.a} := fun x hx => by
      have hb : proj α s.b = proj α s.a := sub_eq_zero.mp hd
      have := hx.1
      simp only [Seg.projInterval, hb, min_self, max_self, Set.Icc_self] at this
      exact this
    exact measure_mono_null hsub (measure_singleton _)
  · let f : ℝ → ℝ := fun u => proj α s.a + d * u
    have hf_img : f '' {u ∈ Set.Icc (0 : ℝ) 1 | proj α (s.pt u) ∈ A} = s.projInterval α ∩ A := by
      ext y
      constructor
      · rintro ⟨u, ⟨hu, huA⟩, rfl⟩
        have hfu : f u = proj α (s.pt u) := (hlin u).symm
        rw [hfu]
        refine ⟨?_, huA⟩
        rw [← Seg.proj_image_toSet]
        exact ⟨s.pt u, s.pt_mem_toSet hu.1 hu.2, rfl⟩
      · rintro ⟨hyI, hyA⟩
        rw [← Seg.proj_image_toSet] at hyI
        obtain ⟨p, hp, rfl⟩ := hyI
        obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image ℝ _ _).subset hp
        change proj α (s.pt u) ∈ _
        have hyA' : proj α (s.pt u) ∈ A := hyA
        exact ⟨u, ⟨⟨hu0, hu1⟩, hyA'⟩, (hlin u).symm⟩
    rw [← hf_img]
    have hvol_f : MeasureTheory.volume (f '' {u ∈ Set.Icc (0 : ℝ) 1 | proj α (s.pt u) ∈ A}) =
        ENNReal.ofReal |d| * MeasureTheory.volume {u ∈ Set.Icc (0 : ℝ) 1 | proj α (s.pt u) ∈ A} :=
          by
      have heq_f : f = (fun x => proj α s.a + x) ∘ (fun u => d * u) := rfl
      rw [heq_f, Set.image_comp]
      have htrans : ∀ T : Set ℝ, MeasureTheory.volume ((fun x => proj α s.a + x) '' T) =
          MeasureTheory.volume T := fun T => by
        have himg : (fun x => proj α s.a + x) '' T = (fun x => -proj α s.a + x) ⁻¹' T := by
          ext x; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa using hy
          · intro hx; exact ⟨-proj α s.a + x, hx, by ring⟩
        rw [himg, measure_preimage_add]
      have hmul_img : (fun u => d * u) '' {u ∈ Set.Icc (0 : ℝ) 1 | proj α (s.pt u) ∈ A} =
          (d⁻¹ * ·) ⁻¹' {u ∈ Set.Icc (0 : ℝ) 1 | proj α (s.pt u) ∈ A} := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; simpa [inv_mul_cancel_left₀ hd] using hu
        · intro hy; exact ⟨d⁻¹ * y, hy, mul_inv_cancel_left₀ hd y⟩
      rw [htrans, hmul_img, Real.volume_preimage_mul_left (inv_ne_zero hd), inv_inv]
    simpa [Seg.projLen, d] using hvol_f

/-- Measurability of `α ↦ volume (unionProj F α)` on `ℝ` via Tonelli on the closed graph. -/
lemma measurable_volume_unionProj (F : List Seg) :
    Measurable (fun α : ℝ => MeasureTheory.volume (unionProj F α)) := by
  let G : Set (ℝ × ℝ) := ⋃ s ∈ F,
    {x : ℝ × ℝ | min (proj x.1 s.a) (proj x.1 s.b) ≤ x.2 ∧
      x.2 ≤ max (proj x.1 s.a) (proj x.1 s.b)}
  have hG_meas : MeasurableSet G := by
    induction F with
    | nil => simp [G]
    | cons s tl ih =>
      have hsub : G = ({x : ℝ × ℝ | min (proj x.1 s.a) (proj x.1 s.b) ≤ x.2 ∧
          x.2 ≤ max (proj x.1 s.a) (proj x.1 s.b)} ∪
          ⋃ t ∈ tl, {x : ℝ × ℝ | min (proj x.1 t.a) (proj x.1 t.b) ≤ x.2 ∧
            x.2 ≤ max (proj x.1 t.a) (proj x.1 t.b)}) := by
        ext x; simp [G]
      rw [hsub]
      refine MeasurableSet.union ?_ ih
      have ha : Continuous (fun x : ℝ × ℝ => proj x.1 s.a) := by unfold proj; fun_prop
      have hb : Continuous (fun x : ℝ × ℝ => proj x.1 s.b) := by unfold proj; fun_prop
      exact (isClosed_le (ha.min hb) continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd (ha.max hb)).measurableSet
  have heq : (fun α : ℝ => MeasureTheory.volume (unionProj F α)) =
      fun α => ∫⁻ t : ℝ, G.indicator (1 : ℝ × ℝ → ℝ≥0∞) (α, t) := by
    ext α
    have hsec : ∀ t : ℝ, (α, t) ∈ G ↔ t ∈ unionProj F α := fun t => by
      simp [G, unionProj, Seg.projInterval]
    have hind : (fun t : ℝ => G.indicator (1 : ℝ × ℝ → ℝ≥0∞) (α, t)) =
        (unionProj F α).indicator (1 : ℝ → ℝ≥0∞) := by
      ext t
      by_cases ht : (α, t) ∈ G
      · have ht' : t ∈ unionProj F α := (hsec t).mp ht
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
      · have ht' : t ∉ unionProj F α := fun h => ht ((hsec t).mpr h)
        simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
    rw [hind, lintegral_indicator_one (measurableSet_unionProj F α)]
  rw [heq]
  exact (measurable_const.indicator hG_meas).lintegral_prod_right'

/-- `AEMeasurable` on `[0, π]` for `α ↦ volume (s.projInterval α ∩ proj α '' K)`. -/
lemma aemeasurable_volume_seg_inter_compact {K : Set E2} (hK : IsCompact K) (s : Seg) :
    AEMeasurable (fun α => MeasureTheory.volume (s.projInterval α ∩ proj α '' K))
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) Real.pi)) := by
  let Φ : ℝ × E2 → ℝ × ℝ := fun x => (x.1, proj x.1 x.2)
  have hΦ_cont : Continuous Φ := by
    unfold Φ proj
    refine Continuous.prodMk continuous_fst ?_
    have h0 : Continuous (fun x : ℝ × E2 => x.2 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd
    have h1 : Continuous (fun x : ℝ × E2 => x.2 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
    fun_prop
  let ImgK : Set (ℝ × ℝ) := Φ '' (Set.Icc (0 : ℝ) Real.pi ×ˢ K)
  have hImgK_closed : IsClosed ImgK := ((isCompact_Icc.prod hK).image hΦ_cont).isClosed
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, proj x.1 (s.pt x.2))
  have hΨ_cont : Continuous Ψ := by
    unfold Ψ Seg.pt proj
    refine Continuous.prodMk continuous_fst ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  let E : Set (ℝ × ℝ) := Ψ ⁻¹' ImgK
  have hE_meas : MeasurableSet E := hImgK_closed.measurableSet.preimage hΨ_cont.measurable
  have hmeas_F : Measurable (E.indicator fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) :=
    (ENNReal.measurable_ofReal.comp ((measurable_seg_projLen s).comp measurable_fst)).indicator
      hE_meas
  have hmeas_int : Measurable (fun α : ℝ => ∫⁻ u in Set.Icc (0 : ℝ) 1,
      E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α, u)) :=
    hmeas_F.lintegral_prod_right'
  refine hmeas_int.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with α hα
  have hKproj_meas : MeasurableSet (proj α '' K) :=
    (hK.image (continuous_proj α)).isClosed.measurableSet
  rw [volume_projInterval_inter s α hKproj_meas]
  have hE_iff : ∀ u : ℝ, (α, u) ∈ E ↔ proj α (s.pt u) ∈ proj α '' K := fun u => by
    simp only [E, Set.mem_preimage, Ψ, ImgK, Set.mem_image, Set.mem_prod, Φ, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨α', p⟩, ⟨_, hpK⟩, hαeq, hpeq⟩
      subst hαeq; exact ⟨p, hpK, hpeq⟩
    · rintro ⟨p, hpK, hpeq⟩
      exact ⟨(α, p), ⟨hα, hpK⟩, rfl, hpeq⟩
  have hmeas_sec : MeasurableSet {u : ℝ | proj α (s.pt u) ∈ proj α '' K} := by
    have hset : {u : ℝ | (α, u) ∈ E} = {u : ℝ | proj α (s.pt u) ∈ proj α '' K} := by
      ext u; exact hE_iff u
    rw [← hset]
    exact hE_meas.preimage (measurable_const.prodMk measurable_id)
  have hind : (fun u => E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α, u)) =
      ({u : ℝ | proj α (s.pt u) ∈ proj α '' K}).indicator (fun _ => ENNReal.ofReal
        (s.projLen α)) := by
    ext u
    by_cases hu : (α, u) ∈ E
    · have hu' : u ∈ {u : ℝ | proj α (s.pt u) ∈ proj α '' K} := (hE_iff u).mp hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
    · have hu' : u ∉ {u : ℝ | proj α (s.pt u) ∈ proj α '' K} := fun h => hu ((hE_iff u).mpr h)
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  rw [hind, lintegral_indicator hmeas_sec, Measure.restrict_restrict hmeas_sec, setLIntegral_const]
  congr 1
  have hset_eq : {u : ℝ | proj α (s.pt u) ∈ proj α '' K} ∩ Set.Icc (0 : ℝ) 1 =
      {u ∈ Set.Icc (0 : ℝ) 1 | proj α (s.pt u) ∈ proj α '' K} := by
    ext u; simp [and_comm]
  rw [hset_eq]

/-- **Exterior Waste Lemma (Kawamura Lemma 6 / Kiderlen–Pausinger Lemma 2.2)** via Tonelli on
`[0, π] × [0, 1]`: if `K` is compact and every open interior point `s.pt u` (`u ∈ (0, 1)`) admits
an open angle interval of length `ζ ∈ [0, π]` whose lines miss `K`, then
`∫⁻ α ∈ [0, π], volume (s.projInterval α ∩ proj α '' K) ≤ ENNReal.ofReal (2 * cos
  (ζ / 2) * s.len)`. -/
theorem lintegral_seg_inter_compact_le {K : Set E2} (hK : IsCompact K)
    {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζpi : ζ ≤ Real.pi) (s : Seg)
    (hmiss : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ α₀ : ℝ,
      ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2), proj α (s.pt u) ∉ proj α '' K) :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (s.projInterval α ∩ proj α '' K) ≤
      ENNReal.ofReal (2 * Real.cos (ζ / 2) * s.len) := by
  let Φ : ℝ × E2 → ℝ × ℝ := fun x => (x.1, proj x.1 x.2)
  have hΦ_cont : Continuous Φ := by
    unfold Φ proj
    refine Continuous.prodMk continuous_fst ?_
    have h0 : Continuous (fun x : ℝ × E2 => x.2 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd
    have h1 : Continuous (fun x : ℝ × E2 => x.2 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
    fun_prop
  let ImgK : Set (ℝ × ℝ) := Φ '' (Set.Icc (0 : ℝ) Real.pi ×ˢ K)
  have hImgK_closed : IsClosed ImgK := ((isCompact_Icc.prod hK).image hΦ_cont).isClosed
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, proj x.1 (s.pt x.2))
  have hΨ_cont : Continuous Ψ := by
    unfold Ψ Seg.pt proj
    refine Continuous.prodMk continuous_fst ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  let E : Set (ℝ × ℝ) := Ψ ⁻¹' ImgK
  have hE_meas : MeasurableSet E := hImgK_closed.measurableSet.preimage hΨ_cont.measurable
  have hE_iff : ∀ α ∈ Set.Icc (0 : ℝ) Real.pi, ∀ u : ℝ,
      (α, u) ∈ E ↔ proj α (s.pt u) ∈ proj α '' K := fun α hα u => by
    simp only [E, Set.mem_preimage, Ψ, ImgK, Set.mem_image, Set.mem_prod, Φ, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨α', p⟩, ⟨_, hpK⟩, hαeq, hpeq⟩
      subst hαeq; exact ⟨p, hpK, hpeq⟩
    · rintro ⟨p, hpK, hpeq⟩
      exact ⟨(α, p), ⟨hα, hpK⟩, rfl, hpeq⟩
  have hlhs : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (s.projInterval α ∩ proj α ''
    K) =
      ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ∫⁻ u in Set.Icc (0 : ℝ) 1,
        E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α, u) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun α hα => ?_
    have hKproj_meas : MeasurableSet (proj α '' K) :=
      (hK.image (continuous_proj α)).isClosed.measurableSet
    rw [volume_projInterval_inter s α hKproj_meas]
    have hmeas_sec : MeasurableSet {u : ℝ | proj α (s.pt u) ∈ proj α '' K} := by
      have hset : {u : ℝ | (α, u) ∈ E} = {u : ℝ | proj α (s.pt u) ∈ proj α '' K} := by
        ext u; exact hE_iff α hα u
      rw [← hset]
      exact hE_meas.preimage (measurable_const.prodMk measurable_id)
    have hind : (fun u => E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α, u)) =
        ({u : ℝ | proj α (s.pt u) ∈ proj α '' K}).indicator (fun _ => ENNReal.ofReal
          (s.projLen α)) := by
      ext u
      by_cases hu : (α, u) ∈ E
      · have hu' : u ∈ {u : ℝ | proj α (s.pt u) ∈ proj α '' K} := (hE_iff α hα u).mp hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
      · have hu' : u ∉ {u : ℝ | proj α (s.pt u) ∈ proj α '' K} := fun h => hu ((hE_iff α hα u).mpr
        h)
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
    rw [hind, lintegral_indicator hmeas_sec, Measure.restrict_restrict hmeas_sec,
      setLIntegral_const]
    congr 1
    have hset_eq : {u : ℝ | proj α (s.pt u) ∈ proj α '' K} ∩ Set.Icc (0 : ℝ) 1 =
        {u ∈ Set.Icc (0 : ℝ) 1 | proj α (s.pt u) ∈ proj α '' K} := by
      ext u; simp [and_comm]
    rw [hset_eq]
  rw [hlhs]
  let Ffun : ℝ → ℝ → ℝ≥0∞ := fun α u =>
    E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α, u)
  have hmeas_F : Measurable (Function.uncurry Ffun) :=
    (ENNReal.measurable_ofReal.comp ((measurable_seg_projLen s).comp measurable_fst)).indicator
      hE_meas
  change ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ∫⁻ u in Set.Icc (0 : ℝ) 1, Ffun α u ≤ _
  rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
  have hinner_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
        E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α, u)) ≤
      ENNReal.ofReal (2 * Real.cos (ζ / 2) * s.len) := fun u hu => by
    obtain ⟨α₀, hα₀⟩ := hmiss u hu
    let S : Set ℝ := {α : ℝ | (α, u) ∈ E}
    have hSm : MeasurableSet S := hE_meas.preimage (measurable_id.prodMk measurable_const)
    have hrewrite : (fun α => E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α,
      u)) =
        fun α => ENNReal.ofReal s.len * S.indicator (fun α => ENNReal.ofReal |Real.cos
          (α - s.angle)|) α := by
      ext α
      by_cases h : (α, u) ∈ E
      · have hS : α ∈ S := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hS, s.projLen_eq, ENNReal.ofReal_mul
          s.len_nonneg]
      · have hS : α ∉ S := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hS, mul_zero]
    rw [hrewrite, lintegral_const_mul _ (Measurable.indicator (by fun_prop) hSm)]
    have hmiss_S : ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2), ∀ k : ℤ, α + k * Real.pi ∉ S := by
      intro α hα k hkS
      have hmemE : (α + k * Real.pi, u) ∈ E := hkS
      have hα_in : α + k * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := by
        simp only [E, Set.mem_preimage, Ψ, ImgK, Set.mem_image, Set.mem_prod, Φ,
          Prod.mk.injEq] at hmemE
        obtain ⟨⟨α', p⟩, ⟨hα', _⟩, hEq, _⟩ := hmemE
        exact hEq ▸ hα'
      have hproj := (hE_iff (α + k * Real.pi) hα_in u).mp hmemE
      obtain ⟨p, hpK, hpeq⟩ := hproj
      have hneg : ∀ q : E2, proj (α + k * Real.pi) q = (-1 : ℝ) ^ k * proj α q := fun q => by
        simp only [proj, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
        ring
      rw [hneg, hneg] at hpeq
      have hpow_ne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
      have heq_base : proj α p = proj α (s.pt u) := mul_left_cancel₀ hpow_ne hpeq
      exact hα₀ α hα ⟨p, hpK, heq_base⟩
    have hbound := lintegral_abs_cos_sub_avoiding_arc (θ := s.angle) hζ0 hζpi hSm hmiss_S
    calc
      ENNReal.ofReal s.len * ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
          S.indicator (fun α => ENNReal.ofReal |Real.cos (α - s.angle)|) α
          ≤ ENNReal.ofReal s.len * ENNReal.ofReal (2 * Real.cos (ζ / 2)) := by
        gcongr
      _ = ENNReal.ofReal (2 * Real.cos (ζ / 2) * s.len) := by
        rw [← ENNReal.ofReal_mul s.len_nonneg, mul_comm]
  have hIoo : ∫⁻ u in Set.Icc (0 : ℝ) 1,
      (∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
        E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α, u)) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
      (∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
        E.indicator (fun x : ℝ × ℝ => ENNReal.ofReal (s.projLen x.1)) (α, u)) :=
    setLIntegral_congr Ioo_ae_eq_Icc.symm
  rw [hIoo]
  calc
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, _
        ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.cos (ζ / 2) * s.len) :=
      setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hinner_le)
    _ = ENNReal.ofReal (2 * Real.cos (ζ / 2) * s.len) := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- List version of the Exterior Waste Lemma: summing over `F_out` gives waste
`2 * (1 - cos (ζ / 2)) * totalLen F_out`. -/
theorem lintegral_unionProj_inter_compact_le {K : Set E2} (hK : IsCompact K)
    {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζpi : ζ ≤ Real.pi) (F_out : List Seg)
    (hmiss : ∀ s ∈ F_out, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ α₀ : ℝ,
      ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2), proj α (s.pt u) ∉ proj α '' K) :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_out α ∩ proj α '' K) ≤
      ENNReal.ofReal (2 * Real.cos (ζ / 2) * totalLen F_out) := by
  induction F_out with
  | nil => simp [unionProj, totalLen]
  | cons s tl ih =>
    have hcos_nn : 0 ≤ 2 * Real.cos (ζ / 2) := by
      have := Real.cos_nonneg_of_mem_Icc (x := ζ / 2) ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith
    have hs := lintegral_seg_inter_compact_le hK hζ0 hζpi s (hmiss s List.mem_cons_self)
    have htl := ih fun t ht => hmiss t (List.mem_cons_of_mem s ht)
    have hpt : ∀ α, MeasureTheory.volume (unionProj (s :: tl) α ∩ proj α '' K) ≤
        MeasureTheory.volume (s.projInterval α ∩ proj α '' K) +
        MeasureTheory.volume (unionProj tl α ∩ proj α '' K) := fun α => by
      rw [unionProj_cons, Set.union_inter_distrib_right]
      exact measure_union_le _ _
    calc
      ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj (s :: tl) α ∩ proj α '' K)
          ≤ ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
              (MeasureTheory.volume (s.projInterval α ∩ proj α '' K) +
               MeasureTheory.volume (unionProj tl α ∩ proj α '' K)) :=
        lintegral_mono hpt
      _ = (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (s.projInterval α ∩ proj α '' K)) +
            (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj tl α ∩ proj α '' K))
              :=
        lintegral_add_left' (aemeasurable_volume_seg_inter_compact hK s) _
      _ ≤ ENNReal.ofReal (2 * Real.cos (ζ / 2) * s.len) +
            ENNReal.ofReal (2 * Real.cos (ζ / 2) * totalLen tl) :=
        add_le_add hs htl
      _ = ENNReal.ofReal (2 * Real.cos (ζ / 2) * totalLen (s :: tl)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hcos_nn s.len_nonneg)
          (mul_nonneg hcos_nn (totalLen_nonneg tl))]
        simp only [totalLen, List.map_cons, List.sum_cons]
        congr 1; ring

/-! ## Universal cone and unit-disk viewing-angle lemmas -/

/-- **Universal Cone Viewing-Angle Lemma**: if `u₁, u₂ : E2` are nonzero vectors with positive 2D
determinant `u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 > 0`, satisfying the algebraic angle bound
`inner ℝ u₁ u₂ * Real.sin ζ + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * Real.cos ζ > 0` for `ζ ∈ (0, π)`,
and every `q ∈ K` satisfies `q - p = c₁ • u₁ + c₂ • u₂` with `c₁ ≥ 0, c₂ ≥ 0, c₁ + c₂ > 0`,
then there is an open angle interval `(α₀ - ζ / 2, α₀ + ζ / 2)` whose lines through `p` miss `K`. -/
lemma missing_arc_of_cone_pair {K : Set E2} {p u₁ u₂ : E2} {ζ : ℝ}
    (_hζ0 : 0 < ζ) (hζpi : ζ < Real.pi)
    (hdet : 0 < u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0)
    (hang : 0 < inner ℝ u₁ u₂ * Real.sin ζ + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * Real.cos ζ)
    (hcone : ∀ q ∈ K, ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 < c₁ + c₂ ∧ q - p = c₁ • u₁ + c₂ • u₂) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2), proj α p ∉ proj α '' K := by
  have hu1_ne : u₁ ≠ 0 := by intro h0; simp [h0] at hdet
  have hu2_ne : u₂ ≠ 0 := by intro h0; simp [h0] at hdet
  have h1pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu1_ne
  have h2pos : 0 < ‖u₂‖ := norm_pos_iff.mpr hu2_ne
  let z₁ : ℂ := ⟨u₁ 0, u₁ 1⟩
  let z₂ : ℂ := ⟨u₂ 0, u₂ 1⟩
  have hz1_ne : z₁ ≠ 0 := fun h => hu1_ne (by
    ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h)
  have hz2_ne : z₂ ≠ 0 := fun h => hu2_ne (by
    ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h)
  have hz1_norm : ‖z₁‖ = ‖u₁‖ := by
    have hsq : ‖z₁‖ ^ 2 = ‖u₁‖ ^ 2 := by
      rw [norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]; simp [z₁, sq]
    nlinarith [norm_nonneg z₁, norm_nonneg u₁]
  have hz2_norm : ‖z₂‖ = ‖u₂‖ := by
    have hsq : ‖z₂‖ ^ 2 = ‖u₂‖ ^ 2 := by
      rw [norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]; simp [z₂, sq]
    nlinarith [norm_nonneg z₂, norm_nonneg u₂]
  set φ₁ := Complex.arg z₁
  set φ₂_raw := Complex.arg z₂
  have hφ_ne : φ₁ ≠ φ₂_raw := by
    intro hEq
    have h10 : u₁ 0 = ‖u₁‖ * Real.cos φ₁ := by
      rw [← hz1_norm, Complex.cos_arg hz1_ne]; change z₁.re = ‖z₁‖ * (z₁.re / ‖z₁‖)
      field_simp [norm_ne_zero_iff.mpr hz1_ne]
    have h11 : u₁ 1 = ‖u₁‖ * Real.sin φ₁ := by
      rw [← hz1_norm, Complex.sin_arg]; change z₁.im = ‖z₁‖ * (z₁.im / ‖z₁‖)
      field_simp [norm_ne_zero_iff.mpr hz1_ne]
    have h20 : u₂ 0 = ‖u₂‖ * Real.cos φ₁ := by
      rw [hEq, ← hz2_norm, Complex.cos_arg hz2_ne]; change z₂.re = ‖z₂‖ * (z₂.re / ‖z₂‖)
      field_simp [norm_ne_zero_iff.mpr hz2_ne]
    have h21 : u₂ 1 = ‖u₂‖ * Real.sin φ₁ := by
      rw [hEq, ← hz2_norm, Complex.sin_arg]; change z₂.im = ‖z₂‖ * (z₂.im / ‖z₂‖)
      field_simp [norm_ne_zero_iff.mpr hz2_ne]
    rw [h10, h11, h20, h21] at hdet
    linarith
  let φ₂ : ℝ := if φ₁ < φ₂_raw then φ₂_raw else φ₂_raw + 2 * Real.pi
  have hu1_eq : u₁ = ‖u₁‖ • dirVec φ₁ := by
    ext i; fin_cases i
    · change u₁ 0 = ‖u₁‖ * Real.cos φ₁
      rw [← hz1_norm, Complex.cos_arg hz1_ne]; change z₁.re = ‖z₁‖ * (z₁.re / ‖z₁‖)
      field_simp [norm_ne_zero_iff.mpr hz1_ne]
    · change u₁ 1 = ‖u₁‖ * Real.sin φ₁
      rw [← hz1_norm, Complex.sin_arg]; change z₁.im = ‖z₁‖ * (z₁.im / ‖z₁‖)
      field_simp [norm_ne_zero_iff.mpr hz1_ne]
  have hu2_eq : u₂ = ‖u₂‖ • dirVec φ₂ := by
    have hcos : Real.cos φ₂ = Real.cos φ₂_raw := by
      dsimp only [φ₂]; split_ifs <;> simp [Real.cos_add_two_pi]
    have hsin : Real.sin φ₂ = Real.sin φ₂_raw := by
      dsimp only [φ₂]; split_ifs <;> simp [Real.sin_add_two_pi]
    ext i; fin_cases i
    · change u₂ 0 = ‖u₂‖ * Real.cos φ₂
      rw [hcos, ← hz2_norm, Complex.cos_arg hz2_ne]; change z₂.re = ‖z₂‖ * (z₂.re / ‖z₂‖)
      field_simp [norm_ne_zero_iff.mpr hz2_ne]
    · change u₂ 1 = ‖u₂‖ * Real.sin φ₂
      rw [hsin, ← hz2_norm, Complex.sin_arg]; change z₂.im = ‖z₂‖ * (z₂.im / ‖z₂‖)
      field_simp [norm_ne_zero_iff.mpr hz2_ne]
  set Δ := φ₂ - φ₁
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ, φ₂]
    split_ifs with h
    · linarith
    · have h1 := Complex.neg_pi_lt_arg z₂
      have h2 := Complex.arg_le_pi z₁
      linarith
  have hΔ_lt2pi : Δ < 2 * Real.pi := by
    dsimp only [Δ, φ₂]
    split_ifs with h
    · have h1 := Complex.neg_pi_lt_arg z₁
      have h2 := Complex.arg_le_pi z₂
      linarith
    · push Not at h
      have hlt : φ₂_raw < φ₁ := lt_of_le_of_ne h (Ne.symm hφ_ne)
      linarith
  have hsinΔ_eq : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = ‖u₁‖ * ‖u₂‖ * Real.sin Δ := by
    have h10 : u₁ 0 = ‖u₁‖ * Real.cos φ₁ := by
      simpa [dirVec] using congrArg (fun p : E2 ↦ p 0) hu1_eq
    have h11 : u₁ 1 = ‖u₁‖ * Real.sin φ₁ := by
      simpa [dirVec] using congrArg (fun p : E2 ↦ p 1) hu1_eq
    have h20 : u₂ 0 = ‖u₂‖ * Real.cos φ₂ := by
      simpa [dirVec] using congrArg (fun p : E2 ↦ p 0) hu2_eq
    have h21 : u₂ 1 = ‖u₂‖ * Real.sin φ₂ := by
      simpa [dirVec] using congrArg (fun p : E2 ↦ p 1) hu2_eq
    rw [h10, h11, h20, h21, Real.sin_sub]
    ring
  have hcosΔ_eq : inner ℝ u₁ u₂ = ‖u₁‖ * ‖u₂‖ * Real.cos Δ := by
    have h10 : u₁ 0 = ‖u₁‖ * Real.cos φ₁ := by
      simpa [dirVec] using congrArg (fun p : E2 ↦ p 0) hu1_eq
    have h11 : u₁ 1 = ‖u₁‖ * Real.sin φ₁ := by
      simpa [dirVec] using congrArg (fun p : E2 ↦ p 1) hu1_eq
    have h20 : u₂ 0 = ‖u₂‖ * Real.cos φ₂ := by
      simpa [dirVec] using congrArg (fun p : E2 ↦ p 0) hu2_eq
    have h21 : u₂ 1 = ‖u₂‖ * Real.sin φ₂ := by
      simpa [dirVec] using congrArg (fun p : E2 ↦ p 1) hu2_eq
    rw [inner_eq, h10, h11, h20, h21, Real.cos_sub]
    ring
  have hsinΔ_pos : 0 < Real.sin Δ := by
    rw [hsinΔ_eq] at hdet
    nlinarith [mul_pos h1pos h2pos]
  have hsin_nonpos_Icc : ∀ x : ℝ, Real.pi ≤ x → x ≤ 2 * Real.pi → Real.sin x ≤ 0 := fun x h1 h2 =>
    by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  have hΔ_lt_pi : Δ < Real.pi := by
    by_contra hge; push Not at hge
    linarith [hsin_nonpos_Icc Δ hge hΔ_lt2pi.le]
  have hsin_sum_pos : 0 < Real.sin (Δ + ζ) := by
    rw [hcosΔ_eq, hsinΔ_eq] at hang
    have hcomb : ‖u₁‖ * ‖u₂‖ * Real.cos Δ * Real.sin ζ + ‖u₁‖ * ‖u₂‖ * Real.sin Δ * Real.cos ζ =
        ‖u₁‖ * ‖u₂‖ * Real.sin (Δ + ζ) := by
      rw [Real.sin_add]; ring
    rw [hcomb] at hang
    nlinarith [mul_pos h1pos h2pos]
  have hΔ_lt_pi_sub : Δ < Real.pi - ζ := by
    by_contra hge; push Not at hge
    linarith [hsin_nonpos_Icc (Δ + ζ) (by linarith) (by linarith)]
  refine ⟨(φ₁ + φ₂) / 2 + Real.pi, fun α hα ⟨q, hqK, hqeq⟩ => ?_⟩
  have hα1_lo : Real.pi / 2 < α - φ₁ := by linarith [hα.1]
  have hα1_hi : α - φ₁ < Real.pi + Real.pi / 2 := by linarith [hα.2]
  have hα2_lo : Real.pi / 2 < α - φ₂ := by linarith [hα.1]
  have hα2_hi : α - φ₂ < Real.pi + Real.pi / 2 := by linarith [hα.2]
  have hcos1_neg : Real.cos (α - φ₁) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα1_lo hα1_hi
  have hcos2_neg : Real.cos (α - φ₂) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα2_lo hα2_hi
  have hp1 : proj α u₁ < 0 := by
    rw [hu1_eq, proj_smul]
    have : proj α (dirVec φ₁) = Real.cos (α - φ₁) := by
      simp [proj, dirVec, Real.cos_sub]; ring
    rw [this]; exact mul_neg_of_pos_of_neg h1pos hcos1_neg
  have hp2 : proj α u₂ < 0 := by
    rw [hu2_eq, proj_smul]
    have : proj α (dirVec φ₂) = Real.cos (α - φ₂) := by
      simp [proj, dirVec, Real.cos_sub]; ring
    rw [this]; exact mul_neg_of_pos_of_neg h2pos hcos2_neg
  obtain ⟨c₁, c₂, hc₁, hc₂, hcpos, hqp⟩ := hcone q hqK
  have hdiff : proj α q - proj α p < 0 := by
    rw [← proj_sub, hqp, proj_add, proj_smul, proj_smul]
    by_cases hc1' : 0 < c₁
    · nlinarith
    · have hc2' : 0 < c₂ := by linarith
      nlinarith
  linarith

/-- Viewing-angle lemma for the unit disk: any point `p` with `‖p‖ > 1 + r` (`r > 0`) admits an
open angle interval of length `ζ = 2 * arccos (1 / (1 + r))` whose lines through `p` miss
`unitDisk`. -/
lemma missing_arc_of_outside_unitDisk {r : ℝ} (hr : 0 < r) {p : E2} (hp : 1 + r < ‖p‖) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - Real.arccos (1 / (1 + r))) (α₀ + Real.arccos (1 / (1 + r))),
      proj α p ∉ proj α '' unitDisk := by
  have hp_pos : 0 < ‖p‖ := by linarith
  have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
  let z : ℂ := ⟨p 0, p 1⟩
  have hz_ne : z ≠ 0 := fun h => hp_ne (by
    ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h)
  have hz_norm : ‖z‖ = ‖p‖ := by
    have hsq : ‖z‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
    nlinarith [norm_nonneg z, norm_nonneg p]
  set φ := Complex.arg z
  have hp_eq : p = ‖p‖ • dirVec φ := by
    ext i; fin_cases i
    · change p 0 = ‖p‖ * Real.cos φ
      rw [← hz_norm, Complex.cos_arg hz_ne]; change z.re = ‖z‖ * (z.re / ‖z‖)
      field_simp [norm_ne_zero_iff.mpr hz_ne]
    · change p 1 = ‖p‖ * Real.sin φ
      rw [← hz_norm, Complex.sin_arg]; change z.im = ‖z‖ * (z.im / ‖z‖)
      field_simp [norm_ne_zero_iff.mpr hz_ne]
  refine ⟨φ, fun α hα ⟨q, hqU, hqeq⟩ => ?_⟩
  have h1r_pos : 0 < 1 + r := by linarith
  have hinv_le1 : 1 / (1 + r) ≤ 1 := (div_le_one h1r_pos).mpr (by linarith)
  have hinv_nn : 0 ≤ 1 / (1 + r) := by positivity
  have harg_lt : |α - φ| < Real.arccos (1 / (1 + r)) := abs_lt.mpr ⟨by linarith [hα.1],
    by linarith [hα.2]⟩
  have harc_le : Real.arccos (1 / (1 + r)) ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hinv_nn
  have hcos_gt : 1 / (1 + r) < Real.cos (α - φ) := by
    rw [← Real.cos_arccos (by linarith) hinv_le1, ← Real.cos_abs (α - φ)]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, harg_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨Real.arccos_nonneg _, by linarith [Real.pi_pos]⟩ harg_lt
  have hproj_p : 1 < proj α p := by
    rw [hp_eq, proj_smul]
    have hdir : proj α (dirVec φ) = Real.cos (α - φ) := by
      simp [proj, dirVec, Real.cos_sub]; ring
    rw [hdir]
    have h1 : (1 + r) * (1 / (1 + r)) = 1 := mul_one_div_cancel h1r_pos.ne'
    have hcos_pos : 0 < Real.cos (α - φ) := lt_trans (by positivity) hcos_gt
    nlinarith
  have hproj_q : proj α q ≤ 1 := by
    have hq_norm : ‖q‖ ≤ 1 := by simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using hqU
    exact (le_abs_self _).trans ((abs_proj_le_norm α q).trans hq_norm)
  linarith

end PlanarOpaqueSets
