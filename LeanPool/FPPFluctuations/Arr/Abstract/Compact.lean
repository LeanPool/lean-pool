/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Compactness and continuous extrema of fields

The compact-open topology allows passage to the limit in spatial extrema on fixed
compact sets. Bounds at the origin and on the oscillations give compact families.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FPPFluctuations.Arr

private theorem isCompact_box (N : ℝ) : IsCompact (box N) :=
  isCompact_Icc.prod isCompact_Icc

private theorem zero_mem_box {N : ℝ} (hN : 0 ≤ N) : (0, 0) ∈ box N :=
  ⟨⟨neg_nonpos.mpr hN, hN⟩, ⟨neg_nonpos.mpr hN, hN⟩⟩

private def modulusDomain (N δ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (box N ×ˢ box N) ∩ {z | dist z.1 z.2 ≤ δ}

private theorem isCompact_modulusDomain (N δ : ℝ) : IsCompact (modulusDomain N δ) :=
  ((isCompact_box N).prod (isCompact_box N)).inter_right
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const)

private theorem ciSup_real_le_of_nonneg {ι : Sort*} {g : ι → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hg : ∀ i, g i ≤ a) : (⨆ i, g i) ≤ a := by
  rcases isEmpty_or_nonempty ι with h | h
  · simpa only [iSup_of_empty', Real.sSup_empty] using ha
  · exact ciSup_le hg

private theorem fieldModulus_eq_sSup (f : FieldMap) {N δ : ℝ}
    (hN : 0 ≤ N) (hδ : 0 ≤ δ) :
    fieldModulus f N δ = sSup ((fun z : (ℝ × ℝ) × (ℝ × ℝ) => |f z.1 - f z.2|) ''
      modulusDomain N δ) := by
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => |f z.1 - f z.2|
  have hg : Continuous g := (f.continuous.comp continuous_fst |>.sub
    (f.continuous.comp continuous_snd)).abs
  have hb := (isCompact_modulusDomain N δ).bddAbove_image hg.continuousOn
  have hz : ((0, 0), (0, 0)) ∈ modulusDomain N δ :=
    ⟨⟨zero_mem_box hN, zero_mem_box hN⟩, by simpa only [mem_ofPred_eq, dist_self] using hδ⟩
  have hnonneg : 0 ≤ sSup (g '' modulusDomain N δ) := by
    simpa only [g, sub_self, abs_zero] using le_csSup hb (mem_image_of_mem g hz)
  have hle (x y : box N) (hxy : dist (x : ℝ × ℝ) y ≤ δ) :
      |f x - f y| ≤ sSup (g '' modulusDomain N δ) :=
    le_csSup hb (mem_image_of_mem g (show ((x : ℝ × ℝ), (y : ℝ × ℝ)) ∈ modulusDomain N δ
      from ⟨⟨x.property, y.property⟩, hxy⟩))
  have hinner (x y : box N) :
      (⨆ _ : dist (x : ℝ × ℝ) y ≤ δ, |f x - f y|) ≤ sSup (g '' modulusDomain N δ) :=
    ciSup_real_le_of_nonneg hnonneg (hle x y)
  have hmiddle (x : box N) :
      (⨆ (y : box N) (_ : dist (x : ℝ × ℝ) y ≤ δ), |f x - f y|) ≤
        sSup (g '' modulusDomain N δ) :=
    ciSup_real_le_of_nonneg hnonneg (hinner x)
  refine le_antisymm (ciSup_real_le_of_nonneg hnonneg hmiddle) ?_
  refine csSup_le ((show (modulusDomain N δ).Nonempty from ⟨_, hz⟩).image g) ?_
  rintro _ ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
  let x' : box N := ⟨x, hx⟩
  let y' : box N := ⟨y, hy⟩
  have hmid : BddAbove (range fun b : box N =>
      ⨆ _ : dist (x' : ℝ × ℝ) b ≤ δ, |f x' - f b|) :=
    ⟨_, by rintro _ ⟨b, rfl⟩; exact hinner x' b⟩
  have hout : BddAbove (range fun a : box N =>
      ⨆ (b : box N) (_ : dist (a : ℝ × ℝ) b ≤ δ), |f a - f b|) :=
    ⟨_, by rintro _ ⟨a, rfl⟩; exact hmiddle a⟩
  exact ((le_ciSup (f := fun _ : dist x y ≤ δ => g (x, y))
    ⟨g (x, y), by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hxy).trans
    (le_ciSup hmid y')).trans (le_ciSup hout x')

theorem continuous_fieldModulus {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ δ) :
    Continuous fun f : FieldMap => fieldModulus f N δ := by
  simp_rw [fieldModulus_eq_sSup _ hN hδ]
  apply (isCompact_modulusDomain N δ).continuous_sSup
  exact ((continuous_fst.eval continuous_snd.fst).sub
    (continuous_fst.eval continuous_snd.snd)).abs

private theorem abs_sub_le_fieldModulus (f : FieldMap) {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ δ)
    {x y : ℝ × ℝ} (hx : x ∈ box N) (hy : y ∈ box N) (hxy : dist x y ≤ δ) :
    |f x - f y| ≤ fieldModulus f N δ := by
  rw [fieldModulus_eq_sSup f hN hδ]
  exact le_csSup ((isCompact_modulusDomain N δ).bddAbove_image
    ((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd)).abs.continuousOn)
    (mem_image_of_mem _ (show (x, y) ∈ modulusDomain N δ from ⟨⟨hx, hy⟩, hxy⟩))

/-- A nonnegative bound on the modulus is equivalent to the corresponding pairwise bound. -/
theorem fieldModulus_le_iff (f : FieldMap) {N δ a : ℝ}
    (hN : 0 ≤ N) (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    fieldModulus f N δ ≤ a ↔
      ∀ x ∈ box N, ∀ y ∈ box N, dist x y ≤ δ → |f x - f y| ≤ a := by
  refine ⟨fun h x hx y hy hxy => (abs_sub_le_fieldModulus f hN hδ hx hy hxy).trans h, ?_⟩
  intro h
  exact ciSup_real_le_of_nonneg ha fun x => ciSup_real_le_of_nonneg ha fun y =>
    ciSup_real_le_of_nonneg ha (h x x.property y y.property)

private theorem exists_box_ball (x : ℝ × ℝ) : ∃ N : ℕ, Metric.ball x 1 ⊆ box N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max |x.1| |x.2| + 1)
  have h₁ : |x.1| + 1 < (N : ℝ) :=
    (add_le_add_left (le_max_left |x.1| |x.2|) 1).trans_lt hN
  have h₂ : |x.2| + 1 < (N : ℝ) :=
    (add_le_add_left (le_max_right |x.1| |x.2|) 1).trans_lt hN
  refine ⟨N, fun y hy => ⟨?_, ?_⟩⟩
  · have hy₁ : dist y.1 x.1 < 1 := (le_max_left _ _).trans_lt (Metric.mem_ball.mp hy)
    rw [Real.dist_eq] at hy₁
    have ht : |y.1| ≤ |y.1 - x.1| + |x.1| := by
      simpa only [sub_zero] using abs_sub_le y.1 x.1 0
    exact abs_le.mp (by linarith only [ht, hy₁, h₁])
  · have hy₂ : dist y.2 x.2 < 1 := (le_max_right _ _).trans_lt (Metric.mem_ball.mp hy)
    rw [Real.dist_eq] at hy₂
    have ht : |y.2| ≤ |y.2 - x.2| + |x.2| := by
      simpa only [sub_zero] using abs_sub_le y.2 x.2 0
    exact abs_le.mp (by linarith only [ht, hy₂, h₂])

private theorem isOpen_pointwise_bounded {S : Set FieldMap}
    (hS : Equicontinuous (fun (f : S) (x : ℝ × ℝ) => (f : FieldMap) x)) :
    IsClopen {x : ℝ × ℝ | ∃ B : ℝ, ∀ f : S, |(f : FieldMap) x| ≤ B} := by
  let U := {x : ℝ × ℝ | ∃ B : ℝ, ∀ f : S, |(f : FieldMap) x| ≤ B}
  have hlocal (x : ℝ × ℝ) : ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ U ↔ x ∈ U := by
    obtain ⟨r, hr, h⟩ := Metric.equicontinuousAt_iff.mp (hS x) 1 one_pos
    refine ⟨r, hr, fun y hy => ?_⟩
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨B + 1, fun f => ?_⟩
      have hd := h y (Metric.mem_ball.mp hy) f
      rw [Real.dist_eq] at hd
      have ht : |(f : FieldMap) x| ≤ |(f : FieldMap) x - (f : FieldMap) y| +
          |(f : FieldMap) y| := by
        simpa only [sub_zero] using abs_sub_le ((f : FieldMap) x) ((f : FieldMap) y) 0
      linarith only [ht, hd, hB f]
    · rintro ⟨B, hB⟩
      refine ⟨B + 1, fun f => ?_⟩
      have hd := h y (Metric.mem_ball.mp hy) f
      rw [dist_comm, Real.dist_eq] at hd
      have ht : |(f : FieldMap) y| ≤ |(f : FieldMap) y - (f : FieldMap) x| +
          |(f : FieldMap) x| := by
        simpa only [sub_zero] using abs_sub_le ((f : FieldMap) y) ((f : FieldMap) x) 0
      linarith only [ht, hd, hB f]
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff]
    exact Metric.isOpen_iff.mpr fun x hx =>
      let ⟨r, hr, h⟩ := hlocal x
      ⟨r, hr, fun y hy hUy => hx ((h y hy).mp hUy)⟩
  · exact Metric.isOpen_iff.mpr fun x hx =>
      let ⟨r, hr, h⟩ := hlocal x
      ⟨r, hr, fun y hy => (h y hy).mpr hx⟩

/-- Arzelà–Ascoli for `C(ℝ × ℝ, ℝ)`: a bound at the origin and a prescribed modulus on every square
give a compact set. -/
theorem isCompact_modulusSet (A : ℝ) (δ : ℕ → ℕ → ℝ) (hδ : ∀ N k, 0 < δ N k) :
    IsCompact {f : FieldMap | |f (0, 0)| ≤ A ∧ ∀ N k : ℕ, fieldModulus f N (δ N k) ≤ 1 / (k + 1)} :=
    by
  let S := {f : FieldMap | |f (0, 0)| ≤ A ∧ ∀ N k : ℕ, fieldModulus f N (δ N k) ≤ 1 / (k + 1)}
  change IsCompact S
  have hS_closed : IsClosed S := by
    have hS_eq : S = {f | |(f : FieldMap) (0, 0)| ≤ A} ∩
        ⋂ (N : ℕ) (k : ℕ), {f | fieldModulus f N (δ N k) ≤ 1 / (k + 1)} := by
      ext f
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hS_eq]
    exact (isClosed_le (continuous_eval_const (0, 0)).abs continuous_const).inter
      (isClosed_iInter fun N => isClosed_iInter fun k =>
        isClosed_le (continuous_fieldModulus (Nat.cast_nonneg N) (hδ N k).le) continuous_const)
  have hequi : Equicontinuous (fun (f : S) (x : ℝ × ℝ) => (f : FieldMap) x) := by
    intro x
    refine Metric.equicontinuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_box_ball x
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨min 1 (δ N k), lt_min one_pos (hδ N k), fun y hy f => ?_⟩
    have hx := hN (Metric.mem_ball_self one_pos)
    have hy' := hN (Metric.mem_ball.mpr (hy.trans_le (min_le_left _ _)))
    rw [Real.dist_eq]
    exact ((abs_sub_le_fieldModulus f (Nat.cast_nonneg N) (hδ N k).le hx hy'
      (dist_comm y x ▸ (hy.trans_le (min_le_right _ _)).le)).trans (f.property.2 N k)).trans_lt hk
  let U := {x : ℝ × ℝ | ∃ B : ℝ, ∀ f : S, |(f : FieldMap) x| ≤ B}
  have horigin : (0, 0) ∈ U := ⟨A, fun f => f.property.1⟩
  have hU : U = univ := (isClopen_iff.mp (isOpen_pointwise_bounded hequi)).resolve_left
    (ne_empty_iff_nonempty.mpr ⟨_, horigin⟩)
  rw [← hS_closed.closure_eq]
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun (f : FieldMap) (z : ℝ × ℝ) => f z)
    (𝔖 := {K : Set (ℝ × ℝ) | IsCompact K}) (fun _ h => h) ?_ ?_ ?_
  · refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    change IsClosed (range (ContinuousMap.toUniformOnFunIsCompact (α := ℝ × ℝ) (β := ℝ)))
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  · exact fun _ _ => hequi.equicontinuousOn _
  · intro _ _ x _
    obtain ⟨B, hB⟩ : x ∈ U := hU ▸ mem_univ x
    exact ⟨Icc (-B) B, isCompact_Icc, fun f hf => abs_le.mp (hB ⟨f, hf⟩)⟩

/-- The truncated composition `inf_{|z| ≤ K} (F(x, z) + G(z, y))`. -/
def infOver (K : ℝ) (F G : FieldMap) (x y : ℝ) : ℝ :=
  ⨅ z : Set.Icc (-K) K, (F (x, z) + G ((z : ℝ), y))

theorem continuous_infOver {K : ℝ} (_hK : 0 ≤ K) :
    Continuous fun q : FieldMap × FieldMap × (ℝ × ℝ) => infOver K q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let g (q : FieldMap × FieldMap × (ℝ × ℝ)) (z : ℝ) :=
    q.1 (q.2.2.1, z) + q.2.1 (z, q.2.2.2)
  have hg : Continuous ↿g :=
    (continuous_fst.fst.eval (continuous_fst.snd.snd.fst.prodMk continuous_snd)).add
      (continuous_fst.snd.fst.eval (continuous_snd.prodMk continuous_fst.snd.snd.snd))
  have heq (q : FieldMap × FieldMap × (ℝ × ℝ)) :
      infOver K q.1 q.2.1 q.2.2.1 q.2.2.2 = sInf (g q '' Icc (-K) K) := by
    rw [infOver, iInf]
    congr 1
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  simpa only [heq] using isCompact_Icc.continuous_sInf hg

theorem continuous_cellMin (p : TimePair) {h : ℝ} (_hh : 0 ≤ h) (j : ℤ) :
    Continuous fun ζ : FieldArray => cellMin ζ p h j := by
  let X := Icc (-h / 2) (h / 2)
  let Y := Icc (h * j - h / 2) (h * j + h / 2)
  let g (ζ : FieldArray) (q : ℝ × ℝ) := ζ p q
  have hg : Continuous ↿g := ((continuous_apply p).comp continuous_fst).eval continuous_snd
  have hXY : IsCompact (X ×ˢ Y) := isCompact_Icc.prod isCompact_Icc
  have heq (ζ : FieldArray) : cellMin ζ p h j = sInf (g ζ '' (X ×ˢ Y)) := by
    let f : X × Y → ℝ := fun q => g ζ (q.1, q.2)
    have hrange : range f = g ζ '' (X ×ˢ Y) := by
      ext a
      constructor
      · rintro ⟨⟨x, y⟩, rfl⟩
        exact ⟨(x, y), ⟨x.property, y.property⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    have hb : BddBelow (range f) := hrange ▸
      hXY.bddBelow_image (ζ p).continuous.continuousOn
    change (⨅ (x : X) (y : Y), f (x, y)) = _
    rw [← ciInf_prod hb, iInf, hrange]
  simpa only [heq] using hXY.continuous_sInf hg

end FPPFluctuations.Arr
