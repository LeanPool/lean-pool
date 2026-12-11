/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ActualEqualWeightReduction
public import LeanPool.FermiWindowDepletion.C181Broader.ActualNormalizedRoofTranslation
import all LeanPool.FermiWindowDepletion.C181Broader.ActualWeightedRoofCuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Actual Roof Homothety Converse -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

private theorem actual_unit_volume_scale {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ))
    (kpos : 0 < volume.real K) :
    let s := (volume.real K)^((d : ℝ) + 1)⁻¹
    volume.real (s⁻¹ • K)=1 := by
  let s := (volume.real K)^((d : ℝ) + 1)⁻¹
  have sp : 0<s := Real.rpow_pos_of_pos kpos _
  have dp : 0<((d : ℝ) + 1)⁻¹ := by positivity
  apply (Real.rpow_left_inj ENNReal.toReal_nonneg zero_le_one dp.ne').mp
  change (volume (s⁻¹ • K)).toReal^((d : ℝ) + 1)⁻¹=1^((d : ℝ) + 1)⁻¹
  rw [scaled_roof_vol (inv_pos.mpr sp), Real.one_rpow]
  change (s⁻¹ ^ (d + 1) * volume.real K)^((d : ℝ) + 1)⁻¹ = 1
  rw [scaled_roof_root (d:=d) (x:=volume.real K) (inv_pos.mpr sp) kpos.le]
  exact inv_mul_cancel₀ sp.ne'

/-- Strictness for the exact product-space limiting hard roofs, with arbitrary
positive volumes and no chosen ratio or equal-mass hypothesis. -/
theorem actual_roof_positive_homothety_of_equal_BM {d : ℕ} (K L W : Set ((Fin d → ℝ) × ℝ))
    (kc : IsCompact K) (lc : IsCompact L) (wc : IsCompact W) (kv : Convex ℝ K) (lv : Convex ℝ L)
    (kp : 0 < volume.real K) (lp : 0 < volume.real L) (wp : 0 < volume.real W)
    (inc : K + L ⊆ W) (eq : (volume.real K) ^ ((d : ℝ) + 1)⁻¹ + (volume.real L) ^ ((d : ℝ) + 1)⁻¹ =
      (volume.real W) ^ ((d : ℝ) + 1)⁻¹) :
    ∃ (b : ℝ) (v : (Fin d→ℝ)×ℝ), 0<b ∧ L = (fun x => b • x + v) '' K := by
  let r := ((d : ℝ) + 1)⁻¹
  let s := (volume.real K)^r
  let t := (volume.real L)^r
  have sp : 0<s := Real.rpow_pos_of_pos kp _
  have tp : 0<t := Real.rpow_pos_of_pos lp _
  have p := add_pos sp tp
  let X := t⁻¹ • L
  let Y := s⁻¹ • K
  let Z := (s + t)⁻¹ • W
  have ex : volume.real X=1 := actual_unit_volume_scale L lp
  have ey : volume.real Y=1 := actual_unit_volume_scale K kp
  have ez : volume.real Z=1 := by
    have tr : s + t=(volume.real W)^r := eq
    change volume.real ((s + t)⁻¹ • W)=1
    rw [tr];exact actual_unit_volume_scale W wp
  have ratios : t / (s + t) + s / (s + t)=1 := by rw [← add_div, add_comm, div_self p.ne']
  have weighted : (t / (s + t)) • X + (s / (s + t)) • Y ⊆ Z := by
    rintro _ ⟨_, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, _, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    refine ⟨k + l, inc (add_mem_add hk hl), ?_⟩
    change (s + t)⁻¹ • (k + l)=(t / (s + t)) • (t⁻¹ • l) + (s / (s + t)) • (s⁻¹ • k)
    rw [smul_add, smul_smul, smul_smul, show t / (s + t) * t⁻¹=(s + t)⁻¹ by field_simp [tp.ne',
      p.ne'],
      show s / (s + t) * s⁻¹=(s + t)⁻¹ by field_simp [sp.ne', p.ne'], add_comm]
  have xc : IsCompact X := lc.smul _
  have yc : IsCompact Y := kc.smul _
  have xv : Convex ℝ X := lv.smul _
  have yv : Convex ℝ Y := kv.smul _
  let M := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y
  have em : volume.real M=1 := unit_roof_midpoint_eq_one_of_weighted X Y Z xc yc (wc.smul _) xv yv
    ex ey ez (div_pos tp p) (div_pos sp p) ratios weighted
  have ne (B : Set ((Fin d→ℝ)×ℝ)) (mass : volume.real B=1) : B.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no, measureReal_empty] at mass
    exact zero_ne_one mass
  have mat := actual_unit_midpoint_forces_translation X Y M xc yc ((xc.smul _).add (yc.smul _))
    (ne X ex) (ne Y ey) (ne M em) xv yv ((xv.smul _).add (yv.smul _)) ex ey em (fun _ h => h)
  let w := unitRoofCentroid X-unitRoofCentroid Y
  have translated : X=(fun x => x + w) '' Y := mat
  have scaled : t • X = (fun x => (t * s⁻¹) • x + t • w) '' K := by
    rw [translated]
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, by change (t * s⁻¹) • x + t • w = t • (s⁻¹ • x + w);rw [smul_add, smul_smul]⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨s⁻¹ • x + w, ⟨s⁻¹ • x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      change t • (s⁻¹ • x + w) = (t * s⁻¹) • x + t • w
      rw [smul_add, smul_smul]
  change t • (t⁻¹ • L)=_ at scaled
  rw [smul_smul, mul_inv_cancel₀ tp.ne', one_smul] at scaled
  exact ⟨t * s⁻¹, t • w, mul_pos tp (inv_pos.mpr sp), scaled⟩

end C181Broader
