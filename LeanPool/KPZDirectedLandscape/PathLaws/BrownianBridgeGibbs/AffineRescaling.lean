/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Comparison
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTailAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.Uniqueness

/-! Affine rescaling of free Brownian bridges. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.BrownianBridgeGibbs

/-- The affine time map sends the original interval into its scaled interval. -/
def affineIntervalTime {a b : ℝ} (c : ℝ≥0) (e : ℝ) :
    C(Set.Icc a b, Set.Icc (e + c * a) (e + c * b)) :=
  ⟨fun t => ⟨e + c * t.val,
    add_le_add (le_refl e) (mul_le_mul_of_nonneg_left t.property.1 c.coe_nonneg),
    add_le_add (le_refl e) (mul_le_mul_of_nonneg_left t.property.2 c.coe_nonneg)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- Rescale a curve in time and space and add an affine function. -/
noncomputable def affineBridgeRescale {a b : ℝ} (c : ℝ≥0) (e u v : ℝ)
    (p : C(Set.Icc (e + c * a) (e + c * b), ℝ)) : C(Set.Icc a b, ℝ) :=
  ⟨fun t => (Real.sqrt c)⁻¹ * p (affineIntervalTime c e t) + u + v * t.val,
    by fun_prop⟩

/-- The rescaling is continuous in the curve, by `ContinuousMap.continuous_precomp`.
Task brief: free-bridge rescaling helper, motivating the change of coordinates in
Corwin–Hammond `d.cntx` and `rescaledHBGP`. -/
theorem continuous_affineBridgeRescale {a b : ℝ} (c : ℝ≥0) (e u v : ℝ) :
    Continuous (affineBridgeRescale (a := a) (b := b) c e u v) := by
  -- Precomposition, scalar multiplication and adding a fixed curve are continuous.
  have h : Continuous (fun p : C(Set.Icc (e + c * a) (e + c * b), ℝ) =>
      (Real.sqrt c)⁻¹ • p.comp (affineIntervalTime c e) +
        (⟨fun t => u + v * t.val, by fun_prop⟩ : C(Set.Icc a b, ℝ))) := by
    fun_prop
  convert h using 1
  funext p
  ext t
  simp only [affineBridgeRescale, add_apply, smul_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul]
  ring

/-- The rescaling preserves pointwise order, by nonnegativity of the square root.
Task brief: free-bridge rescaling helper, motivating the change of coordinates in
Corwin–Hammond `d.cntx` and `rescaledHBGP`. -/
theorem monotone_affineBridgeRescale {a b : ℝ} (c : ℝ≥0) (e u v : ℝ) :
    Monotone (affineBridgeRescale (a := a) (b := b) c e u v) := by
  intro p q hp t
  -- The nonnegative spatial factor preserves the pointwise comparison.
  change (Real.sqrt c)⁻¹ * p (affineIntervalTime c e t) + u + v * t.val ≤
    (Real.sqrt c)⁻¹ * q (affineIntervalTime c e t) + u + v * t.val
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hp _) (inv_nonneg.mpr (Real.sqrt_nonneg _))) (le_refl u))
      (le_refl (v * t.val))

private noncomputable def wienerScale (c : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => (Real.sqrt c)⁻¹ * w (c * t), by fun_prop⟩

private theorem measurable_wienerScale (c : ℝ≥0) : Measurable (wienerScale c) := by
  -- Each evaluation is a multiple of an evaluation of the original path.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (c * t)).const_mul _

private theorem map_wienerScale (c : ℝ≥0) (hc : c ≠ 0)
    (W W' : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (hW' : IsBrownianReal (fun t w => w t) (W' : Measure C(ℝ≥0, ℝ))) :
    (W : Measure C(ℝ≥0, ℝ)).map (wienerScale c) = W' := by
  -- Brownian scaling gives a Brownian coordinate process on the mapped law.
  have hb : IsBrownianReal (fun t w => wienerScale c w t) (W : Measure C(ℝ≥0, ℝ)) :=
    hW.smul hc
  let V := W.map (wienerScale c)
  have hV : IsBrownianReal (fun t w => w t) (V : Measure C(ℝ≥0, ℝ)) :=
    brownian_continuousPath_map _ _ hb
  -- Uniqueness identifies the mapped path law with the target law.
  have heq := Provider.brownian_coordinate_law_eq V W' hV hW'
  exact congrArg (fun ν : ProbabilityMeasure C(ℝ≥0, ℝ) =>
    (ν : Measure C(ℝ≥0, ℝ))) heq

private theorem affineBridgeRescale_path {a b : ℝ} (h : a < b)
    (c : ℝ≥0) (hc : 0 < c) (e u v y x : ℝ) (w : C(ℝ≥0, ℝ)) :
    let H : e + (c : ℝ) * a < e + (c : ℝ) * b :=
      add_lt_add_right (mul_lt_mul_of_pos_left h (by exact_mod_cast hc)) e
    affineBridgeRescale c e u v (brownianBridgePath H y x w) =
      brownianBridgePath h ((Real.sqrt c)⁻¹ * y + u + v * a)
        ((Real.sqrt c)⁻¹ * x + u + v * b) (wienerScale c w) := by
  dsimp only
  ext t
  -- Both elapsed time and duration acquire the same factor c.
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  have he : e + (c : ℝ) * t.val - (e + (c : ℝ) * a) = c * (t.val - a) := by ring
  have hd : e + (c : ℝ) * b - (e + (c : ℝ) * a) = c * (b - a) := by ring
  have hr : (e + (c : ℝ) * t.val - (e + (c : ℝ) * a)) /
      (e + (c : ℝ) * b - (e + (c : ℝ) * a)) = (t.val - a) / (b - a) := by
    rw [he, hd, mul_div_mul_left _ _ hc']
  -- Identify the two Brownian evaluations and expand the endpoint chord.
  change (Real.sqrt c)⁻¹ * (w ⟨_, _⟩ - _ * w ⟨_, _⟩ + y + _ * (x - y)) + u + v * t.val = _
  dsimp only [affineIntervalTime, ContinuousMap.coe_mk]
  rw [hr]
  have ht : (⟨e + (c : ℝ) * t.val - (e + (c : ℝ) * a),
      sub_nonneg.mpr
        (add_le_add (le_refl e) (mul_le_mul_of_nonneg_left t.property.1 c.coe_nonneg))⟩ : ℝ≥0) =
      c * NNReal.mk (t.val - a) (sub_nonneg.mpr t.property.1) := by
    apply NNReal.eq
    exact he
  have hT : (⟨e + (c : ℝ) * b - (e + (c : ℝ) * a),
      sub_nonneg.mpr
        (add_le_add (le_refl e) (mul_le_mul_of_nonneg_left h.le c.coe_nonneg))⟩ : ℝ≥0) =
      c * NNReal.mk (b - a) (sub_nonneg.mpr h.le) := by
    apply NNReal.eq
    exact hd
  rw [ht, hT]
  change (Real.sqrt c)⁻¹ * (w (c * NNReal.mk (t.val - a) (sub_nonneg.mpr t.property.1)) -
      ((t.val - a) / (b - a)) * w (c * NNReal.mk (b - a) (sub_nonneg.mpr h.le)) +
      y + ((t.val - a) / (b - a)) * (x - y)) + u + v * t.val =
    (Real.sqrt c)⁻¹ * w (c * NNReal.mk (t.val - a) (sub_nonneg.mpr t.property.1)) -
      ((t.val - a) / (b - a)) * ((Real.sqrt c)⁻¹ * w (c * NNReal.mk (b - a) (sub_nonneg.mpr h.le)))
          +
      ((Real.sqrt c)⁻¹ * y + u + v * a) + ((t.val - a) / (b - a)) *
      (((Real.sqrt c)⁻¹ * x + u + v * b) - ((Real.sqrt c)⁻¹ * y + u + v * a))
  have hab : b - a ≠ 0 := ne_of_gt (sub_pos.mpr h)
  field_simp
  ring

/-- Affine rescaling maps a free bridge to the free bridge with rescaled endpoints,
using `brownianBridgePath` and `Provider.brownian_coordinate_law_eq`. Task brief:
free-bridge rescaling helper, motivating the change of coordinates in Corwin–Hammond
`d.cntx` and `rescaledHBGP`. -/
theorem map_affineBridgeRescale_brownianBridgeLaw {a b : ℝ} (h : a < b)
    (c : ℝ≥0) (hc : 0 < c) (e u v y x : ℝ)
    (W W' : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (hW' : IsBrownianReal (fun t w => w t) (W' : Measure C(ℝ≥0, ℝ))) :
    let H : e + (c : ℝ) * a < e + (c : ℝ) * b :=
      add_lt_add_right (mul_lt_mul_of_pos_left h (by exact_mod_cast hc)) e
    (brownianBridgeLaw H y x W : Measure C(Set.Icc (e + c * a) (e + c * b), ℝ)).map
      (affineBridgeRescale c e u v) =
    (brownianBridgeLaw h ((Real.sqrt c)⁻¹ * y + u + v * a)
      ((Real.sqrt c)⁻¹ * x + u + v * b) W' : Measure C(Set.Icc a b, ℝ)) := by
  dsimp only
  -- Compose the bridge construction with the rescaling map.
  change ((W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath _ y x)).map
    (affineBridgeRescale c e u v) = _
  rw [Measure.map_map (continuous_affineBridgeRescale c e u v).measurable
    (measurable_brownianBridgePath _ y x)]
  -- The path identity moves the scaling to the Brownian input.
  have hp : affineBridgeRescale c e u v ∘ brownianBridgePath
      (add_lt_add_right (mul_lt_mul_of_pos_left h (by exact_mod_cast hc)) e) y x =
      brownianBridgePath h ((Real.sqrt c)⁻¹ * y + u + v * a)
        ((Real.sqrt c)⁻¹ * x + u + v * b) ∘ wienerScale c := by
    funext w
    exact affineBridgeRescale_path h c hc e u v y x w
  rw [hp, ← Measure.map_map (measurable_brownianBridgePath h _ _)
    (measurable_wienerScale c), map_wienerScale c (ne_of_gt hc) W W' hW hW']
  rfl

end PathLaws.BrownianBridgeGibbs
