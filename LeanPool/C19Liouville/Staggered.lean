/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Liouville.Native

/-! # Kick-drift chart for native staggered momentum -/

@[expose] public section

namespace Liouville

open MeasureTheory LeanDirac

noncomputable section

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]

/-- A kick changes the staggered momentum at fixed configuration. -/
def momentumKick (k : G → G) (z : G × G) : G × G :=
  (z.1, z.2 + k z.1)

/-- A drift changes the configuration at fixed staggered momentum. -/
def positionDrift (d : G → G) (z : G × G) : G × G :=
  (z.1 + d z.2, z.2)

omit [MeasurableNeg G] in
theorem momentumKick_measurePreserving (μ : Measure G) [SFinite μ]
    [Measure.IsAddLeftInvariant μ] (k : G → G) (hk : Measurable k) :
    MeasurePreserving (momentumKick k) (μ.prod μ) (μ.prod μ) := by
  have hfiber (q : G) : MeasurePreserving (fun p : G => p + k q) μ μ := by
    convert measurePreserving_add_left μ (k q) using 1
    funext p
    exact add_comm _ _
  convert
    (MeasurePreserving.id μ).skew_product
      (measurable_snd.add (hk.comp measurable_fst))
      (Filter.Eventually.of_forall fun q => (hfiber q).map_eq) using 1
  rfl

omit [MeasurableNeg G] in
theorem positionDrift_measurePreserving (μ : Measure G) [SFinite μ]
    [Measure.IsAddLeftInvariant μ] (d : G → G) (hd : Measurable d) :
    MeasurePreserving (positionDrift d) (μ.prod μ) (μ.prod μ) := by
  have hs := momentumKick_measurePreserving μ d hd
  have hw := (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ))
  convert hw.comp (hs.comp hw) using 1
  funext ⟨q, p⟩
  rfl

/-- The staggered kick-drift update with arbitrary force and step size. -/
def staggeredStep [SMul ℝ G] (h : ℝ) (force : G → G) (z : G × G) : G × G :=
  positionDrift (fun p => h • p)
    (momentumKick (fun q => h • force q) z)

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem staggeredStep_formula [SMul ℝ G] (h : ℝ) (force : G → G) (q p : G) :
    staggeredStep h force (q, p) =
      (q + h • (p + h • force q), p + h • force q) := rfl

omit [MeasurableNeg G] in
/-- A measurable native force gives exact volume preservation in staggered
configuration-momentum coordinates. -/
theorem staggeredStep_measurePreserving [Module ℝ G] [MeasurableSMul ℝ G]
    (μ : Measure G) [SFinite μ] [Measure.IsAddLeftInvariant μ]
    (h : ℝ) (force : G → G) (hf : Measurable force) :
    MeasurePreserving (staggeredStep h force) (μ.prod μ) (μ.prod μ) := by
  have hk : Measurable (fun q : G => h • force q) := hf.const_smul h
  have hd : Measurable (fun p : G => h • p) := measurable_id.const_smul h
  convert
    (positionDrift_measurePreserving μ (fun p : G => h • p) hd).comp
      (momentumKick_measurePreserving μ (fun q : G => h • force q) hk) using 1
  rfl

/-- The same theorem specialized to the actual C19 action force, at every
finite site and bond set and any real step size. -/
theorem nativeStaggeredStep_measurePreserving {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ) (bond : E → Bond S) :
    MeasurePreserving (staggeredStep h (coordAcceleration bond))
      ((volume : Measure (Coord S)).prod volume)
      ((volume : Measure (Coord S)).prod volume) := by
  exact staggeredStep_measurePreserving (volume : Measure (Coord S))
    h (coordAcceleration bond) (measurable_coordAcceleration bond)

/-- Read a two-layer history as configuration and staggered momentum. -/
def pairToStaggered [Module ℝ G] (h : ℝ) (z : G × G) : G × G :=
  (z.2, h⁻¹ • (z.2 - z.1))

/-- Reconstruct the two consecutive configurations from staggered momentum. -/
def staggeredToPair [Module ℝ G] (h : ℝ) (z : G × G) : G × G :=
  (z.1 - h • z.2, z.1)

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem staggeredToPair_pairToStaggered [Module ℝ G] (h : ℝ) (hh : h ≠ 0)
    (z : G × G) :
    staggeredToPair h (pairToStaggered h z) = z := by
  rcases z with ⟨old, now⟩
  simp only [staggeredToPair, pairToStaggered, smul_smul]
  rw [mul_inv_cancel₀ hh]
  simp

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem pairToStaggered_staggeredToPair [Module ℝ G] (h : ℝ) (hh : h ≠ 0)
    (z : G × G) :
    pairToStaggered h (staggeredToPair h z) = z := by
  rcases z with ⟨q, p⟩
  simp only [staggeredToPair, pairToStaggered]
  have heq : q - (q - h • p) = h • p := by abel
  rw [heq, smul_smul]
  rw [inv_mul_cancel₀ hh]
  simp

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
/-- The action-derived two-layer update is exactly the staggered kick-drift
map after the momentum change of coordinates. -/
theorem pairStep_staggered_conjugacy [Module ℝ G] (h : ℝ) (hh : h ≠ 0)
    (force : G → G) (z : G × G) :
    pairToStaggered h (pairStep h force z) =
      staggeredStep h force (pairToStaggered h z) := by
  rcases z with ⟨old, now⟩
  simp only [pairToStaggered, pairStep, staggeredStep_formula]
  ext <;> simp [two_smul, smul_add, smul_sub, smul_smul, pow_two, hh] <;> abel

theorem native_staggered_conjugacy {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (hh : h ≠ 0) (bond : E → Bond S)
    (z : Coord S × Coord S) :
    pairToStaggered h (nativePairStep h bond z) =
      staggeredStep h (coordAcceleration bond) (pairToStaggered h z) := by
  rw [nativePairStep_eq_pairStep]
  exact pairStep_staggered_conjugacy h hh (coordAcceleration bond) z

end
end Liouville
