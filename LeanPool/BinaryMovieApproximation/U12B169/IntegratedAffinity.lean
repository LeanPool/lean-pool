/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B169.MatchedGate
public import LeanPool.BinaryMovieApproximation.U12B169.NativeWeight

/-! On the actual held trace chart, the integrated common-reference
root has the original geometric jump weights and both true exterior
boundary weights. It is not the root of the marginalized duration law. -/

@[expose] public section
namespace U12B169
open Set MeasureTheory A62U12.Ideal U12B161
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (d : X → Bool) (k : ℕ)

open scoped Classical in
/-- Geometric mean of the state’s entrance flux and its outside exit rate. -/
def geometricEndpoint (i : X) : ℝ :=
  Real.sqrt (entrance C d i)*Real.sqrt (departure C d i)

open scoped Classical in
/-- Trace density with geometrically paired boundary weights and symmetrized internal edge
rates. -/
def geometricForward {n : ℕ} (z : Trace X n) : ℝ :=
  geometricEndpoint C d (z 0).1*holdProd C z*stepProd (symRate C) z*
    geometricEndpoint C d (z (Fin.last n)).1

open scoped Classical in
/-- Geometric trace density restricted to accepted traces, across all trace lengths. -/
def geometricDensity (z : AllTraces X) : ℝ :=
  if z.2∈accepted d k then geometricForward C d z.2 else 0

open scoped Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem real_geometric_product {n : ℕ} (z : Trace X n) :
    Real.sqrt (stepProd C.rate z)*Real.sqrt (stepProd (fun i j=>C.rate j i) z)=
      stepProd (symRate C) z := by
  unfold stepProd symRate
  rw [Real.sqrt_prod _ (fun _ _=>C.nonneg ..),
    Real.sqrt_prod _ (fun _ _=>C.nonneg ..),Finset.prod_mul_distrib]

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
theorem geometric_root {n : ℕ} (z : Trace X n) :
    Real.sqrt (forward C d z)*Real.sqrt (forward C d (revE n z))=
      geometricForward C d z := by
  have hp : 0≤holdProd C z := Finset.prod_nonneg fun _ _=>(Real.exp_pos _).le
  have step0 : 0≤stepProd C.rate z := Finset.prod_nonneg fun _ _=>C.nonneg ..
  have step1 : 0≤stepProd (fun i j=>C.rate j i) z := Finset.prod_nonneg fun _ _=>C.nonneg ..
  unfold forward geometricForward geometricEndpoint
  rw [hold_reverse,step_reverse]
  simp only [rev_apply,Fin.rev_zero,Fin.rev_last]
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (entrance_nn C d _) hp) step0),
    Real.sqrt_mul (mul_nonneg (entrance_nn C d _) hp),Real.sqrt_mul (entrance_nn C d _),
    Real.sqrt_mul (mul_nonneg (mul_nonneg (entrance_nn C d _) hp) step1),
    Real.sqrt_mul (mul_nonneg (entrance_nn C d _) hp),Real.sqrt_mul (entrance_nn C d _)]
  rw [show ∀ a b c h t x y : ℝ,a*h*x*b*(c*h*y*t)=(a*t)*(h*h)*(x*y)*(c*b) by intros;ring,
    Real.mul_self_sqrt hp,real_geometric_product C z]

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem literal_affinity_density (z : AllTraces X) :
    rootWeight C d k z=geometricDensity C d k z := by
  classical
  rcases z with ⟨n,z⟩
  by_cases h : z∈accepted d k
  · change Real.sqrt (heldDensity C d k z) * Real.sqrt (heldDensity C d k (revE n z)) =
      (if z ∈ accepted d k then geometricForward C d z else 0)
    have hrev : revE n z ∈ accepted d k := (accepted_reverse d k z).mpr h
    have entry {w : Trace X n} (hw : w ∈ accepted d k) : heldDensity C d k w = forward C d w := by
      unfold heldDensity
      split
      · rfl
      · contradiction
    rw [entry h, entry hrev, ite_eq_left h]
    exact geometric_root C d z
  · simp [rootWeight, density, geometricDensity, allRev, heldDensity, h]

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
/-- Entire microscopic overlap measure is exactly the measure of the
geometric physical factors, before masking a visit or choosing a bin. -/
theorem integrated_geometric_weight :
    overlap C d k=allRef.withDensity (fun z=>ENNReal.ofReal (geometricDensity C d k z)) := by
  classical
  unfold overlap
  congr 1
  funext z
  rw [literal_affinity_density]

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem real_mutual_support (z : AllTraces X) :
    0<density C d k z↔0<density (reversedRival C) d k z := by
  classical
  change 0<heldDensity C d k z.2↔0<heldDensity (reversedRival C) d k z.2
  rw [←heldDensity_reversal]
  exact (held_support C d k z.2).symm

open scoped Classical in
omit [DecidableEq X] in
theorem mutually_ac :
    law C d k ≪ law (reversedRival C) d k ∧ law (reversedRival C) d k ≪ law C d k := by
  classical
  have eq (z : AllTraces X) :
      ENNReal.ofReal (density C d k z)=0↔ENNReal.ofReal (density (reversedRival C) d k z)=0 := by
    simp only [ENNReal.ofReal_eq_zero]
    simpa only [not_lt] using not_congr (real_mutual_support C d k z)
  have e : {z : AllTraces X | ENNReal.ofReal (density C d k z)≠0}=
      {z : AllTraces X | ENNReal.ofReal (density (reversedRival C) d k z)≠0} :=
    Set.ext fun z=>not_congr (eq z)
  have mz : ∀ S,law C d k S=0 ↔ law (reversedRival C) d k S=0 := by
    intro S
    unfold law
    rw [withDensity_apply_eq_zero (density_measurable C d k).ennreal_ofReal,
      withDensity_apply_eq_zero (density_measurable (reversedRival C) d k).ennreal_ofReal,e]
  exact ⟨Measure.AbsolutelyContinuous.mk (fun S _=>(mz S).mpr),
    Measure.AbsolutelyContinuous.mk (fun S _=>(mz S).mp)⟩

open scoped Classical in
omit [DecidableEq X] in
/-- The common-reference geometric affinity is also literally the
square-root RN tilt of the integrated reversed reference law. -/
theorem overlap_is_rn_tilt :
    overlap C d k=(law (reversedRival C) d k).withDensity
      (fun z=>ENNReal.ofReal (Real.sqrt (((law C d k).rnDeriv (law
        (reversedRival C) d k) z).toReal))) := by
  classical
  let L := law C d k
  let R := law (reversedRival C) d k
  let f := density C d k
  let g := density (reversedRival C) d k
  have fn (z : AllTraces X) : 0≤f z := density_nn C d k z
  have gn (z : AllTraces X) : 0≤g z := density_nn (reversedRival C) d k z
  let a (z : AllTraces X) := ENNReal.ofReal (Real.sqrt (f z/g z))
  have ma : Measurable a :=
    (((density_measurable C d k).div (density_measurable
      (reversedRival C) d k)).sqrt).ennreal_ofReal
  have eq : (fun z=>ENNReal.ofReal (Real.sqrt ((L.rnDeriv R z).toReal)))=ᵐ[R] a := by
    filter_upwards [integrated_rn C d k] with z h
    change L.rnDeriv R z=ENNReal.ofReal (f z)/ENNReal.ofReal (f (allRev z)) at h
    have e : f (allRev z)=g z := heldDensity_reversal C d k z.2
    rw [e] at h
    dsimp only [a]
    rw [h,ENNReal.toReal_div,ENNReal.toReal_ofReal (fn z),ENNReal.toReal_ofReal (gn z)]
  change overlap C d k=R.withDensity _
  rw [withDensity_congr_ae eq]
  change allRef.withDensity _=(allRef.withDensity (fun z=>ENNReal.ofReal (g z))).withDensity a
  rw [←withDensity_mul _ (density_measurable (reversedRival C) d k).ennreal_ofReal ma]
  congr 1
  funext z
  change ENNReal.ofReal (rootWeight C d k z)=ENNReal.ofReal (g z)*ENNReal.ofReal (Real.sqrt
    (f z/g z))
  have e : f (allRev z)=g z := heldDensity_reversal C d k z.2
  rw [show rootWeight C d k z=Real.sqrt (f z)*Real.sqrt (g z) by unfold rootWeight;rw [←e],
    ←ENNReal.ofReal_mul (gn z)]
  congr 1
  rw [Real.sqrt_div (fn z)]
  by_cases p : g z=0
  · simp [p]
  · have nz := (Real.sqrt_pos_of_pos (lt_of_le_of_ne (gn z) (Ne.symm p))).ne'
    rw [←mul_div_assoc,eq_div_iff nz,mul_assoc,Real.mul_self_sqrt (gn z)]
    ring

open scoped Classical in
omit [DecidableEq X] in
/-- The RN log on the integrated reversible pair is the actual sum of
microscopic stationary-flow affinities plus the two exterior signs.
This identifies the integrand, not its entire Palm expectation. -/
theorem integrated_log_rn :
    (fun z=>Real.log (((law C d k).rnDeriv (law (reversedRival C) d k) z).toReal))
       =ᵐ[law (reversedRival C) d k] fun z=>heldScore C d z.2 := by
  classical
  let R := reversedRival C
  have pg : ∀ᵐ z ∂law R d k, 0<density R d k z := by
    unfold law
    apply (ae_withDensity_iff' (density_measurable R d k).ennreal_ofReal.aemeasurable).mpr
    exact Filter.Eventually.of_forall (fun z hz=>lt_of_not_ge (fun h=>hz
      (ENNReal.ofReal_eq_zero.mpr h)))
  filter_upwards [integrated_rn C d k,pg] with z h p
  have pf := (real_mutual_support C d k z).mpr p
  have hr : density C d k (allRev z)=density R d k z := heldDensity_reversal C d k z.2
  have hA : z.2∈accepted d k := by
    by_contra hh
    have e : density C d k z=0 := by simp [density,heldDensity,hh]
    exact pf.ne' e
  have f : density C d k z=forward C d z.2 := by simp [density,heldDensity,hA]
  have g : density R d k z=forward R d z.2 := by simp [density,heldDensity,hA]
  rw [h,hr,ENNReal.toReal_div,ENNReal.toReal_ofReal pf.le,ENNReal.toReal_ofReal p.le,f,g]
  exact heldScore_exact C d z.2 (f ▸ pf)

end
end U12B169
