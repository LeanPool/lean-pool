/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianOccupationPath
public import LeanPool.C187.C187FreeHeatDensity
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Labeled-configuration Brownian laws for the physical free generator

The variance of each labeled scalar increment is its duration, as required
by the physical generator Δ/2. Position and increment laws identify the
existing native transition measure and density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C187.PassB

/-- One scalar Brownian path for each label on a single axis. -/
abbrev BrownianAxisPaths (L : ℕ) := Fin L → BrownianCylinder
/-- The pair of axis path families for a planar labeled configuration. -/
abbrev BrownianConfigurationPaths (L : ℕ) := BrownianAxisPaths L × BrownianAxisPaths L

/-- Different labeled coordinates use independent copies of the scalar path law. -/
noncomputable def axisBrownianMeasure (L : ℕ) : Measure (BrownianAxisPaths L) :=
  Measure.pi fun _ => brownianCylinderMeasure

instance (L : ℕ) : IsProbabilityMeasure (axisBrownianMeasure L) := by
  unfold axisBrownianMeasure
  infer_instance

/-- The x- and y-axis path arrays are independent. -/
noncomputable def configBrownianMeasure (L : ℕ) : Measure (BrownianConfigurationPaths L) :=
  (axisBrownianMeasure L).prod (axisBrownianMeasure L)

instance (L : ℕ) : IsProbabilityMeasure (configBrownianMeasure L) := by
  unfold configBrownianMeasure
  infer_instance

/-- Labeled-configuration process with starting point `a`. -/
noncomputable def configBrownian {L : ℕ} (a : KatoConfiguration L)
    (t : ℝ≥0) (ω : BrownianConfigurationPaths L) : KatoConfiguration L :=
  fun i => ((a i).1 + occupationBrownian t (ω.1 i), (a i).2 + occupationBrownian t (ω.2 i))

theorem measurable_configBrownian {L : ℕ} (a : KatoConfiguration L) :
    Measurable (Function.uncurry (configBrownian a)) := by
  apply measurable_pi_iff.2
  intro i
  let S := ℝ≥0 × BrownianConfigurationPaths L
  let pullX (p : S) : ℝ≥0 × BrownianCylinder := (p.1, p.2.1 i)
  let pullY (p : S) : ℝ≥0 × BrownianCylinder := (p.1, p.2.2 i)
  have hx : Measurable pullX :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  have hy : Measurable pullY :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have mx : Measurable (Function.uncurry occupationBrownian ∘ pullX) :=
    measurable_occupationBrownian.comp hx
  have my : Measurable (Function.uncurry occupationBrownian ∘ pullY) :=
    measurable_occupationBrownian.comp hy
  exact (mx.const_add (a i).1).prodMk (my.const_add (a i).2)

/-- An increment from time `s` to `s + t`, translated to a deterministic configuration. -/
noncomputable def configBrownianIncrement {L : ℕ} (a : KatoConfiguration L)
    (s t : ℝ≥0) (ω : BrownianConfigurationPaths L) : KatoConfiguration L :=
  fun i =>
    ((a i).1 + (occupationBrownian (s + t) (ω.1 i) - occupationBrownian s (ω.1 i)),
      (a i).2 + (occupationBrownian (s + t) (ω.2 i) - occupationBrownian s (ω.2 i)))

private theorem axisProduct_hasLaw {L : ℕ} {E : Type*} [MeasurableSpace E]
    (X : Fin L → BrownianCylinder → E) (ν : Fin L → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hX : ∀ i, HasLaw (X i) (ν i) brownianCylinderMeasure) :
    HasLaw (fun (ω : BrownianAxisPaths L) i => X i (ω i)) (Measure.pi ν)
      (axisBrownianMeasure L) := by
  let (i : Fin L) : IsProbabilityMeasure (brownianCylinderMeasure.map (X i)) := by
    rw [(hX i).map_eq]
    infer_instance
  refine ⟨AEMeasurable.of_eval fun i => (hX i).aemeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin L => brownianCylinderMeasure) i), ?_⟩
  unfold axisBrownianMeasure
  rw [Measure.pi_map_pi (f := X) (fun i => (hX i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (hX i).map_eq)

private theorem configProduct_hasLaw {L : ℕ} (a : KatoConfiguration L) (t : ℝ≥0)
    (Y : ℝ → BrownianCylinder → ℝ)
    (hm : ∀ x, Measurable (Y x))
    (hY : ∀ x, HasLaw (Y x) (gaussianReal x t) brownianCylinderMeasure) :
    HasLaw (fun (ω : BrownianConfigurationPaths L) i => (Y (a i).1 (ω.1 i), Y (a i).2 (ω.2 i)))
      (configFreeLaw a t) (configBrownianMeasure L) := by
  let X (ω : BrownianAxisPaths L) (i : Fin L) := Y (a i).1 (ω i)
  let Z (ω : BrownianAxisPaths L) (i : Fin L) := Y (a i).2 (ω i)
  let groupAxes (p : (Fin L → ℝ) × (Fin L → ℝ)) := fun i => (p.1 i, p.2 i)
  have hX : Measurable X := measurable_pi_iff.2 fun i => (hm (a i).1).comp (measurable_pi_apply i)
  have hZ : Measurable Z := measurable_pi_iff.2 fun i => (hm (a i).2).comp (measurable_pi_apply i)
  have hgroup : Measurable groupAxes := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hLawX := axisProduct_hasLaw (L := L) (fun i => Y (a i).1)
    (fun i => gaussianReal (a i).1 t) (fun i => hY (a i).1)
  have hLawZ := axisProduct_hasLaw (L := L) (fun i => Y (a i).2)
    (fun i => gaussianReal (a i).2 t) (fun i => hY (a i).2)
  change HasLaw (groupAxes ∘ Prod.map X Z) _ _
  refine ⟨(hgroup.comp (hX.prodMap hZ)).aemeasurable, ?_⟩
  rw [← Measure.map_map hgroup (hX.prodMap hZ)]
  unfold configBrownianMeasure configFreeLaw axisFreeLaw
  rw [← Measure.map_prod_map _ _ hX hZ, hLawX.map_eq, hLawZ.map_eq]

/-- The law at time `t` is the existing free heat transition. -/
theorem configBrownian_hasLaw {L : ℕ} (a : KatoConfiguration L) (t : ℝ≥0) :
    HasLaw (configBrownian a t) (configFreeLaw a t) (configBrownianMeasure L) :=
  configProduct_hasLaw a t (fun x ω => x + occupationBrownian t ω)
    (fun _ => (measurable_occupationBrownian.of_uncurry_left (x := t)).const_add _)
    (fun x => by
      simpa only [zero_add] using
        gaussianReal_const_add (occupationBrownian_isPreBrownianReal.hasLaw_eval t) x)

private theorem nndist_add_right_duration (s t : ℝ≥0) :
    nndist ((s + t : ℝ≥0) : ℝ) (s : ℝ) = t := by
  apply Subtype.ext
  change dist ((s + t : ℝ≥0) : ℝ) (s : ℝ) = (t : ℝ)
  rw [Real.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg t.coe_nonneg]

/-- The translated increment has variance given by the elapsed time in every scalar coordinate. -/
theorem configBrownianIncrement_hasLaw {L : ℕ} (a : KatoConfiguration L) (s t : ℝ≥0) :
    HasLaw (configBrownianIncrement a s t) (configFreeLaw a t) (configBrownianMeasure L) := by
  refine configProduct_hasLaw a t
    (fun x ω => x + (occupationBrownian (s + t) ω - occupationBrownian s ω))
    (fun _ => ((measurable_occupationBrownian.of_uncurry_left (x := s + t)).sub
      (measurable_occupationBrownian.of_uncurry_left (x := s))).const_add _) ?_
  intro x
  let LawAt (v : ℝ≥0) := HasLaw (occupationBrownian (s + t) - occupationBrownian s)
    (gaussianReal 0 v) brownianCylinderMeasure
  have hinc : LawAt t :=
    Eq.mp (congrArg LawAt (nndist_add_right_duration s t))
      (occupationBrownian_isPreBrownianReal.hasLaw_sub (s + t) s)
  simpa only [Pi.sub_apply, zero_add] using gaussianReal_const_add hinc x

/-- The increment law has the native heat density for positive elapsed time. -/
theorem configBrownianIncrement_hasDensity {L : ℕ} (a : KatoConfiguration L) (s : ℝ≥0)
    {t : ℝ} (ht : 0 < t) :
    HasLaw (configBrownianIncrement a s t.toNNReal)
      (volume.withDensity (configFreeDensity t a)) (configBrownianMeasure L) := by
  rw [← configFreeLaw_eq_density a ht]
  exact configBrownianIncrement_hasLaw a s t.toNNReal

/-- Integrals of nonnegative observables of the increment use the native transition law. -/
theorem lintegral_configBrownianIncrement {L : ℕ} (a : KatoConfiguration L) (s t : ℝ≥0)
    (F : KatoConfiguration L → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, F (configBrownianIncrement a s t ω) ∂configBrownianMeasure L) =
      ∫⁻ x, F x ∂configFreeLaw a t :=
  (configBrownianIncrement_hasLaw a s t).lintegral_comp hF.aemeasurable

private theorem measurable_pathPotential {L : ℕ} (a : KatoConfiguration L)
    (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) :
    Measurable (fun p : BrownianConfigurationPaths L × ℝ =>
      V (configBrownian a p.2.toNNReal p.1)) := by
  let rearrange (p : BrownianConfigurationPaths L × ℝ) : ℝ≥0 × BrownianConfigurationPaths L :=
    (p.2.toNNReal, p.1)
  have hr : Measurable rearrange := measurable_snd.real_toNNReal.prodMk measurable_fst
  have hpath : Measurable (Function.uncurry (configBrownian a) ∘ rearrange) :=
    (measurable_configBrownian a).comp hr
  exact hV.comp hpath

/-- A nonnegative potential has a measurable time-integrated occupation. -/
theorem measurable_configBrownianOccupation {L : ℕ} (a : KatoConfiguration L)
    (T : ℝ) (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) :
    Measurable (fun ω : BrownianConfigurationPaths L =>
      ∫⁻ t in Set.Icc 0 T, V (configBrownian a t.toNNReal ω)) :=
  (measurable_pathPotential a V hV).lintegral_prod_right'

/-- The first path occupation moment is the integrated physical free-law moment. -/
theorem lintegral_configBrownianOccupation {L : ℕ} (a : KatoConfiguration L)
    (T : ℝ) (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) :
    (∫⁻ ω, (∫⁻ t in Set.Icc 0 T, V (configBrownian a t.toNNReal ω))
      ∂configBrownianMeasure L) =
      ∫⁻ t in Set.Icc 0 T, ∫⁻ x, V x ∂configFreeLaw a t.toNNReal := by
  rw [lintegral_lintegral_swap (measurable_pathPotential a V hV).aemeasurable]
  exact lintegral_congr fun t => (configBrownian_hasLaw a t.toNNReal).lintegral_comp hV.aemeasurable

private noncomputable def scalarIncrements {n : ℕ} (clock : Fin (n + 1) → ℝ≥0)
    (ω : BrownianCylinder) (j : Fin n) : ℝ :=
  occupationBrownian (clock j.succ) ω - occupationBrownian (clock j.castSucc) ω

private noncomputable def scalarIncrementLaw {n : ℕ}
    (clock : Fin (n + 1) → ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun j => gaussianReal 0
    (nndist (clock j.succ : ℝ) (clock j.castSucc : ℝ))

private instance {n : ℕ} (clock : Fin (n + 1) → ℝ≥0) :
    IsProbabilityMeasure (scalarIncrementLaw clock) := by
  unfold scalarIncrementLaw
  infer_instance

private theorem scalarIncrements_hasLaw {n : ℕ} (clock : Fin (n + 1) → ℝ≥0)
    (hclock : Monotone clock) :
    HasLaw (scalarIncrements clock) (scalarIncrementLaw clock) brownianCylinderMeasure := by
  let V (j : Fin n) := occupationBrownian (clock j.succ) - occupationBrownian (clock j.castSucc)
  have hLaw (j : Fin n) := occupationBrownian_isPreBrownianReal.hasLaw_sub
    (clock j.succ) (clock j.castSucc)
  have hi : iIndepFun V brownianCylinderMeasure :=
    occupationBrownian_isPreBrownianReal.hasIndepIncrements n clock hclock
  refine ⟨AEMeasurable.of_eval fun j => (hLaw j).aemeasurable, ?_⟩
  change brownianCylinderMeasure.map (fun ω j => V j ω) = _
  rw [hi.map_fun_eq_pi_map (fun j => (hLaw j).aemeasurable)]
  exact congrArg Measure.pi (funext fun j => (hLaw j).map_eq)

/-- Along one axis, the entire matrix of successive increments has the product law
over labels and consecutive time intervals. -/
theorem axisBrownianIncrements_hasLaw {L n : ℕ} (clock : Fin (n + 1) → ℝ≥0)
    (hclock : Monotone clock) :
    HasLaw (fun (ω : BrownianAxisPaths L) i j =>
      occupationBrownian (clock j.succ) (ω i) - occupationBrownian (clock j.castSucc) (ω i))
      (Measure.pi fun _ : Fin L => Measure.pi fun j : Fin n => gaussianReal 0
        (nndist (clock j.succ : ℝ) (clock j.castSucc : ℝ))) (axisBrownianMeasure L) :=
  axisProduct_hasLaw (fun _ => scalarIncrements clock) (fun _ => scalarIncrementLaw clock)
    (fun _ => scalarIncrements_hasLaw clock hclock)

end C187.PassB
