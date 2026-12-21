/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Interp

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Marginals of the independent coupling and the endpoints of the interpolation

Under `tripleLaw a P μ = horizonLaw a ⊗ dovFieldLaw P ⊗ μ` the coordinates have the expected
marginals, and the interpolation (23) is `M_0 = R ◇ M_{0,1}` and `M_1 = R ◇ L_{0,1}`, so the laws
of `(R, M_0)` and `(R, M_1)` are the two sides of DZ (22).
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport PathLaws.DL.Draft

variable {k : ℕ} {a : Fin k → ℝ} {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
  {μ : FieldLaw}

instance (a : Fin k → ℝ) (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (μ : FieldLaw) : IsProbabilityMeasure (tripleLaw a P μ) := by
  unfold tripleLaw; infer_instance

theorem tripleLaw_map_fst_snd_snd :
    (tripleLaw a P μ).map (fun ω => (ω.1, ω.2.2)) = (horizonLaw a).prod (μ : Measure Field) := by
  have e : (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, ω.2.2)) = Prod.map id Prod.snd :=
    rfl
  rw [tripleLaw, e, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    Measure.map_snd_prod, measure_univ, one_smul]

theorem tripleLaw_map_fst_snd_fst :
    (tripleLaw a P μ).map (fun ω => (ω.1, ω.2.1)) =
      (horizonLaw a).prod (dovFieldLaw P : Measure Field) := by
  have e : (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, ω.2.1)) = Prod.map id Prod.fst :=
    rfl
  rw [tripleLaw, e, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem tripleLaw_map_fst : (tripleLaw a P μ).map Prod.fst = horizonLaw a := by
  rw [tripleLaw, Measure.map_fst_prod, measure_univ, one_smul]

theorem tripleLaw_map_snd_fst :
    (tripleLaw a P μ).map (fun ω => ω.2.1) = (dovFieldLaw P : Measure Field) := by
  have e : (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => ω.2.1) =
      Prod.snd ∘ fun ω => (ω.1, ω.2.1) := rfl
  have hm : Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, ω.2.1) := by
    fun_prop
  rw [e, ← Measure.map_map measurable_snd hm, tripleLaw_map_fst_snd_fst, Measure.map_snd_prod,
    measure_univ, one_smul]

theorem tripleLaw_map_snd_snd :
    (tripleLaw a P μ).map (fun ω => ω.2.2) = (μ : Measure Field) := by
  have e : (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => ω.2.2) =
      Prod.snd ∘ fun ω => (ω.1, ω.2.2) := rfl
  have hm : Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, ω.2.2) := by
    fun_prop
  rw [e, ← Measure.map_map measurable_snd hm, tripleLaw_map_fst_snd_snd, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- The map `(R, K) ↦ (R, (R_i ◇ K_{0,1}(y_i))_i)` of DZ (22). -/
@[expose] noncomputable def stationaryMap (y : Fin k → ℝ) (p : (Fin k → C(ℝ, ℝ)) × Field) :
    (Fin k → C(ℝ, ℝ)) × (Fin k → ℝ) :=
  (p.1, fun i => leftComp (p.1 i) (fieldSlab 0 1 zero_lt_one p.2) (y i))

theorem measurable_stationaryMap (y : Fin k → ℝ) : Measurable (stationaryMap y) :=
  measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_leftComp (y i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_fieldSlab 0 1 zero_lt_one).comp measurable_snd) :
        Measurable fun p : (Fin k → C(ℝ, ℝ)) × Field => (p.1 i, fieldSlab 0 1 zero_lt_one p.2)))

theorem interpVec_zero (y : Fin k → ℝ) (ω : (Fin k → C(ℝ, ℝ)) × Field × Field) :
    (ω.1, interpVec y 0 ω) = stationaryMap y (ω.1, ω.2.2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change interpValue (ω.1 i) ω.2.1 ω.2.2 0 (y i) = _
  simp [interpValue, stationaryMap]

theorem interpVec_one (y : Fin k → ℝ) (ω : (Fin k → C(ℝ, ℝ)) × Field × Field) :
    (ω.1, interpVec y 1 ω) = stationaryMap y (ω.1, ω.2.1) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change interpValue (ω.1 i) ω.2.1 ω.2.2 1 (y i) = _
  simp [interpValue, stationaryMap]

theorem tripleLaw_map_interpVec_zero (y : Fin k → ℝ) :
    (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y 0 ω)) =
      ((horizonLaw a).prod (μ : Measure Field)).map (stationaryMap y) := by
  have e : (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, interpVec y 0 ω)) =
      stationaryMap y ∘ fun ω => (ω.1, ω.2.2) := funext (interpVec_zero y)
  have hm : Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, ω.2.2) := by
    fun_prop
  rw [e, ← Measure.map_map (measurable_stationaryMap y) hm, tripleLaw_map_fst_snd_snd]

theorem tripleLaw_map_interpVec_one (y : Fin k → ℝ) :
    (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y 1 ω)) =
      ((horizonLaw a).prod (dovFieldLaw P : Measure Field)).map (stationaryMap y) := by
  have e : (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, interpVec y 1 ω)) =
      stationaryMap y ∘ fun ω => (ω.1, ω.2.1) := funext (interpVec_one y)
  have hm : Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, ω.2.1) := by
    fun_prop
  rw [e, ← Measure.map_map (measurable_stationaryMap y) hm, tripleLaw_map_fst_snd_fst]

end KPZIdentification.DZ

end
