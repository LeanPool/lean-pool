/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Form
public import LeanPool.LiYau.Form.MeasureQuad

/-! # Invariance of energy measures and transfer of energy dominance -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)


instance [IsLocallyFiniteMeasure μ] : IsLocallyFiniteMeasure w.vol where
  finiteAtNhds x := by
    obtain ⟨s,m,l⟩ := μ.finiteAt_nhds x
    exact ⟨s,m,(w.upper s).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top l)⟩

instance [μ.IsOpenPosMeasure] : w.vol.IsOpenPosMeasure :=
  ⟨fun _ o n e => o.measure_ne_zero μ n (w.back e)⟩

omit [MetricSpace X] in
theorem integrable (f : X → ℝ) :
    Integrable f w.vol ↔ Integrable (fun x => w.h x ^ 2 * f x) μ := by
  rw [vol,integrable_withDensity_iff_integrable_smul' (w.measurable.pow_const 2).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (sq_nonneg _)]

/-- View a weighted core test in the original form’s continuous core. -/
def core (f : (w.form H).coreSpace) : D.coreSpace :=
  ⟨f.val,by
    obtain ⟨x,e⟩ := f.property
    exact ⟨w.equiv H x,(w.rep_iff H x _).mp e⟩⟩

theorem lift (f : (w.form H).coreSpace) :
    w.equiv H ((w.dirichlet H).coreLift f) = H.coreLift (w.core H f) :=
  H.rep_unique ((w.rep_iff H _ _).mp ((w.dirichlet H).coreLift_ae f)) (H.coreLift_ae _)

variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular]

theorem measure (f : (w.form H).coreSpace) :
    (w.dirichlet H).coreMeasure f = H.coreMeasure (w.core H f) := by
  apply (w.dirichlet H).core_ext
  intro g
  rw [(w.dirichlet H).coreMeasure_test,w.energy,w.energy,w.lift,w.lift,w.lift,w.lift]
  exact (H.coreMeasure_test (w.core H f) (w.core H g)).symm

theorem dominant (d : H.EnergyDominant) : (w.dirichlet H).EnergyDominant := by
  intro f
  rw [w.measure]
  exact (d _).trans w.back

end Weight
end
end LiYau
