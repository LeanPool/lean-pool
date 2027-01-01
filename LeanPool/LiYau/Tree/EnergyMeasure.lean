/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Dirichlet
public import LeanPool.LiYau.Form.MeasureQuad

/-! # The energy measure has density equal to the squared arclength derivative -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)
variable [Nontrivial X] [ProperSpace X] [GeodesicSpace X]
  [IsLocallyFiniteMeasure (μH[1] : Measure X)]

open FormData.IsDirichlet
theorem core_primitive (u : T.form.coreSpace) : Primitive (T.dirichlet.coreLift u) u.val :=
  primitive_of_continuous u.val.continuous (T.dirichlet.coreLift_ae u)

theorem core_integral (u v : T.form.coreSpace) :
    (∫ x, v.val x ∂T.dirichlet.coreMeasure u) =
      ∫ x, T.slopeL (T.dirichlet.coreLift u) x ^ 2 * v.val x ∂ℓ := by
  let h := T.dirichlet
  let w (a : T.form.coreSpace) := T.slopeL (h.coreLift a)
  have e (a b : T.form.coreSpace) :
      ∀ᵐ x ∂ℓ, w (h.coreProd a b) x = w a x * b.val x + a.val x * w b x :=
    (core_primitive a).product (core_primitive b) (core_primitive (h.coreProd a b))
  have j (a b : T.form.coreSpace) :
      Integrable (fun x => inner ℝ (w a x) (w b x)) ℓ := by
    simp only [Real.inner_apply]
    exact (Lp.memLp (w a)).integrable_mul (Lp.memLp (w b))
  rw [h.coreMeasure_test,energy,energy,L2.inner_def,L2.inner_def,← integral_div,
    ← integral_sub (j _ _) ((j _ _).div_const _)]
  apply integral_congr_ae
  filter_upwards [e u v,e u u] with x a b
  change inner ℝ (w u x) (w (h.coreProd u v) x) -
    inner ℝ (w (h.coreProd u u) x) (w v x) / 2 = w u x ^ 2 * v.val x
  rw [Real.inner_apply,Real.inner_apply,a,b]
  ring

theorem measure_eq (u : T.form.coreSpace) :
    T.dirichlet.coreMeasure u = (ℓ).withDensity
      (fun x => ENNReal.ofReal (T.slopeL (T.dirichlet.coreLift u) x ^ 2)) := by
  have i := (Lp.memLp (T.slopeL (T.dirichlet.coreLift u))).integrable_sq
  have := density_finite i
  apply T.dirichlet.core_ext
  intro v
  rw [core_integral,integral_withDensity_eq_integral_toReal_smul₀ i.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

theorem dominant (T : Atlas X) : T.dirichlet.EnergyDominant := by
  intro u
  rw [measure_eq]
  exact withDensity_absolutelyContinuous _ _

end Atlas
end Tree
end
end LiYau
