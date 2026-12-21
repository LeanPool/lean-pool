/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Clamp

/-! # Markov truncation on the complete domain -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsFiniteMeasureOnCompacts μ]
open UniformSpace

theorem markov (a : A.Space μ) :
    ∃ b : A.Space μ, (∀ᵐ x ∂μ, (A.form μ).j b x = min 1 (max 0 ((A.form μ).j a x))) ∧
      (A.form μ).energy b b ≤ (A.form μ).energy a a := by
  let D := A.form μ
  let P (x : ℝ) := min 1 (max 0 x)
  have p : LipschitzWith 1 P := (LipschitzWith.id.const_max 0).const_min 1
  have m : MemLp (P ∘ (D.j a)) 2 μ :=
    (Lp.memLp (D.j a)).norm.mono' (p.continuous.comp_aestronglyMeasurable
      (Lp.memLp _).aestronglyMeasurable) (by
        filter_upwards with x
        simpa [P,Function.comp_apply] using p.dist_le_mul (D.j a x) 0)
  let v := m.toLp _
  have r : ⇑v =ᵐ[μ] P ∘ (D.j a) := m.coeFn_toLp
  obtain ⟨u,t⟩ := seq a
  choose w j h using fun n => (u n).core_contract
  have l : Tendsto (fun n => D.j (w n)) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have y := (D.j.continuous.tendsto a).comp t
    rw [tendsto_iff_norm_sub_tendsto_zero] at y
    apply squeeze_zero (fun _ => norm_nonneg _) _ y
    intro n
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (D.j (w n)) v,Lp.coeFn_sub (D.j (u n)) (D.j a),
      j n,r] with x hx hy hz hv
    change D.j (w n) x = P (D.j (u n) x) at hz
    change ‖(D.j (w n)-v) x‖ ≤ ‖(D.j (u n)-D.j a) x‖
    rw [hx,hy,Pi.sub_apply,Pi.sub_apply,hz,hv,Function.comp_apply]
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using p.dist_le_mul (D.j (u n) x) (D.j a x)
  have y := (D.energy.continuous.clm_apply continuous_id).tendsto a
  obtain ⟨b,s,z⟩ := lower (C:=fun n => D.energy (u n) (u n)) l h (y.comp t)
  exact ⟨b,by rw [s]; exact r,z⟩

end DiffusionSymbol
end
end LiYau
