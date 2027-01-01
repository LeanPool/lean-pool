/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GeneratorLocal
public import LeanPool.LiYau.Form.SlopeResolvent

/-! # Evolution and approximation of the generator graph on representatives -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
namespace Kernel
variable {h} {p : ℝ → X → X → ℝ} (K : h.Kernel p) (d : h.EnergyDominant)
include K

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem laplacian_heat (l : D.Laplacian f g) (ht : 0 < t) :
    D.Laplacian (fun x => ∫ y, p t x y * f y ∂μ) (fun x => ∫ y, p t x y * g y ∂μ) := by
  obtain ⟨a,v,e,j,k⟩ := l
  refine ⟨_,h.heat t v,K.lift_version e ht,
    (K.heat_version ht v).trans (Eventually.of_forall fun x => (K.pair_eq ht x j).symm),?_⟩
  have r := h.heat_hasOperator k ht.le
  rwa [h.j_heatLift _ ht,← show h.heat t (-v) = -h.heat t v from map_neg (h.heatMap t) v]

theorem gamma_heat_approx (e : ⇑(D.j a) =ᵐ[μ] f) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => h.localGamma d (fun x => ∫ y, p (ε n) x y * f y ∂μ) x)
        atTop (𝓝 (h.localGamma d f x)) := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have i (n : ℕ) : 0 < r n := by unfold r; positivity
  have j : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,q,b⟩ := h.formGamma_subseq d (h.heatLift_limit a i j)
  refine ⟨r ∘ k,fun _ => i _,j.comp q.tendsto_atTop,?_⟩
  filter_upwards [b,h.localGamma_global d e,
    ae_all_iff.mpr (fun n => h.localGamma_global d (K.lift_version e (i n)))] with x hx hy hz
  rw [hy]
  exact hx.congr fun n => (hz (k n)).symm

omit [LocallyCompactSpace X] [μ.Regular] in
theorem laplacian_ftc (l : D.Laplacian f g) (ht : 0 < t) :
    ∀ᵐ x ∂μ, f x = (∫ y, p t x y * f y ∂μ) - ∫ r in (0:ℝ)..t, ∫ y, p r x y * g y ∂μ := by
  obtain ⟨a,v,e,j,k⟩ := l
  exact K.time_ftc e j k ht

end Kernel
end
end LiYau.FormData.IsDirichlet
