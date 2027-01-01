/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelPair
public import LeanPool.LiYau.Form.Loss

/-! # Left invariance of the heat kernel passes to the form -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

/-- The kernel is invariant under simultaneous left translation in its spatial arguments. -/
def LeftKernel (p : ℝ → X → X → ℝ) : Prop :=
  ∀ t > 0, ∀ z x y, p t (z*x) (z*y) = p t x y

/-- Left translation acts by an isometry on L² for the left-invariant measure. -/
def leftL2 (z : X) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_mul_left μ z)

omit [SecondCountableTopology X] in
theorem leftL2_rep (z : X) (v : Lp ℝ 2 μ) :
    ⇑(leftL2 z v) =ᵐ[μ] fun x => v (z*x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_mul_left μ z)

namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
omit [SecondCountableTopology X]
include K L

theorem left_heat (ht : 0 < t) (z : X) (v : Lp ℝ 2 μ) :
    h.heat t (leftL2 z v) = leftL2 z (h.heat t v) := by
  apply Lp.ext
  filter_upwards [K.represents t ht (leftL2 z v),leftL2_rep z (h.heat t v),
    (measurePreserving_mul_left μ z).quasiMeasurePreserving.ae (K.represents t ht v)]
    with x hx hy hz
  rw [hx,hy,hz,← integral_mul_left_eq_self (μ:=μ) (fun y => p t (z*x) y * v y) z]
  apply integral_congr_ae
  filter_upwards [leftL2_rep z v] with y he
  rw [he,L t ht]

theorem left_loss (ht : 0 < t) (z : X) (v : Lp ℝ 2 μ) :
    h.loss t (leftL2 z v) = h.loss t v := by
  rw [loss,loss,K.left_heat L ht,LinearIsometry.norm_map,LinearIsometry.inner_map_map]

theorem left_domain (z : X) (a : F) : ∃ w, D.j w = leftL2 z (D.j a) := by
  apply (h.loss_bounded_iff _).mp
  refine ⟨D.energy a a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [K.left_loss L ht]
  exact h.loss_bound a ht

/-- The form-domain representative of the left-translated L² function. -/
def translate (K : h.Kernel p) (L : LeftKernel p) (z : X) (a : F) : F :=
  (K.left_domain L z a).choose

theorem j_translate (z : X) (a : F) : D.j (K.translate L z a) = leftL2 z (D.j a) :=
  (K.left_domain L z a).choose_spec

theorem translate_rep (z : X) (e : ⇑(D.j a) =ᵐ[μ] f) :
    ⇑(D.j (K.translate L z a)) =ᵐ[μ] fun x => f (z*x) := by
  rw [K.j_translate]
  exact (leftL2_rep z _).trans ((measurePreserving_mul_left μ z).quasiMeasurePreserving.ae e)

theorem translate_energy (z : X) (a b : F) :
    D.energy (K.translate L z a) (K.translate L z b) = D.energy a b := by
  apply tendsto_nhds_unique_of_eventuallyEq (h.heat_form_limit _ _) (h.heat_form_limit _ _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [K.j_translate,K.j_translate,K.left_heat L ht,← map_sub,LinearIsometry.inner_map_map]

theorem translate_norm (z : X) (a : F) : ‖K.translate L z a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h.graph,h.graph,K.translate_energy,K.j_translate,LinearIsometry.norm_map]

end Kernel
end
end LiYau.FormData.IsDirichlet
