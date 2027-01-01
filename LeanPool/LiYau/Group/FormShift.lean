/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.LeftForm

/-! # Translations on the form domain before constructing a kernel -/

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

omit [SecondCountableTopology X]

namespace LeftForm
variable (H : LeftForm D)

/-- The chosen form-domain lift of an L² left translation. -/
def shift (H : LeftForm D) (z : X) (a : F) := (H z a).choose

omit [CompleteSpace F] in
theorem j_shift (z : X) (a : F) : D.j (H.shift z a) = leftL2 z (D.j a) :=
  (H z a).choose_spec.1

omit [CompleteSpace F] in
theorem shift_rep (z : X) (e : ⇑(D.j a) =ᵐ[μ] f) :
    ⇑(D.j (H.shift z a)) =ᵐ[μ] fun x => f (z*x) := by
  rw [H.j_shift]
  exact (leftL2_rep z _).trans ((measurePreserving_mul_left μ z).quasiMeasurePreserving.ae e)

omit [CompleteSpace F] in
include h in
theorem shift_norm (z : X) (a : F) : ‖H.shift z a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h.graph,h.graph,show D.energy (H.shift z a) (H.shift z a) = D.energy a a from
    (H z a).choose_spec.2,H.j_shift,LinearIsometry.norm_map]

include H h in
theorem shift_increment (z : X) {u v w q : Lp ℝ 2 μ} (ht : 0 < t) :
    (2 * inner ℝ (leftL2 z u - h.heat t (leftL2 z u)) (leftL2 z v) -
      inner ℝ (leftL2 z w - h.heat t (leftL2 z w)) (leftL2 z q)) =
    (2 * inner ℝ (u - h.heat t u) v - inner ℝ (w - h.heat t w) q) := by
  rw [← H.heat (h:=h) z ht.le,← H.heat (h:=h) z ht.le,← map_sub,← map_sub,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]

end LeftForm

namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L

theorem leftForm : LeftForm D :=
  fun z u => ⟨K.translate L z u,K.j_translate L z u,K.translate_energy L z u u⟩

theorem translate_eq_shift : K.translate L = (K.leftForm L).shift := by
  ext z a
  apply h.injective
  rw [K.j_translate,LeftForm.j_shift]

end Kernel
end
end LiYau.FormData.IsDirichlet
