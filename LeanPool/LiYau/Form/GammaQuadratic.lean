/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaCore

/-! # The pointwise quadratic law for the core energy density -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

omit [SigmaFinite μ] in
theorem coreProd_lin (f g k : D.coreSpace) (r : ℝ) :
    h.coreProd (f + r • g) k = h.coreProd f k + r • h.coreProd g k := by
  apply Subtype.ext
  change (f.val + r • g.val) * k.val = f.val * k.val + r • (g.val * k.val)
  rw [add_mul,smul_mul_assoc]

omit [SigmaFinite μ] in
theorem coreProd_comm (f g : D.coreSpace) : h.coreProd f g = h.coreProd g f :=
  Subtype.ext (mul_comm f.val g.val)

include d

theorem gammaCore_quad (f g : D.coreSpace) (r : ℝ) :
    ∀ᵐ x ∂μ, h.gammaCore (f + r • g) x = (1-r) * h.gammaCore f x +
      r * h.gammaCore (f+g) x + (r^2-r) * h.gammaCore g x := by
  have a := h.gammaCore_integrable (f + r • g)
  have b := h.gammaCore_integrable f
  have c := h.gammaCore_integrable (f+g)
  have e := h.gammaCore_integrable g
  have q := a.sub (((b.const_mul (1-r)).add (c.const_mul r)).add (e.const_mul (r^2-r)))
  suffices v : ∀ k : D.coreSpace, (∫ x, (h.gammaCore (f + r • g) x -
      ((1-r) * h.gammaCore f x + r * h.gammaCore (f+g) x + (r^2-r) * h.gammaCore g x)) *
        k.val x ∂μ) = 0 by
    filter_upwards [h.core_detect q v] with x hx
    exact sub_eq_zero.mp hx
  intro k
  have A := test_integrable a k
  have B := (test_integrable b k).const_mul (1-r)
  have C := (test_integrable c k).const_mul r
  have E := (test_integrable e k).const_mul (r^2-r)
  simp only [sub_mul,add_mul,mul_assoc]
  simp only [← sub_mul (r^2) r,← sub_mul 1 r]
  erw [integral_sub A ((B.add C).add E),integral_add (B.add C) E,integral_add B C,
    integral_const_mul,integral_const_mul,integral_const_mul]
  simp only [h.gammaCore_test d]
  have add (u v w : D.coreSpace) : h.coreProd (u+v) w = h.coreProd u w + h.coreProd v w := by
    simpa using h.coreProd_lin u v w 1
  have add' (u v w : D.coreSpace) : h.coreProd w (u+v) = h.coreProd w u + h.coreProd w v := by
    rw [h.coreProd_comm,add,h.coreProd_comm u,h.coreProd_comm v]
  have lin (u v w : D.coreSpace) : h.coreProd w (u+r • v) =
      h.coreProd w u + r • h.coreProd w v := by
    rw [h.coreProd_comm,h.coreProd_lin,h.coreProd_comm u,h.coreProd_comm v]
  have aa (A B : F →L[ℝ] ℝ) (x : F) : (A+B) x = A x + B x := rfl
  have ab (A : F →L[ℝ] ℝ) (x : F) : (r • A) x = r * A x := rfl
  simp only [h.coreProd_lin,lin,add,add',map_add,map_smul,aa,
    ab,smul_eq_mul]
  ring

end
end LiYau.FormData.IsDirichlet
