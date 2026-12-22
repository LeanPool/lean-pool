/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaQuadratic

/-! # Parallelogram law before energy dominance -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

theorem coreMeasure_test (f g : D.coreSpace) :
    (∫ x, g.val x ∂h.coreMeasure f) =
      D.energy (h.coreLift f) (h.coreLift (h.coreProd f g)) -
        D.energy (h.coreLift (h.coreProd f f)) (h.coreLift g) / 2 := by
  have r (k : D.coreSpace) : h.coreLift (h.coreProd f k) =
      h.coreMul (h.core_bound f).choose_spec k := by
    apply h.rep_unique (h.coreLift_ae _)
    filter_upwards [h.coreMul_ae (h.core_bound f).choose_spec k,h.coreLift_ae f,h.coreLift_ae k]
      with x hx he hg
    rw [hx,he,hg]
    rfl
  rw [r,r]
  exact h.coreMeasure_integral f g

theorem coreMeasure_para (f g : D.coreSpace) :
    h.coreMeasure (f+g) + h.coreMeasure (f + (-1:ℝ) • g) =
      (h.coreMeasure f + h.coreMeasure f) + (h.coreMeasure g + h.coreMeasure g) := by
  apply h.core_ext
  intro k
  have i (ν : Measure X) [IsFiniteMeasure ν] : Integrable k.val ν :=
    k.val.continuous.integrable_of_hasCompactSupport k.val.hasCompactSupport
  simp only [integral_add_measure (i _) (i _),h.coreMeasure_test]
  have add (u v w : D.coreSpace) : h.coreProd (u+v) w = h.coreProd u w + h.coreProd v w := by
    simpa using h.coreProd_lin u v w 1
  have add' (u v w : D.coreSpace) : h.coreProd w (u+v) = h.coreProd w u + h.coreProd w v := by
    rw [h.coreProd_comm,add,h.coreProd_comm u,h.coreProd_comm v]
  have lin (u v w : D.coreSpace) (r : ℝ) : h.coreProd w (u+r • v) =
      h.coreProd w u + r • h.coreProd w v := by
    rw [h.coreProd_comm,h.coreProd_lin,h.coreProd_comm u,h.coreProd_comm v]
  have aa (A B : F →L[ℝ] ℝ) (x : F) : (A+B) x = A x + B x := rfl
  have ab (A : F →L[ℝ] ℝ) (x : F) : ((-1:ℝ) • A) x = -1 * A x := rfl
  simp only [h.coreProd_lin,lin,add,add',map_add,map_smul,aa,ab,smul_eq_mul]
  ring

theorem coreMeasure_small (f g : D.coreSpace) (U : Set X) (z : h.coreMeasure g U = 0) :
    (h.coreMeasure f).real U ≤ 2 * ‖h.coreLift f - h.coreLift g‖^2 := by
  have a := congrArg (fun ν : Measure X => ν U) (h.coreMeasure_para g (f + (-1:ℝ) • g))
  have G : g + (f + (-1:ℝ) • g) = f := by
    apply Subtype.ext
    ext x
    change g.val x + (f.val x + -1 * g.val x) = f.val x
    ring
  simp only [G,add_apply,z,zero_add] at a
  have i := (le_add_right (le_refl (h.coreMeasure f U))).trans_eq a
  have j := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,measure_ne_top _ _⟩) i
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at j
  have l := measureReal_mono (μ:=h.coreMeasure (f + (-1:ℝ) • g)) (subset_univ U)
  rw [h.coreMeasure_mass,map_add,map_smul,neg_one_smul,← sub_eq_add_neg] at l
  simp only [neg_one_smul, ← sub_eq_add_neg] at j l
  have b := h.graph (h.coreLift f - h.coreLift g)
  unfold Measure.real at *
  linarith [sq_nonneg ‖D.j (h.coreLift f - h.coreLift g)‖]

end
end LiYau.FormData.IsDirichlet
