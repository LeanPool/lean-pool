/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

/-! # SaddleHalfLineExtension

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, proof of lem:dulac, lines
265–267. Agent expansion of the omitted invariant-manifold construction on the existing
Lyapunov–Perron route.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology NNReal

namespace Hilbert16

/-- Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, proof of lem:dulac, lines
265–267. Agent expansion of the omitted invariant-manifold construction on the existing
Lyapunov–Perron route.

A within-half-line integral curve of a globally Lipschitz saddle field has an ordinary ODE
extension to an open half-line crossing zero, equal to the original path at every nonnegative
time.

Proof:

Put F(u,v)=(-mu*u,lam*v)+R(u,v). In the max norm the diagonal linear map has Lipschitz constant
max(abs(mu),abs(lam)), so F is globally K-Lipschitz with K=max(abs(mu),abs(lam))+ell. At
x0=w(0), the norm of F is at most norm(F(x0))+K on the closed unit ball. Let L=norm(F(x0))+K+1>0
and delta=1/(2*L)>0. On [-delta,delta], construct IsPicardLindelof for the autonomous field,
center x0, state radius 1, initial radius 0, speed bound L and Lipschitz constant K. The four
fields follow from global Lipschitz continuity, constant time dependence, the ball bound, and
L*delta=1/2<=1. Picard–Lindelöf gives a curve alpha with alpha(0)=x0 and the within ODE on the
closed interval; it has the ordinary ODE on its interior. On [0,delta/2], alpha and w are
continuous and satisfy right derivatives in Ici t, obtained by restricting their within
derivatives to this local right neighborhood. ODE_solution_unique_of_mem_Icc_right with state
sets univ identifies alpha and w there. Define z(t)=alpha(t) when t<0 and z(t)=w(t) otherwise.
For t near zero this splice equals alpha, including at zero by the initial identity and on its
positive side by uniqueness. At negative times in (-delta/2,0) it locally equals alpha; at
positive times it locally equals w. Each local expression has the ordinary ODE derivative: for
positive times use the original within derivative and that Ici 0 is a neighborhood. The splice
therefore solves the ODE on Ioi(-delta/2), equals w on Ici 0 and gives epsilon=delta/2. There is
no assertion about the original path's negative-time values, and no boundedness or smallness of
the Lipschitz constant is needed.
-/
theorem saddleHalfLineExtension
    (mu lam : ℝ) (ell : ℝ≥0) (R : (ℝ × ℝ) → ℝ × ℝ)
    (hRlip : LipschitzWith ell R) (w : ℝ → ℝ × ℝ)
    (hw : IsIntegralCurveOn w
      (fun _ z ↦ (-mu * z.1, lam * z.2) + R z) (Ici 0)) :
    ∃ (ε : ℝ) (z : ℝ → ℝ × ℝ), 0 < ε ∧ EqOn z w (Ici 0) ∧
      ∀ t ∈ Ioi (-ε), HasDerivAt z ((-mu * (z t).1, lam * (z t).2) + R (z t)) t := by
  classical
  let F : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu * z.1, lam * z.2) + R z
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-mu) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (lam • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let K : ℝ≥0 := ‖A‖₊ + ell
  have hF : LipschitzWith K F := A.lipschitzWith.add hRlip
  let L : ℝ≥0 := ⟨‖F (w 0)‖ + K + 1, by positivity⟩
  have hL : 0 < (L : ℝ) := by
    change 0 < ‖F (w 0)‖ + (K : ℝ) + 1
    positivity
  let d : ℝ := 1 / (2 * (L : ℝ))
  have hd : 0 < d := div_pos one_pos (mul_pos two_pos hL)
  have hLd : (L : ℝ) * d = 1 / 2 := by dsimp [d]; field_simp
  have hbound (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall (w 0) 1) : ‖F x‖ ≤ L := by
    have hx' : ‖x - w 0‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    calc
      ‖F x‖ ≤ ‖F x - F (w 0)‖ + ‖F (w 0)‖ := by
        simpa using norm_add_le (F x - F (w 0)) (F (w 0))
      _ ≤ (K : ℝ) * 1 + ‖F (w 0)‖ :=
        add_le_add ((hF.norm_sub_le x (w 0)).trans
          (mul_le_mul_of_nonneg_left hx' K.coe_nonneg)) le_rfl
      _ ≤ L := by
        change (K : ℝ) * 1 + ‖F (w 0)‖ ≤ ‖F (w 0)‖ + (K : ℝ) + 1
        linarith
  have hpl : IsPicardLindelof (fun _ ↦ F)
      (⟨0, by linarith, hd.le⟩ : Icc (-d) d) (w 0) 1 0 L K := by
    refine ⟨fun _ _ ↦ hF.lipschitzOnWith, fun _ _ ↦ continuousOn_const,
      fun _ _ x hx ↦ hbound x hx, ?_⟩
    change (L : ℝ) * max (d - 0) (0 - -d) ≤ 1 - 0
    simp only [sub_zero, sub_neg_eq_add, zero_add, max_self]
    linarith [hLd]
  obtain ⟨α, hα0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hαder (t : ℝ) (ht : t ∈ Ioo (-d) d) : HasDerivAt α (F (α t)) t :=
    (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hαcurve : IsIntegralCurveOn α (fun _ ↦ F) (Icc (-d) d) := hα
  have heq : EqOn α w (Icc 0 (d / 2)) := by
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ univ)
      (fun _ _ ↦ hF.lipschitzOnWith)
      (hαcurve.continuousOn.mono (show Icc 0 (d / 2) ⊆ Icc (-d) d from
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun t ht ↦ (hαder t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (hw.continuousOn.mono (fun _ ht ↦ ht.1))
      (fun t ht ↦ (hw t ht.1).mono (Ici_subset_Ici.mpr ht.1))
      (fun _ _ ↦ mem_univ _) hα0
  let z : ℝ → ℝ × ℝ := fun t ↦ if t < 0 then α t else w t
  have hzw : EqOn z w (Ici 0) := by
    intro t ht
    simp [z, not_lt.mpr (show 0 ≤ t from ht)]
  have hza (t : ℝ) (ht : t ∈ Ioo (-d / 2) (d / 2)) : z t = α t := by
    dsimp [z]
    split_ifs with hneg
    · rfl
    · exact (heq ⟨not_lt.mp hneg, ht.2.le⟩).symm
  refine ⟨d / 2, z, by positivity, hzw, ?_⟩
  intro t ht
  change HasDerivAt z (F (z t)) t
  by_cases hsmall : t < d / 2
  · have hti : t ∈ Ioo (-d / 2) (d / 2) := ⟨by linarith [show -(d / 2) < t from ht], hsmall⟩
    have hevent : z =ᶠ[𝓝 t] α := by
      filter_upwards [Ioo_mem_nhds hti.1 hti.2] with u hu
      exact hza u hu
    rw [hza t hti]
    exact (hαder t ⟨by linarith [hti.1], by linarith [hti.2]⟩).congr_of_eventuallyEq hevent
  · have htpos : 0 < t := by linarith [not_lt.mp hsmall]
    have hevent : z =ᶠ[𝓝 t] w := by
      filter_upwards [Ioi_mem_nhds htpos] with u hu
      exact hzw (show 0 ≤ u from le_of_lt hu)
    rw [hzw htpos.le]
    exact ((hw t htpos.le).hasDerivAt (Ici_mem_nhds htpos)).congr_of_eventuallyEq hevent

end Hilbert16
