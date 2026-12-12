/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3CompactHaarQuadrature
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeWidthBallGeometry
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualRotationOrbitTransfer
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualRotationOrbitTransfer
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualFiniteRotations
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-! # Cor3 Native Width Orbit Approx -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise InnerProductSpace Topology

namespace C181Broader

/-- Exact finite weighted rotated Minkowski support, seated in the
original spatial body and the same list-fold used by native pressure. -/
theorem cor3_native_weighted_rotations_support {d : ℕ}
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (nA : A.Nonempty)
    (L : List (ℝ × Cor3NativeOrthogonal d)) (hp : ∀ q ∈ L, 0 ≤ q.1) :
    let LA := L.map (fun q => (q.1, cor3NativeRotationEquiv d q.2))
    let B := cor3WeightedRotationSum A LA
    IsCompact B ∧ B.Nonempty ∧ ∀ y : Cor3NativeSphere d,
      cor3NativeBodySupport B y =
        ((L.map (fun q => q.1 • cor3NativeOrbitContinuousSupport A hA nA q.2)).sum) y := by
  induction L with
  | nil =>
      change IsCompact (0 : Set (PhysicalSpace d)) ∧ (0 : Set (PhysicalSpace d)).Nonempty ∧ _
      refine ⟨isCompact_singleton, singleton_nonempty _, ?_⟩
      intro y
      change cor3NativeBodySupport ({0} : Set (PhysicalSpace d)) y = 0
      simp only [cor3NativeBodySupport, image_singleton, inner_zero_left, csSup_singleton]
  | cons q L ih =>
      obtain ⟨hc, hn, hs⟩ := ih (fun p hm => hp p (List.mem_cons_of_mem _ hm))
      let Q := cor3NativeRotationEquiv d q.2
      let T := cor3WeightedRotationSum A (L.map (fun p => (p.1, cor3NativeRotationEquiv d p.2)))
      have qC : IsCompact (Q '' A) := hA.image Q.continuous
      have qN : (Q '' A).Nonempty := nA.image _
      have qP : 0 ≤ q.1 := hp q (List.mem_cons_self)
      change IsCompact (q.1 • (Q '' A) + T) ∧ (q.1 • (Q '' A) + T).Nonempty ∧ _
      refine ⟨(qC.smul q.1).add hc, qN.smul_set.add hn, ?_⟩
      intro y
      change cor3NativeBodySupport (q.1 • (Q '' A) + T) y =
        ((q.1 • cor3NativeOrbitContinuousSupport A hA nA q.2)+
          (L.map (fun p => p.1 • cor3NativeOrbitContinuousSupport A hA nA p.2)).sum) y
      have E : cor3NativeBodySupport (Q '' A) y =
          cor3NativeOrbitContinuousSupport A hA nA q.2 y := by
        rw [cor3_native_support_orthogonal_image]
        change cor3NativeBodySupport A (Q.symm y) =
          cor3NativeBodySupport A (cor3NativeRotationEquiv d q.2⁻¹ y)
        rw [map_inv]
        rfl
      rw [cor3_native_body_support_add _ T (qC.smul q.1) qN.smul_set hc hn,
        cor3_native_body_support_smul _ qC qN _ qP, hs y, E]
      rfl

/-- Positive finite weighted genuine rotations yield the exact native
outer approximation needed by the original partial-depletion theorem.
There is one finite list uniformly on the whole sphere. The enclosing
radius is (1+ε) times precisely half of the printed mean width. -/
theorem cor3_native_width_ball_orbit_outer_approx {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (iA : (interior A).Nonempty) :
    Cor3HasOrbitOuterApprox A (cor3NativeWidthBall A) := by
  intro ε hε
  have nA : A.Nonempty := iA.mono interior_subset
  let r := cor3NativeMeanWidth A / 2
  have hr : 0 < r := cor3_native_mean_width_radius_pos hd A hA iA
  let f := cor3NativeOrbitContinuousSupport A hA nA
  have hF : Continuous f := cor3_native_orbit_support_continuous A hA nA
  obtain ⟨L, hp, hm, hE⟩ := cor3_compact_probability_finite_quadrature (cor3NativeRotationLaw d)
    f hF (mul_pos hε hr)
  let LA := L.map (fun q => (q.1, cor3NativeRotationEquiv d q.2))
  refine ⟨LA, ?_, ?_, ?_⟩
  · intro q hq
    have hq' : q ∈ L.map (fun p => (p.1, cor3NativeRotationEquiv d p.2)) := hq
    obtain ⟨p, hm', he⟩ := List.mem_map.mp hq'
    rw [← he]
    exact hp p hm'
  · change ((L.map (fun q => (q.1, cor3NativeRotationEquiv d q.2))).map Prod.fst).sum = 1
    rw [List.map_map]
    exact hm
  · obtain ⟨hB, nB, hS⟩ := cor3_native_weighted_rotations_support A hA nA L (fun q hq => (hp q
    hq).le)
    change cor3WeightedRotationSum A LA ⊆ (1 + ε) • Metric.closedBall 0 r
    rw [smul_closedBall (1 + ε) (0 : PhysicalSpace d) hr.le, smul_zero,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ε)]
    apply cor3_native_body_subset_closedBall_of_support _ hB nB (by positivity)
    intro y hy
    let z : Cor3NativeSphere d := ⟨y, (dist_zero_right y).trans hy⟩
    let V := (L.map (fun q => q.1 • f q.2)).sum
    let I := ∫ Q, f Q ∂cor3NativeRotationLaw d
    have fI : Integrable f (cor3NativeRotationLaw d) :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hI : I z = r := by
      change (∫ Q, f Q ∂cor3NativeRotationLaw d) z = _
      rw [ContinuousMap.integral_apply fI]
      exact cor3_native_orbit_support_integral_eq_half_width hd A hA nA z
    have hN : ‖V z-I z‖ ≤ ‖V-I‖ := (V-I).norm_coe_le_norm z
    have hV : V z-r ≤ ε * r := by
      apply le_trans ((le_abs_self _).trans ?_) hE.le
      rw [← hI]
      exact hN
    have hT : cor3NativeBodySupport (cor3WeightedRotationSum A LA) y = V z := hS z
    rw [hT]
    nlinarith only [hV]

end C181Broader
