/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Suffix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeSurvivalContinuity

/-! # CH bridge prefix split independence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped NNReal

namespace PathLaws.DL

/-- The one-cut prefix construction of Corwin–Hammond, Lemma 2.8 and Figure 1:
the centered prefix fluctuation is independent of the split value, and adding
the affine interpolant reconstructs the physical prefix. In the proof of
Lemma 5.10, this construction is applied to the centered curves to obtain
independent residual pieces and a split vector. Here `B(s)` in the proof is
the centered Gaussian split value; `Z` is the physical split value obtained
by adding the deterministic affine mean.

The Gaussian evaluation laws and covariance kernel come from
`hasGaussianLaw_brownianBridgePath_eval`; the path independence argument uses
the evaluation-generated Borel sigma-algebra. The independent suffix is a
separate accepted ingredient in `BrownianBridgeGibbs.Suffix`. -/
theorem ch_bridge_centered_prefix_independent_split
    {T s : NNReal} (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hst : s < T)
    (x y : ℝ) :
    let cut : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.coe_nonneg, hst.le⟩
    let Z : C(NNReal, ℝ) → ℝ := fun w => brownianBridgePath hT x y w cut
    let R := brownianBridgePath hs 0 0
    IndepFun R Z (standardWienerPathLaw : Measure C(NNReal, ℝ)) ∧
      ∀ w, bridgePrefix hT hst.le x y w =
        R w + brownianBridgePath hs x (Z w) (ContinuousMap.const NNReal 0) := by
  classical
  intro cut Z R
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let B := brownianBridgePath hT 0 0
  let liftTime (u : Icc (0 : ℝ) (s : ℝ)) : Icc (0 : ℝ) (T : ℝ) :=
    ⟨u, u.property.1, u.property.2.trans hst.le⟩
  let X (u : Icc (0 : ℝ) (s : ℝ)) (w : NonnegativePath) :=
    B w (liftTime u) - (u : ℝ) / s * B w cut
  let Y (_ : Unit) (w : NonnegativePath) := B w cut
  -- The full bridge evaluations form a Gaussian process.
  have hB : IsGaussianProcess (fun u w => B w u) W := by
    constructor
    intro I
    exact (hasGaussianLaw_brownianBridgePath_eval hT 0 0 W
      standardWienerPathLaw_isBrownian.toIsPreBrownianReal (fun i : I => i.val)).1
  -- Both families are finite linear combinations of full bridge evaluations.
  have hG : IsGaussianProcess (Sum.elim X Y) W := by
    apply hB.of_isGaussianProcess
    rintro (u | v)
    · refine ⟨{liftTime u, cut},
        { toFun := fun z => z ⟨liftTime u, by simp⟩ - (u : ℝ) / s * z ⟨cut, by simp⟩
          map_add' := by intros; dsimp; ring
          map_smul' := by intros; dsimp; ring }, ?_⟩
      intro w
      rfl
    · refine ⟨{cut},
        { toFun := fun z => z ⟨cut, by simp⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }, ?_⟩
      intro w
      rfl
  -- The bridge covariance kernel makes the residual orthogonal to the split value.
  have hc (u : Icc (0 : ℝ) (s : ℝ)) : cov[X u, Y (); W] = 0 := by
    let τ : Bool → Icc (0 : ℝ) (T : ℝ) := fun b => if b then liftTime u else cut
    have h := hasGaussianLaw_brownianBridgePath_eval hT 0 0 W
      standardWienerPathLaw_isBrownian.toIsPreBrownianReal τ
    have hu := (h.2.1 true).1
    have hm := (h.2.1 false).1
    have huv := h.2.2 true false
    have hvv := h.2.2 false false
    simp only [τ, Bool.false_eq_true, ↓reduceIte, sub_zero] at hu hm huv hvv
    change cov[fun w => B w (liftTime u), fun w => B w cut; W] = _ at huv
    change cov[fun w => B w cut, fun w => B w cut; W] = _ at hvv
    change cov[fun w => B w (liftTime u) - (u : ℝ) / s * B w cut,
      fun w => B w cut; W] = 0
    rw [covariance_fun_sub_left hu (hm.const_mul _) hm, covariance_const_mul_left, huv, hvv]
    dsimp [liftTime, cut]
    rw [min_eq_left u.property.2, min_self]
    field_simp
    ring
  have hi := hG.indepFun_of_covariance_eq_zero
    (fun u => (hB.aemeasurable (liftTime u)).sub ((hB.aemeasurable cut).const_mul _))
    (fun _ => hB.aemeasurable cut) (fun u _ => hc u)
  have he : IndepFun (fun w u => X u w) (fun w => B w cut) W :=
    hi.comp measurable_id (measurable_pi_apply ())
  have hpath : IndepFun R (fun w => B w cut) W := by
    have hx : ∀ w u, R w u = X u w := by
      intro w u
      simp only [R, X, B, liftTime, cut, brownianBridgePath, ContinuousMap.coe_mk, sub_zero,
        mul_zero, add_zero]
      change w ⟨u, u.property.1⟩ - (u : ℝ) / s * w s =
        (w ⟨u, u.property.1⟩ - (u : ℝ) / T * w T) -
          (u : ℝ) / s * (w s - (s : ℝ) / T * w T)
      field_simp
      ring
    unfold IndepFun Kernel.IndepFun at he ⊢
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simpa only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
      Function.comp_def, hx] using he
  -- Adding the deterministic endpoint interpolant preserves independence.
  have hz : Z = fun w => B w cut + (x + (s : ℝ) / T * (y - x)) := by
    funext w
    dsimp [Z, B, cut, brownianBridgePath]
    ring
  constructor
  · rw [hz]
    exact hpath.comp measurable_id (show Measurable (fun z : ℝ => z + (x + (s : ℝ) / T * (y - x)))
      from by fun_prop)
  · -- The prefix is its centered fluctuation plus the chord to the split value.
    intro w
    ext u
    simp only [bridgePrefix, R, Z, cut, brownianBridgePath, ContinuousMap.coe_mk,
      add_apply, ContinuousMap.const_apply, sub_zero, mul_zero, add_zero]
    change w ⟨u, u.property.1⟩ - (u : ℝ) / T * w T + x + (u : ℝ) / T * (y - x) =
      (w ⟨u, u.property.1⟩ - (u : ℝ) / s * w s) +
        (0 - (u : ℝ) / s * 0 + x + (u : ℝ) / s *
          (w s - (s : ℝ) / T * w T + x + (s : ℝ) / T * (y - x) - x))
    field_simp
    ring

end PathLaws.DL
