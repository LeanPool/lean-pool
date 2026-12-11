/-
Copyright (c) 2026 Dean Cureton and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dean Cureton, The Moving Sofa contributors
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.Development004
public import LeanPool.MovingSofa.GerverSofa.KernelOnly.Core.Bundle008
public import LeanPool.MovingSofa.Development.Geometry.Foundations.Development003
public import Mathlib.Analysis.Convex.Continuous

/-!
# Measure and area estimates for a planar frame
-/

public section

noncomputable section

namespace MovingSofa.FrameMeasures

section

open Set MeasureTheory

/-- A planar set on one line of a moving frame, with bounded tangent coordinate, is short. -/
theorem hausdorffMeasure_le_of_frame_bounds {S : Set Point} {t e lo hi : ℝ}
    (hS : ∀ p ∈ S, inner ℝ p (normalVector (t : Real.Angle)) = e ∧
      lo ≤ inner ℝ p (tangentVector (t : Real.Angle)) ∧
      inner ℝ p (tangentVector (t : Real.Angle)) ≤ hi) :
    Measure.hausdorffMeasure 1 S ≤ ENNReal.ofReal (max 0 (hi - lo)) := by
  have hvv : inner ℝ (tangentVector (t : Real.Angle)) (tangentVector (t : Real.Angle)) = 1 :=
    inner_tangentVector_self t
  have hnorm : ‖tangentVector (t : Real.Angle)‖ = 1 := by
    have h := real_inner_self_eq_norm_mul_norm (tangentVector (t : Real.Angle))
    rw [hvv] at h
    nlinarith only [h, norm_nonneg (tangentVector (t : Real.Angle))]
  have hsub : S ⊆ segment ℝ
      (e • normalVector (t : Real.Angle) + lo • tangentVector (t : Real.Angle))
      (e • normalVector (t : Real.Angle) + max lo hi • tangentVector (t : Real.Angle)) := by
    intro p hp
    obtain ⟨hpn, hplo, hphi⟩ := hS p hp
    obtain ⟨y, hy⟩ : ∃ y : ℝ, inner ℝ p (tangentVector (t : Real.Angle)) = y := ⟨_, rfl⟩
    rw [hy] at hplo hphi
    have hdecomp : p = e • normalVector (t : Real.Angle) + y • tangentVector (t : Real.Angle) := by
      conv_lhs => rw [← inner_normalVector_smul_add_inner_tangentVector_smul p (t : Real.Angle)]
      rw [hpn, hy]
    have hym : y ≤ max lo hi := hphi.trans (le_max_right lo hi)
    rcases le_or_gt (max lo hi) lo with hml | hml
    · have hylo : y = lo := le_antisymm (hym.trans hml) hplo
      rw [hdecomp, hylo]
      exact left_mem_segment ℝ _ _
    · rw [segment_eq_image]
      refine ⟨(y - lo) / (max lo hi - lo),
        ⟨div_nonneg (by linarith only [hplo]) (by linarith only [hml]), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith only [hml])]
        linarith only [hym]
      · have hθ : lo + (y - lo) / (max lo hi - lo) * (max lo hi - lo) = y := by
          field_simp
          ring
        have hexp : (1 - (y - lo) / (max lo hi - lo)) •
              (e • normalVector (t : Real.Angle) + lo • tangentVector (t : Real.Angle)) +
            ((y - lo) / (max lo hi - lo)) •
              (e • normalVector (t : Real.Angle) +
                max lo hi • tangentVector (t : Real.Angle)) =
            e • normalVector (t : Real.Angle) +
              (lo + (y - lo) / (max lo hi - lo) * (max lo hi - lo)) •
                tangentVector (t : Real.Angle) := by
          module
        change (1 - (y - lo) / (max lo hi - lo)) •
              (e • normalVector (t : Real.Angle) + lo • tangentVector (t : Real.Angle)) +
            ((y - lo) / (max lo hi - lo)) •
              (e • normalVector (t : Real.Angle) +
                max lo hi • tangentVector (t : Real.Angle)) = p
        rw [hexp, hθ]
        exact hdecomp.symm
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [MeasureTheory.hausdorffMeasure_segment, edist_dist, dist_eq_norm]
  congr 1
  have hdiff : e • normalVector (t : Real.Angle) + lo • tangentVector (t : Real.Angle) -
      (e • normalVector (t : Real.Angle) + max lo hi • tangentVector (t : Real.Angle)) =
      (lo - max lo hi) • tangentVector (t : Real.Angle) := by module
  rw [hdiff, norm_smul, hnorm, mul_one, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (le_max_left lo hi)), neg_sub]
  rcases le_total hi lo with hle | hle
  · rw [max_eq_left hle, max_eq_left (by linarith only [hle]), sub_self]
  · rw [max_eq_right hle, max_eq_right (by linarith only [hle])]

end

section

open Set

/-- A supporting chord of a convex-body frontier cuts off a rectifiable oriented arc, and the
closed signed area is the sum of the arc area and the oppositely oriented chord area. -/
theorem exists_rectifiableOrientedArc_of_cut_with_area
    (K : ConvexBody Point) {t c d α β : ℝ} {P Q : Point} {U : Set Point}
    {x : ContinuousBVPaths α β}
    (hαβ : α < β)
    (hx : IsOrientedJordanParametrization hαβ.le (frontier (K : Set Point)) true x.val)
    (hPQ : P ≠ Q) (hbase : x.val ⟨α, le_rfl, hαβ.le⟩ ∉ segment ℝ P Q)
    (hfrontier : frontier (K : Set Point) = U ∪ segment ℝ P Q)
    (hinter : U ∩ segment ℝ P Q = {P, Q})
    (hPt : inner ℝ P (normalVector (t : Real.Angle)) = c)
    (hQt : inner ℝ Q (normalVector (t : Real.Angle)) = c)
    (hterminal : exposedEdge K (t + Real.pi) = segment ℝ Q P)
    (hd : 0 < d) (hdir : Q - P = d • tangentVector (t : Real.Angle)) :
    ∃ A : RectifiableOrientedArc,
      A.val.carrier = U ∧
      A.val.startPoint = P ∧ A.val.endPoint = Q ∧
      curveAreaFunctional x = jordanArcArea A + segmentArea Q P := by
  let θ : Real.Angle := (t + Real.pi : ℝ)
  have hhalf : frontier (K : Set Point) ⊆ normalHalfPlane θ (-c) false false := by
    intro z hz
    have hzK : z ∈ K := K.isClosed.frontier_subset hz
    have hzle := inner_le_supportValue K hzK θ
    have hPterm : P ∈ exposedEdge K θ := by
      rw [show exposedEdge K θ = segment ℝ Q P by
        simpa only [θ, Real.Angle.coe_add] using hterminal]
      exact right_mem_segment ℝ Q P
    have hsupp : supportValue K θ = -c := by
      have h := hPterm.2
      change inner ℝ P (normalVector θ) = supportValue K θ at h
      change inner ℝ P (normalVector (((t + Real.pi : ℝ) : Real.Angle))) = _ at h
      rw [normalVector_add_pi, inner_neg_right, hPt] at h
      linarith only [h]
    change inner ℝ z (normalVector θ) ≤ -c
    rwa [hsupp] at hzle
  have hQline : Q ∈ normalLine θ (-c) := by
    change inner ℝ Q (normalVector θ) = -c
    change inner ℝ Q (normalVector (((t + Real.pi : ℝ) : Real.Angle))) = -c
    rw [normalVector_add_pi, inner_neg_right, hQt]
  have hdir' : P = Q + d • tangentVector θ := by
    have htangent : tangentVector θ = -tangentVector (t : Real.Angle) := by
      ext i
      fin_cases i <;> simp [θ, tangentVector, frame]
    rw [htangent]
    calc
      P = Q - (Q - P) := by module
      _ = Q - d • tangentVector (t : Real.Angle) := by rw [hdir]
      _ = Q + d • -tangentVector (t : Real.Angle) := by module
  exact exists_rectifiableOrientedArc_of_supportingChord_with_area
    hαβ hx P Q hPQ
    hbase hfrontier hinter θ (-c) hhalf hQline d hd hdir'

end

end MovingSofa.FrameMeasures
