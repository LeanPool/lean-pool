/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.TiltMesh
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionTiltProperties
import Mathlib.Tactic

/-!
# Tilt subdivisions and overlapping windows

A finite strict tilt chain can have arbitrarily small adjacent steps. Its overlapping two-step
windows cover every interior tilt, and their squared spans satisfy the estimate used in
Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

private theorem tilt_distance_eq_arclength_sub {h h' : ℝ × ℝ}
    (hfirst : h.1 ≤ h'.1) (hsecond : h'.2 ≤ h.2) :
    tiltDistance h h' = tiltArclength h' - tiltArclength h := by
  unfold tiltDistance tiltArclength
  rw [abs_of_nonneg (sub_nonneg.mpr hfirst), abs_of_nonpos (sub_nonpos.mpr hsecond)]
  ring

private theorem tiltStrictlyBefore_of_arclength_lt
    (f : Direction → ℝ × ℝ)
    (hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2)
    {ξ ζ : Direction} (h : tiltArclength (f ξ) < tiltArclength (f ζ)) :
    TiltStrictlyBefore (f ξ) (f ζ) := by
  have hcoord : (ξ.val.1 : ℝ) < (ζ.val.1 : ℝ) := by
    by_contra hnot
    have hrev : (ζ.val.1 : ℝ) ≤ (ξ.val.1 : ℝ) := le_of_not_gt hnot
    have hrevMono := hmono ζ ξ hrev
    have harc : tiltArclength (f ζ) ≤ tiltArclength (f ξ) := by
      unfold tiltArclength
      linarith only [hrevMono.1, hrevMono.2]
    exact (not_le_of_gt h) harc
  have hforward := hmono ξ ζ (le_of_lt hcoord)
  have hne : f ξ ≠ f ζ := by
    intro heq
    rw [heq] at h
    exact (lt_irrefl _ h)
  exact ⟨hforward.1, hforward.2, hne⟩

/--
A dense set contains a finite, strictly ordered tilt chain with any prescribed positive maximum
step, `eq:chain-eta`.
-/
theorem exists_fine_strict_tilt_chain
    {f : Direction → ℝ × ℝ} (hf : Continuous f)
    (hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2)
    (D : Set Direction) (hD : Dense D)
    (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D)
    (hζ : TiltStrictlyBefore (f ζ₁) (f ζ₂))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ η : ℕ → Direction,
      η 0 = ζ₁ ∧ η N = ζ₂ ∧
        (∀ j < N, η j ∈ D ∧ η (j + 1) ∈ D ∧
          TiltStrictlyBefore (f (η j)) (f (η (j + 1))) ∧
          tiltDistance (f (η j)) (f (η (j + 1))) ≤ ε) := by
  classical
  obtain ⟨out, houtLength, houtHead, houtLast, houtChain, houtDense⟩ :=
    exists_fine_tilt_list hf hmono D hD ζ₁ ζ₂ hζ₁ hζ₂ hζ ε hε
  let N : ℕ := out.length - 1
  have hN : 2 ≤ N := by dsimp [N]; omega
  have houtNe : out ≠ [] := by
    intro hnil
    simp [hnil] at houtLength
  have hheadVal : out.head houtNe = ζ₁ := by
    apply Option.some.inj
    rw [← List.head?_eq_some_head houtNe]
    exact houtHead
  have hfirstGet : out.get ⟨0, by omega⟩ = ζ₁ := by
    rw [List.head_eq_getElem_zero houtNe] at hheadVal
    exact hheadVal
  have hlastVal : out.getLast houtNe = ζ₂ := by
    apply Option.some.inj
    rw [← List.getLast?_eq_getLast_of_ne_nil houtNe]
    exact houtLast
  have hlastGet : out.get ⟨N, by omega⟩ = ζ₂ := by
    rw [List.getLast_eq_getElem] at hlastVal
    simpa [N] using hlastVal
  let η : ℕ → Direction := fun j =>
    if hj : j ≤ N then out.get ⟨j, by omega⟩ else ζ₂
  have hηGet (j : ℕ) (hj : j ≤ N) : η j = out.get ⟨j, by omega⟩ := by
    simp [η, hj]
  have hηzero : η 0 = ζ₁ := by rw [hηGet 0 (by omega)]; exact hfirstGet
  have hηlast : η N = ζ₂ := by rw [hηGet N le_rfl]; exact hlastGet
  refine ⟨N, hN, η, hηzero, hηlast, ?_⟩
  intro j hjN
  have hnext : j + 1 ≤ N := by omega
  have hgetChain := (List.isChain_iff_getElem.mp houtChain) j (by omega)
  have hgetChain' :
      tiltArclength (f (out.get ⟨j, by omega⟩)) <
          tiltArclength (f (out.get ⟨j + 1, by omega⟩)) ∧
        tiltArclength (f (out.get ⟨j + 1, by omega⟩)) -
          tiltArclength (f (out.get ⟨j, by omega⟩)) ≤ ε := by
    simpa only [List.get_eq_getElem] using hgetChain
  have hηD₀ : η j ∈ D := by
    rw [hηGet j (by omega)]
    exact houtDense _ (List.get_mem out ⟨j, by omega⟩)
  have hηD₁ : η (j + 1) ∈ D := by
    rw [hηGet (j + 1) hnext]
    exact houtDense _ (List.get_mem out ⟨j + 1, by omega⟩)
  rw [← hηGet j (by omega), ← hηGet (j + 1) hnext] at hgetChain'
  have horder := tiltStrictlyBefore_of_arclength_lt f hmono hgetChain'.1
  have hdist := tilt_distance_eq_arclength_sub horder.1 horder.2.1
  exact ⟨hηD₀, hηD₁, horder, hdist ▸ hgetChain'.2⟩

/-- A dense set contains a fine strict chain of direction tilts, `eq:chain-eta`. -/
theorem exists_fine_direction_tilt_chain
    (μ : Measure ℝ)
    (hμ : NotAPointMass μ) (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (D : Set Direction) (hD : Dense D)
    (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D)
    (hζ : TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ζ₂))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ η : ℕ → Direction,
      η 0 = ζ₁ ∧ η N = ζ₂ ∧
        (∀ j < N, η j ∈ D ∧ η (j + 1) ∈ D ∧
          TiltStrictlyBefore (directionTilt g (η j)) (directionTilt g (η (j + 1))) ∧
          tiltDistance (directionTilt g (η j)) (directionTilt g (η (j + 1))) ≤ ε) := by
  have htilt := Proof.directionTilt_continuous_and_ordered μ hμ hneg hpos g hShape
  exact exists_fine_strict_tilt_chain htilt.1 htilt.2.1 D hD ζ₁ ζ₂ hζ₁ hζ₂ hζ ε hε

private theorem exists_two_step_window_aux (a : ℕ → ℝ) :
    ∀ N : ℕ, 2 ≤ N → (∀ j < N, a j < a (j + 1)) →
      ∀ x, a 0 < x → x < a N →
        ∃ j, j + 2 ≤ N ∧ a j < x ∧ x < a (j + 2) := by
  intro N hN hinc x hxleft hxright
  let predecessors : Finset ℕ := (Finset.range N).filter fun j => a j < x
  have hpredecessors : predecessors.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [predecessors, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hxleft⟩
  -- `eq:chain-eta`: choose the largest mesh index strictly below the target tilt.
  let i := predecessors.max' hpredecessors
  have hi : i < N ∧ a i < x := by
    simpa only [i, predecessors, Finset.mem_filter, Finset.mem_range] using
      (Finset.max'_mem predecessors hpredecessors)
  -- If the next index were still below the target, it would contradict maximality.
  have hnext : x ≤ a (i + 1) := by
    by_cases hfinal : i + 1 = N
    · rw [hfinal]
      exact le_of_lt hxright
    · have hiNext : i + 1 < N := by omega
      by_contra hnot
      have hlt : a (i + 1) < x := lt_of_not_ge hnot
      have hnextMem : i + 1 ∈ predecessors := by
        simp only [predecessors, Finset.mem_filter, Finset.mem_range]
        exact ⟨hiNext, hlt⟩
      have hmax := Finset.le_max' predecessors (i + 1) hnextMem
      have himax : i + 1 ≤ i := by simpa only [i] using hmax
      omega
  by_cases hfinal : i + 1 = N
  · -- `eq:chain-eta`: at the last predecessor, step back one index.
    refine ⟨N - 2, by omega, ?_, ?_⟩
    · have hlastStep := hinc (N - 2) (by omega)
      rw [show N - 2 + 1 = i by omega] at hlastStep
      exact lt_trans hlastStep hi.2
    · simpa [show N - 2 + 2 = N by omega] using hxright
  · -- `eq:chain-eta`: equality at the next mesh point is allowed; strict increase gives the
    -- required strict upper bound at the following index.
    have hiNext : i + 1 < N := by omega
    refine ⟨i, by omega, hi.2, ?_⟩
    have hstep := hinc (i + 1) hiNext
    have hlt : x < a (i + 2) := lt_of_le_of_lt hnext hstep
    exact hlt

/--
The open two-step tilt windows cover every strictly bracketed tilt, including equality at an
interior mesh point, `eq:chain-eta`.
-/
theorem exists_two_step_tilt_window
    {f : Direction → ℝ × ℝ}
    (hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2)
    (η : ℕ → Direction) (N : ℕ) (hN : 2 ≤ N)
    (hstep : ∀ j < N, TiltStrictlyBefore (f (η j)) (f (η (j + 1))))
    (ξ : Direction)
    (hleft : TiltStrictlyBefore (f (η 0)) (f ξ))
    (hright : TiltStrictlyBefore (f ξ) (f (η N))) :
    ∃ j, j + 2 ≤ N ∧
      TiltStrictlyBefore (f (η j)) (f ξ) ∧
      TiltStrictlyBefore (f ξ) (f (η (j + 2))) := by
  have hinc (j : ℕ) (hj : j < N) :
      tiltArclength (f (η j)) < tiltArclength (f (η (j + 1))) :=
    tiltArclength_lt_of_strictlyBefore (hstep j hj)
  obtain ⟨j, hjN, hjleft, hjright⟩ := exists_two_step_window_aux
    (fun j => tiltArclength (f (η j))) N hN hinc (tiltArclength (f ξ))
    (tiltArclength_lt_of_strictlyBefore hleft)
    (tiltArclength_lt_of_strictlyBefore hright)
  exact ⟨j, hjN,
    tiltStrictlyBefore_of_arclength_lt f hmono hjleft,
    tiltStrictlyBefore_of_arclength_lt f hmono hjright⟩

private theorem sum_two_step_arclength_le_twice_total
    (a : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hmono : ∀ j < N, a j ≤ a (j + 1)) :
    (∑ j ∈ Finset.range (N - 1), (a (j + 2) - a j)) ≤
      2 * (a N - a 0) := by
  let d : ℕ → ℝ := fun j => a (j + 1) - a j
  have hd_nonneg (j : ℕ) (hj : j < N) : 0 ≤ d j :=
    sub_nonneg.mpr (hmono j hj)
  have htel : ∀ n : ℕ, (∑ j ∈ Finset.range n, d j) = a n - a 0 := by
    intro n
    simpa only [d] using (Finset.sum_range_sub a n)
  have hfirst :
      (∑ j ∈ Finset.range (N - 1), d j) ≤ ∑ j ∈ Finset.range N, d j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j hjN _ => hd_nonneg j (Finset.mem_range.mp hjN))
  have hNsub : N - 1 + 1 = N := by omega
  have hsecond :
      (∑ j ∈ Finset.range (N - 1), d (j + 1)) ≤ ∑ j ∈ Finset.range N, d j := by
    rw [← hNsub, Finset.sum_range_succ']
    exact le_add_of_nonneg_right (hd_nonneg 0 (by omega))
  calc
    (∑ j ∈ Finset.range (N - 1), (a (j + 2) - a j)) =
        (∑ j ∈ Finset.range (N - 1), (d j + d (j + 1))) := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [d]
      have hindex : j + 1 + 1 = j + 2 := by omega
      rw [hindex]
      ring
    _ = (∑ j ∈ Finset.range (N - 1), d j) +
          (∑ j ∈ Finset.range (N - 1), d (j + 1)) := Finset.sum_add_distrib
    _ ≤ (∑ j ∈ Finset.range N, d j) + (∑ j ∈ Finset.range N, d j) :=
      add_le_add hfirst hsecond
    _ = 2 * (a N - a 0) := by rw [htel N]; ring

/--
The sum of squared two-step spans is at most four times the mesh size times the full span,
`eq:chain-eta`.
-/
theorem two_step_tilt_spans_sq_le_four
    {f : Direction → ℝ × ℝ}
    (hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2)
    (η : ℕ → Direction) (N : ℕ) (hN : 2 ≤ N)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hstep : ∀ j < N, TiltStrictlyBefore (f (η j)) (f (η (j + 1))) ∧
      tiltDistance (f (η j)) (f (η (j + 1))) ≤ ε) :
    (∑ j ∈ Finset.range (N - 1),
      tiltDistance (f (η j)) (f (η (j + 2))) ^ 2) ≤
      4 * ε * tiltDistance (f (η 0)) (f (η N)) := by
  let a : ℕ → ℝ := fun j => tiltArclength (f (η j))
  have hainc (j : ℕ) (hj : j < N) : a j ≤ a (j + 1) :=
    le_of_lt (tiltArclength_lt_of_strictlyBefore (hstep j hj).1)
  have hstepBound (j : ℕ) (hj : j < N) : a (j + 1) - a j ≤ ε := by
    have heq : tiltDistance (f (η j)) (f (η (j + 1))) = a (j + 1) - a j := by
      simpa only [a] using tilt_distance_eq_arclength_sub
        (hstep j hj).1.1 (hstep j hj).1.2.1
    rw [← heq]
    exact (hstep j hj).2
  have htotal :
      (∑ j ∈ Finset.range (N - 1), (a (j + 2) - a j)) ≤ 2 * (a N - a 0) :=
    sum_two_step_arclength_le_twice_total a N hN hainc
  -- `eq:chain-eta`: each adjacent increment enters at most two overlapping windows.
  have hwindowNonneg (j : ℕ) (hj : j < N - 1) : 0 ≤ a (j + 2) - a j := by
    have hfirst := hainc j (by omega)
    have hsecond := hainc (j + 1) (by omega)
    exact sub_nonneg.mpr (le_trans hfirst hsecond)
  have hwindowBound (j : ℕ) (hj : j < N - 1) : a (j + 2) - a j ≤ 2 * ε := by
    have hfirst := hstepBound j (by omega)
    have hsecond := hstepBound (j + 1) (by omega)
    have hsum : a (j + 2) - a j =
        (a (j + 1) - a j) + (a (j + 2) - a (j + 1)) := by ring
    rw [hsum]
    linarith only [hfirst, hsecond]
  have hsq :
      (∑ j ∈ Finset.range (N - 1), (a (j + 2) - a j) ^ 2) ≤
        2 * ε * ∑ j ∈ Finset.range (N - 1), (a (j + 2) - a j) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (N - 1), (2 * ε * (a (j + 2) - a j)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjlt : j < N - 1 := Finset.mem_range.mp hj
        have hnn := hwindowNonneg j hjlt
        have hbound := hwindowBound j hjlt
        have hprod := mul_nonneg hnn (sub_nonneg.mpr hbound)
        nlinarith only [hprod]
      _ = 2 * ε * ∑ j ∈ Finset.range (N - 1), (a (j + 2) - a j) := by
        rw [← Finset.mul_sum]
  have hchain : a 0 < a N := by
    have h01 : a 0 < a 1 := tiltArclength_lt_of_strictlyBefore (hstep 0 (by omega)).1
    have hstrict : StrictMonoOn a (Set.Iic N) :=
      strictMonoOn_Iic_of_lt_succ fun j hj => by
        simpa only [a, ← Order.succ_eq_add_one] using
          tiltArclength_lt_of_strictlyBefore (hstep j hj).1
    have h1le : 1 ≤ N := by omega
    have h1mem : (1 : ℕ) ∈ Set.Iic N := h1le
    have hNmem : N ∈ Set.Iic N := by simp
    have h1N : a 1 ≤ a N :=
      le_of_lt (hstrict h1mem hNmem (by omega))
    exact lt_of_lt_of_le h01 h1N
  have hendpoint : tiltDistance (f (η 0)) (f (η N)) = a N - a 0 := by
    have horder := tiltStrictlyBefore_of_arclength_lt f hmono hchain
    have heq := tilt_distance_eq_arclength_sub horder.1 horder.2.1
    simpa only [a] using heq
  have hcoef : 0 ≤ 2 * ε := by nlinarith only [hε]
  calc
    _ = ∑ j ∈ Finset.range (N - 1), (a (j + 2) - a j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < N - 1 := Finset.mem_range.mp hj
      have hfirst := tiltArclength_lt_of_strictlyBefore (hstep j (by omega)).1
      have hsecond := tiltArclength_lt_of_strictlyBefore (hstep (j + 1) (by omega)).1
      have horder := tiltStrictlyBefore_of_arclength_lt f hmono (lt_trans hfirst hsecond)
      have heq := tilt_distance_eq_arclength_sub horder.1 horder.2.1
      have hindex : j + 1 + 1 = j + 2 := by omega
      have heq' : tiltDistance (f (η j)) (f (η (j + 2))) = a (j + 2) - a j := by
        simpa only [a, hindex] using heq
      exact congrArg (fun x : ℝ => x ^ 2) heq'
    _ ≤ 2 * ε * (2 * (a N - a 0)) := hsq.trans (mul_le_mul_of_nonneg_left htotal hcoef)
    _ = 4 * ε * tiltDistance (f (η 0)) (f (η N)) := by
      rw [hendpoint]
      ring

end LPP.NoThreeGeodesics
