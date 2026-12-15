/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith

/-! Ordinary shell tests for the field obtained by keeping only the completed layers. -/

public section

open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem upper_intervalZ_congr (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
    (c₁ uStar ε Cε : ℝ) {ω ω' : Config 1}
    (hω : ∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer L i e) → ω e = ω' e) :
    intervalZ μ t h L a b c₁ uStar ε Cε ω =
      intervalZ μ t h L a b c₁ uStar ε Cε ω' := by
  have hw {x y : Vertex 1} {p : (latticeGraph 1).Walk x y} (hp : IsLayeredWalk L a b p) :
      walkCost ω p = walkCost ω' p := by
    apply CurvatureVariance.Infra.FPP.walkCost_congr
    intro e he
    rw [Walk.edges_eq_map_darts] at he
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
    have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
    subst e
    obtain ⟨hjoin, hlo, hhi⟩ := hp.1 d hd
    exact hω _ ⟨_, hlo, hhi, hjoin, rfl⟩
  have hcut (i j y w : ℤ) (hi : a ≤ i) (hj : j ≤ b) :
      cutReduced μ t L ω i j y w = cutReduced μ t L ω' i j y w := by
    unfold cutReduced layeredTime
    congr 2
    refine iInf_congr fun p => iInf_congr fun hp => ?_
    rw [hw ⟨fun d hd => ⟨(hp.1 d hd).1, hi.trans (hp.1 d hd).2.1,
      (hp.1 d hd).2.2.trans_le hj⟩, hp.2⟩]
  have htests (z : ℝ) :
      IntervalTests μ t h L a b c₁ uStar ε Cε z ω ↔
        IntervalTests μ t h L a b c₁ uStar ε Cε z ω' := by
    unfold IntervalTests
    refine and_congr ?_ ?_
    · refine forall_congr' fun l => forall_congr' fun α => ?_
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun p => ?_
      exact imp_congr_right fun hp => by rw [reducedCost, reducedCost, hw hp]
    · refine and_congr ?_ ?_ <;>
        refine forall_congr' fun i => forall_congr' fun j =>
          imp_congr_right fun hi => imp_congr_right fun _ => imp_congr_right fun hj =>
          forall_congr' fun y => forall_congr' fun w => ?_ <;>
        rw [hcut i j y w hi hj]
  unfold intervalZ
  congr 1
  funext z
  rw [propext (and_congr_right fun _ => htests z)]

private theorem upper_shell_pow_pos (j : ℕ) : (1 : ℤ) ≤ 2 ^ j :=
  one_le_pow₀ (by decide)

private theorem upper_shell_pow_le {i j : ℕ} (h : i ≤ j) :
    (2 : ℤ) ^ i ≤ 2 ^ j :=
  pow_le_pow_right₀ (by decide) h

/-- An endpoint of the hole at a dyadic number of layers never cuts a test shell. -/
theorem upper_shell_inside_or_disjoint {K j : ℕ} {I : ℤ × ℤ}
    (hI : I ∈ shellIntervals K) :
    let s : ℤ := 2 ^ j
    (-s ≤ I.1 ∧ I.2 ≤ s) ∨ I.2 ≤ -s ∨ s ≤ I.1 := by
  dsimp only
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · have hs := upper_shell_pow_pos j
    exact Or.inl ⟨by omega, hs⟩
  · have hs := upper_shell_pow_pos j
    exact Or.inl ⟨by omega, by omega⟩
  · by_cases hi : i < j
    · have h := upper_shell_pow_le hi
      have hp := upper_shell_pow_pos i
      have hs := upper_shell_pow_pos j
      exact Or.inl ⟨by omega, h⟩
    · exact Or.inr (Or.inr (upper_shell_pow_le (Nat.le_of_not_gt hi)))
  · by_cases hi : i < j
    · have h := upper_shell_pow_le hi
      have hp := upper_shell_pow_pos i
      have hs := upper_shell_pow_pos j
      exact Or.inl ⟨by omega, by omega⟩
    · have h := upper_shell_pow_le (Nat.le_of_not_gt hi)
      exact Or.inr (Or.inl (by omega))

/-- The completed field on the hole layers and the old field on the other layers inherit the
ordinary tests on every shell. This only uses the two fields on their respective layers. -/
theorem upper_shell_tests_hole_paste (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (N c₁ uStar ε Cε lam Z r h : ℝ) (o : Site) (j : ℕ) (old completed : RSample)
    (hL : (0 : ℝ) < L) (hs : h * r = (2 : ℝ) ^ j * L)
    (hold : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (fun _ => True) o old)
    (hnew : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (InHole L h r) o completed) :
    let s : ℤ := 2 ^ j
    let field : Config 1 := fun e => if (o.1 : ℤ) - s ≤ layerOf L e ∧ layerOf L e < o.1 + s
      then primaryField completed e else primaryField old e
    ∀ I ∈ shellIntervals (shellCount L N),
      intervalZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L)) L (o.1 + I.1) (o.1 + I.2)
          c₁ uStar ε Cε field ≤
        ENNReal.ofReal (Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * L) r ^ lam) := by
  dsimp only
  intro I hI
  let s : ℤ := 2 ^ j
  have hs₀ : (0 : ℤ) < s := by dsimp [s]; positivity
  rcases upper_shell_inside_or_disjoint (j := j) hI with ⟨hlo, hhi⟩ | hleft | hright
  · have hlo' : -s ≤ I.1 := hlo
    have hhi' : I.2 ≤ s := hhi
    have hI₀ : I.1 ≤ I.2 := by
      simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_range] at hI
      rcases hI with ((rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
      · decide
      · decide
      · exact upper_shell_pow_le (Nat.le_succ i)
      · exact neg_le_neg (upper_shell_pow_le (Nat.le_succ i))
    have hhole : InHole L h r I := by
      rw [InHole, hs]
      have hcoe : (s : ℝ) = (2 : ℝ) ^ j := by simp [s]
      rw [← hcoe]
      refine ⟨mul_le_mul_of_nonneg_right ?_ hL.le, mul_le_mul_of_nonneg_right ?_ hL.le⟩
      · apply abs_le.mpr
        exact ⟨by exact_mod_cast hlo', by exact_mod_cast hI₀.trans hhi'⟩
      · apply abs_le.mpr
        exact ⟨by exact_mod_cast hlo'.trans hI₀, by exact_mod_cast hhi'⟩
    refine le_of_eq_of_le (upper_intervalZ_congr _ _ _ _ _ _ _ _ _ _ ?_) (hnew.1 I hI hhole)
    rintro e ⟨i, hi, hi', _, hd⟩
    rw [hd, ite_eq_left]
    exact ⟨by omega, by omega⟩
  · refine le_of_eq_of_le (upper_intervalZ_congr _ _ _ _ _ _ _ _ _ _ ?_) (hold.1 I hI trivial)
    rintro e ⟨i, hi, hi', _, hd⟩
    rw [hd, ite_eq_right]
    intro hband
    change I.2 ≤ -s at hleft
    omega
  · refine le_of_eq_of_le (upper_intervalZ_congr _ _ _ _ _ _ _ _ _ _ ?_) (hold.1 I hI trivial)
    rintro e ⟨i, hi, hi', _, hd⟩
    rw [hd, ite_eq_right]
    intro hband
    change s ≤ I.1 at hright
    omega

/-- The composite field has the shell bound at radius `r`. -/
theorem upper_shellZ_hole_paste (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (N c₁ uStar ε Cε lam Z r h : ℝ) (o : Site) (j : ℕ) (old completed : RSample)
    (hL : (0 : ℝ) < L) (hr : 0 < r) (hs : h * r = (2 : ℝ) ^ j * L)
    (hold : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (fun _ => True) o old)
    (hnew : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (InHole L h r) o completed) :
    let s : ℤ := 2 ^ j
    let field : Config 1 := fun e => if (o.1 : ℤ) - s ≤ layerOf L e ∧ layerOf L e < o.1 + s
      then primaryField completed e else primaryField old e
    shellZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L))
      L N c₁ uStar ε Cε lam o.1 r field ≤ ENNReal.ofReal Z := by
  dsimp only
  apply Finset.sup_le
  intro I hI
  have hp : I.1 < I.2 := by
    simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range] at hI
    rcases hI with ((rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · decide
    · decide
    · have hp := upper_shell_pow_pos i
      rw [pow_succ]
      omega
    · have hp := upper_shell_pow_pos i
      rw [pow_succ]
      omega
  let χ := chiRatio (((I.2 : ℝ) - I.1) * L) r
  have hχ : 0 < χ := by
    have hh : (0 : ℝ) < (I.2 : ℝ) - I.1 := sub_pos.mpr (by exact_mod_cast hp)
    exact (by positivity : 0 < ((I.2 : ℝ) - I.1) * L / r).trans_le (le_max_left ..)
  have ht := upper_shell_tests_hole_paste μ t L d N c₁ uStar ε Cε lam Z r h o j old completed
    hL hs hold hnew I hI
  change _ * ENNReal.ofReal (χ ^ (-lam)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (Z * χ ^ lam) * ENNReal.ofReal (χ ^ (-lam)) := by
      exact mul_le_mul' (by simpa only [χ, Int.cast_sub] using ht) le_rfl
    _ = ENNReal.ofReal Z := by
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hχ.le _), mul_assoc,
        ← Real.rpow_add hχ, add_neg_cancel, Real.rpow_zero, mul_one]

end FPPCurvature
