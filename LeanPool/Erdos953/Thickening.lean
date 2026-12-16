/-
Copyright (c) 2026 ProofMesh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ProofMesh contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Thickening separated configurations in the plane

Lean Pool extracted the measurable thickening argument from the upstream monolithic proof and
replaced its blanket Mathlib import with the dependencies needed by this module.
-/

@[expose] public noncomputable section

namespace Erdos953

/-- Thicken a finite set with separated distances into a measurable set of controlled area. -/
theorem thicken_separated_points : (
  let D (a b : ℝ × ℝ) := Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)
  ∀ (r δ : ℝ) (P : Finset (ℝ × ℝ)), 0 < δ → δ ≤ 1 / 4 → (∀ p ∈ P, D p (0, 0) < r - δ) → (∀ p ∈ P,
    ∀ q ∈ P, p ≠ q → ∀ m : ℤ, δ ≤ |D p q - (m : ℝ)|) →
    ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧ (∀ x ∈ A, D x (0, 0) < r) ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ¬ ∃ m : ℤ, (m : ℝ) = D a b) ∧ (P.card : ℝ) *
      δ ^ 2 / 16 ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).real A
) :=
  by
    classical
    intro D r δ P hδ hsmall hball hgap
    let u (x : ℝ × ℝ) : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 x
    have hD (x y : ℝ × ℝ) : D x y = dist (u x) (u y) := by
      rw [WithLp.prod_dist_eq_of_L2]
      change D x y = Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2)
      simp [D, Real.dist_eq, sq_abs]
    let B (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
      Set.Ioo (p.1 - δ / 8) (p.1 + δ / 8) ×ˢ Set.Ioo (p.2 - δ / 8) (p.2 + δ / 8)
    have hB (p : ℝ × ℝ) : MeasurableSet (B p) := measurableSet_Ioo.prod measurableSet_Ioo
    have hclose {x p : ℝ × ℝ} (hx : x ∈ B p) : dist (u x) (u p) < δ / 4 := by
      rcases hx with ⟨⟨hx₁, hx₂⟩, ⟨hx₃, hx₄⟩⟩
      have h1 : |x.1 - p.1| < δ / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : |x.2 - p.2| < δ / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hs : Real.sqrt ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) ≤
          |x.1 - p.1| + |x.2 - p.2| := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [sq_abs (x.1 - p.1), sq_abs (x.2 - p.2),
          mul_nonneg (abs_nonneg (x.1 - p.1)) (abs_nonneg (x.2 - p.2))]
      rw [← hD]
      change Real.sqrt ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) < δ / 4
      linarith
    have hpert {x y p q : ℝ × ℝ} (hx : x ∈ B p) (hy : y ∈ B q) :
        |D x y - D p q| < δ / 2 := by
      rw [hD, hD]
      have h1 := dist_triangle4 (u x) (u p) (u q) (u y)
      have h2 := dist_triangle4 (u p) (u x) (u y) (u q)
      rw [dist_comm (u q) (u y)] at h1
      rw [dist_comm (u p) (u x)] at h2
      exact abs_lt.mpr ⟨by linarith [hclose hx, hclose hy], by linarith [hclose hx, hclose hy]⟩
    have hdis : (P : Set (ℝ × ℝ)).PairwiseDisjoint B := by
      intro p hp q hq hpq
      refine Set.disjoint_left.mpr (fun x hx hy ↦ ?_)
      have hg := hgap p hp q hq hpq 0
      have hl := hpert hx hy
      rw [hD x x, dist_self, zero_sub, abs_neg] at hl
      norm_num at hg
      linarith
    let μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume
    have hvol (p : ℝ × ℝ) : μ (B p) = ENNReal.ofReal (δ / 4) ^ 2 := by
      change MeasureTheory.volume (B p) = _
      rw [MeasureTheory.Measure.volume_eq_prod]
      unfold B
      rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      rw [show p.1 + δ / 8 - (p.1 - δ / 8) = δ / 4 by ring,
        show p.2 + δ / 8 - (p.2 - δ / 8) = δ / 4 by ring, pow_two]
    have hfin (p : ℝ × ℝ) : μ (B p) ≠ ⊤ := by
      rw [hvol]
      finiteness
    refine ⟨⋃ p ∈ P, B p, P.measurableSet_biUnion (fun p _ ↦ hB p), ?_, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨p, hp, hx⟩ := hx
      have ht := dist_triangle (u x) (u p) (u (0, 0))
      rw [← hD p (0, 0), ← hD x (0, 0)] at ht
      linarith [hball p hp, hclose hx]
    · intro x hx y hy hxy hm
      simp only [Set.mem_iUnion] at hx hy
      obtain ⟨p, hp, hx⟩ := hx
      obtain ⟨q, hq, hy⟩ := hy
      obtain ⟨m, hm⟩ := hm
      by_cases hpq : p = q
      · subst q
        have hpos : 0 < D x y := by
          rw [hD]
          exact dist_pos.mpr (fun h ↦ hxy ((WithLp.toLp_injective 2) h))
        have hlt : D x y < 1 := by
          rw [hD]
          have ht := dist_triangle (u x) (u p) (u y)
          rw [dist_comm (u p) (u y)] at ht
          linarith [hclose hx, hclose hy]
        have hmpos : 0 < m := by exact_mod_cast (hm.symm ▸ hpos)
        have hmlt : m < 1 := by exact_mod_cast (hm.symm ▸ hlt)
        omega
      · have hh := hpert hx hy
        rw [← hm, abs_sub_comm] at hh
        linarith [hgap p hp q hq hpq m]
    · change _ ≤ μ.real _
      rw [MeasureTheory.measureReal_biUnion_finset hdis (fun p _ ↦ hB p) (fun p _ ↦ hfin p)]
      have hv (p : ℝ × ℝ) : μ.real (B p) = (δ / 4) ^ 2 := by
        rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity)]
      simp_rw [hv, Finset.sum_const, nsmul_eq_mul]
      nlinarith

end Erdos953
