/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Crowd.Array
import LeanPool.FPPFluctuations.Curvature.Profile.Crowd.Partitions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Summing the array probabilities using the column partition bound. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private def crowdOrdered {k m : ℕ} (H : Fin k → Fin (m + 1) → ℤ) : Prop :=
  ∀ j, Monotone fun i => H i j

private noncomputable def crowdMass {k m : ℕ} (H : Fin k → Fin (m + 1) → ℤ) : ℝ :=
  ∑ j, ∑ i, |(H i j : ℝ)|

private theorem crowd_row_le {m : ℕ} (f : Fin (m + 1) → ℤ) (j : Fin (m + 1)) :
    |(f j : ℝ)| ≤ |(f 0 : ℝ)| + ∑ v : Fin m, |((f v.succ - f v.castSucc : ℤ) : ℝ)| := by
  let g (i : ℕ) : ℝ := if hi : i ≤ m then (f ⟨i, by omega⟩ : ℝ) else 0
  have hg (i : Fin (m + 1)) : g i = f i := by
    exact dite_eq_left (show (i : ℕ) ≤ m by omega)
  have hg0 : g 0 = f 0 := hg 0
  have h (n : ℕ) : |g n| ≤ |g 0| + ∑ v ∈ Finset.range n, |g (v + 1) - g v| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      calc
        |g (n + 1)| = |g (n + 1) - g n + g n| := by rw [sub_add_cancel]
        _ ≤ |g (n + 1) - g n| + |g n| := abs_add_le _ _
        _ ≤ _ := by linarith only [ih]
  have hs : ∑ v ∈ Finset.range (j : ℕ), |g (v + 1) - g v| ≤
      ∑ v ∈ Finset.range m, |g (v + 1) - g v| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun _ _ _ => abs_nonneg _)
  have hj := (h j).trans (add_le_add_right hs _)
  rw [hg, hg0] at hj
  rw [← Fin.sum_univ_eq_sum_range (fun v => |g (v + 1) - g v|)] at hj
  have he (v : Fin m) : |g (v + 1) - g v| = |((f v.succ - f v.castSucc : ℤ) : ℝ)| := by
    change |g v.succ - g v.castSucc| = _
    rw [hg, hg, Int.cast_sub]
  simpa only [he] using hj

private theorem crowd_mass_le {k m : ℕ} (H : Fin k → Fin (m + 1) → ℤ) (D : ℝ)
    (hH : ∀ i, |(H i 0 : ℝ)| ≤ D * m) :
    crowdMass H ≤ ((m : ℝ) + 1) * (D * (k * m) + crowdVariation H) := by
  unfold crowdMass
  have hv (j : Fin (m + 1)) : ∑ i, |(H i j : ℝ)| ≤ D * (k * m) + crowdVariation H := by
    calc
      _ ≤ ∑ i, (|(H i 0 : ℝ)| + ∑ v : Fin m, |((H i v.succ - H i v.castSucc : ℤ) : ℝ)|) :=
        Finset.sum_le_sum (fun i _ => crowd_row_le (H i) j)
      _ ≤ ∑ i : Fin k, (D * m + ∑ v : Fin m, |((H i v.succ - H i v.castSucc : ℤ) : ℝ)|) :=
        Finset.sum_le_sum (fun i _ => add_le_add_left (hH i) _)
      _ = _ := by
        rw [Finset.sum_add_distrib, crowdVariation, Fintype.sum_prod_type]
        simp [mul_left_comm]
  exact (Finset.sum_le_sum (fun j _ => hv j)).trans_eq (by simp [mul_add])

private theorem crowd_sum_mass {k m : ℕ} {C u : ℝ}
    (hcol : ∀ S : Finset (Fin k → ℤ), (∀ f ∈ S, Monotone f) →
      ∑ f ∈ S, Real.exp (-u * ∑ j, |(f j : ℝ)|) ≤ (k + 1) * Real.exp (C / u))
    (S : Finset (Fin k → Fin (m + 1) → ℤ)) (hS : ∀ H ∈ S, crowdOrdered H) :
    ∑ H ∈ S, Real.exp (-u * crowdMass H) ≤ ((k + 1) * Real.exp (C / u)) ^ (m + 1) := by
  classical
  let E (H : Fin k → Fin (m + 1) → ℤ) (j : Fin (m + 1)) (i : Fin k) := H i j
  let T := S.biUnion fun H => Finset.univ.image (E H)
  let f (j : Fin k → ℤ) := Real.exp (-u * ∑ i, |(j i : ℝ)|)
  have hT : ∀ g ∈ T, Monotone g := by
    intro g hg
    obtain ⟨H, hH, hmem⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hS H hH j
  have hsub : S.image E ⊆ Fintype.piFinset (fun _ : Fin (m + 1) => T) := by
    intro g hg
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hg
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_biUnion.mpr
      ⟨H, hH, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hE : Function.Injective E :=
    fun H H' h => funext fun i => funext fun j => congrFun (congrFun h j) i
  calc
    _ = ∑ g ∈ S.image E, ∏ j, f (g j) := by
      rw [Finset.sum_image hE.injOn]
      apply Finset.sum_congr rfl
      intro H _
      simp only [crowdMass, Finset.mul_sum, Real.exp_sum, E, f]
    _ ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin (m + 1) => T), ∏ j, f (g j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = ∏ _j : Fin (m + 1), ∑ g ∈ T, f g :=
      (Finset.prod_univ_sum _ (fun (_ : Fin (m + 1)) => f)).symm
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (hcol T hT) _

/-- Summation over the height arrays. The penalty for variation pays for a small
exponential weight on the total absolute mass of the columns. -/
theorem crowd_sum_arrays {k m : ℕ} (P : Measure (Config 1))
    (event : Set (Config 1)) (E : (Fin k → Fin (m + 1) → ℤ) → Set (Config 1))
    {C u A D L : ℝ} (hu : 0 < u) (hA : u * ((m : ℝ) + 1) ≤ A)
    (hcol : ∀ S : Finset (Fin k → ℤ), (∀ f ∈ S, Monotone f) →
      ∑ f ∈ S, Real.exp (-u * ∑ j, |(f j : ℝ)|) ≤ (k + 1) * Real.exp (C / u))
    (hcover : ∀ ω ∈ event, ∃ H, (∀ j, Monotone fun i => H i j) ∧
      (∀ i, |(H i 0 : ℝ)| ≤ D * m) ∧ ω ∈ E H)
    (hE : ∀ H, P (E H) ≤ ENNReal.ofReal (Real.exp (L - A * crowdVariation H))) :
    P event ≤ ENNReal.ofReal
      (Real.exp (L + u * ((m : ℝ) + 1) * (D * (k * m))) *
        ((k + 1) * Real.exp (C / u)) ^ (m + 1)) := by
  classical
  let T := {H : Fin k → Fin (m + 1) → ℤ // crowdOrdered H ∧ ∀ i, |(H i 0 : ℝ)| ≤ D * m}
  have hsub : event ⊆ ⋃ H : T, E H := by
    intro ω hω
    obtain ⟨H, hm, hi, hω⟩ := hcover ω hω
    exact Set.mem_iUnion.mpr ⟨⟨H, hm, hi⟩, hω⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  refine (Finset.sum_le_sum (fun (H : T) _ => hE H.val)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  let B := L + u * ((m : ℝ) + 1) * (D * (k * m))
  change ∑ H ∈ S, Real.exp (L - A * crowdVariation H.val) ≤
    Real.exp B * ((k + 1) * Real.exp (C / u)) ^ (m + 1)
  have hv (H : T) : 0 ≤ crowdVariation H.val := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ ∑ H ∈ S, Real.exp (B - u * crowdMass H.val) := by
      apply Finset.sum_le_sum
      intro H _
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left (crowd_mass_le H.val D H.property.2) hu.le
      have hm := mul_le_mul_of_nonneg_right hA (hv H)
      dsimp only [B]
      nlinarith only [hh, hm]
    _ = Real.exp B * ∑ H ∈ S.image Subtype.val, Real.exp (-u * crowdMass H) := by
      rw [Finset.mul_sum, Finset.sum_image Subtype.val_injective.injOn]
      apply Finset.sum_congr rfl
      intro H _
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (crowd_sum_mass hcol _ (by
      intro H hH
      obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp hH
      exact H'.property.1)) (Real.exp_pos _).le

end FPPCurvature
