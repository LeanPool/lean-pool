/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.FiniteIntervalGluing
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! # First-hit trajectories from finitely many matching closed flights
Source: manuscript §2.4, lines 269–280. This lemma performs the pointwise gluing.
-/

@[expose] public section

open Set
namespace Hilbert16

/-- Glue a positive finite chain, preserving every closed piece and excluding both
interior and seam hits of a supplied set. Source: §2.4, lines 269–280.
Proof: induct on the positive number of pieces. A single piece needs no gluing.
For the successor, translate the last curve by the previous cumulative clock and
apply finiteIntervalGluing; its seam derivatives agree because both equal the
same vector field at the common state. Previous pieces remain inside the old
closed interval by monotonicity of the positive partial sums. Split an intermediate
time into before, at, or after the new seam, using respectively the old avoidance,
the seam hypothesis, or the last piece's avoidance. No smoothness of the field
or uniqueness theorem is needed for this closed-interval construction.
-/
theorem finitePassageGluing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (U sectionSet : Set E) (N : ℕ) (hN : 0 < N)
    (d : ℕ → ℝ) (z : ℕ → E) (α : ℕ → ℝ → E)
    (hd : ∀ i < N, 0 < d i)
    (hode : ∀ i < N, IsIntegralCurveOn (α i) (fun _ ↦ X) (Icc 0 (d i)))
    (hU : ∀ i < N, MapsTo (α i) (Icc 0 (d i)) U)
    (hstart : ∀ i < N, α i 0 = z i)
    (hend : ∀ i < N, α i (d i) = z (i + 1))
    (havoid : ∀ i < N, ∀ t ∈ Ioo 0 (d i), α i t ∉ sectionSet)
    (hseam : ∀ i, 0 < i → i < N → z i ∉ sectionSet) :
    let clock : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, d i
    ∃ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ X) (Icc 0 (clock N)) ∧
      MapsTo γ (Icc 0 (clock N)) U ∧ γ 0 = z 0 ∧ γ (clock N) = z N ∧
      (∀ i < N, ∀ t ∈ Icc 0 (d i), γ (clock i + t) = α i t) ∧
      ∀ t ∈ Ioo 0 (clock N), γ t ∉ sectionSet := by
  dsimp only
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨α 0, ?_, ?_, hstart 0 (by omega), ?_, ?_, ?_⟩
      · simpa using hode 0 (by omega)
      · simpa using hU 0 (by omega)
      · simpa using hend 0 (by omega)
      · intro i hi t ht
        have : i = 0 := by omega
        subst i
        simp
      · simpa using havoid 0 (by omega)
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨γ, hγode, hγU, hγstart, hγend, hγpieces, hγavoid⟩ :=
      ih hnpos (fun i hi ↦ hd i (by omega)) (fun i hi ↦ hode i (by omega))
        (fun i hi ↦ hU i (by omega)) (fun i hi ↦ hstart i (by omega))
        (fun i hi ↦ hend i (by omega)) (fun i hi ↦ havoid i (by omega))
        (fun i hi hin ↦ hseam i hi (by omega))
    let c : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range j, d i
    have hc : c (n + 1) = c n + d n := Finset.sum_range_succ _ _
    have hcn : 0 ≤ c n := Finset.sum_nonneg (fun i hi ↦
      (hd i (by have := Finset.mem_range.mp hi; omega)).le)
    have hdn : 0 < d n := hd n (by omega)
    have hshift (t : ℝ) (ht : t ∈ Icc (c n) (c (n + 1))) :
        t - c n ∈ Icc 0 (d n) := by rw [hc] at ht; constructor <;> linarith [ht.1, ht.2]
    have hβ : IsIntegralCurveOn (fun t ↦ α n (t - c n)) (fun _ ↦ X)
        (Icc (c n) (c (n + 1))) := by
      intro t ht
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hode n (by omega) _ (hshift t ht)).scomp t
        ((hasDerivAt_id t).sub_const (c n)).hasDerivWithinAt (fun t ht ↦ hshift t ht)
    obtain ⟨β, hβode, hleft, hright⟩ := finiteIntervalGluing (fun _ ↦ X)
      0 (c n) (c (n + 1)) hcn (by rw [hc]; linarith) γ
      (fun t ↦ α n (t - c n)) hγode hβ (by simpa [hstart n (by omega)] using hγend)
    refine ⟨β, hβode, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      by_cases htn : t ≤ c n
      · rw [hleft ⟨ht.1, htn⟩]
        exact hγU ⟨ht.1, htn⟩
      · have ht' : t ∈ Icc (c n) (c (n + 1)) := ⟨(not_le.mp htn).le, ht.2⟩
        rw [hright ht']
        exact hU n (by omega) (hshift t ht')
    · exact (hleft ⟨le_rfl, hcn⟩).trans hγstart
    · rw [hright ⟨by rw [hc]; linarith, le_rfl⟩]
      change α n (c (n + 1) - c n) = z (n + 1)
      rw [hc, add_sub_cancel_left]
      exact hend n (by omega)
    · intro i hi t ht
      by_cases hin : i < n
      · have hci : 0 ≤ c i := Finset.sum_nonneg (fun j hj ↦
          (hd j (by have := Finset.mem_range.mp hj; omega)).le)
        have hcnext : c (i + 1) ≤ c n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          intro j hj _
          exact (hd j (by have := Finset.mem_range.mp hj; omega)).le
        have hcis : c (i + 1) = c i + d i := Finset.sum_range_succ _ _
        rw [hleft ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        exact hγpieces i hin t ht
      · have : i = n := by omega
        subst i
        rw [hright ⟨by linarith [ht.1], by rw [hc]; linarith [ht.2]⟩]
        change α n (c n + t - c n) = α n t
        rw [add_sub_cancel_left]
    · intro t ht
      rcases lt_trichotomy t (c n) with hlt | heq | hgt
      · rw [hleft ⟨ht.1.le, hlt.le⟩]
        exact hγavoid t ⟨ht.1, hlt⟩
      · subst t
        rw [hleft ⟨hcn, le_rfl⟩, hγend]
        exact hseam n hnpos (by omega)
      · rw [hright ⟨hgt.le, ht.2.le⟩]
        apply havoid n (by omega)
        change t ∈ Ioo 0 (c (n + 1)) at ht
        rw [hc] at ht
        constructor <;> linarith [ht.2]

end Hilbert16
