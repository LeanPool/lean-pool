/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FineIncrementsAux

/-!
# The fine increments of the comparison path: the assembly

* `marked_marks_card_le`: the number of marks lying in marked cells is at most `C₂ n²` times the
number of marked cells visited
  by the cell walk.
* `sum_incr_bound`: the sum of the increments and the upper bound for `n ∑ μ(z_i)`.
* `incr_lower`: a full increment has `μ`-length at least `ϱ / L`.
* `upper_arith`: the arithmetic of the upper bound.
-/

@[expose] public section

open AhlbergHoffman SimpleGraph
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.FineIncrementsAux

variable {μ : PlaneNorm} {f : FlatFace μ}

open Classical in
/-- The marks lying in marked cells: at most `C₂ n²` per marked cell of the cell walk. -/
theorem marked_marks_card_le (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (ω : Config) {y : ℤ × ℤ} (γ :
  grid.Walk 0 y)
    (r : ℕ) (m : ℕ → ℕ) {C₂ : ℝ}
    (hper : ∀ z₀ : ℤ × ℤ, (((Finset.range (r + 1)).filter
      fun i => cellOf g n (γ.support.getD (m i) 0) = z₀).card : ℝ) ≤ C₂ * (n : ℝ) ^ 2)
    {y' : ℤ × ℤ} (β : grid.Walk 0 y') (hβ : ∀ i, i ≤ r → cellOf g n (γ.support.getD (m i) 0) ∈
      β.support)
    (L : ℕ) (hβL : β.length ≤ L) {T : ℝ} (hT : 0 ≤ T) (hmax : maxMarkedCells g n CK ω L ≤
      ENNReal.ofReal T) :
    (((Finset.range (r + 1)).filter
      fun i => IsMarkedCell g n CK (cellOf g n (γ.support.getD (m i) 0)) ω).card : ℝ) ≤
        T * (C₂ * (n : ℝ) ^ 2) := by
  have hSmcard : (((β.support.toFinset.filter fun z₀ => IsMarkedCell g n CK z₀ ω).card : ℕ) : ℝ≥0∞)
    ≤
      maxMarkedCells g n CK ω L := by
    unfold maxMarkedCells
    refine le_trans ?_ (le_iSup_of_le y' (le_iSup_of_le β (le_iSup_of_le hβL le_rfl)))
    rw [Finset.sum_boole]
  have hSmT : (((β.support.toFinset.filter fun z₀ => IsMarkedCell g n CK z₀ ω).card : ℕ) : ℝ) ≤
    T := by
    have h1 := hSmcard.trans hmax
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hT] at h1
    exact h1
  have hC2 : 0 ≤ C₂ * (n : ℝ) ^ 2 := (Nat.cast_nonneg _).trans (hper 0)
  have hsub : ((Finset.range (r + 1)).filter
      fun i => IsMarkedCell g n CK (cellOf g n (γ.support.getD (m i) 0)) ω) ⊆
      (β.support.toFinset.filter fun z₀ => IsMarkedCell g n CK z₀ ω).biUnion
        fun z₀ => (Finset.range (r + 1)).filter fun i => cellOf g n (γ.support.getD (m i) 0) =
          z₀ := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_biUnion]
    refine ⟨cellOf g n (γ.support.getD (m i) 0), ?_, ?_⟩
    · rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨hβ i (by omega), hi.2⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi.1, rfl⟩
  have hcard : (((Finset.range (r + 1)).filter
      fun i => IsMarkedCell g n CK (cellOf g n (γ.support.getD (m i) 0)) ω).card : ℝ) ≤
      ((β.support.toFinset.filter fun z₀ => IsMarkedCell g n CK z₀ ω).card : ℝ) * (C₂ * (n : ℝ) ^
        2) := by
    calc _ ≤ (((β.support.toFinset.filter fun z₀ => IsMarkedCell g n CK z₀ ω).biUnion
          fun z₀ => (Finset.range (r + 1)).filter fun i => cellOf g n (γ.support.getD (m i) 0) =
            z₀).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ z₀ ∈ (β.support.toFinset.filter fun z₀ => IsMarkedCell g n CK z₀ ω),
          (((Finset.range (r + 1)).filter fun i => cellOf g n (γ.support.getD (m i) 0) =
            z₀).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ z₀ ∈ (β.support.toFinset.filter fun z₀ => IsMarkedCell g n CK z₀ ω), C₂ * (n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun z₀ _ => hper z₀
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact hcard.trans (mul_le_mul_of_nonneg_right hSmT hC2)

open Classical in
/-- The sum of the increments is the scaled endpoint, and `n ∑ μ(z_i)` is at most the cost of the
path, plus the errors of
the pieces, plus the cost of the pieces starting in marked cells. -/
theorem sum_incr_bound (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (ω :
Config)
    {Cμ : ℝ} (hCμ0 : 0 ≤ Cμ) (hCμ : ∀ x : Plane, μ.val x ≤ Cμ * ‖abCoord g x‖) (ϱ : ℝ) (hϱ : 0 < ϱ)
    (hCK : ϱ + 1 ≤ (CK : ℝ)) (hstep1 : MarksOnPathAux.stepConst g / (n : ℝ) ≤ 1) {z : ℤ × ℤ} (γ :
    grid.Walk 0 z)
    (r : ℕ) (m : ℕ → ℕ) (hm : ∀ i, i ≤ r → exitMark g n ϱ γ i = some (m i))
    (hnone : exitMark g n ϱ γ (r + 1) = none) (incr : ℕ → Plane)
    (hincr : ∀ i, incr i = (1 / (n : ℝ)) •
      (toPlane (if i < r then γ.support.getD (m (i + 1)) 0 else z) - toPlane (γ.support.getD (m i)
      0))) :
    ∑ i ∈ Finset.range (r + 1), incr i = (1 / (n : ℝ)) • toPlane z ∧
    (n : ℝ) * ∑ i ∈ Finset.range (r + 1), μ.val (incr i) ≤ (walkCost ω γ : ℝ) +
      ((r : ℝ) + 1) * (n : ℝ) ^ (9 / 10 : ℝ) + (n : ℝ) * (Cμ * (CK : ℝ)) *
        (((Finset.range (r + 1)).filter
          fun i => IsMarkedCell g n CK (cellOf g n (γ.support.getD (m i) 0)) ω).card : ℝ) := by
  obtain ⟨hm0, hmlt, hmmono, hmfar, hmnear, hmlast⟩ := mark_facts g n ϱ γ hm hnone
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun i => if i ≤ r then m i else γ.length := ⟨_, rfl⟩
  have hp_m : ∀ i, i ≤ r → p i = m i := fun i hi => by simp [hp, hi]
  have hp_last : p (r + 1) = γ.length := by simp [hp]
  have hp_lt : ∀ i, i < r → p (i + 1) = m (i + 1) := fun i hi => hp_m (i + 1) hi
  have hlen_lt : γ.length < γ.support.length := by simp
  have hm_le_len : ∀ i, i ≤ r → m i ≤ γ.length := fun i hi => by
    have := hmlt i hi
    rw [γ.length_support] at this
    omega
  have hp_mono : ∀ i, i ≤ r → p i ≤ p (i + 1) := by
    intro i hi
    by_cases h : i < r
    · rw [hp_m i hi, hp_lt i h]
      exact (hmmono i h).le
    · have hir : i = r := by omega
      rw [hir, hp_m r le_rfl, hp_last]
      exact hm_le_len r le_rfl
  have hp_succ_lt : ∀ i, i ≤ r → p (i + 1) < γ.support.length := by
    intro i hi
    by_cases h : i < r
    · rw [hp_lt i h]
      exact hmlt _ h
    · have hir : i = r := by omega
      rw [hir, hp_last]
      exact hlen_lt
  have hincr' : ∀ i, i ≤ r → incr i = (1 / (n : ℝ)) •
      (toPlane (γ.support.getD (p (i + 1)) 0) - toPlane (γ.support.getD (p i) 0)) := by
    intro i hi
    rw [hincr i]
    by_cases h : i < r
    · simp only [h, ↓reduceIte]
      rw [hp_lt i h, hp_m i hi]
    · have hir : i = r := by omega
      simp only [h, ↓reduceIte]
      rw [hir, hp_last, hp_m r le_rfl, getD_length]
  have hsum_incr : ∑ i ∈ Finset.range (r + 1), incr i = (1 / (n : ℝ)) • toPlane z := by
    rw [Finset.sum_congr rfl fun i hi => hincr' i (by have := Finset.mem_range.1 hi; omega),
      ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_range_sub (fun i => toPlane (γ.support.getD (p i) 0)), hp_last, getD_length,
      hp_m 0 (Nat.zero_le _), hm0, getD_zero, MarksOnPathAux.toPlane_zero, sub_zero]
  refine ⟨hsum_incr, ?_⟩
  have hcost : ∑ i ∈ Finset.range (r + 1), segmentCost ω γ (p i) (p (i + 1)) = (walkCost ω γ : ℝ) :=
  by
    rw [sum_segmentCost_range ω γ p (r + 1) (fun i hi => hp_mono i (by omega)), hp_last,
      hp_m 0 (Nat.zero_le _), hm0, segmentCost_full]
  -- every piece lies in the enlargement of its starting cell
  have hdiam : ∀ i, i ≤ r → ∀ k, p i ≤ k → k ≤ p (i + 1) →
      abDist g n (γ.support.getD (p i) 0) (γ.support.getD k 0) ≤ (CK : ℝ) := by
    intro i hi
    have hbase : ∀ k, p i ≤ k → k ≤ p (i + 1) →
        abDist g n (γ.support.getD (p i) 0) (γ.support.getD k 0) ≤
          ϱ + MarksOnPathAux.stepConst g / (n : ℝ) := by
      apply abDist_le_of_forall_le g n γ hϱ.le (hp_mono i hi) (hp_succ_lt i hi)
      intro k hk1 hk2
      by_cases hk : k = p i
      · rw [hk, abDist_self]
        exact hϱ.le
      · have hk3 : p i < k := lt_of_le_of_ne hk1 (Ne.symm hk)
        by_cases h : i < r
        · rw [hp_m i hi]
          rw [hp_m i hi] at hk3
          rw [hp_lt i h] at hk2
          exact (hmnear i h k hk3 hk2).le
        · have hir : i = r := by omega
          have e1 : p i = m r := by rw [hir]; exact hp_m r le_rfl
          have e2 : p (i + 1) = γ.length := by rw [hir]; exact hp_last
          rw [e1]
          rw [e1] at hk3
          rw [e2] at hk2
          exact (hmlast k hk3 (by omega)).le
    intro k h1 h2
    linarith [hbase k h1 h2]
  have hpiece : ∀ i, i ≤ r → (n : ℝ) * μ.val (incr i) ≤ segmentCost ω γ (p i) (p (i + 1)) +
      (n : ℝ) ^ (9 / 10 : ℝ) +
        (if IsMarkedCell g n CK (cellOf g n (γ.support.getD (m i) 0)) ω then
          (n : ℝ) * (Cμ * (CK : ℝ)) else 0) := by
    intro i hi
    rw [hincr' i hi, mu_smul_inv, ← hp_m i hi]
    exact piece_bound μ f g n CK ω hCμ0 hCμ γ (hp_mono i hi) (hp_succ_lt i hi) (hdiam i hi)
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.range (r + 1), (n : ℝ) * μ.val (incr i)
      ≤ ∑ i ∈ Finset.range (r + 1), (segmentCost ω γ (p i) (p (i + 1)) + (n : ℝ) ^ (9 / 10 : ℝ) +
        (if IsMarkedCell g n CK (cellOf g n (γ.support.getD (m i) 0)) ω then
          (n : ℝ) * (Cμ * (CK : ℝ)) else 0)) :=
        Finset.sum_le_sum fun i hi => hpiece i (by have := Finset.mem_range.1 hi; omega)
    _ = (walkCost ω γ : ℝ) + ((r : ℝ) + 1) * (n : ℝ) ^ (9 / 10 : ℝ) + (n : ℝ) * (Cμ * (CK : ℝ)) *
        (((Finset.range (r + 1)).filter
          fun i => IsMarkedCell g n CK (cellOf g n (γ.support.getD (m i) 0)) ω).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcost, Finset.sum_const,
        Finset.card_range,
          nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring

/-- A full increment has `μ`-length at least `ϱ / L`. -/
theorem incr_lower (μ : PlaneNorm) (g : RoadGeometry f) (n : ℕ+) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ x : Plane, ‖abCoord g x‖ ≤ L * μ.val x) (ϱ : ℝ) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    (r : ℕ) (m : ℕ → ℕ) (hm : ∀ i, i ≤ r → exitMark g n ϱ γ i = some (m i))
    (hnone : exitMark g n ϱ γ (r + 1) = none) (incr : ℕ → Plane)
    (hincr : ∀ i, incr i = (1 / (n : ℝ)) •
      (toPlane (if i < r then γ.support.getD (m (i + 1)) 0 else z) - toPlane (γ.support.getD (m i)
      0))) :
    ∀ i, i < r → 1 / L * ϱ ≤ μ.val (incr i) := by
  intro i hi
  obtain ⟨-, -, -, hmfar, -, -⟩ := mark_facts g n ϱ γ hm hnone
  have h1 := hmfar i hi
  have h2 : ‖abCoord g (incr i)‖ = abDist g n (γ.support.getD (m i) 0) (γ.support.getD (m (i + 1))
  0) := by
    rw [hincr i, abCoord_displacement]
    simp only [hi, ↓reduceIte]
    rfl
  have h3 := hL (incr i)
  rw [h2] at h3
  rw [one_div, inv_mul_le_iff₀ hL0]
  linarith

/-- The arithmetic of the upper bound for `∑ μ(z_i)`. -/
theorem upper_arith {n N r τ Cr Bm C₂ x3 S nh walk M : ℝ} (hn : 0 < n) (hN : 0 < N) (hx3 : 0 ≤ x3)
    (hBm : 0 ≤ Bm) (hr : r + 1 ≤ (Cr + 1) * N) (hwalk : walk ≤ N / n + (n * N + nh))
    (hS : n * S ≤ walk + (r + 1) * (n * x3) + n * Bm * M)
    (hM : M ≤ τ * N / n ^ 3 * (C₂ * n ^ 2)) :
    S ≤ N + (N * (1 / n ^ 2) + nh * (N * (1 / (n * N))) + (Cr + 1) * (N * x3) +
      Bm * C₂ * (N * (τ / n))) := by
  have h1 : n * S ≤ N / n + (n * N + nh) + (r + 1) * (n * x3) + n * Bm * (τ * N / n ^ 3 * (C₂ * n ^
  2)) := by
    have := mul_le_mul_of_nonneg_left hM (mul_nonneg hn.le hBm)
    linarith
  have e : N / n + (n * N + nh) + (r + 1) * (n * x3) + n * Bm * (τ * N / n ^ 3 * (C₂ * n ^ 2)) =
      n * (N + (N * (1 / n ^ 2) + nh * (N * (1 / (n * N))) + (r + 1) * x3 + Bm * C₂ * (N * (τ /
      n)))) := by
    field_simp
    ring
  rw [e] at h1
  have h5 := le_of_mul_le_mul_left h1 hn
  have h6 : (r + 1) * x3 ≤ (Cr + 1) * (N * x3) := by
    calc (r + 1) * x3 ≤ (Cr + 1) * N * x3 := by gcongr
      _ = (Cr + 1) * (N * x3) := by ring
  linarith

end AhlbergHoffman.Strict.Improvement.FineIncrementsAux
