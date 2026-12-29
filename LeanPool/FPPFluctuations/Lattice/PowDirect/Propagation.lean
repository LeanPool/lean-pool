/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
import LeanPool.FPPFluctuations.Lattice.PowDirect.Radial
import LeanPool.FPPFluctuations.Lattice.PowDirect.Support
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Propagation on the longer side of a strip walk and comparison across its center. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- The travel-order displacements incident to the center of a walk satisfy one of the
three triangle comparisons, depending on the order of the two indices and the center. -/
theorem pow_direct_compare_at_indices {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (μ : PtNorm 1) (j i k : ℕ) {E : ℝ}
    (htri : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      (a = j ∨ a = i ∨ a = k) → (b = j ∨ b = i ∨ b = k) →
      (c = j ∨ c = i ∨ c = k) →
      μ.val (point (γ.getVert b) - point (γ.getVert a)) +
        μ.val (point (γ.getVert c) - point (γ.getVert b)) -
        μ.val (point (γ.getVert c) - point (γ.getVert a)) ≤ E) :
    let d (l : ℕ) := point (γ.getVert (max l j)) - point (γ.getVert (min l j))
    μ.val (d i) + μ.val (d k - d i) - μ.val (d k) ≤ E ∨
      μ.val (d k) + μ.val (d i - d k) - μ.val (d i) ≤ E ∨
      μ.val (d i) + μ.val (d k) - μ.val (d i + d k) ≤ E := by
  dsimp only
  rcases le_total i j with hij | hji <;> rcases le_total k j with hkj | hjk
  · rw [max_eq_right hij, min_eq_left hij, max_eq_right hkj, min_eq_left hkj]
    rcases le_total i k with hik | hki
    · right; left
      have h := htri i k j hik hkj (by omega) (by omega) (by omega)
      rw [show (point (γ.getVert j) - point (γ.getVert i)) -
          (point (γ.getVert j) - point (γ.getVert k)) =
          point (γ.getVert k) - point (γ.getVert i) by abel, add_comm]
      exact h
    · left
      have h := htri k i j hki hij (by omega) (by omega) (by omega)
      rw [show (point (γ.getVert j) - point (γ.getVert k)) -
          (point (γ.getVert j) - point (γ.getVert i)) =
          point (γ.getVert i) - point (γ.getVert k) by abel, add_comm]
      exact h
  · right; right
    rw [max_eq_right hij, min_eq_left hij, max_eq_left hjk, min_eq_right hjk,
      show (point (γ.getVert j) - point (γ.getVert i)) +
        (point (γ.getVert k) - point (γ.getVert j)) =
        point (γ.getVert k) - point (γ.getVert i) by abel]
    exact htri i j k hij hjk (by omega) (by omega) (by omega)
  · right; right
    rw [max_eq_left hji, min_eq_right hji, max_eq_right hkj, min_eq_left hkj,
      show (point (γ.getVert i) - point (γ.getVert j)) +
        (point (γ.getVert j) - point (γ.getVert k)) =
        point (γ.getVert i) - point (γ.getVert k) by abel]
    simpa only [add_comm] using htri k j i hkj hji (by omega) (by omega) (by omega)
  · rw [max_eq_left hji, min_eq_right hji, max_eq_left hjk, min_eq_right hjk]
    rcases le_total i k with hik | hki
    · left
      rw [show (point (γ.getVert k) - point (γ.getVert j)) -
          (point (γ.getVert i) - point (γ.getVert j)) =
          point (γ.getVert k) - point (γ.getVert i) by abel]
      exact htri j i k hji hik (by omega) (by omega) (by omega)
    · right; left
      rw [show (point (γ.getVert i) - point (γ.getVert j)) -
          (point (γ.getVert k) - point (γ.getVert j)) =
          point (γ.getVert i) - point (γ.getVert k) by abel]
      exact htri j k i hjk hki (by omega) (by omega) (by omega)

/-- A bound at macroscopic distances and a summable bound for comparable distances
control all travel-order displacements from the center. -/
theorem pow_direct_propagate_support {n : ℕ} {a b : ℤ}
    (γ : (latticeGraph 1).Walk (vtx 0 a) (vtx n b))
    (j : ℕ) (hj : j ≤ γ.length) {G : Type*} [SeminormedAddCommGroup G]
    (D : Pt 1 → G) (d : G) {R ε : ℝ} (hR : 1 ≤ R)
    (budget : ℝ → ℝ) (hbudget : Antitone budget) (hbudget₀ : ∀ r, 0 ≤ budget r)
    (hcompare : ∀ r : ℝ, R ≤ r → ∀ i k, i ≤ γ.length → k ≤ γ.length →
      let v (l : ℕ) := point (γ.getVert (max l j)) - point (γ.getVert (min l j))
      r ≤ ‖v i‖ → ‖v i‖ ≤ 3 * r → r ≤ ‖v k‖ → ‖v k‖ ≤ 3 * r →
      ‖D (v i) - D (v k)‖ ≤ budget r - budget (2 * r))
    (hlarge : ∀ i ≤ γ.length,
      let v := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
      (n : ℝ) / 4 ≤ ‖v‖ → ‖D v - d‖ ≤ ε) :
    ∀ i ≤ γ.length,
      let v := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
      R ≤ ‖v‖ → ‖D v - d‖ ≤ 2 * budget ‖v‖ + ε := by
  let v (l : ℕ) := point (γ.getVert (max l j)) - point (γ.getVert (min l j))
  have hleft (l : ℕ) (hl : l ≤ j) :
      v l = point (γ.getVert j) - point (γ.getVert l) := by
    simp only [v, max_eq_right hl, min_eq_left hl]
  have hright (l : ℕ) (hl : j ≤ l) :
      v l = point (γ.getVert l) - point (γ.getVert j) := by
    simp only [v, max_eq_left hl, min_eq_right hl]
  have hsum : (n : ℝ) ≤ ‖v 0‖ + ‖v γ.length‖ := by
    have hc := stripCompare_abs_fst_le_norm (point (vtx n b) - point (vtx 0 a))
    change |((n : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| ≤ _ at hc
    rw [Int.cast_natCast, Int.cast_zero] at hc
    rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hc
    rw [hleft 0 (Nat.zero_le _), hright _ hj, Walk.getVert_zero, Walk.getVert_length]
    exact hc.trans ((norm_sub_le_norm_sub_add_norm_sub
      (point (vtx n b)) (point (γ.getVert j)) (point (vtx 0 a))).trans_eq (add_comm _ _))
  have hstep (l : ℕ) (hl : l < γ.length) :
      ‖point (γ.getVert (l + 1)) - point (γ.getVert l)‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact (norm_point_sub_point_of_adj (γ.adj_getVert_succ hl)).le
  change (∀ r : ℝ, R ≤ r → ∀ i k, i ≤ γ.length → k ≤ γ.length →
    r ≤ ‖v i‖ → ‖v i‖ ≤ 3 * r → r ≤ ‖v k‖ → ‖v k‖ ≤ 3 * r →
    ‖D (v i) - D (v k)‖ ≤ budget r - budget (2 * r)) at hcompare
  change (∀ i ≤ γ.length, (n : ℝ) / 4 ≤ ‖v i‖ → ‖D (v i) - d‖ ≤ ε) at hlarge
  change ∀ i ≤ γ.length, R ≤ ‖v i‖ → ‖D (v i) - d‖ ≤ 2 * budget ‖v i‖ + ε
  have htrack (f : ℕ → ℕ) (N : ℕ) (hf : ∀ i ≤ N, f i ≤ γ.length)
      (hz : f 0 = j) (hN : (n : ℝ) / 2 ≤ ‖v (f N)‖)
      (hfstep : ∀ i < N, ‖v (f (i + 1)) - v (f i)‖ ≤ 1) :
      ∀ i ≤ γ.length, R ≤ ‖v i‖ → ‖D (v i) - d‖ ≤ 2 * budget ‖v i‖ + ε := by
    have hv₀ : v (f 0) = 0 := by rw [hz, hleft _ le_rfl, sub_self]
    have hside := pow_direct_norm_sub_le_of_radial_budget
      (v ∘ f) D d hR hv₀ hN hfstep budget hbudget hbudget₀
      (fun i k hi hk hRi h₂ h₃ => by
        change 2 * ‖v (f i)‖ ≤ ‖v (f k)‖ at h₂
        exact hcompare ‖v (f i)‖ hRi (f i) (f k) (hf i hi) (hf k hk) le_rfl
          (by linarith only [norm_nonneg (v (f i))])
          (by linarith only [h₂, norm_nonneg (v (f i))]) h₃)
      (fun i hi h => hlarge (f i) (hf i hi) (by
        change (n : ℝ) / 2 / 2 ≤ ‖v (f i)‖ at h
        linarith only [h]))
    intro i hi hir
    by_cases h : (n : ℝ) / 4 ≤ ‖v i‖
    · exact (hlarge i hi h).trans (by linarith only [hbudget₀ ‖v i‖])
    have hn : ‖v i‖ ≤ ‖v (f N)‖ := by linarith only [hN, lt_of_not_ge h, (Nat.cast_nonneg n : (0 :
    ℝ) ≤ n)]
    have hri : 0 < ‖v i‖ := (by norm_num : (0 : ℝ) < 1).trans_le (hR.trans hir)
    obtain ⟨k, hk, hkr, hkr'⟩ :=
      pow_direct_exists_first_exit (v ∘ f) hri
        hv₀ hfstep hn
    change ‖v i‖ ≤ ‖v (f k)‖ at hkr
    change ‖v (f k)‖ ≤ ‖v i‖ + 1 at hkr'
    have hcost := hcompare ‖v i‖ hir i (f k) hi (hf k hk) le_rfl
      (by linarith only [norm_nonneg (v i)]) hkr (by linarith only [hR, hir, hkr'])
    have hbound := hside k hk (hir.trans hkr)
    change ‖D (v (f k)) - d‖ ≤ budget ‖v (f k)‖ + ε at hbound
    have hmon := hbudget hkr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (D (v (f k))) _).trans ?_
    linarith only [hcost, hbound, hmon, hbudget₀ (2 * ‖v i‖)]
  rcases le_total ((n : ℝ) / 2) ‖v 0‖ with hl | hl
  · apply htrack (fun l => j - l) j (fun l _ => (Nat.sub_le j l).trans hj)
      (Nat.sub_zero _) (by rwa [Nat.sub_self])
    intro l hl'
    rw [hleft _ (Nat.sub_le _ _), hleft _ (Nat.sub_le _ _),
      show (point (γ.getVert j) - point (γ.getVert (j - (l + 1)))) -
        (point (γ.getVert j) - point (γ.getVert (j - l))) =
        point (γ.getVert (j - l)) - point (γ.getVert (j - (l + 1))) by abel,
      ← show j - (l + 1) + 1 = j - l by omega]
    exact hstep _ (by omega)
  · apply htrack (fun l => j + l) (γ.length - j) (fun l hl => by omega)
      (Nat.add_zero _) (by rw [Nat.add_sub_of_le hj]; linarith only [hl, hsum])
    intro l hl'
    rw [hright _ (Nat.le_add_right _ _), hright _ (Nat.le_add_right _ _),
      show (point (γ.getVert (j + (l + 1))) - point (γ.getVert j)) -
        (point (γ.getVert (j + l)) - point (γ.getVert j)) =
        point (γ.getVert (j + (l + 1))) - point (γ.getVert (j + l)) by abel,
      ← Nat.add_assoc]
    exact hstep _ (by omega)

end FPPLattice
