/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Chord
import LeanPool.FPPFluctuations.Lattice.LocTest.Interior
import LeanPool.FPPFluctuations.Lattice.LocTest.StripCrude
import LeanPool.FPPFluctuations.Lattice.LocTest.Square

/-! A sum of local free comparisons along an equally spaced part of a chord. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

theorem locTest_squareTime_self {Cs R : ℝ} {N : ℤ} {p x : Vertex 1}
    (ω : Config 1) (hx : InTestSquare Cs p R x) : squareTime Cs p R N true ω x x = 0 := by
  refine le_antisymm ?_ bot_le
  exact squareTime_le_walkCost ω .nil (by simpa using hx) (by simp [IsStripWalk])

private theorem locTest_sum_steps {α : Type*} (D : α → α → ℝ)
    (g : ℕ → α) (hdiag : D (g 0) (g 0) = 0) {n : ℕ} (e : ℝ)
    (htri : ∀ i < n, D (g 0) (g (i + 1)) ≤ D (g 0) (g i) + D (g i) (g (i + 1)))
    (hcost : ∀ i < n, D (g i) (g (i + 1)) ≤ e) :
    D (g 0) (g n) ≤ n * e := by
  induction n with
  | zero => simp [hdiag]
  | succ n ih =>
    have h0 := ih (fun i hi => htri i (Nat.lt_succ_of_lt hi))
      (fun i hi => hcost i (Nat.lt_succ_of_lt hi))
    have ht := htri n (Nat.lt_succ_self _)
    have hc := hcost n (Nat.lt_succ_self _)
    push_cast
    linarith only [h0, ht, hc]

theorem locTest_mesh_strip_le {μ : PtNorm 1} {B L s Cs R : ℝ} {N : ℤ}
    {p x y : Vertex 1} {ω : Config 1}
    (hB : 0 ≤ B) (hμ : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖)
    (hL : 0 ≤ L) (hs : 1 ≤ s) (hR : 1 ≤ R) (hCs : 12 ≤ Cs) (hN : 2 ≤ N)
    (hfree : ∀ u v : Vertex 1, ‖point u - point p‖ ≤ 2 * R →
      ‖point v - point p‖ ≤ 2 * R →
      ∃ γ : (latticeGraph 1).Walk u v, (γ.length : ℝ) ≤ L * (‖point v - point u‖ + s) ∧
        walkCost ω γ = passageTime ω u v ∧
        (passageTime ω u v : ℝ) ≤ μ.val (point v - point u) + s)
    {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    (hball : ∀ t ∈ Set.Icc a b, ‖point (floorVertex (locTestChord x y t)) - point p‖ ≤ 2 * R)
    (hmargin : ∀ t ∈ Set.Icc a b, let u := floorVertex (locTestChord x y t)
      L * ((b - a) / n * ‖point y - point x‖ + 4 + s) < (u.1 : ℝ) ∧
      L * ((b - a) / n * ‖point y - point x‖ + 4 + s) < (N : ℝ) - u.1)
    (hss : L * ((b - a) / n * ‖point y - point x‖ + 4 + s) + 2 * R ≤ Cs * R) :
    (squareTime Cs p R N true ω (floorVertex (locTestChord x y a))
      (floorVertex (locTestChord x y b))).toReal ≤
      (b - a) * μ.val (point y - point x) + (4 * B + s) * n := by
  let δ : ℝ := (b - a) / n
  let t (i : ℕ) := a + (i : ℝ) * δ
  let g (i : ℕ) := floorVertex (locTestChord x y (t i))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hnR.le
  have hδn : (n : ℝ) * δ = b - a := by
    dsimp [δ]
    field_simp
  have hmem {i : ℕ} (hi : i ≤ n) : t i ∈ Set.Icc a b := by
    have hiR : (i : ℝ) ≤ n := by exact_mod_cast hi
    have hh := mul_le_mul_of_nonneg_right hiR hδ
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ),
      by dsimp [t]; linarith only [hh, hδn]⟩
  have hball' {i : ℕ} (hi : i ≤ n) : ‖point (g i) - point p‖ ≤ 2 * R := hball _ (hmem hi)
  have hc : 0 ≤ L * (δ * ‖point y - point x‖ + 4 + s) := by
    exact mul_nonneg hL (by linarith only [mul_nonneg hδ (norm_nonneg (point y - point x)), hs])
  have hg {i : ℕ} (hi : i ≤ n) : InStrip 0 N (g i) := by
    obtain ⟨hl, hu⟩ := hmargin _ (hmem hi)
    have hl' : (0 : ℝ) ≤ (g i).1 := hc.trans hl.le
    have hu' : ((g i).1 : ℝ) ≤ N := by linarith only [hc, hu]
    exact ⟨by exact_mod_cast hl', by exact_mod_cast hu'⟩
  let D (u v : Vertex 1) := (squareTime Cs p R N true ω u v).toReal
  have hdiag : D (g 0) (g 0) = 0 := by
    have hsq := locTest_support_in_square (Cs := Cs) (hball' (Nat.zero_le n))
      (.nil : (latticeGraph 1).Walk (g 0) (g 0)) (by simp; linarith only [hc, hss])
    have he := locTest_squareTime_self (N := N) ω (hsq (g 0) (by simp))
    exact congrArg ENNReal.toReal he
  have htri {i : ℕ} (hi : i < n) :
      D (g 0) (g (i + 1)) ≤ D (g 0) (g i) + D (g i) (g (i + 1)) := by
    have h0 := Nat.zero_le n
    exact locTest_squareTime_strip_real_triangle
      (locTest_squareTime_strip_finite hCs hR hN (hball' h0) (hball' hi.le) (hg h0) (hg hi.le))
      (locTest_squareTime_strip_finite hCs hR hN (hball' hi.le) (hball' hi) (hg hi.le) (hg hi))
  have hstep {i : ℕ} (hi : i < n) : D (g i) (g (i + 1)) ≤
      δ * μ.val (point y - point x) + 4 * B + s := by
    have htd : t (i + 1) - t i = δ := by dsimp [t]; push_cast; ring
    have ht : t i ≤ t (i + 1) := by linarith only [htd, hδ]
    have hdist := locTest_chord_rounded_dist_le x y ht
    have hnorm := locTest_chord_rounded_cost_le hB hμ x y ht
    rw [htd] at hdist hnorm
    obtain ⟨γ, hlen, hcost, hfree'⟩ := hfree (g i) (g (i + 1)) (hball' hi.le) (hball' hi)
    have hlen' := hlen.trans (mul_le_mul_of_nonneg_left (add_le_add hdist (le_refl s)) hL)
    obtain ⟨hl, hu⟩ := hmargin _ (hmem hi.le)
    have heq := locTest_squareTime_eq_free_of_interior_geodesic (hball' hi.le) γ hcost
      (hlen'.trans_lt hl) (hlen'.trans_lt hu) ((add_le_add hlen' (le_refl _)).trans hss)
    dsimp [D]
    rw [heq, ENNReal.coe_toReal]
    exact hfree'.trans (add_le_add hnorm (le_refl _))
  have hc' := locTest_sum_steps D g hdiag _ (fun _ => htri) (fun _ => hstep)
  have hta : t 0 = a := by simp [t]
  have htb : t n = b := by dsimp [t]; linarith only [hδn]
  have hcost' : (n : ℝ) * (δ * μ.val (point y - point x) + 4 * B + s) =
      (b - a) * μ.val (point y - point x) + (4 * B + s) * n := by
    rw [← hδn]
    ring
  simpa only [D, g, hta, htb, hcost'] using hc'

end FPPLattice
