/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Convex.Segment
public import LeanPool.FPPFluctuations.Lattice.CorCover.Tube
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! First-exit cuts of minimizing walks and edge covers of their chords. -/

public section

open Set
open scoped NNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- A coordinate-square cover of a chord in the original lattice. -/
@[expose] noncomputable def powRateChordEdges (u v : Vertex 1) (d r : ℝ) : Finset (Edge 1) :=
  corCoverTube 0 u.1 (u.2 0) v.1 (v.2 0) d r

private theorem powRate_walkIn_chord {u v a b : Vertex 1} {d r : ℝ}
    (γ : (latticeGraph 1).Walk a b) (hd : 0 < d) (hr : 0 < r)
    (hlen : ‖point v - point u‖ ≤ d)
    (hnear : ∀ x ∈ γ.support, ∃ z ∈ segment ℝ (point u) (point v), ‖point x - z‖ ≤ r) :
    corWalkIn (↑(powRateChordEdges u v d r)) γ := by
  intro e he
  obtain ⟨z, hz, hx⟩ := hnear e.fst (γ.dart_fst_mem_support_of_mem_darts he)
  rw [segment_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hx₁ := (stripCompare_abs_fst_le_norm _).trans hx
  have hx₂ := (stripCompare_abs_snd_le_norm _).trans hx
  have h₁ := (stripCompare_abs_fst_le_norm (point v - point u)).trans hlen
  change |(v.1 : ℝ) - (u.1 : ℝ)| ≤ d at h₁
  have h₂ := (stripCompare_abs_snd_le_norm (point v - point u)).trans hlen
  change |(e.fst.1 : ℝ) - ((1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ))| ≤ r at hx₁
  change |(e.fst.2 0 : ℝ) - ((1 - t) * (u.2 0 : ℝ) + t * (v.2 0 : ℝ))| ≤ r at hx₂
  simpa only [powRateChordEdges, Finset.mem_coe, Dart.edge, corColumn, zero_mul, add_zero,
    corCoverLerp]
    using (mem_corCoverTube_of_adj (k := 0) (x₀ := u.1) (x₁ := v.1) (y₀ := u.2 0) (y₁ :=
      v.2 0) e.adj hd hr ht
      (by simpa only [corColumn, zero_mul, add_zero] using h₁)
      (by exact h₂)
      (by simpa only [corColumn, zero_mul, add_zero, corCoverLerp] using hx₁)
      (by exact hx₂))

private theorem powRate_geodesic_split {ω : Config 1} {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (hγ : walkCost ω γ = passageTime ω u v) (i : ℕ) :
    walkCost ω (γ.take i) = passageTime ω u (γ.getVert i) ∧
    walkCost ω (γ.drop i) = passageTime ω (γ.getVert i) v := by
  have ht := CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (γ.take i)
  have hd := CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (γ.drop i)
  have hsum : walkCost ω (γ.take i) + walkCost ω (γ.drop i) = passageTime ω u v := by
    rw [← walkCost_append, γ.append_take_drop_eq, hγ]
  have htri := CurvatureVariance.Infra.FPP.passageTime_triangle ω u (γ.getVert i) v
  have hleft := (add_le_add (le_refl (walkCost ω (γ.take i))) hd).trans (hsum.le.trans htri)
  have hright := (add_le_add ht (le_refl (walkCost ω (γ.drop i)))).trans (hsum.le.trans htri)
  exact ⟨ht.antisymm' (le_of_add_le_add_right hleft), hd.antisymm' (le_of_add_le_add_left hright)⟩

private theorem powRate_first_exit {s : ℕ} (hs : 0 < s) {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v)
    (hex : ∃ i ≤ γ.length, (s : ℝ) ≤ ‖point (γ.getVert i) - point u‖) :
    ∃ i ≤ γ.length, s ≤ i ∧ (s : ℝ) ≤ ‖point (γ.getVert i) - point u‖ ∧
      ‖point (γ.getVert i) - point u‖ ≤ (s : ℝ) + 1 ∧
      ∀ j < i, ‖point (γ.getVert j) - point u‖ ≤ s := by
  classical
  let i := Nat.find hex
  have hiN : i ≤ γ.length := (Nat.find_spec hex).1
  have hei : (s : ℝ) ≤ ‖point (γ.getVert i) - point u‖ := (Nat.find_spec hex).2
  have hi (j : ℕ) (hj : j < i) : ‖point (γ.getVert j) - point u‖ < s :=
    lt_of_not_ge fun hj' => Nat.find_min hex hj ⟨hj.le.trans hiN, hj'⟩
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hi₀ : 0 < i := by
    by_contra! h
    have hz : i = 0 := by omega
    rw [hz, Walk.getVert_zero, sub_self, norm_zero] at hei
    exact hs₀.not_ge hei
  have htake := norm_point_sub_le_length (γ.take i)
  rw [norm_sub_rev, Walk.take_length, min_eq_left hiN] at htake
  have hsi : s ≤ i := by exact_mod_cast hei.trans htake
  let j := i - 1
  have hj : j < i := by dsimp [j]; omega
  have hji : j + 1 = i := by dsimp [j]; omega
  have ha := γ.adj_getVert_succ (hj.trans_le hiN)
  have hstep := norm_point_sub_le_length ha.toWalk
  have hstep₁ : ‖point (γ.getVert (j + 1)) - point (γ.getVert j)‖ ≤ 1 := by
    simpa only [norm_sub_rev, Adj.length_toWalk, Nat.cast_one] using hstep
  have hstep' : ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ 1 := hji ▸ hstep₁
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (point (γ.getVert i)) (point (γ.getVert j)) (point u)
  exact ⟨i, hiN, hsi, hei, by linarith only [htri, hstep', hi j hj], fun j hj => (hi j hj).le⟩

/-- Cut at first exits. The short final piece has its own ball, and every other
piece is covered by the tube of its two endpoints. -/
theorem powRate_walk_cuts (μ : PtNorm 1) (S : Finset (Vertex 1)) (s : ℕ) (r : ℝ)
    (hs : 2 ≤ s) (hr : 0 < r) (ω : Config 1)
    (hfit : ∀ x ∈ S, ∀ y ∈ S, ‖point y - point x‖ ≤ 4 * (s : ℝ) →
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ (s : ℝ) ^ (3 / 4 : ℝ))
    (htube : ∀ (u v : Vertex 1) (γ : (latticeGraph 1).Walk u v),
      walkCost ω γ = passageTime ω u v →
      (s : ℝ) ≤ ‖point v - point u‖ → ‖point v - point u‖ ≤ (s : ℝ) + 1 →
      (∀ i : ℕ, i < γ.length → ‖point (γ.getVert i) - point u‖ ≤ s) →
      (∀ x ∈ γ.support, ∀ y ∈ γ.support,
        |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ (s : ℝ) ^ (3 / 4 : ℝ)) →
      ∀ x ∈ γ.support, ∃ d ∈ segment ℝ (point u) (point v), ‖point x - d‖ ≤ r)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (hγ : walkCost ω γ = passageTime ω u v)
    (hS : ∀ x ∈ γ.support, x ∈ S) :
    ∃ (a : Vertex 1) (cuts : List (Vertex 1 × Vertex 1)), a ∈ S ∧
      (∀ q ∈ cuts, q.1 ∈ S ∧ q.2 ∈ S) ∧ cuts.length * s ≤ γ.length ∧
      corWalkIn (↑(powRateChordEdges a a s s) ∪
        ⋃ q ∈ cuts, ↑(powRateChordEdges q.1 q.2 (s + 1) r)) γ := by
  classical
  have hs₀ : 0 < s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs₀
  generalize he : γ.length = n
  induction n using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases hex : ∃ i ≤ γ.length, (s : ℝ) ≤ ‖point (γ.getVert i) - point u‖
    · obtain ⟨i, hiN, hsi, hei, hupper, hbefore⟩ := powRate_first_exit hs₀ γ hex
      let x := γ.getVert i
      let p := γ.take i
      let q := γ.drop i
      obtain ⟨hp, hq⟩ := powRate_geodesic_split γ hγ i
      have hpN : p.length = i := by rw [Walk.take_length, min_eq_left hiN]
      have hqN : q.length = n - i := by rw [Walk.drop_length, he]
      have hi₀ : 0 < i := hs₀.trans_le hsi
      have hn₀ : 0 < n := by omega
      have hqS (y : Vertex 1) (hy : y ∈ q.support) : y ∈ S := by
        apply hS
        rw [Walk.drop_support_eq_support_drop_min] at hy
        exact List.mem_of_mem_drop hy
      obtain ⟨a, cuts, ha, hcuts, hlength, hqIn⟩ :=
        ih q.length (by omega) q hq hqS rfl
      have hpR (j : ℕ) (hj : j < p.length) : ‖point (p.getVert j) - point u‖ ≤ s := by
        rw [hpN] at hj
        rw [Walk.take_getVert, min_eq_right hj.le]
        exact hbefore j hj
      have hpS (y : Vertex 1) (hy : y ∈ p.support) : y ∈ S := by
        apply hS
        rw [Walk.support_take] at hy
        exact List.mem_of_mem_take hy
      have hpR' (y : Vertex 1) (hy : y ∈ p.support) : ‖point y - point u‖ ≤ (s : ℝ) + 1 := by
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
        rcases hj.eq_or_lt with h | h
        · rw [h, hpN, Walk.take_getVert, min_self]
          exact hupper
        · exact (hpR j h).trans (by linarith)
      have hlocal (y : Vertex 1) (hy : y ∈ p.support) (z : Vertex 1) (hz : z ∈ p.support) :=
        hfit y (hpS y hy) z (hpS z hz) (by
          have ht := norm_sub_le_norm_sub_add_norm_sub (point z) (point u) (point y)
          rw [norm_sub_rev (point u) (point y)] at ht
          have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
          linarith only [ht, hpR' y hy, hpR' z hz, hs'])
      have hpIn := powRate_walkIn_chord p (by positivity) hr hupper
        (htube u x p hp hei hupper hpR hlocal)
      refine ⟨a, (u, x) :: cuts, ha, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨hS u γ.start_mem_support, hS x (γ.getVert_mem_support i)⟩
        · exact hcuts w hw
      · rw [List.length_cons, Nat.add_mul, one_mul]
        omega
      · rw [← γ.append_take_drop_eq i]
        exact (hpIn.mono fun e he => Or.inr (mem_iUnion₂.mpr ⟨(u, x), by simp, he⟩)).append
          (hqIn.mono fun e he => he.elim Or.inl fun he =>
            Or.inr (by
              obtain ⟨w, hw, he⟩ := mem_iUnion₂.mp he
              exact mem_iUnion₂.mpr ⟨w, List.mem_cons_of_mem _ hw, he⟩))
    · refine ⟨u, [], hS u γ.start_mem_support, by simp, by simp, ?_⟩
      apply corWalkIn.mono _ Set.subset_union_left
      apply powRate_walkIn_chord γ hsR hsR (by simp [hsR.le])
      intro y hy
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      exact ⟨point u, left_mem_segment ℝ _ _, (lt_of_not_ge fun h => hex ⟨i, hi, h⟩).le⟩

end FPPLattice
