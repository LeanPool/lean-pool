/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleSubwalkAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinalAuxBasic
import Mathlib.Tactic

/-!
# Geometry of the cuts and pieces for `extraction_final`

* `occ_spec`, `markWall_spec`: the cut occurrence is a vertex occurrence of the selected wall inside
its window; the label of
  the selected wall belongs to the entry face of the mark.
* `piece_dist_le`: every vertex of a piece is within `2K` of its initial cut (marks at first exit,
terminal arcs).
* `cell_diff_le`, `box_dist_le`: cells of vertices at bounded distance, and the vertices of a piece
in the cell box.
* the end vertices of a walk.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ExtractionFinalAux

open MeasureTheory
open scoped NNReal ENNReal

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The triangle inequality and cells -/

theorem abDist_triangle (a b c : ℤ × ℤ) : abDist g n a c ≤ abDist g n a b + abDist g n b c := by
  unfold abDist
  have : abPos g n c - abPos g n a = (abPos g n c - abPos g n b) + (abPos g n b - abPos g n a) :=
    by abel
  rw [this, add_comm]
  exact norm_add_le _ _

theorem abPos_diff_le (a b : ℤ × ℤ) (i : Fin 2) : |abPos g n b i - abPos g n a i| ≤ abDist g n a b
  := by
  have h := norm_le_pi_norm (abPos g n b - abPos g n a) i
  rw [Real.norm_eq_abs, Pi.sub_apply] at h
  exact h

theorem floor_diff_le {x y : ℝ} {N : ℕ} (h : |x - y| < N) : |⌊x⌋ - ⌊y⌋| ≤ (N : ℤ) := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  rw [abs_lt] at h
  rw [abs_le]
  constructor
  · have h5 : ((-(N : ℤ) - 1 : ℤ) : ℝ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by
      push_cast
      linarith [h.1]
    have h6 : -(N : ℤ) - 1 < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast h5
    omega
  · have h5 : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [h.2]
    have h6 : ⌊x⌋ - ⌊y⌋ < (N : ℤ) + 1 := by exact_mod_cast h5
    omega

/-- Two vertices at distance `< N` have cells whose lower corners differ by at most `N` in each
coordinate.
-/
theorem cell_diff_le (a b : ℤ × ℤ) {N : ℕ} (h : abDist g n a b < N) :
    |(cellOf g n a).1 - (cellOf g n b).1| ≤ (N : ℤ) ∧ |(cellOf g n a).2 - (cellOf g n b).2| ≤
      (N : ℤ) := by
  have h0 := abPos_diff_le (g := g) (n := n) a b 0
  have h1 := abPos_diff_le (g := g) (n := n) a b 1
  refine ⟨floor_diff_le ?_, floor_diff_le ?_⟩
  · rw [abs_sub_comm]; exact lt_of_le_of_lt h0 h
  · rw [abs_sub_comm]; exact lt_of_le_of_lt h1 h

/-- The vertices of a piece at distance `≤ 2K` from its initial cut lie in the box of radius `3K`
around the cell of the cut.
-/
theorem box_dist_le {cv v : ℤ × ℤ} {K : ℕ} (hK : 1 ≤ K) (h : abDist g n cv v ≤ 2 * (K : ℝ)) (i :
  Fin 2) :
    |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord (cellOf g n cv) i| ≤ 3 * (K : ℝ) := by
  have h1 := abPos_diff_le (g := g) (n := n) cv v i
  have hb := cellOf_spec g n cv i
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have : abCoord g ((1 / (n : ℝ)) • toPlane v) i = abPos g n v i := rfl
  rw [this, abs_le]
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2, hb.1, hb.2]

/-! ### Cuts, occurrences and walls -/

/-- The cut occurrence is an occurrence of the cut vertex on the selected wall, inside the window of
the mark cell.
-/
theorem occ_spec (π : RoadPair P g n) (ap : AccessParams) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (t
  c : ℕ)
    (ℓ : Bool × ℤ) (x : World π.U (Bool × ℤ)) (u : ℤ) (h : markCutOccurrence π ap γ t c ℓ x =
      some u) :
    (copyWalk π (gridRoad g n 0 ℓ) x).val.1 u = γ.support.getD c s₀ ∧
      (u : ℝ) ∈ occurrenceWindow π ap.H (cellOf g n (γ.support.getD t s₀)) ℓ x := by
  classical
  unfold markCutOccurrence at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  exact hex.choose_spec.1

/-- The label of the cut wall is the selected wall of an entry face of the mark. -/
theorem markWall_spec (π : RoadPair P g n) (ap : AccessParams) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀
  s₁) (t : ℕ)
    (x : World π.U (Bool × ℤ)) (ℓ : Bool × ℤ) (h : markWall π ap γ t x = some ℓ) :
    ∃ face, markFace g n (ap.H : ℝ) γ t = some face ∧
      ℓ = selectedWall π ap (cellOf g n (γ.support.getD t s₀)) face x := by
  unfold markWall at h
  obtain ⟨face, hface, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨face, hface, rfl⟩

/-- The wall selected on the face `+ξ₁` is a `B`-wall. -/
theorem selectedWall_plus (π : RoadPair P g n) (ap : AccessParams) (b : ℤ × ℤ) (x : World π.U (Bool
  × ℤ)) :
    (selectedWall π ap b Face.plusXi₁ x).1 = true := by
  simp [selectedWall, candidateWall]

/-! ### The vertices of a piece -/

/-- Every vertex of a piece is within `2K` of its initial cut: the marks are first exits at distance
`K`, the cuts lie in the
terminal arcs of the marks at distance `< H` of them. -/
theorem piece_dist_le (K Hw : ℕ) (hKH : Hw + 1 ≤ K) {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (i : ℕ)
    (ti ti' ei ci ci' : ℕ)
    (hE : exitMark g n (K : ℝ) γ (i + 1) = some ti) (hE' : exitMark g n (K : ℝ) γ (i + 1 + 1) = some
    ti')
    (hT : terminalArcStart g n (Hw : ℝ) γ ti = some ei)
    (hC : ei ≤ ci ∧ ci ≤ ti ∧ abDist g n (γ.support.getD ci 0) (γ.support.getD ti 0) < (Hw : ℝ) + 1)
    (hC' : ci' ≤ ti')
    (hP : abDist g n (γ.support.getD ci 0) (γ.support.getD ci' 0) ≤ 2 * (K : ℝ)) :
    ∀ k, ci ≤ k → k ≤ ci' → abDist g n (γ.support.getD ci 0) (γ.support.getD k 0) ≤ 2 * (K : ℝ) :=
    by
  intro k hk1 hk2
  obtain ⟨hei, hcit, hd⟩ := hC
  have hKH' : (Hw : ℝ) + 1 ≤ K := by exact_mod_cast hKH
  have hw0 : (0 : ℝ) ≤ Hw := Nat.cast_nonneg _
  obtain ⟨hlt, _, hdt⟩ := terminalArcStart_spec g n (Hw : ℝ) γ hT
  rcases lt_trichotomy k ti with hkt | hkt | hkt
  · -- before the mark
    rcases eq_or_lt_of_le hk1 with hk | hk
    · subst hk; rw [abDist_self]; positivity
    · have h1 : abDist g n (γ.support.getD k 0) (γ.support.getD ti 0) < (Hw : ℝ) :=
        hdt k (by omega) hkt
      have h2 := abDist_triangle (g := g) (n := n)
        (γ.support.getD ci 0) (γ.support.getD ti 0) (γ.support.getD k 0)
      rw [abDist_comm (g := g) (n := n) (γ.support.getD ti 0)] at h2
      linarith
  · subst hkt
    linarith
  · -- after the mark
    rcases lt_or_eq_of_le (hk2.trans hC') with hlt' | heq
    · obtain ⟨t', ht', _, _, _, hmin⟩ := exitMark_succ_spec g n (K : ℝ) γ hE'
      rw [hE] at ht'
      obtain rfl := Option.some.inj ht'
      have h1 := hmin k hkt (by omega)
      have h2 := abDist_triangle (g := g) (n := n)
        (γ.support.getD ci 0) (γ.support.getD ti 0) (γ.support.getD k 0)
      linarith
    · have : k = ci' := by omega
      subst this
      exact hP

/-! ### The ends of a walk -/

theorem getD_zero {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) : γ.support.getD 0 0 = 0 := by
  have h := AdmissibleSubwalkAux.getVert_eq_getD γ 0 (by simp) 0
  rw [← h]
  simp

theorem getD_last {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) : γ.support.getD (γ.support.length - 1) 0 = s₁
:= by
  have hl : γ.support.length - 1 = γ.length := by
    have := γ.length_support
    omega
  have h := AdmissibleSubwalkAux.getVert_eq_getD γ γ.length (by simp) 0
  rw [hl, ← h]
  simp

theorem abPos_zero (g : RoadGeometry f) (n : ℕ+) (i : Fin 2) : abPos g n (0 : ℤ × ℤ) i = 0 := by
  have h : toPlane (0 : ℤ × ℤ) = 0 := by
    ext j
    fin_cases j <;> simp [toPlane]
  fin_cases i <;> simp [abPos, abCoord, h]

end AhlbergHoffman.Strict.Improvement.ExtractionFinalAux
