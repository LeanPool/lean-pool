/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkCutExistsAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAux

/-!
# Helpers for `extraction_coarse`: the cuts of the marks exist in the occurrence windows
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux


section Helpers

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The terminal arc of a mark meets a wall at distance `4 j` from the cell of the mark, and the
occurrence of the
vertex on the wall lies in the longitudinal window (Part V, Section 7.3). -/
theorem arc_core' (g : RoadGeometry f) (n : ℕ+) (t t' : Fin 2) (htt : t ≠ t') (p : ParametrizedWalk)
(w : ℝ)
    (hs : ∀ u : ℝ, |abCoord g ((1 / (n : ℝ)) • walkPoint p u) t - w| ≤ 1 ∧
      |abCoord g ((1 / (n : ℝ)) • walkPoint p u) t' - p.val.2 u| ≤ 1)
    {a b : ℤ × ℤ} (γ : grid.Walk a b) (e k₀ : ℕ) (he : e ≤ k₀)
    (ξ : ℕ → Fin 2 → ℝ) (hξ : ∀ k, ξ k = abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k)))
    (m H j : ℕ) (hH : H = 4 * (m + 2)) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (cb cb' sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (hw : w = cb - sg * (4 * j))
    (hcell : cb ≤ ξ k₀ t ∧ ξ k₀ t < cb + 1) (hcell' : cb' ≤ ξ k₀ t' ∧ ξ k₀ t' < cb' + 1)
    (harc : ∀ k, e ≤ k → k ≤ k₀ → |ξ k t' - ξ k₀ t'| ≤ (H : ℝ) + 1)
    (hadv : (H : ℝ) ≤ sg * (ξ k₀ t - ξ e t)) :
    ∃ k, e ≤ k ∧ k ≤ k₀ ∧ ∃ i : ℤ, p.val.1 i = γ.getVert k ∧
      p.val.2 (i : ℝ) ∈ Set.Icc (cb' - (H : ℝ) - 6) (cb' + (H : ℝ) + 6) := by
  obtain ⟨σ, hσ⟩ := MarkCutExistsAux.exists_subwalk γ he
  have hHr : (H : ℝ) = 4 * ((m : ℝ) + 2) := by rw [hH]; push_cast; ring
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hbox : ∀ y ∈ σ.support, cb' - H - 2 < abCoord g ((1 / (n : ℝ)) • toPlane y) t' ∧
      abCoord g ((1 / (n : ℝ)) • toPlane y) t' < cb' + H + 3 := by
    intro y hy
    obtain ⟨k, hk1, hk2, rfl⟩ := hσ y hy
    rw [← hξ]
    have := abs_le.1 (harc k hk1 hk2)
    constructor <;> linarith [this.1, this.2, hcell'.1, hcell'.2]
  have hends : (abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert e)) t < w - 1 ∧
        w + 1 < abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k₀)) t) ∨
      (abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k₀)) t < w - 1 ∧
        w + 1 < abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert e)) t) := by
    rw [← hξ, ← hξ]
    rcases hsg with rfl | rfl
    · left
      constructor <;> nlinarith [hcell.1, hcell.2]
    · right
      constructor <;> nlinarith [hcell.1, hcell.2]
  obtain ⟨y, hy, i, hi⟩ := MarkCutExistsAux.meets_wall_gen g n t t' htt w (cb' - H - 2) (cb' + H +
  3) p hs σ
    hbox hends
  have hb := hbox y hy
  obtain ⟨k, hk1, hk2, rfl⟩ := hσ y hy
  refine ⟨k, hk1, hk2, i, hi, ?_⟩
  have h1 := abs_le.1 (hs (i : ℝ)).2
  have hwp : walkPoint p (i : ℝ) = toPlane (γ.getVert k) := by
    rw [← hi]
    simp [walkPoint]
  rw [hwp] at h1
  constructor <;> linarith [h1.1, h1.2, hb.1, hb.2]

/-- The terminal arc of a mark meets every tested wall of the entry face inside the occurrence
window of the
wall, given the tracking of all grid roads (Part V, Section 7.3). -/
theorem main' (g : RoadGeometry f) (n : ℕ+)
    (hn : 8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ))
    (W : Bool × ℤ → ParametrizedWalk)
    (htrack : ∀ (ℓ : Bool × ℤ) (u : ℝ),
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (W ℓ) u - (1 / (n : ℝ)) • toPlane (gridRoad g n 0 ℓ).shift
      -
        (W ℓ).val.2 u • copyDirection g (gridRoad g n 0 ℓ))‖ ≤ (g.s : ℝ) / 1000)
    (m H : ℕ) (hm : 4 < m) (hH : H = 4 * (m + 2))
    {a b : ℤ × ℤ} (γ : grid.Walk a b) (e k₀ : ℕ) (he : e ≤ k₀)
    (ξ : ℕ → Fin 2 → ℝ) (hξ : ∀ k, ξ k = abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k)))
    (c : ℤ × ℤ) (face : Face) (sg : ℝ) (t : Fin 2)
    (hface : (face = Face.plusXi₁ ∧ sg = 1 ∧ t = 0) ∨ (face = Face.minusXi₁ ∧ sg = -1 ∧ t = 0) ∨
      (face = Face.plusXi₂ ∧ sg = 1 ∧ t = 1) ∨ (face = Face.minusXi₂ ∧ sg = -1 ∧ t = 1))
    (hcell : ∀ i : Fin 2, cellCoord c i ≤ ξ k₀ i ∧ ξ k₀ i < cellCoord c i + 1)
    (harc : ∀ k, e ≤ k → k ≤ k₀ → ∀ i : Fin 2, |ξ k i - ξ k₀ i| ≤ (H : ℝ) + 1)
    (hadv : (H : ℝ) ≤ sg * (ξ k₀ t - ξ e t)) :
    ∀ j ∈ candidateIndices m, ∃ k, e ≤ k ∧ k ≤ k₀ ∧ ∃ i : ℤ,
      (W (candidateWall c face j)).val.1 i = γ.getVert k ∧
      (W (candidateWall c face j)).val.2 (i : ℝ) ∈ Set.Icc
        ((longitudinal (candidateWall c face j).1 c : ℝ) - (H : ℝ) - 6)
        ((longitudinal (candidateWall c face j).1 c : ℝ) + (H : ℝ) + 6) := by
  intro j hj
  rw [candidateIndices, Finset.mem_Icc, max_eq_left (by omega : 1 ≤ m)] at hj
  obtain ⟨hj1, hjm⟩ := hj
  have h0 : cellCoord c 0 = (c.1 : ℝ) := by simp [cellCoord]
  have h1 : cellCoord c 1 = (c.2 : ℝ) := by simp [cellCoord]
  rcases hface with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨k, hk1, hk2, i, hi, hwin⟩ := arc_core' g n 0 1 (by decide) _ _
      (fun u => MarkCutExistsAux.strip_B g n hn _ _ (htrack (true, c.1 - 4 * (j : ℤ))) u) γ e k₀ he
      ξ hξ m H j hH
      hj1 hjm (cellCoord c 0) (cellCoord c 1) 1 (Or.inl rfl) (by rw [h0]; push_cast; ring)
      (hcell 0) (hcell 1) (fun k h1 h2 => harc k h1 h2 1) hadv
    refine ⟨k, hk1, hk2, i, hi, ?_⟩
    have hl : (longitudinal (candidateWall c Face.plusXi₁ j).1 c : ℝ) = cellCoord c 1 := by
      simp [candidateWall, longitudinal, h1]
    rw [hl]
    exact hwin
  · obtain ⟨k, hk1, hk2, i, hi, hwin⟩ := arc_core' g n 0 1 (by decide) _ _
      (fun u => MarkCutExistsAux.strip_B g n hn _ _ (htrack (true, c.1 + 4 * (j : ℤ))) u) γ e k₀ he
      ξ hξ m H j hH
      hj1 hjm (cellCoord c 0) (cellCoord c 1) (-1) (Or.inr rfl) (by rw [h0]; push_cast; ring)
      (hcell 0) (hcell 1) (fun k h1 h2 => harc k h1 h2 1) hadv
    refine ⟨k, hk1, hk2, i, hi, ?_⟩
    have hl : (longitudinal (candidateWall c Face.minusXi₁ j).1 c : ℝ) = cellCoord c 1 := by
      simp [candidateWall, longitudinal, h1]
    rw [hl]
    exact hwin
  · obtain ⟨k, hk1, hk2, i, hi, hwin⟩ := arc_core' g n 1 0 (by decide) _ _
      (fun u => MarkCutExistsAux.strip_A g n hn _ _ (htrack (false, c.2 - 4 * (j : ℤ))) u) γ e k₀ he
      ξ hξ m H j hH
      hj1 hjm (cellCoord c 1) (cellCoord c 0) 1 (Or.inl rfl) (by rw [h1]; push_cast; ring)
      (hcell 1) (hcell 0) (fun k h1 h2 => harc k h1 h2 0) hadv
    refine ⟨k, hk1, hk2, i, hi, ?_⟩
    have hl : (longitudinal (candidateWall c Face.plusXi₂ j).1 c : ℝ) = cellCoord c 0 := by
      simp [candidateWall, longitudinal, h0]
    rw [hl]
    exact hwin
  · obtain ⟨k, hk1, hk2, i, hi, hwin⟩ := arc_core' g n 1 0 (by decide) _ _
      (fun u => MarkCutExistsAux.strip_A g n hn _ _ (htrack (false, c.2 + 4 * (j : ℤ))) u) γ e k₀ he
      ξ hξ m H j hH
      hj1 hjm (cellCoord c 1) (cellCoord c 0) (-1) (Or.inr rfl) (by rw [h1]; push_cast; ring)
      (hcell 1) (hcell 0) (fun k h1 h2 => harc k h1 h2 0) hadv
    refine ⟨k, hk1, hk2, i, hi, ?_⟩
    have hl : (longitudinal (candidateWall c Face.minusXi₂ j).1 c : ℝ) = cellCoord c 0 := by
      simp [candidateWall, longitudinal, h0]
    rw [hl]
    exact hwin

/-- The entry face of a mark with a terminal arc exists. -/
theorem markFace_exists (g : RoadGeometry f) (n : ℕ+) (H : ℕ) (hH : 0 < H) {s₀ s₁ : ℤ × ℤ}
    (γ : grid.Walk s₀ s₁) (t e : ℕ) (harc : terminalArcStart g n (H : ℝ) γ t = some e) :
    ∃ (face : Face) (sg : ℝ) (tt : Fin 2), markFace g n (H : ℝ) γ t = some face ∧
      ((face = Face.plusXi₁ ∧ sg = 1 ∧ tt = 0) ∨ (face = Face.minusXi₁ ∧ sg = -1 ∧ tt = 0) ∨
        (face = Face.plusXi₂ ∧ sg = 1 ∧ tt = 1) ∨ (face = Face.minusXi₂ ∧ sg = -1 ∧ tt = 1)) ∧
      (H : ℝ) ≤ sg * (abPos g n (γ.support.getD t s₀) tt - abPos g n (γ.support.getD e s₀) tt) := by
  classical
  have hspec := terminalArcStart_spec g n (H : ℝ) γ harc
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → ℝ,
      v = abPos g n (γ.support.getD t s₀) - abPos g n (γ.support.getD e s₀) := ⟨_, rfl⟩
  have hvH : (H : ℝ) ≤ ‖v‖ := by rw [hv]; exact hspec.2.1
  unfold markFace
  rw [harc, Option.bind_some]
  simp only [← hv]
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hex : ∃ x ∈ [Face.plusXi₁, Face.minusXi₁, Face.plusXi₂, Face.minusXi₂],
      decide ((H : ℝ) ≤ faceCoord x v) = true := by
    by_contra hcon
    push Not at hcon
    have h1 : v 0 < H := not_le.1 fun hle =>
      hcon Face.plusXi₁ (by simp) (decide_eq_true (show (H : ℝ) ≤ faceCoord Face.plusXi₁ v from
      hle))
    have h2 : -v 0 < H := not_le.1 fun hle =>
      hcon Face.minusXi₁ (by simp) (decide_eq_true (show (H : ℝ) ≤ faceCoord Face.minusXi₁ v from
      hle))
    have h3 : v 1 < H := not_le.1 fun hle =>
      hcon Face.plusXi₂ (by simp) (decide_eq_true (show (H : ℝ) ≤ faceCoord Face.plusXi₂ v from
      hle))
    have h4 : -v 1 < H := not_le.1 fun hle =>
      hcon Face.minusXi₂ (by simp) (decide_eq_true (show (H : ℝ) ≤ faceCoord Face.minusXi₂ v from
      hle))
    have : ‖v‖ < H := by
      rw [pi_norm_lt_iff hHr]
      intro i
      rw [Real.norm_eq_abs, abs_lt]
      fin_cases i
      · exact ⟨by simpa using (by linarith : -(H:ℝ) < v 0), by simpa using h1⟩
      · exact ⟨by simpa using (by linarith : -(H:ℝ) < v 1), by simpa using h3⟩
    linarith
  obtain ⟨face, hface⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have hmem := List.mem_of_find?_eq_some hface
  have hdec := List.find?_some hface
  rw [decide_eq_true_eq] at hdec
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨_, 1, 0, hface, Or.inl ⟨rfl, rfl, rfl⟩, by simpa [faceCoord, hv] using hdec⟩
  · exact ⟨_, -1, 0, hface, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by simpa [faceCoord, hv] using hdec⟩
  · exact ⟨_, 1, 1, hface, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), by simpa [faceCoord, hv] using
  hdec⟩
  · exact ⟨_, -1, 1, hface, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), by simpa [faceCoord, hv] using
  hdec⟩

/-- Every vertex of the terminal arc is within `H + 1` of the mark. -/
theorem arc_close (g : RoadGeometry f) (n : ℕ+) (H : ℕ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (t e :
ℕ)
    (harc : terminalArcStart g n (H : ℝ) γ t = some e) (htl : t ≤ γ.length)
    (hstep : ∀ k, k < γ.length →
      abDist g n (γ.support.getD k s₀) (γ.support.getD (k + 1) s₀) ≤ 1) :
    ∀ k, e ≤ k → k ≤ t →
      abDist g n (γ.support.getD k s₀) (γ.support.getD t s₀) ≤ (H : ℝ) + 1 := by
  obtain ⟨het, -, hlt⟩ := terminalArcStart_spec g n (H : ℝ) γ harc
  intro k hek hkt
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  rcases hkt.eq_or_lt with rfl | hkt'
  · rw [abDist_self]; linarith
  rcases hek.eq_or_lt with rfl | hek'
  · have h1 := hstep e (by omega)
    rcases Nat.lt_or_ge (e + 1) t with h2 | h2
    · have h3 := hlt (e + 1) (by omega) h2
      have h4 := MarksOnPathAux.abDist_triangle g n (γ.support.getD e s₀) (γ.support.getD (e + 1)
      s₀)
        (γ.support.getD t s₀)
      linarith
    · obtain rfl : e + 1 = t := by omega
      linarith
  · exact (hlt k hek' hkt').le.trans (by linarith)

theorem wallOccurrences_finite {P : Measure Config} [IsProbabilityMeasure P] {g : RoadGeometry f} {n
: ℕ+}
    (π : RoadPair P g n) (ap : AccessParams) (b : ℤ × ℤ) (ℓ : Bool × ℤ) (x : World π.U (Bool × ℤ))
    (v : ℤ × ℤ) : (wallOccurrences π ap b ℓ x v).Finite := by
  obtain ⟨-, hmono, -, -, hfin, -⟩ := (copyWalk π (gridRoad g n 0 ℓ) x).property
  refine (hfin ((longitudinal ℓ.1 b : ℝ) - (ap.H : ℝ) - 6) ((longitudinal ℓ.1 b : ℝ) + (ap.H : ℝ) +
  6)).subset ?_
  intro u hu
  obtain ⟨-, hw⟩ := hu
  refine ⟨hw.2, ?_⟩
  exact hw.1.trans (hmono (by linarith))


/-- The deterministic core of `cut_exists`: given the tracking of all grid roads. -/
theorem cut_det {P : Measure Config} [IsProbabilityMeasure P] (g : RoadGeometry f) (n : ℕ+)
    (hn : 8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ))
    (π : RoadPair P g n) (ap : AccessParams) (hm : 4 < ap.m) (hH : ap.H = 4 * (ap.m + 2))
    (x : World π.U (Bool × ℤ))
    (hx : ∀ (ℓ : Bool × ℤ) (u : ℝ),
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n 0 ℓ) x) u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n 0 ℓ).shift -
        (copyWalk π (gridRoad g n 0 ℓ) x).val.2 u • copyDirection g (gridRoad g n 0 ℓ))‖ ≤
          (g.s : ℝ) / 1000)
    {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (t e : ℕ)
    (harc : terminalArcStart g n (ap.H : ℝ) γ t = some e) (htl : t ≤ γ.length)
    (hstep : ∀ k, k < γ.length →
      abDist g n (γ.support.getD k s₀) (γ.support.getD (k + 1) s₀) ≤ 1) :
    ∃ (c : ℕ) (ℓ : Bool × ℤ) (u : ℤ) (face : Face),
      markCut π ap γ t x = some c ∧
      markFace g n (ap.H : ℝ) γ t = some face ∧
      ℓ = selectedWall π ap (cellOf g n (γ.support.getD t s₀)) face x ∧
      markWall π ap γ t x = some ℓ ∧
      markCutOccurrence π ap γ t c ℓ x = some u ∧
      (u : ℝ) ∈ occurrenceWindow π ap.H (cellOf g n (γ.support.getD t s₀)) ℓ x := by
  classical
  have hHpos : 0 < ap.H := by omega
  obtain ⟨face, sg, tt, hmf, hfd, hadv⟩ := markFace_exists g n ap.H hHpos γ t e harc
  have hclose := arc_close g n ap.H γ t e harc htl hstep
  have het := (terminalArcStart_spec g n (ap.H : ℝ) γ harc).1
  have hget : ∀ k, k ≤ γ.length → γ.getVert k = γ.support.getD k s₀ := fun k hk =>
    MarksOnPathAux.getVert_eq_getD γ (by rw [SimpleGraph.Walk.length_support]; omega)
  let ξ : ℕ → Fin 2 → ℝ := fun k => abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k))
  have hξ : ∀ k, ξ k = abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k)) := fun k => rfl
  have hξ' : ∀ k, k ≤ γ.length → ξ k = abPos g n (γ.support.getD k s₀) := fun k hk => by
    simp only [ξ, hget k hk]
    rfl
  set b := cellOf g n (γ.support.getD t s₀) with hb
  have hcell : ∀ i : Fin 2, cellCoord b i ≤ ξ t i ∧ ξ t i < cellCoord b i + 1 := fun i => by
    rw [hξ' t htl]
    exact cellOf_spec g n _ i
  have harc' : ∀ k, e ≤ k → k ≤ t → ∀ i : Fin 2, |ξ k i - ξ t i| ≤ (ap.H : ℝ) + 1 := by
    intro k hek hkt i
    rw [hξ' k (by omega), hξ' t htl]
    have h1 := hclose k hek hkt
    have h2 := norm_le_pi_norm (abPos g n (γ.support.getD t s₀) - abPos g n (γ.support.getD k s₀)) i
    rw [Real.norm_eq_abs, Pi.sub_apply] at h2
    rw [abs_sub_comm]
    exact h2.trans h1
  have hadv' : (ap.H : ℝ) ≤ sg * (ξ t tt - ξ e tt) := by
    rw [hξ' t htl, hξ' e (by omega)]
    exact hadv
  have hmain := main' g n hn (fun ℓ => copyWalk π (gridRoad g n 0 ℓ) x) hx ap.m ap.H hm hH γ e t (by
  omega)
    ξ hξ b face sg tt hfd hcell harc' hadv'
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = selectedWall π ap b face x := ⟨_, rfl⟩
  have hcw : candidateWall b face (selectedIndex π ap b face x) = ℓ := hℓ.symm
  obtain ⟨k, hk1, hk2, i, hi, hwin⟩ := hmain (selectedIndex π ap b face x)
    (selectedIndex_mem (π := π) (p := ap) (b := b) (face := face) (x := x))
  rw [hcw] at hi hwin
  have hocc : i ∈ wallOccurrences π ap b ℓ x (γ.support.getD k s₀) := by
    refine ⟨?_, ?_⟩
    · rw [← hget k (by omega)]
      exact hi
    · exact hwin
  have hex : ∃ c, e ≤ c ∧ c ≤ t ∧ (wallOccurrences π ap b ℓ x (γ.support.getD c s₀)).Nonempty :=
    ⟨k, hk1, hk2, ⟨i, hocc⟩⟩
  have hwall : markWall π ap γ t x = some ℓ := by
    rw [hℓ]
    simp only [markWall, hmf, Option.map_some]
    rfl
  have hmc : ∃ c, markCut π ap γ t x = some c := by
    unfold markCut
    rw [harc, Option.bind_some, hwall, Option.bind_some]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hmc
  obtain ⟨e', ℓ', he', hwl', -, -, hne⟩ := markCut_spec π ap γ x hc
  rw [hwall] at hwl'
  obtain rfl := Option.some.inj hwl'
  have hfin := wallOccurrences_finite π ap b ℓ x (γ.support.getD c s₀)
  have hleast : ∃ u, IsLeast (wallOccurrences π ap b ℓ x (γ.support.getD c s₀)) u :=
    ⟨sInf _, Int.csInf_mem hne hfin.bddBelow, fun u hu => csInf_le hfin.bddBelow hu⟩
  refine ⟨c, ℓ, hleast.choose, face, hc, hmf, hℓ, hwall, ?_, hleast.choose_spec.1.2⟩
  unfold markCutOccurrence
  rw [dite_eq_left_of_eq_true (eq_true hleast)]

end Helpers

theorem cut_exists
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+)
    (hn : 8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ))
    (π : RoadPair P g n) (ap : AccessParams) (hm : 4 < ap.m) (hH : ap.H = 4 * (ap.m + 2)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      ∀ {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (t e : ℕ),
        terminalArcStart g n (ap.H : ℝ) γ t = some e → t ≤ γ.length →
        (∀ k, k < γ.length →
          abDist g n (γ.support.getD k s₀) (γ.support.getD (k + 1) s₀) ≤ 1) →
        ∃ (c : ℕ) (ℓ : Bool × ℤ) (u : ℤ) (face : Face),
          markCut π ap γ t x = some c ∧
          markFace g n (ap.H : ℝ) γ t = some face ∧
          ℓ = selectedWall π ap (cellOf g n (γ.support.getD t s₀)) face x ∧
          markWall π ap γ t x = some ℓ ∧
          markCutOccurrence π ap γ t c ℓ x = some u ∧
          (u : ℝ) ∈ occurrenceWindow π ap.H (cellOf g n (γ.support.getD t s₀)) ℓ x := by
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have hall := fun ℓ : Bool × ℤ =>
    WallStripAux.copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 ℓ)
  filter_upwards [ae_all_iff.2 hall] with x hx
  intro s₀ s₁ γ t e harc htl hstep
  exact cut_det g n hn π ap hm hH x hx γ t e harc htl hstep

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
