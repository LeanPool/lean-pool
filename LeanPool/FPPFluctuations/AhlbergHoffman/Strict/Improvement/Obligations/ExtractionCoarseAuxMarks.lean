/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksCutsGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAux

/-!
# Helpers for `extraction_coarse`: the exit marks of the comparison path and their geometry
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- A mark with index `i` is a vertex index `≥ i` on the walk. -/
theorem exitMark_some_le (g : RoadGeometry f) (n : ℕ+) (K : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀
  s₁) :
    ∀ {i s : ℕ}, exitMark g n K γ i = some s → i ≤ s ∧ s < γ.support.length := by
  intro i
  induction i with
  | zero =>
    intro s h
    rw [exitMark_zero] at h
    obtain rfl := (Option.some.inj h).symm
    exact ⟨le_rfl, by rw [SimpleGraph.Walk.length_support]; omega⟩
  | succ i ih =>
    intro s h
    obtain ⟨t, ht, h1, h2, -⟩ := exitMark_succ_spec g n K γ h
    have := ih ht
    exact ⟨by omega, h2⟩

theorem exists_marks (g : RoadGeometry f) (n : ℕ+) (K : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) :
    ∃ (r : ℕ) (m : ℕ → ℕ), (∀ i, i ≤ r → exitMark g n K γ i = some (m i)) ∧
      exitMark g n K γ (r + 1) = none := by
  classical
  have hnone : ∃ i, exitMark g n K γ i = none := by
    refine ⟨γ.support.length, ?_⟩
    cases h : exitMark g n K γ γ.support.length with
    | none => rfl
    | some s =>
      exfalso
      have := exitMark_some_le g n K γ h
      omega
  have hi0 : exitMark g n K γ (Nat.find hnone) = none := Nat.find_spec hnone
  have hpos : Nat.find hnone ≠ 0 := by
    intro h
    rw [h, exitMark_zero] at hi0
    exact Option.some_ne_none _ hi0
  refine ⟨Nat.find hnone - 1, fun i => (exitMark g n K γ i).getD 0, ?_, ?_⟩
  · intro i hi
    have hne : ¬ exitMark g n K γ i = none := Nat.find_min hnone (show i < Nat.find hnone by omega)
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
    simp [hs]
  · rw [show Nat.find hnone - 1 + 1 = Nat.find hnone by omega]
    exact hi0

theorem exitMark_one_isSome (g : RoadGeometry f) (n : ℕ+) (K : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀
  s₁)
    (s : ℕ) (hs0 : 0 < s) (hs : s < γ.support.length)
    (hfar : K ≤ abDist g n (γ.support.getD 0 s₀) (γ.support.getD s s₀)) :
    ∃ t, exitMark g n K γ 1 = some t := by
  classical
  have hex : ∃ s, 0 < s ∧ s < γ.support.length ∧
      K ≤ abDist g n (γ.support.getD 0 s₀) (γ.support.getD s s₀) := ⟨s, hs0, hs, hfar⟩
  refine ⟨Nat.find hex, ?_⟩
  simp only [exitMark, Option.bind_some, hex, dite_true]

/-- If the mark `i` is `t` and the mark `i + 1` does not exist, every later vertex is at distance `<
K` from `t`.
-/
theorem exitMark_succ_none (g : RoadGeometry f) (n : ℕ+) (K : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀
  s₁)
    {i t : ℕ} (h : exitMark g n K γ i = some t) (hnone : exitMark g n K γ (i + 1) = none) :
    ∀ s, t < s → s < γ.support.length →
      abDist g n (γ.support.getD t s₀) (γ.support.getD s s₀) < K := by
  classical
  intro s h1 h2
  by_contra hge
  rw [not_lt] at hge
  have hex : ∃ s, t < s ∧ s < γ.support.length ∧
      K ≤ abDist g n (γ.support.getD t s₀) (γ.support.getD s s₀) := ⟨s, h1, h2, hge⟩
  simp only [exitMark] at hnone
  rw [h] at hnone
  simp only [Option.bind_some] at hnone
  split_ifs at hnone

theorem coarse_marks (g : RoadGeometry f) (n : ℕ+) (K Hw : ℕ) (hHK : 4 * Hw + 8 ≤ K) (hH : 1 ≤ Hw)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    (hstep : ∀ k, k < γ.length →
      abDist g n (γ.support.getD k 0) (γ.support.getD (k + 1) 0) ≤ 1)
    (cutOf : ℕ → Option ℕ)
    (hcut : ∀ t e, terminalArcStart g n (Hw : ℝ) γ t = some e → t ≤ γ.length →
      ∃ c, cutOf t = some c ∧ e ≤ c ∧ c ≤ t)
    (hfar : ∃ t, exitMark g n (K : ℝ) γ 1 = some t) :
    ∃ (m' : ℕ) (t c ea : ℕ → ℕ),
      (∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i)) ∧
      exitMark g n (K : ℝ) γ (m' + 2) = none ∧
      (∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i)) ∧
      (∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i ∧
        abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) < (Hw : ℝ) + 1) ∧
      (∀ i, i < m' → t i < ea (i + 1)) ∧
      (∀ i, i < m' → (K : ℝ) / 2 ≤ abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1))
        0) ∧
        abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤ 2 * (K : ℝ) ∧
        ∀ k, c i ≤ k → k ≤ c (i + 1) →
          abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
      ((∀ k, k ≤ c 0 → abDist g n (γ.support.getD 0 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
        ∀ k, c m' ≤ k → k < γ.support.length →
          abDist g n (γ.support.getD (c m') 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
      (∀ i, i ≤ m' → cutOf (t i) = some (c i)) := by
  classical
  obtain ⟨r, mk, hm, hnone⟩ := exists_marks g n (K : ℝ) γ
  obtain ⟨t1, ht1⟩ := hfar
  have hr : 1 ≤ r := by
    by_contra h
    have h0 : r = 0 := by omega
    subst h0
    have h2 : (none : Option ℕ) = some t1 := hnone.symm.trans ht1
    exact absurd h2 (by simp)
  obtain ⟨m', rfl⟩ : ∃ m', r = m' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → Fin 2 → ℝ, ∀ k, ξ k = abPos g n (γ.support.getD k 0) :=
    ⟨fun k => abPos g n (γ.support.getD k 0), fun _ => rfl⟩
  have hab : ∀ a b, abDist g n (γ.support.getD a 0) (γ.support.getD b 0) = ‖ξ b - ξ a‖ := by
    intro a b
    rw [hξ, hξ]
    rfl
  have hlen : γ.support.length = γ.length + 1 := SimpleGraph.Walk.length_support γ
  have hKR : (4 : ℝ) * Hw + 8 ≤ K := by exact_mod_cast hHK
  have hHw1 : (1 : ℝ) ≤ Hw := by exact_mod_cast hH
  have hKpos : (0 : ℝ) < K := by linarith
  have hHpos : (0 : ℝ) < Hw := by linarith
  have hstep' : ∀ k, k < γ.length → ‖ξ (k + 1) - ξ k‖ ≤ 1 := by
    intro k hk
    have := hstep k hk
    rwa [hab] at this
  have hm0 : mk 0 = 0 := by
    have := hm 0 (Nat.zero_le _)
    rw [exitMark_zero] at this
    exact (Option.some.inj this).symm
  have hmlen : ∀ i, i ≤ m' + 1 → mk i < γ.support.length := fun i hi =>
    (exitMark_some_le g n (K : ℝ) γ (hm i hi)).2
  have hspec : ∀ i, i < m' + 1 → mk i < mk (i + 1) ∧ mk (i + 1) < γ.support.length ∧
      (K : ℝ) ≤ ‖ξ (mk (i + 1)) - ξ (mk i)‖ ∧
      ∀ s', mk i < s' → s' < mk (i + 1) → ‖ξ s' - ξ (mk i)‖ < K := by
    intro i hi
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := exitMark_succ_spec g n (K : ℝ) γ (hm (i + 1) hi)
    rw [hm i hi.le] at ht
    obtain rfl := Option.some.inj ht
    exact ⟨h1, h2, by rw [← hab]; exact h3, fun s' a b => by rw [← hab]; exact h4 s' a b⟩
  have hmk : ∀ i, i < m' + 1 →
      IsLeast {k | mk i < k ∧ k ≤ γ.length ∧ (K : ℝ) ≤ ‖ξ k - ξ (mk i)‖} (mk (i + 1)) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hspec i hi
    refine ⟨⟨h1, by omega, h3⟩, ?_⟩
    rintro k ⟨hk1, hk2, hk3⟩
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (h4 k hk1 hlt) (not_lt.2 hk3)
  have harcex : ∀ i, 1 ≤ i → i ≤ m' + 1 →
      ∃ e, terminalArcStart g n (Hw : ℝ) γ (mk i) = some e := by
    intro i hi1 hir
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨h1, h2, h3, h4⟩ := hspec j (by omega)
    have hHK' : (Hw : ℝ) ≤ K := by linarith
    have hex : ∃ s, s < mk (j + 1) ∧
        (Hw : ℝ) ≤ abDist g n (γ.support.getD s 0) (γ.support.getD (mk (j + 1)) 0) :=
      ⟨mk j, h1, by rw [hab]; linarith⟩
    cases h : terminalArcStart g n (Hw : ℝ) γ (mk (j + 1)) with
    | some e => exact ⟨e, rfl⟩
    | none =>
      exfalso
      unfold terminalArcStart at h
      split_ifs at h
  obtain ⟨e, he_eq⟩ : ∃ e : ℕ → ℕ, ∀ i, 1 ≤ i → i ≤ m' + 1 →
      terminalArcStart g n (Hw : ℝ) γ (mk i) = some (e i) :=
    ⟨fun i => (terminalArcStart g n (Hw : ℝ) γ (mk i)).getD 0, fun i h1 h2 => by
      obtain ⟨e0, h⟩ := harcex i h1 h2
      simp [h]⟩
  have he : ∀ i, 1 ≤ i → i ≤ m' + 1 →
      IsGreatest {k | k < mk i ∧ (Hw : ℝ) ≤ ‖ξ k - ξ (mk i)‖} (e i) := by
    intro i h1 h2
    obtain ⟨a1, a2, a3⟩ := terminalArcStart_spec g n (Hw : ℝ) γ (he_eq i h1 h2)
    refine ⟨⟨a1, ?_⟩, ?_⟩
    · rw [norm_sub_rev, ← hab]
      exact a2
    · rintro k ⟨hk1, hk2⟩
      by_contra hlt
      rw [not_le] at hlt
      have h3 := a3 k hlt hk1
      rw [hab, norm_sub_rev] at h3
      linarith
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ, ∀ i, 1 ≤ i → i ≤ m' + 1 →
      cutOf (mk i) = some (cc i) ∧ e i ≤ cc i ∧ cc i ≤ mk i := by
    refine ⟨fun i => (cutOf (mk i)).getD 0, fun i h1 h2 => ?_⟩
    obtain ⟨c, hc1, hc2, hc3⟩ := hcut (mk i) (e i) (he_eq i h1 h2)
      (by have := hmlen i h2; omega)
    simp [hc1, hc2, hc3]
  obtain ⟨G1, G2, G3, G4⟩ := marks_cuts_geometry K Hw hHK hH ξ γ.length
    hstep' (m' + 1) mk hm0 hmk e cc he (fun i h1 h2 => (hcc i h1 h2).2)
  have hnoex := exitMark_succ_none g n (K : ℝ) γ (hm (m' + 1) le_rfl) hnone
  refine ⟨m', fun i => mk (i + 1), fun i => cc (i + 1), fun i => e (i + 1), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i hi
    exact hm (i + 1) (by omega)
  · exact hnone
  · intro i hi
    exact he_eq (i + 1) (by omega) (by omega)
  · intro i hi
    refine ⟨(hcc (i + 1) (by omega) (by omega)).2.1, (hcc (i + 1) (by omega) (by omega)).2.2, ?_⟩
    rw [hab, norm_sub_rev]
    exact G2 (i + 1) (by omega) (by omega)
  · intro i hi
    have h := G1 (i + 2) (by omega) (by omega)
    rw [show i + 2 - 1 = i + 1 by omega] at h
    exact h
  · intro i hi
    obtain ⟨h1, h2⟩ := G3 (i + 1) (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hab]
      exact h1
    · rw [hab]
      exact h2
    · intro k hk1 hk2
      rw [hab]
      have := G4 (i + 1) (by omega) (by omega) k hk1 hk2
      linarith
  · refine ⟨?_, ?_⟩
    · intro k hk
      have hk' : k ≤ cc 1 := hk
      have hc0 : cc 1 ≤ mk 1 := (hcc 1 (by omega) (by omega)).2.2
      have h1 := MarksCutsGeometryAux.norm_lt_between_marks hstep' hKpos (hmk 0 (by omega))
        (k := k) (by omega) (show k ≤ mk 1 by omega)
      rw [hab]
      rw [hm0] at h1
      linarith
    · intro k hk1 hk2
      have hGc := (hcc (m' + 1) (by omega) le_rfl)
      have hG2 := G2 (m' + 1) (by omega) le_rfl
      have hG2' : ‖ξ (mk (m' + 1)) - ξ (cc (m' + 1))‖ < (Hw : ℝ) + 1 := by
        rw [norm_sub_rev]
        exact hG2
      have htri := MarksCutsGeometryAux.norm_sub_triangle ξ k (mk (m' + 1)) (cc (m' + 1))
      rw [hab]
      rcases le_or_gt k (mk (m' + 1)) with hk | hk
      · have := MarksCutsGeometryAux.norm_lt_near_mark hstep' hHpos
          (by have := hmlen (m' + 1) le_rfl; omega) (he (m' + 1) (by omega) le_rfl)
          (k := k) (le_trans hGc.2.1 hk1) hk
        linarith
      · have := hnoex k hk hk2
        rw [hab] at this
        linarith
  · intro i hi
    exact (hcc (i + 1) (by omega) (by omega)).1

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
