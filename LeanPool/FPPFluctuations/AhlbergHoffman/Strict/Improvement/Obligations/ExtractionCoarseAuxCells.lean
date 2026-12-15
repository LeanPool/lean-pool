/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAux

/-!
# Helpers for `extraction_coarse`: cell walks, multiplicities, marked cells and cut-excess tails
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The taxicab distance of the cells of two vertices at `(A,B)` distance at most `B` is at most `2
⌈B + 1⌉`.
-/
theorem cell_taxi_le (g : RoadGeometry f) (n : ℕ+) (u v : ℤ × ℤ) {B : ℝ} (h : abDist g n u v ≤ B) :
    ((cellOf g n v).1 - (cellOf g n u).1).natAbs + ((cellOf g n v).2 - (cellOf g n u).2).natAbs ≤
      2 * ⌈B + 1⌉₊ := by
  have hc : ∀ j : Fin 2, |abPos g n v j - abPos g n u j| ≤ B := by
    intro j
    have := norm_le_pi_norm (abPos g n v - abPos g n u) j
    rw [Real.norm_eq_abs] at this
    exact this.trans h
  have e0 := MarksOnPathAux.floor_natAbs_le _ _ (hc 0)
  have e1 := MarksOnPathAux.floor_natAbs_le _ _ (hc 1)
  simp only [cellOf]
  omega

/-- The same with a natural-number bound. -/
theorem cell_taxi_le_nat (g : RoadGeometry f) (n : ℕ+) (u v : ℤ × ℤ) {B : ℕ} (h : abDist g n u v ≤
  (B : ℝ)) :
    ((cellOf g n v).1 - (cellOf g n u).1).natAbs + ((cellOf g n v).2 - (cellOf g n u).2).natAbs ≤
      2 * (B + 1) := by
  have := cell_taxi_le g n u v h
  have e : ⌈(B : ℝ) + 1⌉₊ = B + 1 := by
    have : (B : ℝ) + 1 = ((B + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
  rw [e] at this
  exact this

/-- The sequence of cells `0, cell (c 0), cell (t 0), cell (c 1), cell (t 1), …`. -/
noncomputable def cellSeq (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (t c : ℕ →
  ℕ) :
    ℕ → ℤ × ℤ
  | 0 => 0
  | k + 1 =>
      if k % 2 = 0 then cellOf g n (γ.support.getD (c (k / 2)) 0)
      else cellOf g n (γ.support.getD (t (k / 2)) 0)

theorem support_getD_zero {z : ℤ × ℤ} (γ : grid.Walk 0 z) : γ.support.getD 0 0 = 0 := by
  rw [← SimpleGraph.Walk.cons_tail_support γ]
  rfl

theorem cellOf_zero (g : RoadGeometry f) (n : ℕ+) : cellOf g n 0 = 0 := by
  simp [cellOf, MarksOnPathAux.abPos_zero]

/-- A lattice walk of the cell lattice from the origin visiting the cells of the cuts `c i` and of
the marks `t i`.
-/
theorem cell_walk (g : RoadGeometry f) (n : ℕ+) (K Hw : ℕ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (m' : ℕ)
    (t c : ℕ → ℕ)
    (hstart : abDist g n (γ.support.getD 0 0) (γ.support.getD (c 0) 0) ≤ 3 * (K : ℝ))
    (hcc : ∀ i < m', abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤
      2 * (K : ℝ))
    (hct : ∀ i, i ≤ m' → abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) < (Hw : ℝ) +
      1) :
    ∃ (y' : ℤ × ℤ) (β : grid.Walk 0 y'), β.length ≤ (2 * Hw + 6 * K + 4) * (2 * m' + 2) ∧
      ∀ i, i ≤ m' → cellOf g n (γ.support.getD (c i) 0) ∈ β.support ∧
        cellOf g n (γ.support.getD (t i) 0) ∈ β.support := by
  have hgap : ∀ i, i < 2 * m' + 2 →
      ((cellSeq g n γ t c (i + 1)).1 - (cellSeq g n γ t c i).1).natAbs +
        ((cellSeq g n γ t c (i + 1)).2 - (cellSeq g n γ t c i).2).natAbs ≤ 2 * Hw + 6 * K + 4 := by
    intro i hi
    rcases i with _ | j
    · -- 0 → cell (c 0)
      have h0 : cellSeq g n γ t c 0 = cellOf g n (γ.support.getD 0 0) := by
        rw [support_getD_zero, cellOf_zero]; rfl
      have h1 : cellSeq g n γ t c 1 = cellOf g n (γ.support.getD (c 0) 0) := by
        simp [cellSeq]
      rw [h0, h1]
      have := cell_taxi_le_nat g n _ _ (B := 3 * K) (by exact_mod_cast hstart)
      omega
    · obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' j
      · -- cell (c a) → cell (t a)
        have ha : a ≤ m' := by omega
        have h1 : cellSeq g n γ t c (2 * a + 1) = cellOf g n (γ.support.getD (c a) 0) := by
          have e : (2 * a) % 2 = 0 := by omega
          have e' : 2 * a / 2 = a := by omega
          simp [cellSeq, e, e']
        have h2 : cellSeq g n γ t c (2 * a + 1 + 1) = cellOf g n (γ.support.getD (t a) 0) := by
          have e : (2 * a + 1) % 2 = 1 := by omega
          have e' : (2 * a + 1) / 2 = a := by omega
          simp [cellSeq, e, e']
        rw [h1, h2]
        have hd : abDist g n (γ.support.getD (c a) 0) (γ.support.getD (t a) 0) ≤ ((Hw + 1 : ℕ) : ℝ)
          := by
          push_cast; exact (hct a ha).le
        have := cell_taxi_le_nat g n _ _ hd
        omega
      · -- cell (t a) → cell (c (a + 1))
        have ha : a < m' := by omega
        have h1 : cellSeq g n γ t c (2 * a + 1 + 1) = cellOf g n (γ.support.getD (t a) 0) := by
          have e : (2 * a + 1) % 2 = 1 := by omega
          have e' : (2 * a + 1) / 2 = a := by omega
          simp [cellSeq, e, e']
        have h2 : cellSeq g n γ t c (2 * a + 1 + 1 + 1) = cellOf g n (γ.support.getD (c (a + 1)) 0)
          := by
          have e : (2 * a + 1 + 1) % 2 = 0 := by omega
          have e' : (2 * a + 1 + 1) / 2 = a + 1 := by omega
          simp [cellSeq, e, e']
        rw [h1, h2]
        have hd1 : abDist g n (γ.support.getD (t a) 0) (γ.support.getD (c a) 0) ≤ (Hw : ℝ) + 1 := by
          rw [abDist_comm]; exact (hct a ha.le).le
        have hd := MarksOnPathAux.abDist_triangle g n (γ.support.getD (t a) 0) (γ.support.getD (c
          a) 0)
          (γ.support.getD (c (a + 1)) 0)
        have hd2 : abDist g n (γ.support.getD (t a) 0) (γ.support.getD (c (a + 1)) 0) ≤
            ((Hw + 1 + 2 * K : ℕ) : ℝ) := by
          have := hcc a ha
          push_cast
          linarith
        have := cell_taxi_le_nat g n _ _ hd2
        omega
  obtain ⟨β, hβ, hmem⟩ := MarksOnPathAux.exists_walk_through (cellSeq g n γ t c)
    (by simp [cellSeq]) (2 * Hw + 6 * K + 4) (2 * m' + 2) hgap
  refine ⟨_, β, hβ, fun i hi => ⟨?_, ?_⟩⟩
  · have h := hmem (2 * i + 1) (by omega)
    have e : (2 * i) % 2 = 0 := by omega
    have e' : 2 * i / 2 = i := by omega
    simpa [cellSeq, e, e'] using h
  · have h := hmem (2 * i + 2) (by omega)
    have e : (2 * i + 1) % 2 = 1 := by omega
    have e' : (2 * i + 1) / 2 = i := by omega
    simpa [cellSeq, e, e'] using h

theorem c_strictMono_aux (m' : ℕ) (c : ℕ → ℕ) (hc : ∀ i, i < m' → c i < c (i + 1)) {i j : ℕ} (hij :
  i < j)
    (hj : j ≤ m') : c i < c j := by
  induction j, hij using Nat.le_induction with
  | base => exact hc i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (hc j (by omega))

/-- At most `cellConst g * n ^ 2` of the cuts of a simple path lie in one cell. -/
theorem c_cell_card (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (hγ : γ.IsPath)
  (m' : ℕ)
    (c : ℕ → ℕ) (hc : ∀ i, i < m' → c i < c (i + 1)) (hcl : c m' < γ.support.length) (z₀ : ℤ × ℤ) :
    ((((Finset.range (m' + 1)).filter fun i => cellOf g n (γ.support.getD (c i) 0) = z₀).card : ℕ)
      : ℝ) ≤
      MarksOnPathAux.cellConst g * (n : ℝ) ^ 2 := by
  classical
  set F := (Finset.range (m' + 1)).filter fun i => cellOf g n (γ.support.getD (c i) 0) = z₀ with hF
  have hlt : ∀ i, i ≤ m' → c i < γ.support.length := by
    intro i hi
    rcases hi.eq_or_lt with rfl | h
    · exact hcl
    · exact (c_strictMono_aux m' c hc h le_rfl).trans hcl
  have hinj : Set.InjOn (fun i => γ.support.getD (c i) 0) (F : Set ℕ) := by
    intro a ha b hb hab
    simp only [hF, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    have := MarksOnPathAux.getD_injOn hγ (hlt a (by omega)) (hlt b (by omega)) hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd this (c_strictMono_aux m' c hc h (by omega)).ne
    · exact h
    · exact absurd this.symm (c_strictMono_aux m' c hc h (by omega)).ne
  rw [← Finset.card_image_of_injOn hinj]
  apply MarksOnPathAux.card_le_of_same_cell g n z₀
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
  simp only [hF, Finset.mem_filter] at hi
  exact hi.2

/-- The number of marked cells on a short lattice walk is bounded by the maximum over such walks. -/
theorem marked_card_le (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (ω : Config) {y' : ℤ × ℤ}
    (β : grid.Walk 0 y') (L : ℕ) (hβ : β.length ≤ L) (X : ℝ) (hX : 0 ≤ X)
    (hmax : maxMarkedCells g n CK ω L ≤ ENNReal.ofReal X) (Z : Finset (ℤ × ℤ))
    (hZ : ∀ z ∈ Z, z ∈ β.support ∧ IsMarkedCell g n CK z ω) : (Z.card : ℝ) ≤ X := by
  classical
  have h1 : (∑ z₀ ∈ β.support.toFinset, if IsMarkedCell g n CK z₀ ω then (1 : ℝ≥0∞) else 0) ≤
      maxMarkedCells g n CK ω L := by
    unfold maxMarkedCells
    exact le_iSup_of_le y' (le_iSup_of_le β (le_iSup_of_le hβ (by convert le_rfl)))
  have h2 : (Z.card : ℝ≥0∞) ≤ ∑ z₀ ∈ β.support.toFinset, if IsMarkedCell g n CK z₀ ω then (1 :
    ℝ≥0∞) else 0 := by
    calc (Z.card : ℝ≥0∞) = ∑ z ∈ Z, (if IsMarkedCell g n CK z ω then (1 : ℝ≥0∞) else 0) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          simp [(hZ z hz).2]
      _ ≤ ∑ z₀ ∈ β.support.toFinset, if IsMarkedCell g n CK z₀ ω then (1 : ℝ≥0∞) else 0 := by
          apply Finset.sum_le_sum_of_subset
          intro z hz
          simpa using (hZ z hz).1
  have h3 : (Z.card : ℝ≥0∞) ≤ ENNReal.ofReal X := h2.trans (h1.trans hmax)
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hX] at h3
  exact h3

/-- On a short lattice walk the cut excess is finite and its tail sum is bounded, as real numbers.
-/
theorem tail_finite_and_sum_le {P : Measure Config} [IsProbabilityMeasure P] {g : RoadGeometry f}
  {n : ℕ+}
    (π : RoadPair P g n) (ap : AccessParams) (x : World π.U (Bool × ℤ)) (u : ℝ) (hu : 0 ≤
      u) {y' : ℤ × ℤ}
    (β : grid.Walk 0 y') (L : ℕ) (hβ : β.length ≤ L) (X : ℝ) (hX : 0 ≤ X)
    (hmax : maxCutExcessTail π ap x u L ≤ ENNReal.ofReal X) :
    (∀ z ∈ β.support, cutExcess π ap z x ≠ ⊤) ∧
      ∑ z ∈ β.support.toFinset,
        (if u < (cutExcess π ap z x).toReal then (cutExcess π ap z x).toReal else 0) ≤ X := by
  classical
  have h1 : (∑ z ∈ β.support.toFinset,
      if ENNReal.ofReal u < cutExcess π ap z x then cutExcess π ap z x else 0) ≤
      maxCutExcessTail π ap x u L := by
    unfold maxCutExcessTail
    exact le_iSup_of_le y' (le_iSup_of_le β (le_iSup_of_le hβ (by convert le_rfl)))
  have h2 := h1.trans hmax
  have hfin : (∑ z ∈ β.support.toFinset,
      if ENNReal.ofReal u < cutExcess π ap z x then cutExcess π ap z x else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have hz : ∀ z ∈ β.support, cutExcess π ap z x ≠ ⊤ := by
    intro z hz
    by_cases hlt : ENNReal.ofReal u < cutExcess π ap z x
    · have hmem : z ∈ β.support.toFinset := by simpa using hz
      have := Finset.single_le_sum (f := fun z =>
        if ENNReal.ofReal u < cutExcess π ap z x then cutExcess π ap z x else 0)
        (fun _ _ => zero_le) hmem
      simp only [hlt, ite_true] at this
      exact ne_top_of_le_ne_top hfin this
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (not_lt.1 hlt)
  refine ⟨hz, ?_⟩
  have hterm : ∀ z ∈ β.support.toFinset,
      (if ENNReal.ofReal u < cutExcess π ap z x then cutExcess π ap z x else 0) ≠ ⊤ := by
    intro z hzm
    have := hz z (by simpa using hzm)
    split_ifs <;> simp [this]
  have hreal : ∑ z ∈ β.support.toFinset,
      (if u < (cutExcess π ap z x).toReal then (cutExcess π ap z x).toReal else 0) =
      (∑ z ∈ β.support.toFinset,
        if ENNReal.ofReal u < cutExcess π ap z x then cutExcess π ap z x else 0).toReal := by
    rw [ENNReal.toReal_sum hterm]
    refine Finset.sum_congr rfl fun z hzm => ?_
    have hzt := hz z (by simpa using hzm)
    have hiff : ENNReal.ofReal u < cutExcess π ap z x ↔ u < (cutExcess π ap z x).toReal :=
      ENNReal.ofReal_lt_iff_lt_toReal hu hzt
    by_cases hlt : ENNReal.ofReal u < cutExcess π ap z x
    · simp [hlt, hiff.1 hlt]
    · have hlt' : ¬ u < (cutExcess π ap z x).toReal := fun h => hlt (hiff.2 h)
      simp [hlt, hlt']
  rw [hreal]
  exact ENNReal.toReal_le_of_le_ofReal hX h2

/-- Summing a nonnegative function along a map with bounded fibers. -/
theorem sum_le_mul_sum_of_fiber {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (w : ι →
  κ) (Z : Finset κ)
    (hw : ∀ i ∈ S, w i ∈ Z) (M : ℝ) (hM : ∀ z, ((S.filter (fun i => w i = z)).card : ℝ) ≤ M)
    (h : κ → ℝ) (hh : ∀ z, 0 ≤ h z) : ∑ i ∈ S, h (w i) ≤ M * ∑ z ∈ Z, h z := by
  rw [← Finset.sum_fiberwise_of_maps_to hw (fun i => h (w i)), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have : ∑ i ∈ S.filter (fun i => w i = z), h (w i) = ((S.filter (fun i => w i = z)).card : ℝ) * h
    z := by
    rw [Finset.sum_congr rfl (g := fun _ => h z) (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
    simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (hM z) (hh z)

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
