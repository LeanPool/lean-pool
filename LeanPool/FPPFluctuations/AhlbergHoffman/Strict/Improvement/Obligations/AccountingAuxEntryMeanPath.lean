/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxEntryMeanBasic

/-!
# The pathwise comparison of the entry and exit terms with the corner gauges

Source: Part V, Section 7.2. Entry and exit are the signed excesses along the bottom or left and the
top or right
sides of the box, between the corners and the crossings with the endpoint roads, corrected by the
gauges of the endpoint
roads. Writing each signed excess as a corrected cost plus a difference of gauges, the entry and
exit terms are the
corner gauge difference `ψ_{A-top}(q_z) - ψ_{A-bot}(p_z)` plus at most six terms, each bounded by
the local variable
of `costBounds` (corrected side costs and gauge differences at common vertices). This file is purely
deterministic:
the bounds enter as the hypotheses `CostBd`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

namespace AccountingAux

namespace EntryMean

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The conclusion of `costBounds` in one world, with the bound `B`: the corrected costs inside a
window and the gauge
differences at common vertices are at most `B`. -/
structure CostBd (π : RoadPair P g n) (T : Finset (RoadCopy (Bool × ℤ))) (z : ℤ × ℤ) (h : ℤ)
    (w : World π.U (Bool × ℤ)) (B : ℝ) : Prop where
  corr : ∀ c ∈ T, ∀ u u' : ℝ,
    winLo z h c ≤ (copyWalk π c w).val.2 u → (copyWalk π c w).val.2 u ≤ winHi z h c →
    winLo z h c ≤ (copyWalk π c w).val.2 u' → (copyWalk π c w).val.2 u' ≤ winHi z h c →
    |correctedCost π c w u u'| ≤ B
  switch : ∀ c ∈ T, ∀ c' ∈ T, ∀ u u' : ℝ,
    winLo z h c ≤ (copyWalk π c w).val.2 u → (copyWalk π c w).val.2 u ≤ winHi z h c →
    winLo z h c' ≤ (copyWalk π c' w).val.2 u' → (copyWalk π c' w).val.2 u' ≤ winHi z h c' →
    walkPoint (copyWalk π c w) u = walkPoint (copyWalk π c' w) u' →
    |gaugeAt π c w u - gaugeAt π c' w u'| ≤ B

@[simp] theorem gridRoad_isB (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (ℓ : Bool × ℤ) :
    (gridRoad g n φ ℓ).isB = ℓ.1 := by
  rcases ℓ with ⟨b, k⟩
  cases b <;> simp [gridRoad]

theorem walkPoint_eq_of_vertex_eq (p q : ParametrizedWalk) {a b : ℤ} (h : p.val.1 a = q.val.1 b) :
    walkPoint p (a : ℝ) = walkPoint q (b : ℝ) := by
  rw [GridCornerPotentialMeanAux.walkPoint_intCast, GridCornerPotentialMeanAux.walkPoint_intCast, h]

/-- The occurrence of a crossing lies in the window, in the integer form of the longitudinal
condition.
-/
theorem occ_mem_window' (g : RoadGeometry f) (z : ℤ × ℤ) (h : ℤ) {Λ : Type} (c : RoadCopy Λ) {t : ℝ}
{i : ℤ}
    (hr : |t - (i : ℝ)| ≤ 6 * ((g.s : ℝ) / 1000))
    (hi : |i - longitudinal c.isB z| ≤ h) :
    winLo z h c ≤ t ∧ t ≤ winHi z h c :=
  occ_mem_window g z h c hr (by exact_mod_cast hi)

section Sides

variable (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (w : World π.U (Bool × ℤ))
  (T : Finset (RoadCopy (Bool × ℤ))) (h : ℤ) (B : ℝ)

/-- The entry term along an `A`-road bottom side is the corner gauge `-ψ_{A-bot}(p_z)` up to two
terms.
-/
theorem entry_bound_true (hS : h = ((S / 2 : ℕ) : ℤ)) {ℓ : Bool × ℤ} (hℓ1 : ℓ.1 = true)
    (hℓ : |ℓ.2 - transverse ℓ.1 z| ≤ h)
    (hCB : CostBd π T z h w B)
    (hA : gridRoad g n 0 (false, z.2 - h) ∈ T) (hW : gridRoad g n 0 ℓ ∈ T)
    (hp : GridSpec π (z.1 - h) (z.2 - h) w) (he : GridSpec π ℓ.2 (z.2 - h) w) :
    |entryTerm π S z ℓ w + cornerGauge π (z.1 - h) (z.2 - h) w| ≤ 2 * B := by
  subst hS
  obtain ⟨pa, pb, hpc, hpv, hpA, hpB⟩ := hp
  obtain ⟨ea, eb, hec, hev, heA, heB⟩ := he
  rw [entryTerm_true π S z w hℓ1 hpc hec, cornerGauge_of_some π w hpc]
  have hℓ' : |ℓ.2 - z.1| ≤ ((S / 2 : ℕ) : ℤ) := by
    simpa [transverse, hℓ1] using hℓ
  have hℓeq : ℓ = (true, ℓ.2) := Prod.ext hℓ1 rfl
  rw [← hℓeq] at hev heB
  have wp := occ_mem_window' g z ((S / 2 : ℕ) : ℤ)
    (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) hpA
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; rw [abs_le]; omega)
  have we := occ_mem_window' g z ((S / 2 : ℕ) : ℤ)
    (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) heA
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; exact hℓ')
  have we' := occ_mem_window' g z ((S / 2 : ℕ) : ℤ) (gridRoad g n 0 ℓ) heB
    (by simp only [gridRoad_isB, longitudinal, hℓ1, Bool.cond_true]; rw [abs_le]; omega)
  have h1 := hCB.corr _ hA pa ea wp.1 wp.2 we.1 we.2
  have h2 := hCB.switch _ hA _ hW ea eb we.1 we.2 we'.1 we'.2
    (walkPoint_eq_of_vertex_eq _ _ hev.symm)
  unfold correctedCost at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The entry term along a `B`-road left side is the corner gauge `-ψ_{A-bot}(p_z)` up to three
terms.
-/
theorem entry_bound_false (hS : h = ((S / 2 : ℕ) : ℤ)) {ℓ : Bool × ℤ} (hℓ1 : ℓ.1 = false)
    (hℓ : |ℓ.2 - transverse ℓ.1 z| ≤ h)
    (hCB : CostBd π T z h w B)
    (hA : gridRoad g n 0 (false, z.2 - h) ∈ T) (hBl : gridRoad g n 0 (true, z.1 - h) ∈ T)
    (hW : gridRoad g n 0 ℓ ∈ T)
    (hp : GridSpec π (z.1 - h) (z.2 - h) w) (he : GridSpec π (z.1 - h) ℓ.2 w) :
    |entryTerm π S z ℓ w + cornerGauge π (z.1 - h) (z.2 - h) w| ≤ 3 * B := by
  subst hS
  obtain ⟨pa, pb, hpc, hpv, hpA, hpB⟩ := hp
  obtain ⟨ea, eb, hec, hev, heA, heB⟩ := he
  rw [entryTerm_false π S z w hℓ1 hpc hec, cornerGauge_of_some π w hpc]
  have hℓ' : |ℓ.2 - z.2| ≤ ((S / 2 : ℕ) : ℤ) := by
    simpa [transverse, hℓ1] using hℓ
  have hℓeq : ℓ = (false, ℓ.2) := Prod.ext hℓ1 rfl
  have wpA := occ_mem_window' g z ((S / 2 : ℕ) : ℤ) (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) :
  ℤ))) hpA
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; rw [abs_le]; omega)
  have wpB := occ_mem_window' g z ((S / 2 : ℕ) : ℤ)
    (gridRoad g n 0 (true, z.1 - ((S / 2 : ℕ) : ℤ))) hpB
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_true]; rw [abs_le]; omega)
  have weB := occ_mem_window' g z ((S / 2 : ℕ) : ℤ)
    (gridRoad g n 0 (true, z.1 - ((S / 2 : ℕ) : ℤ))) heB
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_true]; exact hℓ')
  have weA := occ_mem_window' g z ((S / 2 : ℕ) : ℤ) (gridRoad g n 0 (false, ℓ.2)) heA
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; rw [abs_le]; omega)
  rw [← hℓeq] at weA
  have h1 := hCB.corr _ hBl pb eb wpB.1 wpB.2 weB.1 weB.2
  have h2 := hCB.switch _ hBl _ hW eb ea weB.1 weB.2 weA.1 weA.2
    (walkPoint_eq_of_vertex_eq _ _ (by rw [← hℓeq] at hev; exact hev))
  have h3 := hCB.switch _ hA _ hBl pa pb wpA.1 wpA.2 wpB.1 wpB.2
    (walkPoint_eq_of_vertex_eq _ _ hpv.symm)
  unfold correctedCost at h1
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The exit term along an `A`-road top side is the corner gauge `ψ_{A-top}(q_z)` up to two terms.
-/
theorem exit_bound_true (hS : h = ((S / 2 : ℕ) : ℤ)) {ℓ' : Bool × ℤ} (hℓ1 : ℓ'.1 = true)
    (hℓ : |ℓ'.2 - transverse ℓ'.1 z| ≤ h)
    (hCB : CostBd π T z h w B)
    (hA : gridRoad g n 0 (false, z.2 + h) ∈ T) (hW : gridRoad g n 0 ℓ' ∈ T)
    (he : GridSpec π ℓ'.2 (z.2 + h) w) (hq : GridSpec π (z.1 + h) (z.2 + h) w) :
    |exitTerm π S z ℓ' w - cornerGauge π (z.1 + h) (z.2 + h) w| ≤ 2 * B := by
  subst hS
  obtain ⟨qa, qb, hqc, hqv, hqA, hqB⟩ := hq
  obtain ⟨ea, eb, hec, hev, heA, heB⟩ := he
  rw [exitTerm_true π S z w hℓ1 hec hqc, cornerGauge_of_some π w hqc]
  have hℓ' : |ℓ'.2 - z.1| ≤ ((S / 2 : ℕ) : ℤ) := by
    simpa [transverse, hℓ1] using hℓ
  have hℓeq : ℓ' = (true, ℓ'.2) := Prod.ext hℓ1 rfl
  rw [← hℓeq] at hev heB
  have wq := occ_mem_window' g z ((S / 2 : ℕ) : ℤ)
    (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) hqA
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; rw [abs_le]; omega)
  have we := occ_mem_window' g z ((S / 2 : ℕ) : ℤ)
    (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) heA
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; exact hℓ')
  have we' := occ_mem_window' g z ((S / 2 : ℕ) : ℤ) (gridRoad g n 0 ℓ') heB
    (by simp only [gridRoad_isB, longitudinal, hℓ1, Bool.cond_true]; rw [abs_le]; omega)
  have h1 := hCB.corr _ hA ea qa we.1 we.2 wq.1 wq.2
  have h2 := hCB.switch _ hW _ hA eb ea we'.1 we'.2 we.1 we.2
    (walkPoint_eq_of_vertex_eq _ _ hev)
  unfold correctedCost at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The exit term along a `B`-road right side is the corner gauge `ψ_{A-top}(q_z)` up to three
terms.
-/
theorem exit_bound_false (hS : h = ((S / 2 : ℕ) : ℤ)) {ℓ' : Bool × ℤ} (hℓ1 : ℓ'.1 = false)
    (hℓ : |ℓ'.2 - transverse ℓ'.1 z| ≤ h)
    (hCB : CostBd π T z h w B)
    (hA : gridRoad g n 0 (false, z.2 + h) ∈ T) (hBr : gridRoad g n 0 (true, z.1 + h) ∈ T)
    (hW : gridRoad g n 0 ℓ' ∈ T)
    (he : GridSpec π (z.1 + h) ℓ'.2 w) (hq : GridSpec π (z.1 + h) (z.2 + h) w) :
    |exitTerm π S z ℓ' w - cornerGauge π (z.1 + h) (z.2 + h) w| ≤ 3 * B := by
  subst hS
  obtain ⟨qa, qb, hqc, hqv, hqA, hqB⟩ := hq
  obtain ⟨ea, eb, hec, hev, heA, heB⟩ := he
  rw [exitTerm_false π S z w hℓ1 hec hqc, cornerGauge_of_some π w hqc]
  have hℓ' : |ℓ'.2 - z.2| ≤ ((S / 2 : ℕ) : ℤ) := by
    simpa [transverse, hℓ1] using hℓ
  have hℓeq : ℓ' = (false, ℓ'.2) := Prod.ext hℓ1 rfl
  have wqA := occ_mem_window' g z ((S / 2 : ℕ) : ℤ) (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) :
  ℤ))) hqA
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; rw [abs_le]; omega)
  have wqB := occ_mem_window' g z ((S / 2 : ℕ) : ℤ)
    (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) hqB
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_true]; rw [abs_le]; omega)
  have weB := occ_mem_window' g z ((S / 2 : ℕ) : ℤ)
    (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) heB
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_true]; exact hℓ')
  have weA := occ_mem_window' g z ((S / 2 : ℕ) : ℤ) (gridRoad g n 0 (false, ℓ'.2)) heA
    (by simp only [gridRoad_isB, longitudinal, Bool.cond_false]; rw [abs_le]; omega)
  rw [← hℓeq] at weA
  have h1 := hCB.corr _ hBr eb qb weB.1 weB.2 wqB.1 wqB.2
  have h2 := hCB.switch _ hW _ hBr ea eb weA.1 weA.2 weB.1 weB.2
    (walkPoint_eq_of_vertex_eq _ _ (by rw [← hℓeq] at hev; exact hev.symm))
  have h3 := hCB.switch _ hBr _ hA qb qa wqB.1 wqB.2 wqA.1 wqA.2
    (walkPoint_eq_of_vertex_eq _ _ hqv)
  unfold correctedCost at h1
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Sides

/-- The entry and exit terms differ from the corner gauge difference by at most six terms bounded by
`B`.
-/
theorem entryExit_sub_cornerDiff_le (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (ℓ ℓ' : Bool × ℤ)
    (w : World π.U (Bool × ℤ)) (T : Finset (RoadCopy (Bool × ℤ))) (B : ℝ) (h : ℤ)
    (hS : h = ((S / 2 : ℕ) : ℤ))
    (hℓ : |ℓ.2 - transverse ℓ.1 z| ≤ h) (hℓ' : |ℓ'.2 - transverse ℓ'.1 z| ≤ h)
    (hCB : CostBd π T z h w B)
    (hT : ∀ ℓ'' ∈ ({(false, z.2 - h), (false, z.2 + h), (true, z.1 - h), (true, z.1 + h), ℓ, ℓ'} :
      Finset (Bool × ℤ)), gridRoad g n 0 ℓ'' ∈ T)
    (hp : GridSpec π (z.1 - h) (z.2 - h) w) (hq : GridSpec π (z.1 + h) (z.2 + h) w)
    (he₁ : GridSpec π ℓ.2 (z.2 - h) w) (he₂ : GridSpec π (z.1 - h) ℓ.2 w)
    (he₃ : GridSpec π ℓ'.2 (z.2 + h) w) (he₄ : GridSpec π (z.1 + h) ℓ'.2 w) :
    |entryTerm π S z ℓ w + exitTerm π S z ℓ' w - cornerDiff π S z w| ≤ 6 * B := by
  have hA₁ : gridRoad g n 0 (false, z.2 - h) ∈ T := hT _ (by simp)
  have hA₂ : gridRoad g n 0 (false, z.2 + h) ∈ T := hT _ (by simp)
  have hB₁ : gridRoad g n 0 (true, z.1 - h) ∈ T := hT _ (by simp)
  have hB₂ : gridRoad g n 0 (true, z.1 + h) ∈ T := hT _ (by simp)
  have hW : gridRoad g n 0 ℓ ∈ T := hT _ (by simp)
  have hW' : gridRoad g n 0 ℓ' ∈ T := hT _ (by simp)
  have hen : |entryTerm π S z ℓ w + cornerGauge π (z.1 - h) (z.2 - h) w| ≤ 3 * B := by
    cases hℓ1 : ℓ.1
    · exact entry_bound_false π S z w T h B hS hℓ1 hℓ hCB hA₁ hB₁ hW hp he₂
    · have := entry_bound_true π S z w T h B hS hℓ1 hℓ hCB hA₁ hW hp he₁
      linarith [abs_nonneg (entryTerm π S z ℓ w + cornerGauge π (z.1 - h) (z.2 - h) w)]
  have hex : |exitTerm π S z ℓ' w - cornerGauge π (z.1 + h) (z.2 + h) w| ≤ 3 * B := by
    cases hℓ1 : ℓ'.1
    · exact exit_bound_false π S z w T h B hS hℓ1 hℓ' hCB hA₂ hB₂ hW' he₄ hq
    · have := exit_bound_true π S z w T h B hS hℓ1 hℓ' hCB hA₂ hW' he₃ hq
      linarith [abs_nonneg (exitTerm π S z ℓ' w - cornerGauge π (z.1 + h) (z.2 + h) w)]
  have e : entryTerm π S z ℓ w + exitTerm π S z ℓ' w -
      (cornerGauge π (z.1 + h) (z.2 + h) w - cornerGauge π (z.1 - h) (z.2 - h) w) =
      (entryTerm π S z ℓ w + cornerGauge π (z.1 - h) (z.2 - h) w) +
        (exitTerm π S z ℓ' w - cornerGauge π (z.1 + h) (z.2 + h) w) := by ring
  unfold cornerDiff
  rw [← hS, e]
  calc _ ≤ |entryTerm π S z ℓ w + cornerGauge π (z.1 - h) (z.2 - h) w| +
        |exitTerm π S z ℓ' w - cornerGauge π (z.1 + h) (z.2 + h) w| := abs_add_le _ _
    _ ≤ 3 * B + 3 * B := add_le_add hen hex
    _ = 6 * B := by ring

end EntryMean

end AccountingAux

end AhlbergHoffman.Strict.Improvement
