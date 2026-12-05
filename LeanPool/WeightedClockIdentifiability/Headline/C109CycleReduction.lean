/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.SharedRankOneCycles
public import LeanPool.WeightedClockIdentifiability.Headline.C109OrientationEnergy

/-! The all-length incidence-cycle and anchor reduction for C109 v0.4. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace C109CycleReduction

/-- Controlled channel labels, with three anchors and a separately indexed path. -/
abbrev Edge (P : Type*) := Fin 3 ⊕ P

variable {P : Type*}

/-- The sensor channel attached to the initial path vertex. -/
abbrev a : Edge P := .inl 0
/-- The sensor channel attached to the terminal path vertex. -/
abbrev b : Edge P := .inl 1
/-- The chord joining the initial and terminal path vertices. -/
abbrev c : Edge P := .inl 2
/-- Include a path edge in the full set of controlled channel labels. -/
abbrev path : P → Edge P := Sum.inr

/-- The two cycles in (14), in the order of that equation. -/
def cycle (s : Fin 2) (e : Edge P) : ℝ :=
  match e with
  | .inl i => if s = 0 then ![-1, 1, -1] i else ![0, 0, -1] i
  | .inr _ => if s = 0 then 0 else 1

variable [Fintype P]

/-- The scalar and per-edge rows of the two physical incidence cycles. -/
structure Equations (Z : Matrix (Edge P) (Edge P) ℝ) (h : Edge P → ℝ) : Prop where
  anchorDiff : h b = h a + h c
  pathSum : (∑ i, h (path i)) = h c
  anchorRow : ∀ e, Z e b * h b = Z e a * h a + Z e c * h c
  pathRow : ∀ e, (∑ i, Z e (path i) * h (path i)) = Z e c * h c

/-- The unpacked equations are exactly the shared homogeneous cycle stack. -/
theorem equations_iff_stack (Z : Matrix (Edge P) (Edge P) ℝ) (h : Edge P → ℝ) :
    Equations Z h ↔ CXS61.SharedRankOneCycles.cycleStack Z cycle *ᵥ h = 0 := by
  have h00 : dotProduct (cycle 0) h = -h a + h b - h c := by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, cycle, a, b, c, sub_eq_add_neg]
  have h10 : dotProduct (cycle 1) h = -h c + ∑ i, h (path i) := by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, cycle, c, path]
  have h01 (e : Edge P) : dotProduct (fun i ↦ Z e i * cycle 0 i) h =
      -(Z e a * h a) + Z e b * h b - Z e c * h c := by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, cycle, a, b, c,
      sub_eq_add_neg]
  have h11 (e : Edge P) : dotProduct (fun i ↦ Z e i * cycle 1 i) h =
      -(Z e c * h c) + ∑ i, Z e (path i) * h (path i) := by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, cycle, c, path]
  constructor
  · intro he
    funext ⟨s, row⟩
    fin_cases s
    · rcases row with _ | e
      · change dotProduct (cycle 0) h = 0
        rw [h00, he.anchorDiff]
        ring
      · change dotProduct (fun i ↦ Z e i * cycle 0 i) h = 0
        rw [h01, he.anchorRow]
        ring
    · rcases row with _ | e
      · change dotProduct (cycle 1) h = 0
        rw [h10, he.pathSum, neg_add_cancel]
      · change dotProduct (fun i ↦ Z e i * cycle 1 i) h = 0
        rw [h11, he.pathRow, neg_add_cancel]
  · intro he
    have hA := congrFun he (0, Sum.inl ())
    have hP := congrFun he (1, Sum.inl ())
    have hAr (e : Edge P) := congrFun he (0, Sum.inr e)
    have hPr (e : Edge P) := congrFun he (1, Sum.inr e)
    change dotProduct (cycle 0) h = 0 at hA
    change dotProduct (cycle 1) h = 0 at hP
    rw [h00] at hA
    rw [h10] at hP
    refine ⟨by linarith only [hA], by linarith only [hP], ?_, ?_⟩
    · intro e
      have hh := hAr e
      change dotProduct (fun i ↦ Z e i * cycle 0 i) h = 0 at hh
      rw [h01] at hh
      linarith only [hh]
    · intro e
      have hh := hPr e
      change dotProduct (fun i ↦ Z e i * cycle 1 i) h = 0 at hh
      rw [h11] at hh
      linarith only [hh]

/-- The incidence factorization gives the two equations independently of the
dimension of the exterior hidden block. -/
theorem physical_equations {H : Type*} [Fintype H]
    (U : Matrix H (Edge P) ℝ) (C : Matrix (Edge P) H ℝ) (q : H → ℝ)
    (B : Matrix (Edge P) (Edge P) ℝ) (j h : Edge P → ℝ)
    (hB : B = C * U) (hh : h = q ᵥ* U)
    (hj : ∀ i, j i ≠ 0) (hhNZ : ∀ i, h i ≠ 0)
    (hcycles : ∀ s, U *ᵥ cycle s = 0) :
    Equations (CXS61.SharedRankOneCycles.normalizedEntries B j h) h := by
  classical
  exact (equations_iff_stack _ _).mpr
    (CXS61.SharedRankOneCycles.physical_cycle_kernel U C q B j h cycle hB hh hj hhNZ hcycles)

omit [Fintype P] in
/-- Actual spoke and chord rows give (B2) after any common right multiplication. -/
theorem anchor_rate_row {H J : Type*} [Fintype H] [DecidableEq H]
    (D : Matrix (Edge P) H ℝ) (M : Matrix H J ℝ) (u v : H)
    (s₁ s₂ k₁₂ k₂₁ : ℝ) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (ha : ∀ x, D a x = if x = u then s₁ else 0)
    (hb : ∀ x, D b x = if x = v then s₂ else 0)
    (hc : ∀ x, D c x = -(if x = u then k₁₂ else 0) + (if x = v then k₂₁ else 0))
    (e : J) :
    (D * M) c e = -(k₁₂ / s₁) * (D * M) a e + (k₂₁ / s₂) * (D * M) b e := by
  simp only [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have h₁ : (if x = u then k₁₂ else 0) = (k₁₂ / s₁) * (if x = u then s₁ else 0) := by
    by_cases h : x = u <;> simp [h, hs₁]
  have h₂ : (if x = v then k₂₁ else 0) = (k₂₁ / s₂) * (if x = v then s₂ else 0) := by
    by_cases h : x = v <;> simp [h, hs₂]
  rw [ha, hb, hc, h₁, h₂]
  ring

/-- Equation (B1) for all rows, including the mixed row of any path edge. -/
theorem normalized_anchor_row {Z : Matrix (Edge P) (Edge P) ℝ} {h : Edge P → ℝ}
    (he : Equations Z h) (ha : h a ≠ 0) (e : Edge P) :
    (Z e b - Z e c) * (h b / h a) + Z e c - Z e a = 0 := by
  field_simp
  linear_combination he.anchorRow e - Z e c * he.anchorDiff

/-- Multiply each observation-normalized entry by its signal, then the
physical rate-row equation becomes the mixed-edge condition (B3). -/
theorem normalized_mixed_row (B : Matrix (Edge P) (Edge P) ℝ)
    (j h : Edge P → ℝ) (u v : ℝ) (e : Edge P)
    (he : Equations (CXS61.SharedRankOneCycles.normalizedEntries B j h) h)
    (hj : ∀ i, j i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (hrow : B c e = -u * B a e + v * B b e) :
    let Z := CXS61.SharedRankOneCycles.normalizedEntries B j h
    let r := h b / h a
    (j c * h c) * Z c e / (r - 1) + u * (j a * h a) * Z a e -
      v * (j b * h b) * Z b e / r = 0 := by
  have hdiff : h b / h a - 1 = h c / h a := by
    field_simp [hh a]
    linear_combination he.anchorDiff
  dsimp only [CXS61.SharedRankOneCycles.normalizedEntries]
  rw [hdiff]
  field_simp [hj, hh]
  linear_combination h a * hrow

/-- A nonzero anchor pivot fixes the two anchor components from the homogeneous
scale `h a`. The input is the surviving anchor equation at normalized scale. -/
theorem anchor_scale {Z : Matrix (Edge P) (Edge P) ℝ} {h : Edge P → ℝ}
    (he : Equations Z h) (r : ℝ) (p : Edge P)
    (hp : Z p b - Z p c ≠ 0)
    (hr : (Z p b - Z p c) * r + Z p c - Z p a = 0) :
    h b = h a * r ∧ h c = h a * (r - 1) := by
  have heq : (Z p b - Z p c) * (h b - h a * r) = 0 := by
    linear_combination he.anchorRow p - Z p c * he.anchorDiff - h a * hr
  have hb : h b = h a * r := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hp)
  refine ⟨hb, ?_⟩
  linear_combination hb - he.anchorDiff

/-- The physical cycle rows in (B.8) yield all three reduced equations (B.11),
with the exact homogeneous scale. -/
theorem reduced_path_system [DecidableEq P] {Z : Matrix (Edge P) (Edge P) ℝ}
    {h : Edge P → ℝ} (he : Equations Z h)
    (swap : P → P → Prop) [DecidableRel swap] (v d : P → ℝ)
    (r κ γ : ℝ) (hκ : κ ≠ 0) (hs : h c = h a * (r - 1))
    (hA : ∀ i, Z a (path i) = κ * v i)
    (hC : ∀ i, Z (path i) c = γ)
    (hP : ∀ i j, Z (path i) (path j) =
      v j + (if j = i then d i else 0) + C109OrientationEnergy.swapEntry swap v i j) :
    let s := r - 1
    let L := Z a c * s / κ
    let c₀ := γ * s - L
    (∑ i, h (path i)) = h a * s ∧
      (∑ i, v i * h (path i)) = h a * L ∧
      ∀ i, d i * h (path i) +
        (∑ j, C109OrientationEnergy.swapEntry swap v i j * h (path j)) = h a * c₀ := by
  have hmoment : (∑ i, v i * h (path i)) = h a * (Z a c * (r - 1) / κ) := by
    have hh := he.pathRow a
    simp only [hA, mul_assoc, ← Finset.mul_sum, hs] at hh
    field_simp
    linear_combination hh
  refine ⟨he.pathSum.trans hs, hmoment, ?_⟩
  intro i
  have hi := he.pathRow (path i)
  simp only [hP, add_mul, Finset.sum_add_distrib, hC, hs] at hi
  have hd : (∑ j, (if j = i then d i else 0) * h (path j)) = d i * h (path i) := by
    classical
    simp [ite_mul]
  rw [hd, hmoment] at hi
  linear_combination hi

end C109CycleReduction

end
