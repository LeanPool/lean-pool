/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Tactic.Linarith

/-! Intrinsic deck displacement for a compact metric orbit quotient. -/

@[expose] public section

namespace A62U5.Deck
open Set Metric
noncomputable section
variable {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
  [IsIsometricSMul Γ X] [ProperlyDiscontinuousSMul Γ X]

omit [IsIsometricSMul Γ X] in
/-- Proper discontinuity and torsion-freeness force a free action. -/
theorem stabilizer_trivial [IsMulTorsionFree Γ] (g : Γ) (x : X) (h : g • x = x) : g = 1 := by
  let s := MulAction.stabilizer Γ x
  have : Finite s := ProperlyDiscontinuousSMul.finite_stabilizer x
  let u : s := ⟨g, h⟩
  exact (s.subtype.isOfFinOrder (isOfFinOrder_of_finite u)).eq_one'

private theorem common_lower {I : Type*} (t : Finset I) (r : I → ℝ) (h : ∀ i, 0 < r i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i ∈ t, d ≤ r i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert a t _ ih =>
    obtain ⟨d,hd,H⟩ := ih
    refine ⟨min d (r a), lt_min hd (h a), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (H i hi)

/-- One positive displacement bound, independent of both the nonidentity
element and the point. Compactness is of the actual orbit quotient, not of X. -/
theorem uniform_gap [LocallyCompactSpace X] [IsMulTorsionFree Γ]
    [CompactSpace (Quotient (MulAction.orbitRel Γ X))] :
    ∃ ε : ℝ, 0<ε ∧ ∀ g : Γ, g≠1 → ∀ x : X, ε ≤ dist x (g • x) := by
  classical
  have localGap (x : X) : ∃ r : ℝ, 0<r ∧ ∀ y ∈ ball x r, ∀ g : Γ, g≠1 → r ≤ dist y (g • y) := by
    obtain ⟨U,hU,HU⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ x
    obtain ⟨s,hs,HS⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨s/2,by linarith,?_⟩
    intro y hy g hg
    by_contra! h
    have hy' : dist y x < s/2 := hy
    have hgy : dist (g • y) x < s := by
      have H := dist_triangle (g • y) y x
      rw [dist_comm (g • y) y] at H
      linarith
    exact hg (stabilizer_trivial g x (HU g
      ⟨g • y, ⟨y,HS (show dist y x < s by linarith),rfl⟩,HS hgy⟩))
  choose r pos H using localGap
  let q := Quotient.mk (MulAction.orbitRel Γ X)
  let U (x : X) := q '' ball x (r x)
  have opens (i : X) : IsOpen (U i) := isOpenMap_quotient_mk'_mul _ isOpen_ball
  have cover : univ ⊆ ⋃ i, U i := by
    rintro ⟨x⟩ _
    exact mem_iUnion.mpr ⟨x,⟨x,mem_ball_self (pos x),rfl⟩⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U opens cover
  obtain ⟨d,hd,Hd⟩ := common_lower t r pos
  refine ⟨d,hd,?_⟩
  intro g hg x
  obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (ht (mem_univ (q x)))
  obtain ⟨y,hy,hxy⟩ := hh
  obtain ⟨k,hk⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact
    hxy.symm))
  have hne : k⁻¹ * g * k ≠ 1 := by
    intro hh
    have e := congrArg (fun a => k*a*k⁻¹) hh
    apply hg
    simpa [mul_assoc] using e
  apply (Hd i hi).trans
  have h := H i y hy (k⁻¹*g*k) hne
  rw [←dist_smul k,smul_smul] at h
  simpa [mul_assoc,←hk,mul_smul] using h

omit [IsIsometricSMul Γ X] in
/-- A proper discontinuity bound on closed balls also derives countability
of the deck group rather than requiring it as a separate hypothesis. -/
theorem countable_of_proper [ProperSpace X] (x : X) : Countable Γ := by
  let S (n : ℕ) := {g : Γ | ((g • ·) '' ({x} : Set X) ∩ closedBall x (n : ℝ)).Nonempty}
  have hS (n : ℕ) : (S n).Finite := finite_disjoint_inter_image isCompact_singleton
    (isCompact_closedBall _ _)
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion (fun n => (hS n).countable)).mono ?_
  intro g _
  obtain ⟨n,hn⟩ := exists_nat_ge (dist (g • x) x)
  exact mem_iUnion.mpr ⟨n,⟨g • x,⟨x,by simp,rfl⟩,hn⟩⟩

end
end A62U5.Deck
