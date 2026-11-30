/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TurningArcSections
public import LeanPool.Hilbert16.Proof.Geometry.LowBandEndpoints
public import LeanPool.Hilbert16.Proof.Geometry.RSignBands

/-! Endpoint heights of the explicit extreme-band arcs, once component membership
has been established. Source: §2.1, lines 179–193; §2.3, line 220.
DAG node: `G04B_TurningArcEndpoints`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- A top arc which is a whole edge has two last-row endpoints. All endpoint
heights are at least the last row by closure; vertex classification gives the
reverse bound. Source: §2.1, lines 179–193; §2.3, line 220. -/
theorem topTurningArc_endpoints (s : ℕ) (hs : 2 ≤ s) (i : Fin s)
    (hE : IsComponentEdge s .B (topTurningArc s hs i)) :
    ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
      closure (topTurningArc s hs i) \ topTurningArc s hs i = {p,q} ∧
      p.2 = level s ⟨2*s-1, by omega⟩ ∧ q.2 = level s ⟨2*s-1, by omega⟩ := by
  obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
  obtain ⟨p,q,hpq,hpV,hqV,hend⟩ := openEdge_endpoints_of_geometry s g _ hE.1
  have hbound : closure (topTurningArc s hs i) ⊆
      {z | level s ⟨2*s-1, by omega⟩ ≤ z.2} :=
    closure_minimal (fun z hz ↦ hz.2.2.le) (isClosed_le continuous_const continuous_snd)
  have hheight (z : ℝ × ℝ) (hzV : z ∈ vertices s)
      (hzcl : z ∈ closure (topTurningArc s hs i)) :
      z.2 = level s ⟨2*s-1, by omega⟩ := by
    have hlo : level s ⟨2*s-1, by omega⟩ ≤ z.2 := hbound hzcl
    have hlev := (heightControl s hs).2.2.2.2.2.2.1 ⟨2*s-1, by omega⟩
    have hc : C z ≠ 0 := by
      dsimp [C, bottomLevel]
      linarith [hlev.1]
    rcases hzV.2 with hab | hac | hbc
    · obtain ⟨j,k,rfl⟩ := (g.upper_iff z).mp hab
      exact le_antisymm ((heightControl s hs).2.2.2.2.2.2.2.1.monotone
        (show j ≤ (⟨2*s-1, by omega⟩ : Fin (2*s)) from by
          change j.val ≤ 2*s-1; omega)) hlo
    · exact (hc hac.2).elim
    · exact (hc hbc.2).elim
  exact ⟨p,q,hpq,hpV,hqV,hend,
    hheight p hpV (hend.symm ▸ (show p ∈ ({p,q} : Set _) from by simp)).1,
    hheight q hqV (hend.symm ▸ (show q ∈ ({p,q} : Set _) from by simp)).1⟩

/-- Valley endpoints cannot be bottom tips: the whole window has |x|≤1 whereas
the tips have |x|>1. The existing low-edge classification then gives two first-row
endpoints. Source: §2.1, lines 179–193; §2.3, line 220. -/
theorem valleyTurningArc_endpoints (s : ℕ) (hs : 2 ≤ s) (i : Fin (s - 1))
    (hE : IsComponentEdge s .B (valleyTurningArc s hs i)) :
    ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
      closure (valleyTurningArc s hs i) \ valleyTurningArc s hs i = {p,q} ∧
      p.2 = level s ⟨0, by omega⟩ ∧ q.2 = level s ⟨0, by omega⟩ := by
  rcases lowBEdge_endpoints s hs _ hE (fun p hp ↦ hp.2.2) with h | h
  · exact h
  obtain ⟨p,q,_,_,_,hend,hpy,_⟩ := h
  have hpcl : p ∈ closure (valleyTurningArc s hs i) :=
    (hend.symm ▸ (show p ∈ ({p,q} : Set _) from by simp)).1
  have hbound : closure (valleyTurningArc s hs i) ⊆ {z | z.1 ∈ Icc (-1 : ℝ) 1} := by
    apply closure_minimal _ (isClosed_Icc.preimage continuous_fst)
    intro z hz
    exact ⟨(Real.neg_one_le_cos _).trans hz.1.1.le,
      hz.1.2.le.trans (Real.cos_le_one _)⟩
  have hzero : closure (valleyTurningArc s hs i) ⊆ {z | B s z = 0} :=
    closure_minimal hE.2.2 (isClosed_eq (continuous_componentValue s .B) continuous_const)
  obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
  have htip := (g.bottom_iff p).mp ⟨hzero hpcl, by simp [C, hpy]⟩
  have hx := hbound hpcl
  rcases htip with rfl | rfl <;> dsimp at hx <;>
    linarith [g.halfWidth_gt_one, hx.1, hx.2]

/-- An exterior arc cannot have two first-row endpoints: both would be the same
root on the same exterior monotone branch. Hence exactly one endpoint is a bottom
tip. Source: §2.1, lines 179–193; §2.3, line 220. -/
theorem outerTurningArc_endpoints (s : ℕ) (hs : 2 ≤ s) (i : Fin 2)
    (hE : IsComponentEdge s .B (outerTurningArc s hs i)) :
    ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
      closure (outerTurningArc s hs i) \ outerTurningArc s hs i = {p,q} ∧
      p.2 = bottomLevel ∧ q.2 = level s ⟨0, by omega⟩ := by
  rcases lowBEdge_endpoints s hs _ hE (fun p hp ↦ hp.2.2) with h | h
  · obtain ⟨p,q,hpq,_,_,hend,hpy,hqy⟩ := h
    have hpcl : p ∈ closure (outerTurningArc s hs i) :=
      (hend.symm ▸ (show p ∈ ({p,q} : Set _) from by simp)).1
    have hqcl : q ∈ closure (outerTurningArc s hs i) :=
      (hend.symm ▸ (show q ∈ ({p,q} : Set _) from by simp)).1
    have hzero : closure (outerTurningArc s hs i) ⊆ {z | B s z = 0} :=
      closure_minimal hE.2.2 (isClosed_eq (continuous_componentValue s .B) continuous_const)
    let u := 1-H s (level s ⟨0, by omega⟩)
    have hu : u ∈ Ioo (0 : ℝ) (1/4) := by
      have hlev := (heightControl s hs).2.2.2.2.2.2.1 ⟨0, by omega⟩
      simp only [u, H, R_at_level, mul_zero, add_zero]
      constructor <;> nlinarith [hlev.1, hlev.2]
    have hval := (chebyshev_branch_core s hs).2.2.2.1
    have hqp : ChebyshevData.q s p.1 = u := by
      have h := hzero hpcl
      dsimp [B] at h
      rw [hpy] at h
      dsimp [u]; linarith
    have hqq : ChebyshevData.q s q.1 = u := by
      have h := hzero hqcl
      dsimp [B] at h
      rw [hqy] at h
      dsimp [u]; linarith
    have hx : p.1 = q.1 := by
      by_cases hi : i.val = 0
      · have hbound : closure (outerTurningArc s hs i) ⊆
            {z | turningPartition s 1 ≤ z.1} := by
          apply closure_minimal _ (isClosed_le continuous_const continuous_fst)
          intro z hz
          exact (show turningPartition s 1 < z.1 from by simpa [outerTurningArc,hi] using hz.1).le
        have hv := (hval 1 (by omega)).2 (by decide : Odd 1)
        change ChebyshevData.q s (turningPartition s 1) = 0 at hv
        have hstrict (z : ℝ × ℝ) (hz : z ∈ closure (outerTurningArc s hs i))
            (hzu : ChebyshevData.q s z.1 = u) : turningPartition s 1 < z.1 := by
          apply lt_of_le_of_ne (hbound hz)
          intro he
          rw [← he, hv] at hzu
          linarith [hu.1]
        obtain ⟨x,hx,huniq⟩ := (outerWindow_fiber s hs u hu).1
        exact (huniq p.1 ⟨hstrict p hpcl hqp,hqp⟩).trans
          (huniq q.1 ⟨hstrict q hqcl hqq,hqq⟩).symm
      · have hbound : closure (outerTurningArc s hs i) ⊆
            {z | z.1 ≤ turningPartition s (2*s-1)} := by
          apply closure_minimal _ (isClosed_le continuous_fst continuous_const)
          intro z hz
          exact (show z.1 < turningPartition s (2*s-1) from by
            simpa [outerTurningArc,hi] using hz.1).le
        have hv := (hval (2*s-1) (by omega)).2 ⟨s-1, by omega⟩
        change ChebyshevData.q s (turningPartition s (2*s-1)) = 0 at hv
        have hstrict (z : ℝ × ℝ) (hz : z ∈ closure (outerTurningArc s hs i))
            (hzu : ChebyshevData.q s z.1 = u) : z.1 < turningPartition s (2*s-1) := by
          apply lt_of_le_of_ne (hbound hz)
          intro he
          rw [he, hv] at hzu
          linarith [hu.1]
        obtain ⟨x,hx,huniq⟩ := (outerWindow_fiber s hs u hu).2
        exact (huniq p.1 ⟨hstrict p hpcl hqp,hqp⟩).trans
          (huniq q.1 ⟨hstrict q hqcl hqq,hqq⟩).symm
    exact (hpq (Prod.ext hx (hpy.trans hqy.symm))).elim
  · exact h

end Hilbert16.SamplingData
