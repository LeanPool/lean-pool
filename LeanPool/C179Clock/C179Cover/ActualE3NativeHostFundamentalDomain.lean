/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3NativeFreeSmallBall
public import LeanPool.C179Clock.C179Analytic.MeasuredLiftHyperbolicArea
public import LeanPool.C179Clock.C179Analytic.QuotientPortPairDescent
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Topology.Compactness.Lindelof

/-! Appendix E: Actual E3 Native Host Fundamental Domain. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck Metric MeasureTheory Set
open C179Analytic.MeasuredLiftHyperbolicArea C179Analytic.QuotientPortPairDescent
open scoped MatrixGroups UpperHalfPlane MeasureTheory
attribute [local instance] upperBorel surfaceBorel
noncomputable section

theorem c179_E3_original_host_countable_lift_balls
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ] :
    ∃ z : ℕ → ℍ, ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ (ball (z n) (r n)).InjOn (project Γ)) ∧
      (⋃ n, project Γ '' ball (z n) (r n)) = (Set.univ : Set (HostSurface Γ)) := by
  let : ContinuousConstSMul Γ ℍ := surfaceCont Γ
  let : SecondCountableTopology (HostSurface Γ) := ContinuousConstSMul.secondCountableTopology
  let p := project Γ
  have hQ : IsOpenQuotientMap p := MulAction.isOpenQuotientMap_quotientMk
  have hSmall (z : ℍ) : ∃ r : ℝ, 0 < r ∧
      ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' ball z r) (ball z r) := by
    obtain ⟨r,hr,hSep,_⟩ := c179_E3_original_host_small_ball Γ z
    exact ⟨r,hr,hSep⟩
  choose ρ hρ hSep using hSmall
  let W (z : ℍ) : Set (HostSurface Γ) := p '' ball z (ρ z)
  have hW (z : ℍ) : IsOpen (W z) := hQ.isOpenMap _ isOpen_ball
  have hAll : (Set.univ : Set (HostSurface Γ)) ⊆ ⋃ z : ℍ, W z := by
    intro q _
    obtain ⟨z,rfl⟩ := hQ.surjective q
    exact Set.mem_iUnion.mpr ⟨z,⟨z,mem_ball_self (hρ z),rfl⟩⟩
  have hLin : IsLindelof (Set.univ : Set (HostSurface Γ)) := isLindelof_univ
  obtain ⟨z,hZ⟩ := hLin.indexed_countable_subcover W hW hAll
  refine ⟨z,fun n => ρ (z n),?_,subset_antisymm (Set.subset_univ _) hZ⟩
  intro n
  refine ⟨hρ (z n),?_⟩
  intro x hx y hy hxy
  obtain ⟨g,hg⟩ := (c179_E3_original_orbit_point_eq Γ x y).mp hxy
  by_cases h : g = 1
  · simpa only [h,one_smul] using hg.symm
  · exact ((Set.disjoint_left.mp (hSep (z n) g h)) ⟨y,hy,hg⟩ hx).elim

private theorem c179_E3_host_project_measurable (Γ : Subgroup PGL(2, ℝ)) :
    Measurable (project Γ) := by
  let : BorelSpace ℍ := ⟨borel_comap.symm⟩
  let : BorelSpace (HostSurface Γ) := ⟨rfl⟩
  exact continuous_quotient_mk'.measurable

/-- A Borel fundamental domain built from the actual injective hyperbolic
ball charts, with quotient map bijective on it. -/
theorem c179_E3_original_native_borel_fundamental_domain
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ] :
    ∃ D : Set ℍ, MeasurableSet D ∧
      Set.BijOn (project Γ) D Set.univ ∧ IsFundamentalDomain Γ D portArea := by
  classical
  let : ContinuousConstSMul Γ ℍ := surfaceCont Γ
  let : BorelSpace ℍ := ⟨borel_comap.symm⟩
  let : BorelSpace (HostSurface Γ) := ⟨rfl⟩
  let p := project Γ
  have hQ : IsOpenQuotientMap p := MulAction.isOpenQuotientMap_quotientMk
  have hp : Measurable p := c179_E3_host_project_measurable Γ
  obtain ⟨z,r,hU,hCover⟩ := c179_E3_original_host_countable_lift_balls Γ
  let U (n : ℕ) := ball (z n) (r n)
  let W (n : ℕ) : Set (HostSurface Γ) := p '' U n
  let P (n : ℕ) : Set (HostSurface Γ) := W n \ ⋃ m : Fin n, W m
  let D : Set ℍ := ⋃ n, U n ∩ p ⁻¹' P n
  have hW (n : ℕ) : IsOpen (W n) := hQ.isOpenMap _ isOpen_ball
  have hPMeas (n : ℕ) : MeasurableSet (P n) :=
    (hW n).measurableSet.diff (MeasurableSet.iUnion fun m : Fin n => (hW m).measurableSet)
  have hDMeas : MeasurableSet D := by
    exact MeasurableSet.iUnion fun n => isOpen_ball.measurableSet.inter ((hPMeas n).preimage hp)
  have hWex (q : HostSurface Γ) : ∃ n : ℕ, q ∈ W n := by
    have h : q ∈ ⋃ n, W n := hCover.symm ▸ (Set.mem_univ q)
    exact Set.mem_iUnion.mp h
  have hPex (q : HostSurface Γ) : ∃ n : ℕ, q ∈ P n := by
    let n := Nat.find (hWex q)
    refine ⟨n,Nat.find_spec (hWex q),?_⟩
    intro h
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
    exact (Nat.find_min (hWex q) m.isLt) hm
  have hPuniq (i j : ℕ) (q : HostSurface Γ) (hi : q ∈ P i) (hj : q ∈ P j) : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hj.2 (Set.mem_iUnion.mpr ⟨⟨i,hij⟩,hi.1⟩)
    · exact hi.2 (Set.mem_iUnion.mpr ⟨⟨j,hji⟩,hj.1⟩)
  have hDInj : Set.InjOn p D := by
    intro x hx y hy hxy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    have hxj : p x ∈ P j := hxy.symm ▸ hj.2
    have hij : i = j := hPuniq i j (p x) hi.2 hxj
    subst j
    exact (hU i).2 hi.1 hj.1 hxy
  have hDSurj : Set.SurjOn p D Set.univ := by
    intro q _
    obtain ⟨n,hn⟩ := hPex q
    obtain ⟨x,hx,hxq⟩ := hn.1
    exact ⟨x,Set.mem_iUnion.mpr ⟨n,hx,(show p x ∈ P n from hxq.symm ▸ hn)⟩,hxq⟩
  refine ⟨D,hDMeas,⟨fun _ _ => Set.mem_univ _,hDInj,hDSurj⟩,?_⟩
  apply IsFundamentalDomain.mk' hDMeas.nullMeasurableSet
  intro x
  obtain ⟨y,hy,hxy⟩ := hDSurj (Set.mem_univ (p x))
  obtain ⟨g,hg⟩ := (c179_E3_original_orbit_point_eq Γ y x).mp hxy
  have hG : g • x ∈ D := hg.symm ▸ hy
  refine ⟨g,hG,?_⟩
  intro g' hg'
  have hPts : g' • x = g • x := hDInj hg' hG
    ((c179_E3_original_orbit_point_smul Γ g' x).trans
      (c179_E3_original_orbit_point_smul Γ g x).symm)
  have hOne : g⁻¹*g' = 1 := by
    apply c179_E3_original_host_stabilizer_trivial Γ x
    rw [mul_smul,hPts,inv_smul_smul]
  calc
    g' = g*(g⁻¹*g') := by rw [mul_inv_cancel_left]
    _ = g := by rw [hOne,mul_one]

end
end C179Cover
