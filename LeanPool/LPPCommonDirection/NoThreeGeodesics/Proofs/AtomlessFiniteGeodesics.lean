/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Basic
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Geometry
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.AtomlessCoordinateAvoidance
import Mathlib.Tactic

/-!
# Uniqueness of finite geodesics

Atomless independent weights give distinct weights to distinct finite paths with the same
endpoints. A countable intersection gives uniqueness of finite geodesics for all endpoints at
once. This supports Remark 4.4 of *Geodesics with a common direction in the planar corner growth
model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability
open scoped BigOperators

namespace LPP.NoThreeGeodesics

private theorem exists_counted_vertex_ne {u : Lattice} {d : ℕ × ℕ}
    (p q : Path u d) (hpq : p ≠ q) :
    ∃ i : Fin (d.1 + d.2), p.vertex i.castSucc ≠ q.vertex i.castSucc := by
  by_contra hne
  have hall : ∀ i : Fin (d.1 + d.2),
      p.vertex i.castSucc = q.vertex i.castSucc := by
    intro i
    by_contra hdiff
    exact hne ⟨i, hdiff⟩
  apply hpq
  apply LPPDifferentiability.Path.ext
  intro i
  refine Fin.lastCases ?_ (fun j => hall j) i
  rw [p.finish, q.finish]

private theorem pathWeight_ne_ae_of_ne
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : Lattice} {d : ℕ × ℕ} (p q : Path u d) (hpq : p ≠ q) :
    ∀ᵐ ω ∂weightLaw μ, pathWeight ω p ≠ pathWeight ω q := by
  classical
  -- Distinct paths with fixed endpoints differ at a counted vertex.
  obtain ⟨i, hi⟩ := exists_counted_vertex_ne p q hpq
  let e : Lattice := p.vertex i.castSucc
  let offSite : MeasurableSpace Environment :=
    ⨆ (z : Lattice) (_ : z ≠ e),
      MeasurableSpace.comap (fun ω : Environment => ω z) inferInstance
  have hPvertex (j : Fin (d.1 + d.2))
      (hj : j ∈ Finset.univ.erase i) : p.vertex j.castSucc ≠ e := by
    intro he
    have hji : j = i := Fin.ext (by
      have h := congrArg Fin.val (Path.vertex_injective p he)
      simpa using h)
    exact (Finset.mem_erase.mp hj).1 hji
  have hQvertex (j : Fin (d.1 + d.2)) : q.vertex j.castSucc ≠ e := by
    intro he
    have hlevel := congrArg (fun z : Lattice => z.1 + z.2) he
    rw [p.level i.castSucc, q.level j.castSucc] at hlevel
    simp only [Fin.val_castSucc] at hlevel
    have hji : i = j := Fin.ext (by omega)
    subst j
    exact hi he.symm
  -- The remainder of either path's weight uses only coordinates away from e.
  have hPcoordinate (j : Fin (d.1 + d.2))
      (hj : j ∈ Finset.univ.erase i) :
      @Measurable Environment ℝ offSite inferInstance
        (fun ω => ω (p.vertex j.castSucc)) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le _ (le_iSup_of_le (hPvertex j hj) le_rfl)
  have hQcoordinate (j : Fin (d.1 + d.2)) :
      @Measurable Environment ℝ offSite inferInstance
        (fun ω => ω (q.vertex j.castSucc)) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le _ (le_iSup_of_le (hQvertex j) le_rfl)
  have hPsum : @Measurable Environment ℝ offSite inferInstance
      (fun ω => ∑ j ∈ Finset.univ.erase i, ω (p.vertex j.castSucc)) :=
    Finset.measurable_sum _ (fun j hj => hPcoordinate j hj)
  have hQweight : @Measurable Environment ℝ offSite inferInstance
      (fun ω => pathWeight ω q) := by
    unfold pathWeight
    exact Finset.measurable_sum _ (fun j _ => hQcoordinate j)
  let F : Environment → ℝ := fun ω =>
    (∑ j ∈ Finset.univ.erase i, ω (p.vertex j.castSucc)) - pathWeight ω q
  have hF : @Measurable Environment ℝ offSite inferInstance F := hPsum.sub hQweight
  -- Atomlessness excludes equality after conditioning on the omitted coordinate.
  have hAvoid :=
    LPPDifferentiability.ae_ne_coordinate_of_measurable_off_site_of_no_atoms
      μ e (-F) hF.neg
  filter_upwards [hAvoid] with ω hAvoid
  intro hEqual
  have hSum : ω e + (∑ j ∈ Finset.univ.erase i, ω (p.vertex j.castSucc)) =
      ∑ j : Fin (d.1 + d.2), ω (p.vertex j.castSucc) := by
    let f : Fin (d.1 + d.2) → ℝ := fun j => ω (p.vertex j.castSucc)
    have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    simpa only [e, f] using h
  have hPathWeight : pathWeight ω p =
      ω e + (∑ j ∈ Finset.univ.erase i, ω (p.vertex j.castSucc)) := by
    unfold pathWeight
    exact hSum.symm
  have hEqual' :
      ω e + (∑ j ∈ Finset.univ.erase i, ω (p.vertex j.castSucc)) =
        pathWeight ω q := by
    simpa only [hPathWeight] using hEqual
  apply hAvoid
  change ω e = -((∑ j ∈ Finset.univ.erase i, ω (p.vertex j.castSucc)) -
    pathWeight ω q)
  linarith only [hEqual']

private theorem pathWeights_injective_ae
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u : Lattice) (d : ℕ × ℕ) :
    ∀ᵐ ω ∂weightLaw μ, Function.Injective (fun p : Path u d => pathWeight ω p) := by
  classical
  apply ae_all_iff.mpr
  intro p
  apply ae_all_iff.mpr
  intro q
  by_cases hpq : p = q
  · filter_upwards [] with ω
    intro _
    exact hpq
  · filter_upwards [pathWeight_ne_ae_of_ne μ p q hpq] with ω hne
    intro heq
    exact (hne heq).elim

/-- Remark 4.4: finite paths with the same endpoints have distinct weights almost surely, so the
finite maximum is attained by a unique geodesic. -/
theorem Proof.finite_geodesics_unique_of_no_atoms
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ ω ∂weightLaw μ, ∀ (u : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : Path u d => pathWeight ω p) ∧
      ∃! p : Path u d, pathWeight ω p = lastPassage ω u d := by
  -- Intersect the events that rule out equal weights for distinct finite paths over all starts and
  -- displacements.
  apply ae_all_iff.mpr
  intro u
  apply ae_all_iff.mpr
  intro d
  filter_upwards [pathWeights_injective_ae μ u d] with ω hinj
  constructor
  · exact hinj
  · -- Finite attainment supplies a maximizer, and injectivity makes it unique.
    obtain ⟨p, hp⟩ := exists_pathWeight_eq_lastPassage ω u d
    refine ⟨p, hp, ?_⟩
    intro q hq
    exact hinj (hq.trans hp.symm)

end LPP.NoThreeGeodesics
