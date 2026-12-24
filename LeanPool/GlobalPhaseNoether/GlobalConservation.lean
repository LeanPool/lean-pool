/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.Continuity
public import LeanPool.GlobalPhaseNoether.BoundaryFlux

/-! Global conservation identities assembled from local balances. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} [Fintype Site]

/-! ### Closed-lattice and finite-region conservation

These lemmas are the finite, algebraic Noether layer.  They use only the
antisymmetry of the directed C19 current and finite reindexing.  They do not
claim that the centered nonlinear update preserves the original Hamiltonian
exactly; that is a separate numerical-integrator question. -/

theorem sum_c19BondCurrent_zero
    (geometry : C19Lattice Site) (state : State Site) :
    (∑ edge : C19Edge Site, c19BondCurrent geometry state edge) = 0 := by
  let rev := LeanDirac.c19EdgeReverseEquiv geometry
  have hsum :
      (∑ edge : C19Edge Site,
        c19BondCurrent geometry state (rev edge)) =
        ∑ edge : C19Edge Site, c19BondCurrent geometry state edge := by
    exact Equiv.sum_comp rev (fun edge => c19BondCurrent geometry state edge)
  have hneg :
      (∑ edge : C19Edge Site,
        c19BondCurrent geometry state (rev edge)) =
        -∑ edge : C19Edge Site, c19BondCurrent geometry state edge := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro edge hedge
    change c19BondCurrent geometry state (reverseC19Edge geometry edge) = _
    rw [c19BondCurrent_reverse]
  linarith

open scoped Classical in
/-- A weighted site sum counts each edge at the weight of its selected endpoint. -/
theorem sum_weighted_endpointFlux
    (geometry : C19Lattice Site) (state : State Site)
    (endpoint : C19Edge Site → Site) (weight : Site → ℝ) :
    (∑ site : Site, weight site *
      ∑ edge : C19Edge Site, if endpoint edge = site then
        c19BondCurrent geometry state edge else 0) =
      ∑ edge : C19Edge Site,
        weight (endpoint edge) * c19BondCurrent geometry state edge := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem sum_sourceFlux_eq_sum_c19BondCurrent
    (geometry : C19Lattice Site) (state : State Site) :
    (∑ site : Site, sourceFlux geometry state site) =
      ∑ edge : C19Edge Site, c19BondCurrent geometry state edge := by
  simpa only [sourceFlux, one_mul] using
    sum_weighted_endpointFlux geometry state (fun edge => (c19Bond geometry edge).source)
      (fun _ => 1)

theorem sum_targetFlux_eq_sum_c19BondCurrent
    (geometry : C19Lattice Site) (state : State Site) :
    (∑ site : Site, targetFlux geometry state site) =
      ∑ edge : C19Edge Site, c19BondCurrent geometry state edge := by
  simpa only [targetFlux, one_mul] using
    sum_weighted_endpointFlux geometry state (fun edge => (c19Bond geometry edge).target)
      (fun _ => 1)

theorem sum_divergence_zero
    (geometry : C19Lattice Site) (state : State Site) :
    (∑ site : Site, divergence geometry state site) = 0 := by
  unfold divergence
  rw [Finset.sum_sub_distrib,
    sum_sourceFlux_eq_sum_c19BondCurrent,
    sum_targetFlux_eq_sum_c19BondCurrent]
  ring

theorem global_charge_conserved
    (geometry : C19Lattice Site) (state : State Site)
    (h : ℝ) (charge : Site → ℝ) :
    (∑ site : Site, chargeUpdate geometry state h charge site) =
      ∑ site : Site, charge site := by
  unfold chargeUpdate
  rw [Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, sum_divergence_zero]
  simp

/-- The sum of a real-valued site observable over the sites in the region. -/
def regionSum (inside : finiteRegion Site) (f : Site → ℝ) : ℝ :=
  by
    classical
    exact ∑ site : Site, if site ∈ inside then f site else 0

/-- The real-valued membership weight, equal to one inside the region and zero outside. -/
def regionIndicator (inside : finiteRegion Site) (site : Site) : ℝ :=
  by
    classical
    exact if site ∈ inside then 1 else 0

theorem regionSum_sub
    (inside : finiteRegion Site) (f g : Site → ℝ) :
    regionSum inside (fun site => f site - g site) =
      regionSum inside f - regionSum inside g := by
  classical
  calc
    regionSum inside (fun site => f site - g site) =
        ∑ site, ((if site ∈ inside then f site else 0) -
          (if site ∈ inside then g site else 0)) := by
      unfold regionSum
      apply Finset.sum_congr rfl
      intro site hsite
      by_cases hi : site ∈ inside <;> simp [hi]
    _ = regionSum inside f - regionSum inside g := by
      unfold regionSum
      rw [Finset.sum_sub_distrib]

theorem regionSum_smul
    (inside : finiteRegion Site) (a : ℝ) (f : Site → ℝ) :
    regionSum inside (fun site => a * f site) = a * regionSum inside f := by
  classical
  unfold regionSum
  calc
    (∑ site, if site ∈ inside then a * f site else 0) =
        ∑ site, a * (if site ∈ inside then f site else 0) := by
      apply Finset.sum_congr rfl
      intro site hsite
      by_cases hi : site ∈ inside <;> simp [hi]
    _ = a * ∑ site, (if site ∈ inside then f site else 0) := by
      rw [Finset.mul_sum]

private theorem regionSum_eq_sum_indicator_mul
    (inside : finiteRegion Site) (f : Site → ℝ) :
    regionSum inside f = ∑ site : Site, regionIndicator inside site * f site := by
  classical
  unfold regionSum regionIndicator
  apply Finset.sum_congr rfl
  intro site _
  by_cases he : site ∈ inside <;> simp [he]

theorem regionSum_sourceFlux_eq
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    regionSum inside (sourceFlux geometry state) =
      ∑ edge : C19Edge Site,
        regionIndicator inside (c19Bond geometry edge).source *
          c19BondCurrent geometry state edge := by
  rw [regionSum_eq_sum_indicator_mul]
  exact sum_weighted_endpointFlux geometry state (fun edge => (c19Bond geometry edge).source)
    (regionIndicator inside)

theorem regionSum_targetFlux_eq
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    regionSum inside (targetFlux geometry state) =
      ∑ edge : C19Edge Site,
        regionIndicator inside (c19Bond geometry edge).target *
          c19BondCurrent geometry state edge := by
  rw [regionSum_eq_sum_indicator_mul]
  exact sum_weighted_endpointFlux geometry state (fun edge => (c19Bond geometry edge).target)
    (regionIndicator inside)

/-- The sum of site divergences over a region is the net flux across its boundary. -/
theorem regionSum_divergence_eq_regionFlux
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    regionSum inside (divergence geometry state) = regionFlux geometry state inside := by
  change regionSum inside (fun site =>
    sourceFlux geometry state site - targetFlux geometry state site) = _
  rw [regionSum_sub, regionSum_sourceFlux_eq, regionSum_targetFlux_eq]
  simp only [regionFlux, incidence, regionIndicator, sub_mul, Finset.sum_sub_distrib]

theorem regionChargeRate_eq_regionSum
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    regionChargeRate geometry state inside =
      regionSum inside (localChargeRate geometry state) := by
  rfl

theorem finite_region_charge_rate_eq_neg_flux
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    regionChargeRate geometry state inside =
      -regionFlux geometry state inside := by
  rw [regionChargeRate_eq_regionSum]
  change regionSum inside (fun site => -divergence geometry state site) = _
  simpa only [neg_one_mul, regionSum_divergence_eq_regionFlux] using
    regionSum_smul inside (-1) (divergence geometry state)

theorem finite_region_charge_update_balance
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) (h : ℝ) (charge : Site → ℝ) :
    regionSum inside (chargeUpdate geometry state h charge) -
      regionSum inside charge =
      -h * regionFlux geometry state inside := by
  classical
  change regionSum inside (fun site =>
      charge site - h * divergence geometry state site) -
      regionSum inside charge = _
  rw [regionSum_sub, regionSum_smul, regionSum_divergence_eq_regionFlux]
  ring

end
end LeanNoether
