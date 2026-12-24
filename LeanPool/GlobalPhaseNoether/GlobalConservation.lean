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

def c19EdgeReverseEquiv (geometry : C19Lattice Site) :
    C19Edge Site ≃ C19Edge Site :=
  { toFun := reverseC19Edge geometry
    invFun := reverseC19Edge geometry
    left_inv := by
      intro edge
      exact Prod.ext (geometry.neighbor_reverse edge.1 edge.2)
        (c19_reverse_involutive edge.2)
    right_inv := by
      intro edge
      exact Prod.ext (geometry.neighbor_reverse edge.1 edge.2)
        (c19_reverse_involutive edge.2) }

theorem sum_c19BondCurrent_zero
    (geometry : C19Lattice Site) (state : State Site) :
    (∑ edge : C19Edge Site, c19BondCurrent geometry state edge) = 0 := by
  let rev := c19EdgeReverseEquiv geometry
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

theorem sum_sourceFlux_eq_sum_c19BondCurrent
    (geometry : C19Lattice Site) (state : State Site) :
    (∑ site : Site, sourceFlux geometry state site) =
      ∑ edge : C19Edge Site, c19BondCurrent geometry state edge := by
  classical
  unfold sourceFlux
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro edge hedge
  simp

theorem sum_targetFlux_eq_sum_c19BondCurrent
    (geometry : C19Lattice Site) (state : State Site) :
    (∑ site : Site, targetFlux geometry state site) =
      ∑ edge : C19Edge Site, c19BondCurrent geometry state edge := by
  classical
  unfold targetFlux
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro edge hedge
  simp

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

def regionSum (inside : finiteRegion Site) (f : Site → ℝ) : ℝ :=
  by
    classical
    exact ∑ site : Site, if site ∈ inside then f site else 0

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

theorem regionSum_sourceFlux_eq
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    regionSum inside (sourceFlux geometry state) =
      ∑ edge : C19Edge Site,
        regionIndicator inside (c19Bond geometry edge).source *
          c19BondCurrent geometry state edge := by
  classical
  unfold regionSum sourceFlux regionIndicator
  have hsite : ∀ site : Site,
      (if site ∈ inside then
          (∑ edge : C19Edge Site,
            if (c19Bond geometry edge).source = site then
              c19BondCurrent geometry state edge else 0) else 0) =
        ∑ edge : C19Edge Site,
          if site ∈ inside then
            (if (c19Bond geometry edge).source = site then
              c19BondCurrent geometry state edge else 0) else 0 := by
    intro site
    by_cases hi : site ∈ inside <;> simp [hi]
  simp_rw [hsite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro edge hedge
  by_cases hs : (c19Bond geometry edge).source ∈ inside
  · have hterm : ∀ site : Site,
        (if site ∈ inside then
            (if (c19Bond geometry edge).source = site then
              c19BondCurrent geometry state edge else 0) else 0) =
          (if site = (c19Bond geometry edge).source then
            c19BondCurrent geometry state edge else 0) := by
      intro site
      by_cases hi : site ∈ inside
      · by_cases he : site = (c19Bond geometry edge).source
        · subst site
          simp [hs]
        · have hne : (c19Bond geometry edge).source ≠ site :=
            fun h => he h.symm
          simp [hi, he, hne]
      · by_cases he : site = (c19Bond geometry edge).source
        · subst site
          exact (hi hs).elim
        · simp [hi, he]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp [hs]
  · have hterm : ∀ site : Site,
        (if site ∈ inside then
            (if (c19Bond geometry edge).source = site then
              c19BondCurrent geometry state edge else 0) else 0) = 0 := by
      intro site
      by_cases hi : site ∈ inside
      · by_cases he : site = (c19Bond geometry edge).source
        · subst site
          exact (hs hi).elim
        · have hne : (c19Bond geometry edge).source ≠ site :=
            fun h => he h.symm
          simp [hi, hne]
      · simp [hi]
    simp_rw [hterm]
    simp [hs]

theorem regionSum_targetFlux_eq
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    regionSum inside (targetFlux geometry state) =
      ∑ edge : C19Edge Site,
        regionIndicator inside (c19Bond geometry edge).target *
          c19BondCurrent geometry state edge := by
  classical
  unfold regionSum targetFlux regionIndicator
  have hsite : ∀ site : Site,
      (if site ∈ inside then
          (∑ edge : C19Edge Site,
            if (c19Bond geometry edge).target = site then
              c19BondCurrent geometry state edge else 0) else 0) =
        ∑ edge : C19Edge Site,
          if site ∈ inside then
            (if (c19Bond geometry edge).target = site then
              c19BondCurrent geometry state edge else 0) else 0 := by
    intro site
    by_cases hi : site ∈ inside <;> simp [hi]
  simp_rw [hsite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro edge hedge
  by_cases ht : (c19Bond geometry edge).target ∈ inside
  · have hterm : ∀ site : Site,
        (if site ∈ inside then
            (if (c19Bond geometry edge).target = site then
              c19BondCurrent geometry state edge else 0) else 0) =
          (if site = (c19Bond geometry edge).target then
            c19BondCurrent geometry state edge else 0) := by
      intro site
      by_cases hi : site ∈ inside
      · by_cases he : site = (c19Bond geometry edge).target
        · subst site
          simp [ht]
        · have hne : (c19Bond geometry edge).target ≠ site :=
            fun h => he h.symm
          simp [hi, he, hne]
      · by_cases he : site = (c19Bond geometry edge).target
        · subst site
          exact (hi ht).elim
        · simp [hi, he]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp [ht]
  · have hterm : ∀ site : Site,
        (if site ∈ inside then
            (if (c19Bond geometry edge).target = site then
              c19BondCurrent geometry state edge else 0) else 0) = 0 := by
      intro site
      by_cases hi : site ∈ inside
      · by_cases he : site = (c19Bond geometry edge).target
        · subst site
          exact (ht hi).elim
        · have hne : (c19Bond geometry edge).target ≠ site :=
            fun h => he h.symm
          simp [hi, hne]
      · simp [hi]
    simp_rw [hterm]
    simp [ht]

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
  classical
  rw [regionChargeRate_eq_regionSum]
  change regionSum inside (fun site => -(
    sourceFlux geometry state site - targetFlux geometry state site)) = _
  have hneg : (fun site => -(
      sourceFlux geometry state site - targetFlux geometry state site)) =
      (fun site => (-1 : ℝ) *
        (sourceFlux geometry state site - targetFlux geometry state site)) := by
    funext site
    ring
  rw [hneg, regionSum_smul, regionSum_sub,
    regionSum_sourceFlux_eq, regionSum_targetFlux_eq]
  unfold regionFlux incidence regionIndicator
  rw [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  calc
    (∑ edge : C19Edge Site, -1 *
        ((if (c19Bond geometry edge).source ∈ inside then 1 else 0) *
          c19BondCurrent geometry state edge -
         (if (c19Bond geometry edge).target ∈ inside then 1 else 0) *
          c19BondCurrent geometry state edge)) =
      ∑ edge : C19Edge Site, -(
        ((if (c19Bond geometry edge).source ∈ inside then 1 else 0) -
          if (c19Bond geometry edge).target ∈ inside then 1 else 0) *
          c19BondCurrent geometry state edge) := by
      apply Finset.sum_congr rfl
      intro edge hedge
      ring
    _ = -∑ edge : C19Edge Site,
        ((if (c19Bond geometry edge).source ∈ inside then 1 else 0) -
          if (c19Bond geometry edge).target ∈ inside then 1 else 0) *
          c19BondCurrent geometry state edge := by
      rw [Finset.sum_neg_distrib]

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
  rw [regionSum_sub, regionSum_smul]
  have hdiv :
      regionSum inside (divergence geometry state) =
        regionFlux geometry state inside := by
    change regionSum inside (fun site =>
      sourceFlux geometry state site - targetFlux geometry state site) = _
    rw [regionSum_sub, regionSum_sourceFlux_eq, regionSum_targetFlux_eq]
    unfold regionFlux incidence regionIndicator
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro edge hedge
    ring
  rw [hdiv]
  ring

end
end LeanNoether

