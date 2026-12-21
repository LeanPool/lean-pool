/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B164.Active
public import LeanPool.BinaryMovieApproximation.U12B164.CrossLaw

/-! The exact original reflected-block jump-charge grouping on integrals
of the physical hazards. Signed directed terms are paired before taking
a stationary upper bound. -/

@[expose] public section
namespace U12B164
open A62U12.Ideal Set MeasureTheory
open A62U12.Path hiding flux

noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Contribution of a directed jump to stationary entropy production. -/
def term (i j : X) : ℝ := flux C i j*affinityQ C i j
/-- Mean of the two oriented entropy contributions of an unordered state pair. -/
def pairTerm (i j : X) : ℝ := (term C i j+term C j i)/2

omit [DecidableEq X] in
theorem pair_nonneg (i j : X) : 0≤pairTerm C i j := by
  have h := local_symmetric C i j
  have pos : 0≤flux C i j*(currentScore C i j)^2+flux C j i*(currentScore C j i)^2 :=
    add_nonneg (mul_nonneg (mul_nonneg (C.positive _).le (C.nonneg ..)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (C.positive _).le (C.nonneg ..)) (sq_nonneg _))
  exact pos.trans h

/-- Part of stationary dissipation contributed by edges wholly inside the specified color
region. -/
def sectorEntropy : ℝ := ∑ i : Inside d,∑ j : Inside d,term C i j
/-- Internal edge-affinity charge weighted by Palm occupation instead of stationary mass. -/
def internalHazardCharge : ℝ := ∑ i : Inside d,∑ j : Inside d,occ C d i*C.rate i j*affinityQ C i j

theorem internal_integrated_charge :
    (∫ t in Ioi (0:ℝ),∑ i : Inside d,∑ j : Inside d,
      ageRow (palm C d) t i*C.rate i j*affinityQ C i j)=internalHazardCharge C d := by
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _
    (fun j _=>((palm_age_integrable C d i).mul_const _).mul_const _))]
  simp_rw [integral_finsetSum _ (fun j _=>((palm_age_integrable C d _).mul_const _).mul_const _),
    integral_mul_const]
  rfl

open scoped Classical in
theorem directed_active_term (i j : Inside d) :
    occ C d i*C.rate i j*affinityQ C i j=if Active C d i then term C i j else 0 := by
  by_cases h : Active C d i <;> simp [complete_occupation C d i,h,term,flux]

open scoped Classical in
omit [DecidableEq X] in
theorem pair_swap_active (i j : Inside d) :
    (if Active C d i then term C j i else 0)=if Active C d j then term C j i else 0 := by
  by_cases p : 0<C.rate j i
  · rw [active_edge_iff C d p]
  · have z := le_antisymm (le_of_not_gt p) (C.nonneg j i)
    simp [term,flux,z]

omit [DecidableEq X] in
theorem sector_paired : sectorEntropy C d=∑ i : Inside d,∑ j : Inside d,pairTerm C i j := by
  unfold sectorEntropy pairTerm
  simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun (i j : Inside d)=>term C j i)]
  ring

open scoped Classical in
theorem active_internal_group :
    internalHazardCharge C d=∑ i : Inside d,∑ j : Inside d,
      if Active C d i then pairTerm C i j else 0 := by
  unfold internalHazardCharge
  simp only [directed_active_term]
  have w (i j : Inside d) :
      (if Active C d i then term C i j+term C j i else 0)=
        (if Active C d i then term C i j else 0)+(if Active C d j then term C j i else 0) := by
    rw [←pair_swap_active C d i j]
    split <;> simp
  have w' (i j : Inside d) :
      (if Active C d i then pairTerm C i j else 0)=
        ((if Active C d i then term C i j else 0)+(if Active C d j then term C j i else 0))/2 := by
    rw [←w]
    by_cases h : Active C d i <;> simp [h,pairTerm]
  simp_rw [w',div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun (i j : Inside d)=>if Active C d j then term C j i else 0)]
  ring

theorem active_internal_le :
    0 ≤ internalHazardCharge C d ∧ internalHazardCharge C d≤sectorEntropy C d := by
  rw [active_internal_group,sector_paired]
  constructor
  · exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>by
      split <;> first | exact pair_nonneg C i j | exact le_rfl))
  · exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>by
      split <;> first | exact le_rfl | exact pair_nonneg C i j))

omit [DecidableEq X] in
theorem split_color_sum (f : X → ℝ) :
    (∑ i : Inside d,f i)+(∑ i : Inside (opp d),f i)=∑ i,f i := by
  classical
  have comp : (∑ i : Inside (opp d),f i)=∑ i,if d i then 0 else f i := by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun i=>opp d i=true))
      (by simp) f,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases h : d i <;> simp [opp,h]
  rw [comp,palette_sum]

omit [DecidableEq X] in
theorem cross_entropy_paired :
    U12B161.crossingEntropy C d =
      ∑ i : Inside d, ∑ j : Inside (opp d), (term C j i + term C i j) := by
  unfold U12B161.crossingEntropy
  apply Finset.sum_congr rfl
  intro i _
  have eq (j : X) :
    (U12B134.relTerm (U12B161.incomingCell C d i j) (U12B161.outgoingCell C d i j) +
        U12B134.relTerm (U12B161.outgoingCell C d i j) (U12B161.incomingCell C d i j)) =
      if d j then 0 else term C j i + term C i j := by
    cases h : d j <;>
      simp [U12B134.relTerm, U12B161.incomingCell, U12B161.outgoingCell, h, term, affinityQ]
  simp only [eq]
  rw [←
    Finset.sum_subtype (Finset.univ.filter (fun j => opp d j = true)) (by simp)
      (fun j => term C j i + term C i j),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases h : d j <;> simp [opp, h]

omit [DecidableEq X] in
theorem cross_entropy_nonneg : 0≤U12B161.crossingEntropy C d := by
  rw [cross_entropy_paired]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  linarith [pair_nonneg C i j,show pairTerm C i j=(term C i j+term C j i)/2 from rfl]

omit [DecidableEq X] in
theorem entropy_three_groups :
    dissipation C=sectorEntropy C d+sectorEntropy C (opp d)+U12B161.crossingEntropy C d := by
  unfold dissipation sectorEntropy
  change (∑ i,∑ j,term C i j)=_
  rw [←split_color_sum d (fun i=>∑ j,term C i j)]
  simp_rw [←split_color_sum d (fun j=>term C _ j),Finset.sum_add_distrib]
  rw [cross_entropy_paired]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun (i : Inside (opp d)) (j : Inside d)=>term C i j)]
  ring

/-- Symmetrized relative entropy between normalized entrance and exit weights, rescaled by total
entrance flux. -/
def endpointCharge : ℝ :=
  let r := ∑ j : Inside d,entering C d j
  let u (j : Inside d) := entering C d j/r
  let v (j : Inside d) := C.π j*U12B161.totalExit C d j/r
  r*∑ j,(U12B134.relTerm (u j) (v j)+U12B134.relTerm (v j) (u j))

/-- The integrated jump-hazard budget of the original 4k-1 block:
2k active A terms, 2k-1 active B terms, 2k-1 cross pairs and the physical
endpoint correction. This groups the actual sector/exiting charges,
but is not yet the KL of an arbitrary integrated Palm path-block. -/
theorem reflected_charge_budget (r0 : 0 < ∑ j : Inside d, entering C d j) (k : ℕ) (hk : 1 ≤ k) :
    let n : ℝ := 2*k
    n*internalHazardCharge C d+(n-1)*internalHazardCharge C (opp d)+
      (n-1)*U12B161.crossingEntropy C d+endpointCharge C d≤n*dissipation C := by
  intro n
  have nn : 0≤n := by dsimp only [n]; positivity
  have n1 : 0≤n-1 := by
    dsimp only [n]
    have h : (1:ℝ)≤k := by exact_mod_cast hk
    linarith
  have a := active_internal_le C d
  have b := active_internal_le C (opp d)
  have bp : 0≤sectorEntropy C (opp d) := b.1.trans b.2
  have e : endpointCharge C d≤U12B161.crossingEntropy C d :=
    U12B161.boundary_jeffreys_price C d r0
  have ea := mul_le_mul_of_nonneg_left a.2 nn
  have eb := mul_le_mul_of_nonneg_left b.2 n1
  have sb := mul_le_mul_of_nonneg_right (show n-1≤n by linarith) bp
  rw [entropy_three_groups C d]
  linarith only [ea,eb,sb,e]

end
end U12B164
