/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzdReverseBudget
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzbLinearClock

/-! Supports the binary-movie formalization, beginning with `relLog`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
variable (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
/-- Log ratio of the proposed interior mass to the stationary mass of a state. -/
def relLog (p : Inside b → ℝ) (i : Inside b) := Real.log (p i/C.π i)
/-- Unnormalized relative entropy of the surviving interior row against the stationary weights. -/
def potential (t : ℝ) := ∑ i : Inside b,ageRow P t i*relLog C b (ageRow P t) i
/-- Derivative expression for the relative-entropy potential of the surviving interior row. -/
def potRate (t : ℝ) := ∑ i : Inside b,velocity P t i*(relLog C b (ageRow P t) i+1)
theorem potential_deriv (t : ℝ) (hp : ∀ i, 0 < ageRow P t i) :
    HasDerivAt (potential C b g hg) (potRate C b g hg t) t := by
  apply HasDerivAt.fun_sum;intro i _
  have d := age_forward P t i
  have dl := (d.div_const (C.π i)).log (div_ne_zero (hp i).ne' (C.positive _).ne')
  convert d.mul dl using 1 <;> try rfl
  unfold relLog velocity moveRow
  field_simp [(hp i).ne',(C.positive _).ne']
/-- Internal entropy-production sum formed from the two directed fluxes at the same age. -/
def transientEP (t : ℝ) := ∑ i,∑ j,ageFlux P t i j*Real.log (ageFlux P t i j/ageFlux P t j i)
/-- Contribution of a jump to an outside state to the entropy and potential balance. -/
def edgeLeak (p : Inside b → ℝ) (i : Inside b) (e : X) :=
    if b e then 0 else p i*C.rate i e*(affinityQ C i e+relLog C b p i+1)
theorem split_log (t : ℝ) (hp : ∀ i, 0 < ageRow P t i) (i j : Inside b) :
    ageFlux P t i j*Real.log (ageFlux P t i j/ageFlux P t j i)=
    ageFlux P t i j*(affinityQ C i j+relLog C b (ageRow P t) i-relLog C b (ageRow P t) j) := by
  by_cases h : 0<C.rate i j
  · have hv:=C.reciprocal _ _ h
    let p:=ageRow P t
    change (p i*C.rate i j)*Real.log ((p i*C.rate i j)/(p j*C.rate j i))=_
    simp only [affinityQ,flux,relLog,ageFlux]
    change (p i*C.rate i j)*Real.log ((p i*C.rate i j)/(p j*C.rate j i))=(p i*C.rate i j)*_
    dsimp [p]
    simp only [Real.log_div (mul_pos (hp _) h).ne' (mul_pos (hp _) hv).ne',
      Real.log_div (mul_pos (C.positive _) h).ne' (mul_pos (C.positive _) hv).ne',
      Real.log_mul (hp _).ne' h.ne',Real.log_mul (hp _).ne' hv.ne',
      Real.log_mul (C.positive _).ne' h.ne',Real.log_mul (C.positive _).ne' hv.ne',
      Real.log_div (hp _).ne' (C.positive _).ne'];ring
  · have z:=(not_lt.mp h).antisymm (C.nonneg ..)
    have zz : ageFlux P t i j=0 := by change ageRow P t i*C.rate i j=0;rw [z,mul_zero]
    simp [zz]
theorem transient_entropy_balance (t : ℝ) (hp : ∀ i, 0 < ageRow P t i) :
    transientEP C b g hg t+potRate C b g hg t=
    (∑ i : Inside b,ageRow P t i*rowKL C i)-∑ i,∑ e,edgeLeak C b (ageRow P t) i e := by
  let p:=ageRow P t;let w:=relLog C b p
  have v : potRate C b g hg t=(∑ i,∑ j,ageFlux P t i j*((w j+1)-(w i+1)))-
      ∑ i,p i*escapePart P i*(w i+1) := by
    unfold potRate velocity;simp_rw [move_net];simp only [sub_mul,Finset.sum_sub_distrib]
    rw [weak_net];rfl
  rw [v];unfold transientEP;simp_rw [split_log C b g hg t hp]
  rw [←add_sub_assoc,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _
  have eq := palette_sum b (fun j => p i*C.rate i j*affinityQ C i j)
  have hr : p i*rowKL C i=∑ j,p i*C.rate i j*affinityQ C i j := by
    simp only [rowKL,Finset.mul_sum,mul_assoc]
  change _=p i*rowKL C i-_
  rw [hr,←eq,← Finset.sum_add_distrib]
  simp only [escapePart,Finset.sum_mul,Finset.mul_sum]
  change (∑ j : Inside b,((p i*C.rate i j)*(affinityQ C i j+w i-w j)+(p i*C.rate i j)*((w j+1)-(w
    i+1))))-
    (∑ e,p i*(if b e then 0 else C.rate i e)*(w i+1))=_
  have hh (j : Inside b) : (p i*C.rate i j)*(affinityQ C i j+w i-w j)+(p i*C.rate i j)*((w j+1)-(w
    i+1))=p i*C.rate i j*affinityQ C i j := by ring
  simp_rw [hh]
  have ext : (∑ e,if b e then 0 else p i*C.rate i e*affinityQ C i e)-
      (∑ e,edgeLeak C b p i e)= -(∑ e,p i*(if b e then 0 else C.rate i e)*(w i+1)) := by
    rw [←Finset.sum_sub_distrib,←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro e _
    cases he : b e <;> simp [edgeLeak,he,w]; ring
  change _=(_+_)-∑ e,edgeLeak C b p i e
  rw [add_sub_assoc,ext,sub_eq_add_neg]
end A62U12.Ideal
