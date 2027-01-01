/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Picture
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Integrate

/-! # Masses, bills and pair scores of a picture -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Window MeasureTheory

namespace Picture

variable {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)

/-- The sum of the masses `m` of the cells. -/
def M := ∑ i, (P.C i).m
/-- The sum of the squared cell masses. -/
def Q := ∑ i, (P.C i).m ^ 2
/-- The factor `exp (-gap)` of the return. -/
def z := exp (-P.e.gap)
/-- The moment of cell `i` at exponent `-1/2`. -/
def L (i) := (P.C i).moment P.S (-1/2)
/-- The moment of cell `i` at exponent `1/2`. -/
def H (i) := (P.C i).moment P.S (1/2)

/-- The product of the total moments at `-1/2` and at `1/2`. -/
def area := (∑ i, P.L i) * (∑ i, P.H i)
/-- The sum over cells of the product of their two half-integer moments. -/
def stake := ∑ i, P.L i * P.H i

theorem sum_slot (f : Strip → ℝ) :
    ∑ j, f (P.plan.slot j) =
    ∑ i, ((∑ u, f ((P.C i).strip P.S P.t u)) +
           ∑ u, f (((P.C i).echo P.e).strip P.S P.t u)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Fintype.sum_bool,add_comm]
  rfl

theorem mass : P.plan.mass = (1 + exp (-P.e.gap/2)) * P.M * width := by
  rw [Layout.mass,P.sum_slot Strip.mass,M,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Cell.mass,Cell.mass]
  simp only [Cell.echo]
  cash

theorem cover : P.plan.cover = 2 * (1+P.z) * P.area := by
  have left : P.plan.moment (-1/2) = exp (-1/2*P.t) * (2 * ∑ i, P.L i) := by
    rw [Layout.moment,P.sum_slot (fun q => q.moment (-1/2)),Finset.mul_sum  _ _ (2:ℝ),
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cell.moment_total,Cell.moment_total,Cell.echo_left,L]
    cash
  have right : P.plan.moment (1/2) = exp (1/2*P.t) * ((1+P.z) * ∑ i, P.H i) := by
    rw [Layout.moment,P.sum_slot (fun q => q.moment (1/2)),Finset.mul_sum _ _
        (1+P.z),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cell.moment_total,Cell.moment_total,Cell.echo_right,H,z]
    cash
  rw [Layout.cover,left,right,mul_mul_mul_comm (exp _) _ (exp _),← exp_add,
      show -1/2*P.t+1/2*P.t=0 by cash,exp_zero,area]
  cash

variable {θ} (R : Tracks A θ) (χ : Color)

open scoped Classical in
/-- The mass-weighted cell score of `F` and `G` plus their two crossed moment products. -/
def cellFee (F G : Cell) :=
  F.m * G.m *
    P.S.P.cellScore P.S.X R χ F.x G.x (F.σ*G.σ) P.t (F.a,G.a) +
    (F.moment P.S (-1/2)*G.moment P.S (1/2) + G.moment P.S (-1/2)*F.moment P.S (1/2))

open scoped Classical in
/-- The sum over active layers of the cell fee from layer `h` of cell `i` to cell `j`. -/
def bill (i j : I) :=
  ∑ h : Bool, if P.On i j h then P.cellFee R χ (P.layer i h) (P.C j) else 0

open scoped Classical in
theorem reward :
    P.plan.reward R χ = ∑ i, ∑ j, P.bill R χ i j := by
  rw [Layout.reward,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma,bill]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  let F := P.layer i h
  let G := P.C j
  let arcPay (p : PPIdx) :=
    F.m * G.m *
      (weight p * P.S.P.reward P.S.X R χ p F.x G.x (F.σ * G.σ) P.t (F.a,G.a))
  refine Eq.trans (b := ∑ p ∈ P.arc i j h, arcPay p) ?_ ?_
  · rw [← Finset.sum_attach _ arcPay]
    refine Finset.sum_congr (by ext; simp) fun p _ => ?_
    exact Cell.reward F P.S P.t G P.d P.jitter_ok R χ p (P.arc_data p.property).2.1
  · unfold arc
    split
    · unfold arcPay F G
      rw [← Finset.mul_sum, cellFee, Palette.cellScore, ← Cell.charge]
      cash
    · simp

open scoped Classical in
/-- The product of the masses of cells `i` and `j` times their sorted score. -/
def pair (i j : I) :=
  (P.C i).m * (P.C j).m *
    P.S.P.sortedScore P.S.X R χ P.e.ζ P.e.gap
      (P.C i).x (P.C j).x ((P.C i).σ*(P.C j).σ) P.t ((P.C i).a,(P.C j).a)

open scoped Classical in
omit [Fintype I] in
private theorem pair_lt {i j} (h : (P.C i).x < (P.C j).x) :
    P.pair R χ i j =
      P.bill R χ i j + P.bill R χ j i - (2+P.z)*(P.L i*P.H j + P.L j*P.H i) := by
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  rw [pair, Palette.sortedScore, ite_eq_left h, Palette.echoScore, bill, bill]
  simp only [Prod.swap_prod_mk, Fintype.univ_bool, On, ne_eq, ne, not_false_eq_true, h,
      implies_true, and_self, ↓reduceIte, cellFee, Finset.mem_singleton, Bool.true_eq_false,
      Finset.sum_insert, true_layer, Cell.echo_left, Cell.echo_right, Finset.sum_singleton,
      false_layer, ne.symm, not_lt_of_ge h.le, imp_false, Bool.not_eq_false, true_and,
      Finset.sum_ite_eq', Finset.mem_insert, or_false]
  simp only [Cell.echo, L,H,z]
  rw [show P.e.ζ * (P.C i).σ * (P.C j).σ = P.e.ζ * ((P.C i).σ * (P.C j).σ) by cash,
      show P.e.ζ * (P.C j).σ * (P.C i).σ = P.e.ζ * ((P.C i).σ * (P.C j).σ) by cash]
  cash

open scoped Classical in
omit [Fintype I] in
theorem pair_eq (i j : I) :
    (if i=j then 0 else P.pair R χ i j) =
      P.bill R χ i j + P.bill R χ j i - (2+P.z)*(P.L i*P.H j + P.L j*P.H i)
        + (if i=j then 2*(2+P.z)*(P.L i*P.H i) else 0) := by
  split
  next hij =>
    subst j
    simp only [bill, Fintype.univ_bool, On, ne_eq, not_true_eq_false, lt_self_iff_false, imp_false,
        Bool.not_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_sub]
    cash
  next hij =>
    rcases lt_or_gt_of_ne
      (show (P.C i).x ≠ (P.C j).x by cash [P.apart i j hij]) with h | h
    · rw [P.pair_lt _ _ h, add_zero]
    have e : P.pair R χ i j = P.pair R χ j i := by
      rw [pair,pair,Palette.sortedScore,Palette.sortedScore, ite_eq_right h.not_gt, ite_eq_left h,
          mul_comm (P.C i).m, mul_comm (P.C i).σ]
      rfl
    rw [e, P.pair_lt _ _ h]
    cash

open scoped Classical in
theorem residual :
    (∑ i, ∑ j, if i=j then 0 else P.pair R χ i j) / 2 =
      P.plan.reward R χ - P.plan.cover + P.z * P.area + (2+P.z) * P.stake := by
  simp_rw [P.pair_eq]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [reward, cover]
  have h : (∑ i, ∑ j, P.bill R χ j i) = ∑ i, ∑ j, P.bill R χ i j := Finset.sum_comm
  cash unfold [area,stake]

open scoped Classical in
theorem M_nonneg : 0 ≤ P.M := Finset.sum_nonneg fun i _ => (P.C i).pos.le

open scoped Classical in
theorem Q_nonneg : 0 ≤ P.Q := Finset.sum_nonneg fun _ _ => sq_nonneg _

open scoped Classical in
omit [Fintype I] in
theorem z_bound : 0 ≤ P.z ∧ P.z ≤ 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by cash [P.e.large,logp_pos P.e.p])⟩

open scoped Classical in
omit [Fintype I] in
private theorem cross (i j : I) :
    P.L i * P.H j ≤ bank P.S.X ^ 2 * exp (((P.C j).x-(P.C i).x)/2) *
      ((P.C i).m * (P.C j).m) := by
  unfold L H Cell.moment
  rw [show ((P.C j).x-(P.C i).x)/2 = -1/2*(P.C i).x + 1/2*(P.C j).x by cash,exp_add]
  refine le_trans (b := (P.C i).m * exp (-1/2*(P.C i).x) * bank P.S.X *
    ((P.C j).m * exp (1/2*(P.C j).x) * bank P.S.X)) ?_ (le_of_eq (by cash))
  have pi := (P.C i).pos
  have pj := (P.C j).pos
  have pb := bank_nonneg P.S.X
  have pf := (P.C j).factor_nonneg P.S (1/2)
  gcongr <;> exact Cell.factor_le _ _ (by norm_num)

open scoped Classical in
theorem stake_le : P.stake ≤ bank P.S.X ^2 * P.Q := by
  rw [Q,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [sub_self,zero_div,exp_zero,mul_one,sq] using P.cross i i

open scoped Classical in
theorem area_le : P.area ≤ bank P.S.X ^2 * exp (P.U/2) * P.M^2 := by
  rw [area,sq P.M,M, Finset.sum_mul_sum,Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (P.cross i j).trans ?_
  have pi := (P.C i).pos
  have pj := (P.C j).pos
  gcongr
  cash [P.inside i,P.inside j]

open scoped Classical in
theorem count : (Fintype.card I : ℝ) ≤ max P.U 0 + 1 := by
  let n := ⌊P.U⌋₊+1
  let f (i : I) : Fin n := ⟨⌊(P.C i).x⌋₊,Nat.lt_succ_of_le (Nat.floor_le_floor (P.inside i).2)⟩
  have hf : Function.Injective f := by
    intro i j he
    have h : ⌊(P.C i).x⌋₊ = ⌊(P.C j).x⌋₊ := congrArg Fin.val he
    by_contra hn
    cash [P.inside i,P.inside j,P.apart i j hn] over ℝ
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at h
  cash

end Picture
end OAI.NumberTheory.RankCircuits.Assembly
