/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149EffectScalarExtreme
public import LeanPool.C149.C149GeneralRateOperators
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The almost-projective comparison effect of Appendix D. The scalar linear
programme is taken in an eigenbasis of the original arbitrary complex effect;
this is not a common eigenbasis assumption on any physical input. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.AlmostProjectiveEffect
open C003B.BlockGap C149.GeneralRateProfile C149.DRE43ThresholdSupport
open C149.GeneralOperatorDensity C149.EffectScalarExtreme
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Exact linear coefficients for a comparison varied in one arbitrary unitary
basis. The tested matrix need not commute with that basis or be Hermitian. -/
theorem rateMatrix_pairing (F : Matrix.unitaryGroup H ℂ) (x : H → ℝ)
    (A : Matrix H H ℂ) :
    rTr (rateMatrix F x*A)=pairing (fun i => (((F : Matrix H H ℂ)ᴴ*A*F) i i).re) x := by
  rw [rTr_mul_comm]
  unfold rateMatrix
  rw [←frame_trace_cycle]
  simp [rTr,Matrix.trace,Matrix.mul_diagonal,pairing,Complex.mul_re]

/-- Every feasible effect admits an almost-projective feasible replacement
whose objective is at least as large. The cost and objective are arbitrary
complex matrix trace tests; only their real traces enter the programme. -/
theorem exists_replacement (A B E : Matrix H H ℂ) (b : ℝ)
    (hE : 0 ≤ E ∧ E ≤ 1) (hbudget : rTr (E * A) ≤ b) :
    ∃ (F : Matrix.unitaryGroup H ℂ) (x : H → ℝ),
      (∀ i, 0≤x i ∧ x i≤1) ∧
      (∀ i j, 0<x i → x i<1 → 0<x j → x j<1 → i=j) ∧
      rTr (rateMatrix F x*A)≤b ∧
      rTr (E*B)≤rTr (rateMatrix F x*B) := by
  obtain ⟨F,e,he,helo,hehi⟩ := exists_capped_rate_representation E 1 hE.1.posSemidef
    (by simpa using hE.2)
  let a : H → ℝ := fun i => (((F : Matrix H H ℂ)ᴴ*A*F) i i).re
  let m : H → ℝ := fun i => (((F : Matrix H H ℂ)ᴴ*B*F) i i).re
  have hne : (feasible a b).Nonempty := by
    refine ⟨e,fun i => ⟨helo i,hehi i⟩,?_⟩
    simpa only [a,←rateMatrix_pairing,he] using hbudget
  obtain ⟨x,hx,hmax,hfrac⟩ := exists_almostBinary_max a m b hne
  refine ⟨F,x,hx.1,hfrac,?_,?_⟩
  · simpa only [a,rateMatrix_pairing] using hx.2
  · have hm := hmax e ⟨fun i => ⟨helo i,hehi i⟩,by
      simpa only [a,←rateMatrix_pairing,he] using hbudget⟩
    simpa only [m,←rateMatrix_pairing,he] using hm

theorem rateMatrix_complement (F : Matrix.unitaryGroup H ℂ) (x : H → ℝ) :
    1-rateMatrix F x=rateMatrix F (fun i => 1-x i) := by
  have hd : diagonal (fun i => ((1-x i:ℝ):ℂ))=
      1-diagonal (fun i => (x i:ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  simp only [rateMatrix,hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
  rw [show (F : Matrix H H ℂ)*(F : Matrix H H ℂ)ᴴ=1 from Unitary.coe_mul_star_self F]

lemma rateMatrix_rank_eq_positive_cut (F : Matrix.unitaryGroup H ℂ) (x : H → ℝ)
    (hx : ∀ i, 0 ≤ x i) : (rateMatrix F x).rank=(rateCut x 0).card := by
  classical
  have hFadj : IsUnit ((F : Matrix H H ℂ)ᴴ).det :=
    Matrix.isUnit_det_of_left_inverse (Unitary.coe_mul_star_self F)
  unfold rateMatrix
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hFadj,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (UnitaryGroup.det_isUnit F),
    Matrix.rank_diagonal,Fintype.card_subtype]
  change (Finset.univ.filter (fun i => (x i:ℂ)≠0)).card=(rateCut x 0).card
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,rateCut]
  constructor
  · intro hi
    have hr : x i≠0 := by exact_mod_cast hi
    exact lt_of_le_of_ne (hx i) (Ne.symm hr)
  · intro hi
    exact_mod_cast hi.ne'

/-- Actual matrix ranks are bounded by n+1 once at most one of the effect's
spectral coordinates is fractional. -/
theorem rank_sum_le (F : Matrix.unitaryGroup H ℂ) (x : H → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hfrac : ∀ i j, 0 < x i → x i < 1 → 0 < x j → x j < 1 → i = j) :
    (rateMatrix F x).rank+(1-rateMatrix F x).rank≤Fintype.card H+1 := by
  classical
  rw [rateMatrix_complement,
    rateMatrix_rank_eq_positive_cut F x (fun i => (hx i).1),
    rateMatrix_rank_eq_positive_cut F (fun i => 1-x i)
      (fun i => sub_nonneg.mpr (hx i).2)]
  let S : Finset H := Finset.univ.filter (fun i => 0<x i)
  let T : Finset H := Finset.univ.filter (fun i => x i<1)
  have hT : rateCut (fun i => 1-x i) 0=T := by
    ext i
    simp [rateCut,T,sub_pos]
  change S.card+(rateCut (fun i => 1-x i) 0).card≤Fintype.card H+1
  rw [hT]
  have hu : S ∪ T=Finset.univ := by
    ext i
    simp only [S,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro _; trivial
    · intro _
      by_cases hi : 0<x i
      · exact Or.inl hi
      · exact Or.inr (by linarith [(hx i).1])
  have hi : (S ∩ T).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    simp only [S,T,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
    exact hfrac i j hi.1 hi.2 hj.1 hj.2
  have hc := Finset.card_union_add_card_inter S T
  rw [hu,Finset.card_univ] at hc
  omega

/-- A unitary diagonalization of the actual effect with at most one
fractional eigenvalue, counted with multiplicity. -/
def AlmostProjective (E : Matrix H H ℂ) : Prop :=
  ∃ (F : Matrix.unitaryGroup H ℂ) (x : H → ℝ),
    E=rateMatrix F x ∧ (∀ i, 0≤x i ∧ x i≤1) ∧
    (∀ i j, 0<x i → x i<1 → 0<x j → x j<1 → i=j)

theorem exists_almostProjective_maximizer (A B E : Matrix H H ℂ) (b : ℝ)
    (hE : 0 ≤ E ∧ E ≤ 1) (hbudget : rTr (E * A) ≤ b)
    (hmax : ∀ Q : Matrix H H ℂ, (0≤Q ∧ Q≤1) → rTr (Q*A)≤b →
      rTr (Q*B)≤rTr (E*B)) :
    ∃ Q : Matrix H H ℂ, (0≤Q ∧ Q≤1) ∧ rTr (Q*A)≤b ∧
      (∀ R : Matrix H H ℂ, (0≤R ∧ R≤1) → rTr (R*A)≤b →
        rTr (R*B)≤rTr (Q*B)) ∧ AlmostProjective Q ∧
      Q.rank+(1-Q).rank≤Fintype.card H+1 := by
  obtain ⟨F,x,hx,hfrac,hb,hm⟩ := exists_replacement A B E b hE hbudget
  let Q := rateMatrix F x
  have hQ : 0≤Q ∧ Q≤1 := by
    obtain ⟨h0,h1⟩ := rateMatrix_bounds F x 1 (fun i => (hx i).1) (fun i => (hx i).2)
    exact ⟨h0.nonneg,by simpa using h1⟩
  refine ⟨Q,hQ,hb,?_,⟨F,x,rfl,hx,hfrac⟩,rank_sum_le F x hx hfrac⟩
  intro R hR hbR
  exact (hmax R hR hbR).trans hm

/-- Existence from any actual primal maximizer, with its maximum preserved.
The last bound is the ordinary Matrix.rank sum, not a supplied rank predicate. -/
theorem exists_rankSmall_maximizer (A B E : Matrix H H ℂ) (b : ℝ)
    (hE : 0 ≤ E ∧ E ≤ 1) (hbudget : rTr (E * A) ≤ b)
    (hmax : ∀ Q : Matrix H H ℂ, (0≤Q ∧ Q≤1) → rTr (Q*A)≤b →
      rTr (Q*B)≤rTr (E*B)) :
    ∃ Q : Matrix H H ℂ, (0≤Q ∧ Q≤1) ∧ rTr (Q*A)≤b ∧
      (∀ R : Matrix H H ℂ, (0≤R ∧ R≤1) → rTr (R*A)≤b →
        rTr (R*B)≤rTr (Q*B)) ∧ Q.rank+(1-Q).rank≤Fintype.card H+1 := by
  obtain ⟨F,x,hx,hfrac,hb,hm⟩ := exists_replacement A B E b hE hbudget
  let Q := rateMatrix F x
  have hQ : 0≤Q ∧ Q≤1 := by
    obtain ⟨h0,h1⟩ := rateMatrix_bounds F x 1 (fun i => (hx i).1) (fun i => (hx i).2)
    exact ⟨h0.nonneg,by simpa using h1⟩
  refine ⟨Q,hQ,hb,?_,rank_sum_le F x hx hfrac⟩
  intro R hR hbR
  exact (hmax R hR hbR).trans hm

end C149.AlmostProjectiveEffect
