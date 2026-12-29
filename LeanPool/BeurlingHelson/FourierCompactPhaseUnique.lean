/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic

/-! # Uniqueness of character and phase decompositions -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactPhaseUnique
open scoped BigOperators
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [PreconnectedSpace G]

theorem equal_phase_difference_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (P Q : C(X, ℝ)) (h : ∀ x, Circle.exp (P x) = Circle.exp (Q x)) (a x : X) :
    P x-Q x=P a-Q a := by
  let R : X→ℝ := fun x=>P x-Q x
  have hc : Continuous R := P.continuous.sub Q.continuous
  have he (x : X) : Circle.exp (R x)=1 := by unfold R; rw [Circle.exp_sub,h];simp
  exact Circle.isCoveringMap_exp.const_of_comp hc (fun x y=>by rw [he,he]) x a

/-- A continuous real logarithm of a character (up to a scalar) has zero
oscillation on a compact connected group. No duality theorem is involved. -/
theorem real_character_lift_constant (P : C(G, ℝ)) (χ : G →* Circle)
    (a : Circle) (h : ∀ x, Circle.exp (P x) = a * χ x) : ∀ x,P x=P 1 := by
  have hstep (x y : G) : P (x*y)-P x=P y-P 1 := by
    let R : G→ℝ := fun x=>P (x*y)-P x
    have hR : Continuous R := by unfold R;fun_prop
    have he (x : G) : Circle.exp (R x)=χ y := by
      unfold R
      rw [Circle.exp_sub,h,h,map_mul]
      rw [←mul_assoc,mul_div_cancel_left]
    have H := Circle.isCoveringMap_exp.const_of_comp hR (fun s t=>by rw [he,he]) x 1
    simpa [R] using H
  intro x
  by_contra hn
  have hR : BddAbove (Set.range P) := (isCompact_range P.continuous).bddAbove
  have hL : BddBelow (Set.range P) := (isCompact_range P.continuous).bddBelow
  obtain ⟨B,hB⟩:=hR
  obtain ⟨A,hA⟩:=hL
  have hp (n : ℕ) : P (x^n)=P 1+(n:ℝ)*(P x-P 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hs := hstep (x^n) x
      rw [ih] at hs
      push_cast
      linarith
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · obtain ⟨n,hn⟩:=exists_nat_gt ((P 1-A)/(P 1-P x))
    have hh := (div_lt_iff₀ (sub_pos.mpr hneg)).mp hn
    have hmin := hA (Set.mem_range_self (x^n))
    rw [hp] at hmin
    nlinarith
  · obtain ⟨n,hn⟩:=exists_nat_gt ((B-P 1)/(P x-P 1))
    have hh := (div_lt_iff₀ (sub_pos.mpr hpos)).mp hn
    have hmax := hB (Set.mem_range_self (x^n))
    rw [hp] at hmax
    nlinarith

/-- Any two continuous real-phase/character decompositions of one unitary
function differ by a real constant. -/
theorem character_phase_difference_constant (P Q : C(G, ℝ)) (χ ψ : G →* Circle)
    (h : ∀ x, Circle.exp (P x) * χ x = Circle.exp (Q x) * ψ x) :
    ∀ x,P x-Q x=P 1-Q 1 := by
  let R : C(G,ℝ) := P-Q
  let φ : G→*Circle := {
    toFun := fun x=>ψ x/χ x
    map_one' := by simp
    map_mul' := by intro x y;rw [map_mul,map_mul,mul_div_mul_comm] }
  have hR (x : G) : Circle.exp (R x)=(1:Circle)*φ x := by
    change Circle.exp (P x-Q x)=_
    rw [Circle.exp_sub,one_mul]
    change Circle.exp (P x)/Circle.exp (Q x)=ψ x/χ x
    have H:=h x
    calc
      _ = (Circle.exp (P x)*χ x)/(Circle.exp (Q x)*χ x) := by
          rw [mul_div_mul_comm,div_self',mul_one]
      _ = (Circle.exp (Q x)*ψ x)/(Circle.exp (Q x)*χ x) := by rw [H]
      _ = _ := by rw [mul_div_mul_left_eq_div]
  exact real_character_lift_constant R φ 1 hR

end FourierCompactPhaseUnique

end
end FourierBank
