/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45FiniteCertSigns

/-!
Pointwise physical mass bounds for comparison coefficients on finite frames.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.GeneralEarlyFinite
open C003B.BlockGap
variable {k I J L : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [Fintype J] [Fintype L]

/-- A nonnegative comparison coefficient is capped on its actual physical mass;
a negative coefficient is discarded using comparison positivity. -/
theorem coefficient_cap (A t v : ℝ) (hv : 0 ≤ v) (hdef : v ≤ t) :
    A*v≤ max 0 A*t := by
  calc
    A*v≤ max 0 A*v := mul_le_mul_of_nonneg_right (le_max_right _ _) hv
    _≤ max 0 A*t := mul_le_mul_of_nonneg_left hdef (le_max_left _ _)

omit [DecidableEq k] in
/-- Finite accounting on one actual packet, with positive parts allowing all
supporting slopes. Geometry and comparison deficits are supplied independently. -/
theorem finite_pointwise_upper
    (tau Pperp : Matrix k k ℂ)
    (P a lambda alpha eta g input0 input1 : ℝ)
    (B omega z x cap t0 t1 k0 l1 : I → ℝ)
    (tL kL : J → ℝ) (tR lR : L → ℝ)
    (hTau : tau.PosSemidef) (hPerp : Pperp.PosSemidef)
    (hP : 0 ≤ P) (halpha : 0 ≤ alpha) (heta : 0 ≤ eta)
    (hMass : (1 : ℝ) = (∑ i, omega i) + (∑ j, tL j) +
      (∑ u, tR u) + rTr (tau * Pperp))
    (hG : g = (∑ i, B i * (k0 i + l1 i)) +
      a * (∑ j, kL j) + a * (∑ u, lR u))
    (hInput0 : input0 = (∑ i, k0 i) + (∑ j, kL j))
    (hInput1 : input1 = (∑ i, l1 i) + (∑ u, lR u))
    (hz : ∀ i, omega i * z i = t0 i + t1 i)
    (hx : ∀ i, omega i * x i = t0 i)
    (hPairDef : ∀ i, k0 i ≤ t0 i ∧ l1 i ≤ t1 i)
    (hPairPos : ∀ i, 0 ≤ k0 i ∧ 0 ≤ l1 i)
    (hOmega : ∀ i, 0 ≤ omega i)
    (hCap : ∀ i, x i ≤ cap i)
    (hSupport : ∀ i, alpha * max 0 (B i - lambda) * z i + eta * cap i ≤ P)
    (hLeftDef : ∀ j, kL j ≤ tL j) (hLeftPos : ∀ j, 0 ≤ kL j)
    (hRightDef : ∀ u, lR u ≤ tR u) (hRightPos : ∀ u, 0 ≤ lR u)
    (hLeftMass : ∀ j, 0 ≤ tL j) (hRightMass : ∀ u, 0 ≤ tR u)
    (hUnpairedL : max 0 (alpha * (a - lambda) + eta) ≤ P)
    (hUnpairedR : max 0 (alpha * (a - lambda)) ≤ P) :
    alpha*(g-lambda*(input0+input1))+eta*input0≤P := by
  have hPairs : ∀ i, alpha*(B i-lambda)*(k0 i+l1 i)+eta*k0 i≤P*omega i := by
    intro i
    have hpair := coefficient_cap (B i-lambda) (t0 i+t1 i) (k0 i+l1 i)
      (add_nonneg (hPairPos i).1 (hPairPos i).2) (add_le_add (hPairDef i).1 (hPairDef i).2)
    have h1 := mul_le_mul_of_nonneg_left hpair halpha
    have h2 := mul_le_mul_of_nonneg_left (hPairDef i).1 heta
    have h3 := mul_le_mul_of_nonneg_left (hCap i) (mul_nonneg heta (hOmega i))
    have h4 := mul_le_mul_of_nonneg_left (hSupport i) (hOmega i)
    rw [←hz i] at h1
    rw [←hx i] at h2
    nlinarith
  have hLeft : ∀ j, (alpha*(a-lambda)+eta)*kL j≤P*tL j := by
    intro j
    exact (coefficient_cap _ _ _ (hLeftPos j) (hLeftDef j)).trans
      (mul_le_mul_of_nonneg_right hUnpairedL (hLeftMass j))
  have hRight : ∀ u, alpha*(a-lambda)*lR u≤P*tR u := by
    intro u
    exact (coefficient_cap _ _ _ (hRightPos u) (hRightDef u)).trans
      (mul_le_mul_of_nonneg_right hUnpairedR (hRightMass u))
  have hsum1 := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hPairs i)
  have hsum2 := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hLeft j)
  have hsum3 := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hRight u)
  have hcomp : 0≤P*rTr (tau*Pperp) :=
    mul_nonneg hP (rTr_mul_nonneg hTau hPerp)
  have hrewrite : alpha*(g-lambda*(input0+input1))+eta*input0 =
      (∑ i, (alpha*(B i-lambda)*(k0 i+l1 i)+eta*k0 i))+
      (∑ j, (alpha*(a-lambda)+eta)*kL j)+
      (∑ u, alpha*(a-lambda)*lR u) := by
    rw [hG,hInput0,hInput1]
    simp only [mul_assoc,mul_add,mul_sub,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ←Finset.mul_sum]
    ring
  rw [hrewrite]
  simp only [←Finset.mul_sum] at hsum1 hsum2 hsum3 ⊢
  have htotal : P=P*((∑ i,omega i)+(∑ j,tL j)+(∑ u,tR u)+rTr (tau*Pperp)) := by
    rw [←hMass]; ring
  nlinarith

end C149.GeneralEarlyFinite
