/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45G5G6SamePacket

/-! Finite scalar accounting for the source DRE45 CERT. This is algebra
on one fixed packet; the physical packet-to-data specialization is separate. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45FiniteScalarCert
open C003B.BlockGap

variable {k I J L : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [Fintype J] [Fintype L]

omit [DecidableEq k] in
/-- The complement mass in the same physical G5 packet is nonnegative. -/
theorem complement_trace_nonneg
    (tau Pperp : Matrix k k ℂ)
    (hTau : tau.PosSemidef) (hPerp : Pperp.PosSemidef) :
    0 ≤ rTr (tau * Pperp) :=
  rTr_mul_nonneg hTau hPerp

omit [Fintype k] in
/-- The source physical lower spectral bound supplies tau positivity. -/
theorem physical_tau_psd
    (tau : Matrix k k ℂ) (m : ℝ)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau) :
    tau.PosSemidef := by
  apply Matrix.LE.le.posSemidef
  exact le_trans (Matrix.PosSemidef.smul Matrix.PosSemidef.one (le_of_lt hm)).nonneg hlo

/-- G5's PSD unused complement has nonnegative physical tau mass. -/
theorem physical_complement_trace_nonneg
    (tau Pperp : Matrix k k ℂ) (m : ℝ)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hPerp : Pperp.PosSemidef) :
    0 ≤ rTr (tau * Pperp) :=
  complement_trace_nonneg tau Pperp (physical_tau_psd tau m hm hlo) hPerp

omit [DecidableEq k] in
/-- The source identity C0+C1=tau identifies a single physical
vector's two comparison masses, with no diagonalization of C0 or C1. -/
theorem same_vector_mass_split
    (tau C0 C1 : Matrix k k ℂ) (u : Matrix k Unit ℂ)
    (hSplit : C0 + C1 = tau) :
    ((uᴴ*tau*u) () ()).re =
      ((uᴴ*C0*u) () ()).re + ((uᴴ*C1*u) () ()).re := by
  rw [← hSplit]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re]

/-- The paired contribution in (CERT), before summing planes. -/
theorem pair_cert_eq
    (P a lambda cap B omega z x t0 t1 k0 l1 : ℝ)
    (hz : omega * z = t0 + t1) (hx : omega * x = t0) :
    (B+a-2*lambda)*(t0-k0) + (B-lambda)*(t1-l1)
      + (a-lambda)*omega*(cap-x)
      + omega*(P-((B-lambda)*z+(a-lambda)*cap))
      = P*omega-((B-lambda)*(k0+l1)+(a-lambda)*k0) := by
  linear_combination -(B-lambda)*hz - (a-lambda)*hx

/-- Unpaired left and right sectors in (CERT). -/
theorem left_cert_eq (P a lambda t k : ℝ) :
    2*(a-lambda)*(t-k)+(P-2*(a-lambda))*t
      = P*t-(a*k-lambda*k+(a-lambda)*k) := by ring

theorem right_cert_eq (P a lambda t l : ℝ) :
    (a-lambda)*(t-l)+(P-(a-lambda))*t
      = P*t-(a*l-lambda*l) := by ring

omit [DecidableEq k] in
/-- Exact finite CERT identity, using one data packet and the physical
complement trace. It does not assert scalar-support nonnegativity. -/
theorem finite_CERT
    (tau Pperp : Matrix k k ℂ)
    (P a lambda g input0 input1 : ℝ)
    (B omega z x cap t0 t1 k0 l1 : I → ℝ)
    (tL kL : J → ℝ) (tR lR : L → ℝ)
    (hMass : (1 : ℝ) = (∑ i, omega i) + (∑ j, tL j) +
      (∑ u, tR u) + rTr (tau * Pperp))
    (hG : g = (∑ i, B i * (k0 i + l1 i)) +
      a * (∑ j, kL j) + a * (∑ u, lR u))
    (hInput0 : input0 = (∑ i, k0 i) + (∑ j, kL j))
    (hInput1 : input1 = (∑ i, l1 i) + (∑ u, lR u))
    (hz : ∀ i, omega i * z i = t0 i + t1 i)
    (hx : ∀ i, omega i * x i = t0 i) :
    P-(g-lambda*(input0+input1)+(a-lambda)*input0)
      = P*rTr (tau*Pperp)
        + (∑ i, ((B i+a-2*lambda)*(t0 i-k0 i)
          + (B i-lambda)*(t1 i-l1 i)
          + (a-lambda)*omega i*(cap i-x i)
          + omega i*(P-((B i-lambda)*z i+(a-lambda)*cap i))))
        + (∑ j, (2*(a-lambda)*(tL j-kL j)
          +(P-2*(a-lambda))*tL j))
        + (∑ u, ((a-lambda)*(tR u-lR u)
          +(P-(a-lambda))*tR u)) := by
  have hPair :
      (∑ i, ((B i+a-2*lambda)*(t0 i-k0 i)
          + (B i-lambda)*(t1 i-l1 i)
          + (a-lambda)*omega i*(cap i-x i)
          + omega i*(P-((B i-lambda)*z i+(a-lambda)*cap i)))) =
      ∑ i, (P*omega i-((B i-lambda)*(k0 i+l1 i)+(a-lambda)*k0 i)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact pair_cert_eq P a lambda (cap i) (B i) (omega i) (z i)
      (x i) (t0 i) (t1 i) (k0 i) (l1 i) (hz i) (hx i)
  have hLeft :
      (∑ j, (2*(a-lambda)*(tL j-kL j)
          +(P-2*(a-lambda))*tL j)) =
      ∑ j, (P*tL j-(a*kL j-lambda*kL j+(a-lambda)*kL j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact left_cert_eq P a lambda (tL j) (kL j)
  have hRight :
      (∑ u, ((a-lambda)*(tR u-lR u)
          +(P-(a-lambda))*tR u)) =
      ∑ u, (P*tR u-(a*lR u-lambda*lR u)) := by
    apply Finset.sum_congr rfl
    intro u _
    exact right_cert_eq P a lambda (tR u) (lR u)
  rw [hPair,hLeft,hRight,hG,hInput0,hInput1]
  have hP : P = P*((∑ i, omega i)+(∑ j, tL j)+
      (∑ u, tR u)+rTr (tau*Pperp)) := by
    calc P = P*1 := by ring
      _ = _ := congrArg (P*·) hMass
  conv_lhs => rw [hP]
  simp only [mul_add, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end C149.DRE45FiniteScalarCert
