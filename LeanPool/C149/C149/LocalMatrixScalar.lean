/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

/-!
# C149/C003-B DRE43 local degree-one plane matrix calculation

This file establishes the real two-by-two identities used in the genuine
physical matrix-to-scalar join. The later local modules transport them to the
actual W/F projectors and native DRE43 objective.

The real paired normal form is valid for arbitrary complex original frames:
the accepted paired block unitary removes the phase while commuting with the
physical helper spectrum. The endpoint cases t=0,1 are included.
-/

@[expose] public section

noncomputable section
open Matrix

namespace C149.DRE43LocalMatrixDraft

/-- The two-by-two real block for the degree-one projector. -/
def pMat (t r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![t, r; r, 1-t]

/-- The diagonal two-by-two helper block with entries `q` and `p`. -/
def jMat (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q, 0; 0, p]

/-- The scalar compression weight for the complementary plane block. -/
def hZero (p q t : ℝ) : ℝ := p*t+q*(1-t)
/-- The scalar compression weight for the degree-one plane block. -/
def hOne (p q t : ℝ) : ℝ := q*t+p*(1-t)

/-
First finite-entry identity. Its statement uses only r²=t(1-t), including
r=0 endpoints. The actual
projector formulas then use Q²=jMat p q, with Q=diag(sqrt q,sqrt p).
-/
theorem pjp (p q t r : ℝ) (hr : r ^ 2 = t * (1 - t)) :
    pMat t r * jMat p q * pMat t r =
      hOne p q t • pMat t r := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [pMat, jMat, hOne, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals rw [hr]
  all_goals ring

/-
Second finite-entry target; equivalently the previous theorem with P replaced
by I-P. It is deliberately not expressed using a division by t or 1-t.
-/
theorem complement_j_complement (p q t r : ℝ)
    (hr : r ^ 2 = t * (1 - t)) :
    (1-pMat t r) * jMat p q * (1-pMat t r) =
      hZero p q t • (1-pMat t r) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [pMat, jMat, hZero, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals rw [hr]
  all_goals ring

/-
Third finite-entry target. h0*h1-pq=(p-q)^2*r^2 follows from hr.
After scaling by h1^-2*h0^-1 it gives R*S*R=(1-z)*R, where
R=Q*P*Q/h1, S=Q*(I-P)*Q/h0, z=pq/(h0*h1).
-/
theorem pjcomplement_jp (p q t r : ℝ)
    (hr : r ^ 2 = t * (1 - t)) :
    pMat t r * jMat p q * (1-pMat t r) * jMat p q * pMat t r =
      (hZero p q t*hOne p q t-p*q) • pMat t r := by
  let P := pMat t r
  let J := jMat p q
  have hJ2 : J*J=jMat (p*p) (q*q) := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [J, jMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hPJ : P*J*P=hOne p q t • P := pjp p q t r hr
  have hPJ2 : P*(J*J)*P=hOne (p*p) (q*q) t • P := by
    rw [hJ2]
    exact pjp (p*p) (q*q) t r hr
  calc
    P*J*(1-P)*J*P = P*(J*J)*P - (P*J*P)*(J*P) := by
      noncomm_ring
    _ = hOne (p*p) (q*q) t • P -
        (hOne p q t • P)*(J*P) := by rw [hPJ2, hPJ]
    _ = (hOne (p*p) (q*q) t - hOne p q t*hOne p q t) • P := by
      rw [smul_mul_assoc, ← Matrix.mul_assoc, hPJ, smul_smul, sub_smul]
    _ = (hZero p q t*hOne p q t-p*q) • P := by
      congr 1
      simp [hZero, hOne]
      ring

theorem complement_j_p_j_complement (p q t r : ℝ)
    (hr : r ^ 2 = t * (1 - t)) :
    (1-pMat t r)*jMat p q*pMat t r*jMat p q*(1-pMat t r) =
      (hZero p q t*hOne p q t-p*q) • (1-pMat t r) := by
  have hr' : (-r)^2=(1-t)*(1-(1-t)) := by nlinarith [hr]
  have hP : pMat (1-t) (-r)=1-pMat t r := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [pMat]
  have hcomp : (1:Matrix (Fin 2) (Fin 2) ℝ)-(1-pMat t r)=pMat t r := by abel
  have hh := pjcomplement_jp p q (1-t) (-r) hr'
  rw [hP, hcomp] at hh
  have h0 : hZero p q (1-t)=hOne p q t := by simp [hZero,hOne]; ring
  have h1 : hOne p q (1-t)=hZero p q t := by simp [hZero,hOne]; ring
  rw [h0, h1, mul_comm (hOne p q t) (hZero p q t)] at hh
  exact hh

/-!
The physical join is provided by the subsequent local modules:

1. Build the genuine two-column plane frame from `HelperPlaneRank.pairedUnitary`
   and `coordinatePlane`. Conjugate `PairedNormalForm.conjugation` to identify
   local P with `pMat t r` and local tau with diag(p,q)/N. Use `degree_trace`
   to identify the low entry as 1-t on every degree-one plane.
2. Use accepted `HelperPlaneWhitening.actual_W_range` and `.actual_F_range`
   plus `ActualPlaneProjectors` invariance to identify the genuine
   restricted physical projectors with Q*P*Q/h1 and Q*(I-P)*Q/h0. This requires
   a proved orthogonal-projector uniqueness lemma, not a new assumption.
3. Trace using Q*diag(p,q)*Q=pq*I to get genuine W mass l/N and F mass k/N.
4. Use the matrix product identity and an idempotent inverse identity in
   `DRE43AmbientBonus` to derive (B(z)-a)*(PF+PW) on this plane. Restrict
   `DRE43PlaneObjective`, obtain exact source scalar objective, then apply the
   scalar `mPlus` bound and continuous source support max S_lambda.

These local identities alone make no `K_j` or optimizer claim.
-/

end C149.DRE43LocalMatrixDraft
