/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call43RealSeatCandidate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Literal equal-time dark contractions and signs in the native Appendix E1 score -/
@[expose] public section
noncomputable section

namespace C173.Call47
open Call38

/-- Printed dark one-site variance for the two native 16-site graphs. -/
def nativeProfileDarkVariance (α k T : ℝ) : ℝ :=
  T/16*(6/(α+4*k)+9/(α+8*k))

private theorem A_diag_zero (G : PairGraph) (i : Site) : A G i i = 0 := by
  cases G <;> fin_cases i <;> decide

/-- Original equal-time diagonal untransformed covariance at every native
site gives exactly the dark variance in (36). -/
theorem nativeProfileDarkDiagonal00 (G : PairGraph) (α k T t : ℝ) (i : Site) :
    darkCovEntry G α k T t t 0 0 i i = nativeProfileDarkVariance α k T := by
  rw [Call43.real_dark_covariance_IAJ]
  norm_num [temporal,darkRate,diag,A_diag_zero,nativeProfileDarkVariance]
  ring

/-- The original equal-time diagonal mixed covariance of X and KX
exactly equals the k-independent dark projector value 15T/16. -/
theorem nativeProfileDarkDiagonal01 (G : PairGraph) {α k T : ℝ}
    (hα : 0 < α) (hk : 0 ≤ k) (t : ℝ) (i : Site) :
    darkCovEntry G α k T t t 0 1 i i = (15/16)*T := by
  rw [Call43.real_dark_covariance_IAJ]
  norm_num [temporal,darkRate,diag,A_diag_zero]
  have h₄ : α+4*k ≠ 0 := by positivity
  have h₈ : α+8*k ≠ 0 := by positivity
  field_simp;
  ring

/-- Printed harmonic trap score in physical observation units. -/
def nativeProfileTrapScore (α T N τ y₀ yτ s₂ : ℝ) : ℝ :=
  1/(2*α)+τ/2-(y₀^2+yτ^2)/(4*N*T)-α*s₂/(2*N*T)

/-- First quartic score read from the original two end vertices, Laplacian
bulk, transformed force bulk, and normalized initial Gibbs correction.
Arguments s₂ and s₄ are integrals of the physical readout squared/fourth
power; v and w are the untransformed and mixed dark diagonal covariances. -/
def nativeProfileFirstQuarticFromMoments (α T N τ v w y₀ yτ s₂ s₄ : ℝ) : ℝ :=
  -(N*((y₀/N)^4+(yτ/N)^4+6*v*((y₀/N)^2+(yτ/N)^2)+6*v^2))/(8*T) +
  (3/2)*N*(s₂/N^2+v*τ) -
  (N*(α*s₄/N^4+3*(α*v+w)*s₂/N^2+3*v*w*τ))/(2*T) +
  3*N*(v+T/(N*α))^2/(4*T)

/-- Exact E1 reassembly once the literal native conditional vertex
moments have been inserted. The identity retains the Gibbs correction,
both endpoint signs, and the mixed dark force covariance; none may be
dropped before taking the shear. -/
theorem nativeProfile_E1_from_insertions {α T N : ℝ} (hα : α ≠ 0) (hT : T ≠ 0)
    (hN : N ≠ 0) (τ v y₀ yτ s₂ s₄ : ℝ) :
    nativeProfileFirstQuarticFromMoments α T N τ v (T*(1-1/N)) y₀ yτ s₂ s₄ =
      3*v/(2*α)+3*T/(4*N*α^2) -
      ((y₀^4+yτ^4)/(8*T*N^3)+3*v*(y₀^2+yτ^2)/(4*T*N)) +
      (3/(2*N^2)-3*α*v/(2*T*N))*s₂ - α*s₄/(2*T*N^3)+3*v*τ/2 := by
  unfold nativeProfileFirstQuarticFromMoments
  field_simp; ring

/-- Exact shear of the inserted E1 expression at two dark variances.
All arguments are the same physical path statistics on each side. -/
theorem nativeProfile_E1_shear_from_insertions {α T N : ℝ}
    (hα : α ≠ 0) (hT : T ≠ 0) (hN : N ≠ 0) (τ v v₀ y₀ yτ s₂ s₄ : ℝ) :
    nativeProfileFirstQuarticFromMoments α T N τ v (T*(1-1/N)) y₀ yτ s₂ s₄ -
      nativeProfileFirstQuarticFromMoments α T N τ v₀ (T*(1-1/N)) y₀ yτ s₂ s₄ =
      3*(v-v₀)*nativeProfileTrapScore α T N τ y₀ yτ s₂ := by
  rw [nativeProfile_E1_from_insertions hα hT hN,nativeProfile_E1_from_insertions hα hT hN]
  unfold nativeProfileTrapScore
  ring

end C173.Call47
