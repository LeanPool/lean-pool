/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149TailoredNativeSum
public import LeanPool.C149.C149GeneralQubitEnvelope

/-! Actual point-dependent finite helper for the contact chord. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.TailoredHelper
open C003B.BlockGap C149.DRE44OnePlane C149.GeneralQubitFrameGeometry
open C149.GeneralQubitScalar C149.TailoredWeights C149.TailoredNativeSum
open C149.NativeBlockSum C149.NativeSumTransport C149.RankSharpPlanes

/-- Assign a scaled `tau p q` block on the left summand and a scaled tracial block on the right. -/
def localHelper (p q theta : ℝ) (M L : ℕ) : Fin M ⊕ Fin L → Matrix (Fin 2) (Fin 2) ℂ
  | .inl _ => (theta/(M:ℝ)) • tau p q
  | .inr _ => ((1-theta)/(L:ℝ)) • tau (1/2) (1/2)

/-- Assemble the finite helper as the block diagonal matrix of the local helper blocks. -/
def helper (p q theta : ℝ) (M L : ℕ) := Matrix.blockDiagonal (localHelper p q theta M L)

/-- Read the helper diagonal from the scaled `p` or `q` on the left and the common tracial value
on the right. -/
def eigenvalue (p q theta : ℝ) (M L : ℕ) : Fin 2 × (Fin M ⊕ Fin L) → ℝ
  | (a,.inl _) => (theta/(M:ℝ))*(if a=0 then p else q)
  | (_,.inr _) => (1-theta)/(2*(L:ℝ))

lemma helper_diagonal (p q theta : ℝ) (M L : ℕ) :
    helper p q theta M L=diagonal (fun i => (eigenvalue p q theta M L i:ℂ)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases i <;> cases j <;>
    simp [helper,localHelper,eigenvalue,Matrix.blockDiagonal_apply,Matrix.diagonal_apply,
      tau_diagonal,Matrix.smul_apply]
  all_goals split_ifs <;> simp_all
  ring

lemma helper_trace (p q theta : ℝ) (M L : ℕ) (hpq : p + q = 1) (hM : 0 < M) (hL : 0 < L) :
    trace (helper p q theta M L)=1 := by
  have hMr : (M:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hLr : (L:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have ht : trace (tau p q)=((p+q:ℝ):ℂ) := by
    simp [tau_diagonal,Matrix.trace,Fin.sum_univ_two]
  have hhalf : trace (tau (1/2) (1/2))=1 := by
    norm_num [tau_diagonal,Matrix.trace,Fin.sum_univ_two]
  rw [helper,Matrix.trace_blockDiagonal]
  simp [localHelper,Fintype.sum_sum_type,Matrix.trace_smul,ht,hpq]
  field_simp [hMr,hLr]
  rw [hhalf]
  ring

lemma helper_spectral (p q theta : ℝ) (M L : ℕ)
    (hq : 0 < q) (hqp : q < p) (ht0 : 0 < theta) (hM : 0 < M)
    (hlo : theta * q / (M : ℝ) ≤ (1 - theta) / (2 * (L : ℝ)))
    (hhi : (1 - theta) / (2 * (L : ℝ)) ≤ theta * p / (M : ℝ)) :
    (helper p q theta M L).PosDef ∧
      (q*(theta/(M:ℝ))) • (1 : Matrix _ _ ℂ)≤helper p q theta M L ∧
      helper p q theta M L≤(p*(theta/(M:ℝ))) • (1 : Matrix _ _ ℂ) := by
  have hs : 0<theta/(M:ℝ) := div_pos ht0 (by exact_mod_cast hM)
  have helo : ∀ i, q*(theta/(M:ℝ))≤eigenvalue p q theta M L i := by
    rintro ⟨a,i⟩
    cases i with
    | inl j =>
      dsimp [eigenvalue]
      split_ifs
      · nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hqp.le)]
      · nlinarith
    | inr j =>
      change q*(theta/(M:ℝ))≤(1-theta)/(2*(L:ℝ))
      convert hlo using 1; ring
  have hehi : ∀ i, eigenvalue p q theta M L i≤p*(theta/(M:ℝ)) := by
    rintro ⟨a,i⟩
    cases i with
    | inl j =>
      dsimp [eigenvalue]
      split_ifs
      · nlinarith
      · nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hqp.le)]
    | inr j =>
      change (1-theta)/(2*(L:ℝ))≤p*(theta/(M:ℝ))
      convert hhi using 1; ring
  rw [helper_diagonal]
  refine ⟨Matrix.PosDef.diagonal (fun i => ?_),diagonal_interval _ _ _ helo hehi⟩
  exact Complex.pos_iff.mpr ⟨lt_of_lt_of_le (mul_pos hq hs) (helo i),by simp⟩


end C149.TailoredHelper
