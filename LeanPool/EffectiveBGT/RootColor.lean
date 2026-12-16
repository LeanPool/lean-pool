/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootSignal
public import LeanPool.EffectiveBGT.WalkColor

/-! A single finite coloring controls both the rotation on a spectral
subspace and the projected displacement of the trial vector. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem augment_kernel (idp : P * P = P) (st : star P = P) (f w : ι → ℝ)
    (ker : (P + vecMulVec f f) *ᵥ w = 0) : P *ᵥ w = 0 ∧ f ⬝ᵥ w = 0 := by
  have tr : Pᵀ = P := by simpa [Matrix.star_eq_conjTranspose] using st
  have h : w ⬝ᵥ P *ᵥ w = len (P *ᵥ w) ^ 2 := by
    rw [← dot_self, dotProduct_mulVec (P *ᵥ w), ← mulVec_transpose, tr, mulVec_mulVec, idp,
      dotProduct_comm]
  have e : vecMulVec f f *ᵥ w = (f ⬝ᵥ w) • f := by
    rw [vecMulVec_mulVec]; ext i; simp [mul_comm]
  have q := congrArg (fun z => w ⬝ᵥ z) ker
  rw [add_mulVec, e, dotProduct_zero, dotProduct_add, h, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w f] at q
  constructor
  · rw [← dotProduct_self_eq_zero, dot_self]
    linarith only [q, sq_nonneg (f ⬝ᵥ w), sq_nonneg (len (P *ᵥ w))]
  nlinarith only [q, sq_nonneg (len (P *ᵥ w))]

theorem augment (idp : P * P = P) (st : star P = P) (f : ι → ℝ) :
    ∃ (J : Matrix ι ι ℝ) (h : J.IsHermitian), J.rank ≤ P.rank + 1 ∧
      P * projection h 0 = P ∧ projection h 0 * P = P ∧ projection h 0 *ᵥ f = f := by
  let L := P + vecMulVec f f
  let h := isHermitian_conjTranspose_mul_self L
  let R := projection h 0
  have rk := (rank_mul_le_right Lᴴ L).trans
    ((rank_sum P (vecMulVec f f)).trans (Nat.add_le_add_left (rank_vecMulVec_le f f) _))
  have p := gram_right L h rfl
  have ker (v) : P *ᵥ (v - R *ᵥ v) = 0 ∧ f ⬝ᵥ (v - R *ᵥ v) = 0 := by
    apply augment_kernel idp st f
    have e := congrArg (fun A : Matrix ι ι ℝ => A *ᵥ v) p
    simpa only [← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec] using e
  have pr : P * R = P := by
    apply mulVec_injective
    funext v
    exact (sub_eq_zero.mp (by simpa only [mulVec_sub, mulVec_mulVec] using (ker v).1 :
      P *ᵥ v - (P * R) *ᵥ v = 0)).symm
  obtain ⟨ri, rs⟩ := projection_laws h 0
  have rp : R * P = P := by
    have e := congrArg star pr
    rwa [star_mul, st, show star R = R from rs] at e
  have rf : R *ᵥ f = f := by
    have d := (ker f).2
    rw [dotProduct_sub, dot_self] at d
    have n := len_one_sub ri rs f
    rw [sub_mulVec, one_mulVec, len_sub_sq] at n
    apply Eq.symm
    rw [← sub_eq_zero, ← dotProduct_self_eq_zero, dot_self, len_sub_sq]
    change len (R *ᵥ f) ^ 2 + (len f ^ 2 + len (R *ᵥ f) ^ 2 - 2 * (f ⬝ᵥ R *ᵥ f)) = len f ^ 2 at n
    linarith only [d, n]
  exact ⟨_, h, rk, pr, rp, rf⟩

/-- The condition that two steps move the distinguished vector and the projected subspace by nearly
the same amount. -/
def Together (P : Matrix ι ι ℝ) (f : ι → ℝ) (δ : ℝ) (x y : Perm ι) : Prop :=
  ∀ w, P *ᵥ w = w ∨ w = f →
    len (P *ᵥ shift y *ᵥ w - P *ᵥ shift x *ᵥ w) ≤ δ * len w

theorem color (idp : P * P = P) (st : star P = P) (f : ι → ℝ)
    {l D : ℕ} (rk : P.rank + 1 ≤ l) (dp : 0 < D) :
    ∃ (β : Type) (_ : Fintype β) (c : Perm ι → β),
      Fintype.card β ≤ (2 * (D * l) + 1) ^ (l * l) ∧
      ∀ x y, c x = c y → Together P f (D : ℝ)⁻¹ x y := by
  obtain ⟨J, h, jk, pr, rp, rf⟩ := augment idp st f
  let S := active h
  let m := D * l
  let U := h.eigenvectorUnitary
  let c := fun x (i : ↥S) (j : ↥S) => bin 1 m _ (rotated_entry U x i j)
  have sl : S.card ≤ l := (active_card h).trans (jk.trans rk)
  have lp : 0 < l := lt_of_lt_of_le (Nat.succ_pos _) rk
  refine ⟨↥S → ↥S → Fin (2 * 1 * m + 1), inferInstance, c,?_,?_⟩
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul,
      Nat.mul_one]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul sl sl)
  intro x y eq w fixed
  let R := projection h 0
  have rw' : R *ᵥ w = w := by
    rcases fixed with e|rfl
    · conv_lhs => rhs; rw [← e]
      rw [mulVec_mulVec, show R * P = P from rp, e]
    exact rf
  have o : OpSq (R * shift y * R - R * shift x * R) (((D : ℝ)⁻¹) ^ 2) := by
    apply compressed_dist h h lp dp sl sl
    intro i hi j hj
    have e := congrFun (congrFun eq.symm ⟨i, hi⟩) ⟨j, hj⟩
    simpa only [m, Nat.cast_mul] using bin_dist (show 0 < m by unfold m; positivity) e
  have z := (len_proj idp st _).trans (op_len (by positivity) o w)
  have k (s : Perm ι) : P *ᵥ (R * shift s * R) *ᵥ w = P *ᵥ shift s *ᵥ w := by
    rw [← mulVec_mulVec, rw', mulVec_mulVec, ← Matrix.mul_assoc, show P * R=P from pr,
      ← mulVec_mulVec]
  rwa [sub_mulVec, mulVec_sub, k, k] at z

end BGT.Root
