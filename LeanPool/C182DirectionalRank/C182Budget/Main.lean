/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Infinite.NormalizedLimit
public import LeanPool.C182DirectionalRank.C182Normalized.ExteriorMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Main -/

@[expose] public section
noncomputable section

open ContinuousLinearMap RCLike
open scoped CStarAlgebra InnerProductSpace

namespace C182Budget

open C182TriadOp

section Algebra
variable {H F G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
local notation "E" => H →L[ℂ] H

private theorem energy_add (A : H →L[ℂ] F) (B : H →L[ℂ] G) (Z : E)
    (h : A.adjoint.comp A + B.adjoint.comp B = Z) (x : H) :
    ‖A x‖^2 + ‖B x‖^2 = re ⟪Z x,x⟫_ℂ := by
  rw [apply_norm_sq_eq_inner_adjoint_left A,apply_norm_sq_eq_inner_adjoint_left B,← h]
  simp only [add_apply, inner_add_left, map_add]

private theorem idempotent_norm {P : E} (ha : IsSelfAdjoint P) (hh : P * P = P) : ‖P‖ ≤ 1 := by
  have h := norm_adjoint_comp_self P
  change ‖P.adjoint * P‖ = _ at h
  rw [show P.adjoint=P from ha,hh] at h
  by_contra! hp
  have hh' := mul_lt_mul_of_pos_left hp (zero_lt_one.trans hp)
  nlinarith only [h,hh']

private theorem projection_split {P : E} (ha : IsSelfAdjoint P) (hh : P * P = P) (x : H) :
    ‖(1-P) x‖^2 + ‖P x‖^2 = ‖x‖^2 := by
  have c : (1-P).adjoint.comp (1-P) + P.adjoint.comp P = (1:E) := by
    change star (1-P) * (1-P) + star P * P = 1
    rw [star_sub,star_one,ha.star_eq]
    calc
      _ = 1 - P - P + P*P + P*P := by noncomm_ring
      _ = 1 := by rw [hh]; abel
  rw [energy_add _ _ _ c,one_apply_eq_self,inner_self_eq_norm_sq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (p : MarkedBlocks (ι := ι) (H := H))

/-- Each orthogonal marked block projection is idempotent. -/
theorem p_idem (j : ι) : p.P j * p.P j = p.P j := by simp [p.mul_eq]

/-- Each marked block projection is a contraction. -/
theorem p_norm (j : ι) : ‖p.P j‖ ≤ 1 :=
  idempotent_norm (p.selfAdjoint j) (p_idem p j)

private theorem p_fixed (j : ι) (x : H) : p.P j (p.P j x)=p.P j x :=
  DFunLike.congr_fun (p_idem p j) x

private theorem normK_le (X : H →L[ℂ] F) (hX : ‖X‖ ≤ 1) (z : H) :
    ‖X.adjoint (X z)‖ ≤ ‖X z‖ := by
  calc
    _ ≤ ‖X.adjoint‖ * ‖X z‖ := X.adjoint.le_opNorm _
    _ ≤ 1 * ‖X z‖ := mul_le_mul_of_nonneg_right
      (by simpa only [LinearIsometryEquiv.norm_map] using hX) (norm_nonneg _)
    _ = _ := one_mul _

private theorem root_comm (K : E) (j : ι) :
    Commute (p.blockRoot K) (p.P j) := by
  unfold MarkedBlocks.blockRoot MarkedBlocks.blockDeficiency
  rw [CFC.sqrt_eq_rpow, CFC.rpow_def]
  exact (p.tagDiagonal_commute j (jointDeficiency K)).cfc_nnreal _

private theorem mark_quadratic (K : E) (j : ι) (z : H) (hz : p.P j z = z) :
    ⟪K z,z⟫_ℂ = ⟪(p.tagDiagonal K) z,z⟫_ℂ := by
  have h := DFunLike.congr_fun (p.tagDiagonal_right j K) z
  change p.tagDiagonal K (p.P j z) = p.P j (K (p.P j z)) at h
  rw [hz] at h
  calc
    _ = ⟪K z,p.P j z⟫_ℂ := by rw [hz]
    _ = ⟪(p.P j).adjoint (K z),z⟫_ℂ := (adjoint_inner_left _ _ _).symm
    _ = _ := by rw [show (p.P j).adjoint = p.P j from p.selfAdjoint j,← h]

private theorem complement_scaled (X : H →L[ℂ] F) (hX : ‖X‖ ≤ 1) (j : ι)
    (z : H) (hz : p.P j z = z) :
    ‖(1-p.P j) ((X.adjoint.comp X) z)‖^2 ≤
      ‖X ((p.blockRoot (X.adjoint.comp X)) z)‖^2 := by
  let K : E := X.adjoint.comp X
  let S : E := p.blockRoot K
  let C : E := p.tagDiagonal K
  have hk0 : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hk1 : K ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg K hk0).mp (by
    change ‖X.adjoint.comp X‖ ≤ 1
    rw [norm_adjoint_comp_self]
    nlinarith [norm_nonneg X, mul_nonneg (norm_nonneg X) (sub_nonneg.mpr hX)])
  have hd0 : 0 ≤ p.blockDeficiency K := by
    rw [p.blockDeficiency_eq,sub_nonneg,← p.tagDiagonal_one]
    exact p.tagDiagonal_mono hk1
  have hs : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have ss : S*S=1-C := by
    change CFC.sqrt (p.blockDeficiency K)*CFC.sqrt (p.blockDeficiency K)=_
    rw [CFC.sqrt_mul_sqrt_self _ (ha:=hd0),p.blockDeficiency_eq]
  have c1 : C=1-S*S := by rw [ss]; abel
  have idc : S*C*S + C*C = C := by rw [c1]; noncomm_ring
  have cz : C z=p.P j (K z) := by
    have hh := DFunLike.congr_fun (p.tagDiagonal_right j K) z
    change C (p.P j z)=p.P j (K (p.P j z)) at hh
    simpa only [hz] using hh
  have hSz : p.P j (S z)= S z := by
    have hh := DFunLike.congr_fun (root_comm p K j).eq z
    change S (p.P j z)=p.P j (S z) at hh
    rw [hz] at hh
    exact hh.symm
  have hc : IsSelfAdjoint C := by
    rw [c1]
    exact (IsSelfAdjoint.one E).sub (by simpa only [pow_two] using hs.pow 2)
  have ee : ‖X (S z)‖^2 + ‖p.P j (K z)‖^2 = ‖X z‖^2 := by
    rw [apply_norm_sq_eq_inner_adjoint_left X (S z),
      apply_norm_sq_eq_inner_adjoint_left X z,← cz,apply_norm_sq_eq_inner_adjoint_left C z,
      show C.adjoint=C from hc]
    change re ⟪K (S z),S z⟫_ℂ + re ⟪C (C z),z⟫_ℂ = re ⟪K z,z⟫_ℂ
    rw [mark_quadratic p K j (S z) hSz,mark_quadratic p K j z hz]
    change re ⟪C (S z),S z⟫_ℂ + re ⟪C (C z),z⟫_ℂ = re ⟪C z,z⟫_ℂ
    have es : ⟪C (S z),S z⟫_ℂ = ⟪S (C (S z)),z⟫_ℂ := by
      simpa only [show S.adjoint=S from hs] using (adjoint_inner_left S z (C (S z))).symm
    rw [es]
    have eq := DFunLike.congr_fun idc z
    change S (C (S z)) + C (C z) = C z at eq
    calc
      _ = re ⟪S (C (S z)) + C (C z),z⟫_ℂ := by rw [inner_add_left,map_add]
      _ = _ := by rw [eq]
  have hks : ‖K z‖^2 ≤ ‖X z‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (normK_le X hX z) 2
  have split := projection_split (p.selfAdjoint j) (p_idem p j) (K z)
  change ‖(1-p.P j) (K z)‖^2 ≤ ‖X (S z)‖^2
  linarith only [split,hks,ee]

/-- Projecting to a single mark cannot increase a vector norm. -/
theorem mark_apply_le (j : ι) (x : H) : ‖p.P j x‖ ≤ ‖x‖ := by
  calc
    _ ≤ ‖p.P j‖ * ‖x‖ := (p.P j).le_opNorm _
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (p_norm p j) (norm_nonneg x)

/-- Bound the transfer between distinct marked blocks in the normalized operator. -/
theorem block_pointwise (X : H →L[ℂ] F) (hX : ‖X‖ < 1) (i j : ι)
    (hij : i ≠ j) (x : H) :
    let K := X.adjoint.comp X
    let L := p.P i * (p.normalizedGram K - 1) * p.P j
    ‖L x‖^2 ≤ ‖X (p.P j x)‖^2 + ‖X (L x)‖^2 := by
  dsimp only
  let K : E := X.adjoint.comp X
  let B := p.normalizedGram K
  let L := p.P i * (B-1) * p.P j
  let W := p.blockInverseRoot K
  let S := p.blockRoot K
  let C := p.tagDiagonal K
  have hk0 : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hkn : ‖K‖ < 1 := by
    change ‖X.adjoint.comp X‖ < 1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hX (norm_nonneg _) (by decide : 2≠0)
  have hd := p.blockDeficiency_strict K hk0 hkn
  have sw : S*W=1 := p.root_mul_inverseRoot K hd
  have scomm := root_comm p K j
  have hz (z : H) : p.P j (p.P j z) = p.P j z := p_fixed p j z
  let z := p.P j (W x)
  have zfix : p.P j z=z := hz _
  have sz : S z = p.P j x := by
    have e := DFunLike.congr_fun (scomm.eq) (W x)
    change S (p.P j (W x)) = p.P j (S (W x)) at e
    have wx := DFunLike.congr_fun sw x
    change S (W x)=x at wx
    simpa only [wx] using e
  have raw : S*L=-(p.P i*K*p.P j*W) := by
    change S * (p.P i * (p.normalizedGram K-1) * p.P j) = _
    rw [p.normalizedGram_block K hd,ite_eq_right hij,mul_neg]
    change -(S*(W*(p.P i*K*p.P j)*W)) = _
    rw [show S*(W*(p.P i*K*p.P j)*W)=(S*W)*(p.P i*K*p.P j)*W by noncomm_ring,sw,one_mul]
  have rawx : S (L x) = -(p.P i (K z)) := DFunLike.congr_fun raw x
  have pi_remove : p.P i * (1-p.P j)=p.P i := by
    rw [mul_sub,mul_one,p.mul_eq,ite_eq_right hij,sub_zero]
  have cst := complement_scaled p X hX.le j z zfix
  have arep : p.P i ((1-p.P j) (K z)) = p.P i (K z) :=
    DFunLike.congr_fun pi_remove (K z)
  have norm_first : ‖S (L x)‖^2 ≤ ‖X (p.P j x)‖^2 := by
    rw [rawx,norm_neg,← arep,← sz]
    exact (pow_le_pow_left₀ (norm_nonneg _) (mark_apply_le p i _) 2).trans cst
  have lfixed : p.P i (L x) = L x := by
    change p.P i (p.P i ((B-1) (p.P j x)))=_
    rw [p_fixed p i]
    rfl
  have hs : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have ss : S*S=1-C := by
    change CFC.sqrt (p.blockDeficiency K)*CFC.sqrt (p.blockDeficiency K)=_
    rw [CFC.sqrt_mul_sqrt_self _ (ha:=hd.nonneg),p.blockDeficiency_eq]
  have ssx := DFunLike.congr_fun ss (L x)
  change S (S (L x)) = L x - C (L x) at ssx
  have ortho : ‖S (L x)‖^2 + ‖X (L x)‖^2 = ‖L x‖^2 := by
    rw [apply_norm_sq_eq_inner_adjoint_left S,apply_norm_sq_eq_inner_adjoint_left X,
      show S.adjoint=S from hs]
    change re ⟪S (S (L x)),L x⟫_ℂ + re ⟪K (L x),L x⟫_ℂ = _
    rw [mark_quadratic p K i (L x) lfixed,ssx,inner_sub_left,map_sub,
      inner_self_eq_norm_sq]
    ring
  change ‖L x‖^2 ≤ _
  linarith only [norm_first,ortho]

end Algebra

end C182Budget
