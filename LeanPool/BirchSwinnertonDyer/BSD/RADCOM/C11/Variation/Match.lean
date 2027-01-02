/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Euler
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.BlockDiag

/-! # Weighted matchings and pair data -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open scoped Quaternion RealInnerProductSpace

/-- Left-to-right pairings `π` and weights `wt` of lanes.
Left site indexed by `false`, right by `true`. -/
structure Match (R Λ : Type) where
  /-- The permutation of `R` pairing left sites to right sites for each lane. -/
  π : Λ → Equiv.Perm R
  /-- The real weight of each lane. -/
  wt : Λ → ℝ

/-- The weights of the matching are nonnegative and sum to 1. -/
structure Match.Valid {R Λ : Type} (M : Match R Λ) : Prop where
  nonneg : ∀ l, 0 ≤ M.wt l
  total : ∑ᶠ l, M.wt l = 1

variable {R Λ I : Type}

namespace Match

/-- A lane's matching (in pair order, returns actual coordinate). -/
def place (M : Match R Λ) (l : Λ) : Equiv.Perm (R × Bool) where
  toFun p := if p.2 then (M.π l p.1, true) else (p.1, false)
  invFun p := if p.2 then ((M.π l).symm p.1, true) else (p.1, false)
  left_inv := by rintro ⟨i, _|_⟩ <;> simp
  right_inv := by rintro ⟨i, _|_⟩ <;> simp

@[simp] theorem place_left (M : Match R Λ) (l : Λ) (i : R) :
    M.place l (i,false) = (i,false) := rfl

@[simp] theorem place_right (M : Match R Λ) (l : Λ) (i : R) :
    M.place l (i,true) = (M.π l i,true) := rfl

/-- A word-lane's matching (in flattened pair order, returns actual coordinate). -/
def index (M : Match R Λ) (l : I → Λ) : ((I × R) × Bool) ≃ I × R × Bool where
  toFun p := (p.1.1, M.place (l p.1.1) (p.1.2,p.2))
  invFun p := let q := (M.place (l p.1)).symm p.2; ((p.1,q.1),q.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem index_apply (M : Match R Λ) (l : I → Λ) (i : I) (r : R) (b : Bool) :
    M.index l ((i,r),b) = (i, M.place (l i) (r,b)) := rfl

/-- The product weight `∏ i, M.wt (l i)` of a tuple of matching choices. -/
def weight (M : Match R Λ) (l : I → Λ) : ℝ := ∏ᶠ i, M.wt (l i)

theorem weight_eq [Fintype I] (M : Match R Λ) (l : I → Λ) :
    M.weight l = ∏ i, M.wt (l i) := finprod_eq_prod_of_fintype _

/-- Matrix sending word column probe to flattened pair coordinates. -/
def proj [Finite R] [Finite I] (M : Match R Λ) (l : I → Λ) :
    QMat ((I × R) × Bool) (I × R × Bool) :=
  QMat.select (M.index l)

end Match

/-- Numeric pair data at block parameter `β`. -/
structure PairData (β : ℝ) where
  /-- The real error term of the pair data. -/
  err : ℝ
  /-- The Hermitian matrix `q` indexed by the two sites. -/
  q : HMat Bool
  /-- The quaternionic Euler form on `I × Bool` for each finite nonempty `I`. -/
  hess (I : Type) [Finite I] [Nonempty I] : QEuler (I × Bool)

namespace PairData

variable {β : ℝ} (P : PairData β)

/-- Block diagonal sum of the pair slope matrices. -/
def diag (I : Type) [Finite I] : HMat (I × Bool) :=
  HMat.blockDiag (fun _ => P.q)

/-- Hessian error. -/
def diff (I : Type) [Finite I] [Nonempty I] : QEuler (I × Bool) :=
  P.hess I - QEuler.corr β (P.diag I)

/-- Laws of pair data: nonnegative error, symmetric Hessian, invariance under reindexing and bounds
on its difference. -/
structure Laws : Prop where
  err_nonneg : 0 ≤ P.err
  symm (I : Type) [Finite I] [Nonempty I] : (P.hess I).IsSymm
  reindex {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J] (f : I ≃ J) :
    QEuler.pull (QMat.select (f.prodCongr (Equiv.refl Bool))) (P.hess I) = P.hess J
  diagonal {I : Type} [Finite I] [Nonempty I] (i : I) (a b : Bool) :
    |P.diff I (QMat.unitCol (i,a)).cov (QMat.unitCol (i,b)).cov| ≤ P.err
  disjoint {I : Type} [Finite I] [Nonempty I] {i j : I} (h : i ≠ j) (a b : Bool) :
    P.diff I (QMat.unitCol (i,a)).cov (QMat.unitCol (j,b)).cov = 0

variable [Finite R] (M : Match R Λ)

/-- Letter lane slopes. -/
def slope (l : Λ) : HMat (R × Bool) :=
  (P.diag R).pull (QMat.select (M.place l))

/-- The weighted average over `l` of the slope matrices. -/
def mean : HMat (R × Bool) :=
  ∑ᶠ l, M.wt l • P.slope M l

/-- The slope at `l` minus the mean slope. -/
def centered (l : Λ) : HMat (R × Bool) :=
  P.slope M l - P.mean M

/-- Word lane slopes. -/
def wordSlope [Finite I] (l : I → Λ) : HMat (I × R × Bool) :=
  (P.diag (I × R)).pull (M.proj l)

/-- The block diagonal matrix repeating the mean slope over every index of `I`. -/
def wordMean (I : Type) [Finite I] : HMat (I × R × Bool) :=
  HMat.blockDiag (fun _ => P.mean M)

/-- The product-weighted average of the pair Hessians pulled back along the matching projections. -/
def wordHess [Nonempty R] (I : Type) [Finite I] [Nonempty I] :
    QEuler (I × R × Bool) :=
  ∑ᶠ l, M.weight l • QEuler.pull (M.proj l) (P.hess (I × R))

/-- The word Hessian minus the Euler correction of the word mean. -/
def raw [Nonempty R] (I : Type) [Finite I] [Nonempty I] :
    QEuler (I × R × Bool) :=
  P.wordHess M I - QEuler.corr β (P.wordMean M I)

end PairData
end OAI.NumberTheory.BSD.RADCOM.Variation
