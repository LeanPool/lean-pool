/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Board.Height
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Axis.Compress
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Axis
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Analytic

/-! # Internal heights and standard matrices on ports -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

variable {S : Obj.{0}} {m : ℕˢ}

/-- The internal height of an integer matrix, the extension of `zHeight`. -/
@[internal] def zHt (P : zMat S) : ℝˢ := ★(zHeight P)
/-- The internal integer matrix of size `m` extending `pasM`. -/
@[internal] def zPas (m : ℕˢ) : zMat (HFin m) := ★(pasM m)
/-- The internal integer matrix of size `m` extending `diffM`. -/
@[internal] def zDiff (m : ℕˢ) : zMat (HFin m) := ★(diffM m)
/-- The internal integer shift matrix of size `m` and shift `z`, extending `shiftM`. -/
@[internal] def zShift (m : ℕˢ) (z : ℤˢ) : zMat (HFin m) := ★(shiftM m z)

/-- The integer matrix obtained by varying `x` with the shift matrices determined by `z`. -/
@[internal] def hpShift (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ) : zMat S :=
  ★(x.vary (fun s => shiftM m (z s)))

/-- The integer-valued function on `S` giving the value of `x` at each point. -/
@[internal] def hpNode (x : HP S (HFin m)) : S ⟶ᵢ fixed ℤ :=
  ★(fun s => x.get s)

/-- The component of `x` along the port `Port.half m`, landing in `HFin m`. -/
@[internal] def hpHalf (x : HP S (HFin (2 * m))) : HP S (HFin m) :=
  hpSub x ★(Port.half m)

/-- The Boolean component of `x` along the port `Port.coin m`. -/
@[internal] def hpCoin (x : HP S (HFin (2 * m))) : HP S (fixed Bool) :=
  hpSub x ★(Port.coin m)

lemma zHt_nonneg (P : zMat S) : 0 ≤ zHt P := by
  standardize
  exact zHeight_nonneg P

lemma hpCoin_orth_half (x : HP S (HFin (2 * m))) :
    hpOrth (hpCoin x) (hpHalf x) := by
  standardize
  exact (Port.coin_orth_half m).inside x

variable [HIdx S]

lemma zHt_zero : zHt (0 : zMat S) = 0 := by
  have h : HFinite S := inferInstance
  standardize with h
  exact zHeight_zero

lemma zHt_one : zHt (1 : zMat S) = 0 := by
  have h : HFinite S := inferInstance
  standardize with h
  exact zHeight_one

lemma zHt_neg (P : zMat S) : zHt (-P) = zHt P := by
  have h : HFinite S := inferInstance
  standardize with h
  exact zHeight_neg P

lemma zHt_add (P Q : zMat S) : zHt (P+Q) ≤ max (zHt P) (zHt Q) + 1 := by
  have h : HFinite S := inferInstance
  standardize with h
  exact zHeight_add P Q

lemma zHt_mul (P Q : zMat S) : zHt (P*Q) ≤ zHt P + zHt Q := by
  standardize
  exact zHeight_mul P Q

lemma zHt_hpShift (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ) {u : ℝˢ}
    (hu : 0 ≤ u) (hz : ∀ s, |(z s : ℝˢ)| ≤ m * hexp u) :
    zHt (hpShift x z) ≤ m * (6+u) := by
  have h : HFinite S := inferInstance
  standardize with h hu hz
  let := Fintype.ofFinite S
  exact zHeight_vary _ _ (by positivity) (fun s => zHeight_shiftM hu (hz s))

lemma hpShift_add (x : HP S (HFin m)) (z w : S ⟶ᵢ fixed ℤ)
    (hw : hpFree x w) :
    hpShift x (z+w) = hpShift x z * hpShift x w := by
  standardize with hw
  simp only [Pi.add_apply,shiftM_add]
  exact x.vary_mul _ _ (hw.map _)

lemma hpShift_zero (x : HP S (HFin m)) : hpShift x 0 = 1 := by
  standardize
  simp only [Pi.zero_apply,shiftM_zero]
  exact x.vary_one

omit [HIdx S] in
lemma hpShift_const (x : HP S (HFin m)) (z : ℤˢ) :
    hpShift x (iconst S z) = hpInf x (zShift m z) := by
  standardize; rfl

end OAI.NumberTheory.RankCircuits.Pas
