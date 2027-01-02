/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.Pivot
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.Expand
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.SpreadVol

/-!
# Repeated block elimination
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology

variable {I J K L : Type}

/-! ## Splitting off one spreading index -/

open scoped Classical in
/-- The equivalence `Unit ⊕ ({i // i ≠ j} ⊕ K) ≃ J ⊕ K` that singles out the index `j`. -/
def oneEquiv (K : Type) (j : J) :
    Unit ⊕ ({i // i ≠ j} ⊕ K) ≃ J ⊕ K :=
  (Equiv.sumAssoc ..).symm.trans
    (Equiv.sumCongr (HMat.firstEquiv j) (Equiv.refl K))

open scoped Classical in
/-- The restriction of `f` to the points not mapping to `j`, with values in `{i // i ≠ j}`. -/
def cutFiber (f : L → J) (j : J) :
    {x // f x ≠ j} → {i // i ≠ j} := fun x => ⟨f x, x.property⟩

open scoped Classical in
@[simp] theorem cutFiber_val (f : L → J) (j : J) (x) :
    (cutFiber f j x).val = f x := rfl

open scoped Classical in
@[simp] theorem fiberSize_cutFiber (f : L → J) (j : J) (i) :
    fiberSize (cutFiber f j) i = fiberSize f i.val :=
  Nat.card_congr
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
      invFun := fun x => ⟨⟨x.val, by rw [x.property]; exact i.property⟩, Subtype.ext x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open scoped Classical in
/-- The equivalence splitting `L ⊕ K` into the fibre of `f` over `j`, the rest of `L`, and `K`. -/
def fiberEquiv (K : Type) (f : L → J) (j : J) :
    {x // f x = j} ⊕ ({x // f x ≠ j} ⊕ K) ≃ L ⊕ K :=
  (Equiv.sumAssoc ..).symm.trans
    (Equiv.sumCongr (Equiv.sumCompl _) (Equiv.refl K))

namespace Sky

variable {G : QGroup} {a : ℕ}
variable (S : Sky G a) [S.CenterLaw]
variable [Finite I] [Finite J] [Finite K] [Finite L]

open scoped Classical in
theorem center_split_empty [IsEmpty J] (B : Edges K Packet)
    (D : HMat (J ⊕ K)) :
    S.center (Edges.block 0 B 0) D = S.center B D.lr := by
  apply S.center_congr (Equiv.emptySum J K).symm
  · rfl
  · apply HMat.ext_apply
    intro i j; simp

open scoped Classical in
omit [Finite J] in
theorem center_fiber (B : Edges K Packet) (M : HMat (L ⊕ K))
    (f : L → J) (j : J) :
    S.center (Edges.block 0 B 0) M =
      S.center (Edges.block 0 (Edges.block 0 B 0) 0) (M.select (fiberEquiv K f j)) := by
  apply S.center_congr (fiberEquiv K f j) _ rfl
  apply Edges.ext; rintro (_|_|_) (_|_|_) <;> simp [fiberEquiv]

/-! ## Spread block calculus -/

open scoped Classical in
omit [S.CenterLaw] in
theorem spreadVol_reduce (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = D.ul.detP ^ a * S.center B D.reduce := rfl

open scoped Classical in
omit [S.CenterLaw] in
theorem spreadVol_empty [IsEmpty J] (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = S.center B D.lr := by
  rw [spreadVol_reduce, HMat.detP_of_isEmpty, HMat.reduce_of_isEmpty, one_pow, one_mul]

open scoped Classical in
theorem spreadVol_full [IsEmpty K] (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = D.ul.detP ^ a := by
  rw [spreadVol_reduce, S.center_isEmpty, mul_one]

open scoped Classical in
theorem spreadVol_equiv (B : Edges K Packet) (D : HMat (J ⊕ K))
    (f : I ≃ J) (g : L ≃ K) :
    S.spreadVol (B.submatrix g) (D.select (Sum.map f g)) = S.spreadVol B D := by
  rw [spreadVol_reduce, spreadVol_reduce,
    HMat.ul_select_sum_map, HMat.detP_select, HMat.reduce_select, S.center_reindex]

open scoped Classical in
theorem spreadVol_assoc (B : Edges K Packet) (D : HMat (I ⊕ J ⊕ K)) :
    S.spreadVol B (D.select (Equiv.sumAssoc ..)) =
      D.ul.detP ^ a * S.spreadVol B D.reduce := by
  rw [spreadVol_reduce, spreadVol_reduce, ← mul_assoc, ← mul_pow,
    ← HMat.detP_ul_select_sumAssoc]
  by_cases h : (D.select (Equiv.sumAssoc ..)).ul.PosDef
  · rw [HMat.reduce_select_sumAssoc h]
  rw [HMat.detP_of_not_posDef h, zero_pow (Basic.pos' S).ne', zero_mul, zero_mul]

open scoped Classical in
theorem spreadVol_one (B : Edges K Packet) (D : HMat (J ⊕ K)) (j : J) :
    S.spreadVol B D =
      (D.select (oneEquiv K j)).ul.detP ^ a *
      S.spreadVol B (D.select (oneEquiv K j)).reduce := by
  rw [← S.spreadVol_assoc, HMat.select_select]
  refine (S.spreadVol_equiv B D (HMat.firstEquiv j) (Equiv.refl K)).symm.trans ?_
  rw [show ((oneEquiv K j) ∘ Equiv.sumAssoc ..) =
    Sum.map (HMat.firstEquiv j) (Equiv.refl K) by funext x; simp [oneEquiv]]
  rfl

/-! ## Repeating -/

open scoped Classical in
theorem center_repeat_eq (B : Edges K Packet) (D : HMat (J ⊕ K))
    (f : L → J) (hf : ∀ j, fiberSize f j = a) :
    S.center (Edges.block 0 B 0) (D.select (Sum.map f id)) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D := by
  induction hcard : Nat.card J generalizing J L with
  | zero =>
    have : IsEmpty J := Finite.card_eq_zero_iff.mp hcard
    have : IsEmpty L := Function.isEmpty f
    rw [S.center_split_empty, HMat.lr_select_sum_map, HMat.select_id,
      S.spreadVol_empty, pow_zero, one_mul]
  | succ n ih =>
    obtain ⟨j⟩ : Nonempty J := Finite.card_pos_iff.mp (by omega)
    rw [S.center_fiber _ _ f j, S.spreadVol_one _ _ j]
    let D' := D.select (oneEquiv K j)
    let g := Sum.map (cutFiber f j) (id : K → K)
    have e : (D.select (Sum.map f id)).select (fiberEquiv K f j) =
        (D'.select (Sum.map (Equiv.refl Unit) g)).select (Sum.map (fun _ => ()) id) := by
      unfold D'
      simp only [HMat.select_select]
      congr 1
      funext x
      rcases x with x|x|x
      · exact congrArg Sum.inl x.property
      · rfl
      · rfl
    have hc : Nat.card {i // i ≠ j} = n := by have := card_cut j; omega
    rw [e, S.center_repeat_one _ _ (hf j), HMat.reduce_select, HMat.ul_select_sum_map,
      HMat.detP_select]
    unfold g D'
    rw [ih _ _ (by intro; rw [fiberSize_cutFiber, hf]) hc, pow_succ]
    ring

open scoped Classical in
private theorem spreadVol_as_center (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = S.center (Edges.block 0 B 0)
      (D.select (Sum.map (Prod.fst : J × Fin a → J) id)) /
      (a.factorial : ℝ) ^ Nat.card J := by
  rw [S.center_repeat_eq _ _ _ (by simp),
    mul_div_cancel_left₀ _ (by positivity)]

open scoped Classical in
theorem spreadVol_continuous (B : Edges K Packet) :
    Continuous (S.spreadVol (J := J) B) := by
  rw [funext (S.spreadVol_as_center B)]
  exact ((S.continuous_center _).comp (HMat.continuous_select _)).div_const _

open scoped Classical in
theorem spreadVol_monotone (B : Edges K Packet) :
    Monotone (S.spreadVol (J := J) B) := by
  intro D D' h
  rw [spreadVol_as_center, spreadVol_as_center]
  exact div_le_div_of_nonneg_right (S.center_mono _ (HMat.select_mono _ h))
    (by positivity)

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
