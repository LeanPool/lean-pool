/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Step
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Cool
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Mask
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.DimPi

/-! # Keyboard screen on stages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Keys

open Mask

variable (X : C.Obj) {k : ℕˢ} [G.Small (HFin k)]

open scoped Classical in
/-- The screen on `HFin k` over `Stage X k` whose set at a predicate `p` is the product of `⊤` on
coordinates in `p` and `⊥` elsewhere. -/
def board : Screen (HFin k) (Stage X k) where
  atSet p := Sub.pi fun i => if i ∈ p then ⊤ else ⊥
  legal_atSet := by legal
  full := by simp only [IPred.mem_fullP, ↓reduceIte]; exact Sub.pi_top (by legal)
  empty := by simp
  cap h := by
    rw [←Sub.pi_inf]
    congr 1
    funext
    simp only [h]; split_ifs <;> simp_all
  cup h := by
    rw [←Sub.pi_sup]
    congr 1
    funext
    simp only [h]; split_ifs <;> simp_all

open scoped Classical in
theorem image_eval (p : IPred (HFin k)) (i : HFin k) :
    (Hom.eval _ i).image ((board X).atSet p) = if i ∈ p then ⊤ else ⊥ :=
  Hom.image_eval_pi ..

open scoped Classical in
/-- The internal predicate on `HFin k` selecting the coordinates `a` with `a.val < i.val`. -/
@[internal] def early (i : Stop k) : IPred (HFin k) := ★(fun a => a.val < i.val)

open scoped Classical in
omit [G.Small (HFin k)] in
@[simp] theorem mem_early (a : HFin k) (i : Stop k) :
    a ∈ early i ↔ hval a < hval i := by standardize; rfl

open scoped Classical in
/-- The subobject of the board at the coordinates before the stop `i`. -/
def left (i : Stop k) := (board X).atSet (early i)
open scoped Classical in
/-- The subobject of the board at the coordinates not before the stop `i`. -/
def right (i : Stop k) := (board X).atSet (¬ₚearly i)
open scoped Classical in
/-- Columns among first i but past first j. -/
def band (j i : Stop k) := left X i ⊓ right X j

open scoped Classical in
@[legal] theorem legal_left : Legal (left X (k:=k)) := by unfold left; legal
open scoped Classical in
@[legal] theorem legal_right : Legal (right X (k:=k)) := by unfold right; legal

open scoped Classical in
@[legal] theorem legal_band : Legal (band X (k:=k)) := by unfold band; legal

open scoped Classical in
theorem mono {i j : Stop k} (le : hval j ≤ hval i) : left X j ≤ left X i :=
  (board X).mono (by simp only [mem_early]; exact fun _ h => h.trans_le le)

open scoped Classical in
theorem full : left X (finalStop k) = ⊤ :=
  (board X).all (by standardize; exact fun i => i.isLt)

open scoped Classical in
theorem empty {i : Stop k} (e : hval i = 0) : left X i = ⊥ :=
  (board X).none (by standardize with e; omega)

open scoped Classical in
theorem apart (i : Stop k) : left X i ⊓ right X i = ⊥ :=
  ((board X).cap (t:=IPred.emptyP) (by simp)).symm.trans (board X).empty

open scoped Classical in
theorem cover (i : Stop k) : left X i ⊔ right X i = ⊤ :=
  ((board X).cup (t:=IPred.fullP) (by simp; grind)).symm.trans (board X).full

open scoped Classical in
theorem left_dim (i : Stop k) :
    (left X i).dim = index G i * X.dim := by
  let f (n : ℕˢ) := G.res (min n (hval i) : ℕˢ) * X.dim
  have m n : G.Mod (min n (hval i) : ℕˢ) := by
    xrtrop +cash only [stop_mod (G:=G) i, min_le_right n (hval i)]
  have lf : Legal f := by
    let r := fun n => G.res (min n (hval i) : ℕˢ)
    have : Legal r := G.legal_res_of_mod (by legal) m
    change Legal (fun n => r n * X.dim)
    legal
  rw [show index G i * X.dim = f k - f 0 by
    simp [index,f,min_eq_right (stop_le i)] , ←lf.sum_step]
  change (Sub.pi _).dim = _
  rw [Sub.dim_pi _]
  focus_sum; intro j
  unfold f; simp only [mem_early]; split
  · next h =>
      rw [min_eq_left (show hval j+1 ≤ _ by standardize with h; omega),
        min_eq_left h.le,hnatCast_add, hnatCast_one,Scale.res_add]
      · rw [Sub.dim_top, Scale.res_one]; ring
      · simpa [min_eq_left h.le] using m (hval j)
      · trop
  · next h =>
      rw [min_eq_right (show _ ≤ hval j+1 by standardize with h; omega),
        min_eq_right (not_lt.mp h),sub_self,Sub.dim_bot]

variable {X}

open scoped Classical in
/-- Prefix dimension profile of a cut (e.g., kernel). -/
def stock (U : (Stage X k).Sub) (i : Stop k) := (left X i ⊓ U).dim

open scoped Classical in
@[legal] theorem legal_stock : Legal (stock (X:=X) (k:=k)) := by unfold stock; legal

variable (U : (Stage X k).Sub)

open scoped Classical in
theorem diagonal (i : Stop k) : band X i i = ⊥ := apart X i

open scoped Classical in
theorem band_bound {i j : Stop k} (le : hval j ≤ hval i) :
    (band X j i ⊓ U).dim ≤ stock U i - stock U j := by
  let A := band X j i ⊓ U
  let B := left X j ⊓ U
  have e : A ⊓ B = ⊥ := bot_unique (by
    rw [←apart X j]
    exact le_inf (inf_le_right.trans inf_le_left)
      (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  rw [le_sub_iff_add_le, stock, stock]
  change A.dim + B.dim ≤ _
  rw [←Sub.dim_inf_add_sup, e, Sub.dim_bot,zero_add]
  exact Sub.dim_mono (sup_le (inf_le_inf inf_le_left le_rfl)
    (inf_le_inf (mono X le) le_rfl))

variable (X)

open scoped Classical in
theorem band_last (j : Stop k) :
    (band X j (finalStop k)).dim = (Stage X k).dim - index G j * X.dim := by
  have h := Sub.dim_inf_add_sup (left X j) (right X j)
  rw [apart,cover,Sub.dim_bot,Sub.dim_top,left_dim] at h
  rw [band,full,top_inf_eq]; linarith only [h]

open scoped Classical in
/-- The homomorphism `X ⟶ₕ Stage X k` including `X` as the `j`-th coordinate. -/
def key (j : HFin k) : X ⟶ₕ Stage X k := Hom.single (fun _ => X) j

open scoped Classical in
@[legal] theorem legal_key : Legal (key X (k:=k)) := by unfold key; legal

open scoped Classical in
theorem key_inj (j : HFin k) : (key X j).Injective := by
  intro _ _ _ h
  unfold key at h
  have z := congrArg (fun x => El.eval x j) h
  rwa [Hom.eval_single_self,Hom.eval_single_self] at z

open scoped Classical in
theorem band_key (i : Stop k) (j : HFin k) (e : hval i = hval j + 1) :
    band X (prev i) i ≤ (key X j).range := by
  rw [band,left,right,←(board X).cap (fun _ => mem_cap)]
  unfold board
  dsimp only
  rw [Sub.pi_eq_join]
  refine Sub.join_le ?_
  intro b
  split
  · next h =>
      have : b = j := by simp only [mem_cap, mem_early, mem_inv, val_prev, not_lt,
          tsub_le_iff_right] at h; standardize with h e; omega
      subst b; exact le_rfl
  · simp

end Keys
end OAI.NumberTheory.EllipticRank.SAM
