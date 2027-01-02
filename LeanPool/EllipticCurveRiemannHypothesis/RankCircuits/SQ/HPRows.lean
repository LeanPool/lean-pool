/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.HPGrid
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Uniform
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Hyper

/-!
# Rows of the height-pressure system

Checks, columns and rows of the internal linear system, and its solutions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.HP

open Growth NSA Tally HX

open HX.Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {I : NSA.Obj.{0}}

open scoped Classical in
/-- The type of internal predicates on positions. -/
abbrev Row (G : Scale) := IPred (D G)

open scoped Classical in
/-- The row `r` with the membership of the position `d` flipped. -/
@[internal] def toggle (d : D G) (r : Row G) : Row G :=
  ★(fun i => if i = d then ¬ r i else r i)

open scoped Classical in
theorem toggle_self (d : D G) (r : Row G) : d ∈ toggle d r ↔ d ∉ r := by
  standardize; simp

open scoped Classical in
theorem toggle_other {i d : D G} (r : Row G) (h : i ≠ d) :
    i ∈ toggle d r ↔ i ∈ r := by
  standardize with h; simp [h]

open scoped Classical in
theorem toggle_toggle (d : D G) (r : Row G) :
    toggle d (toggle d r) = r := by
  standardize
  funext i
  by_cases h : i = d <;> simp [h]

open scoped Classical in
/-- The object of histories: a row and a draw in `I` for every position. -/
@[internal] def Hist (G : Scale) (I : NSA.Obj.{0}) : NSA.Obj.{0} :=
  (D G ⟶ᵢ Row G) ×ᵢ (D G ⟶ᵢ I)

open scoped Classical in
instance [HFinite I] : HFinite (Hist G I) := by
  unfold Hist; infer_instance

open scoped Classical in
attribute [local instance] prod_ne arr_ne

open scoped Classical in
instance [Nonempty I] : Nonempty (Hist G I) := by
  unfold Hist; infer_instance

open scoped Classical in
/-- The row of the history `h` at position `k`. -/
@[internal] def row (h : Hist G I) (k : D G) : Row G :=
  ★(h.1 k)

open scoped Classical in
/-- The draw of the history `h` at position `k`. -/
@[internal] def draw (h : Hist G I) (k : D G) : I :=
  ★(h.2 k)

open scoped Classical in
/-- The history with the draw at position `k` replaced by `i`. -/
@[internal] def write (k : D G) (h : Hist G I) (i : I) : Hist G I :=
  ★((h.1, fun j => if j = k then i else h.2 j))

open scoped Classical in
theorem draw_write (k : D G) (h : Hist G I) (i : I) :
    draw (write k h i) k = i := by standardize; simp

open scoped Classical in
theorem write_undo (k : D G) (h : Hist G I) (i : I) :
    write k (write k h i) (draw h k) = h := by
  standardize
  apply Prod.ext
  · rfl
  · funext j
    by_cases hj : j = k <;> simp [hj]

open scoped Classical in
theorem draw_write_other {j k : D G} (h : Hist G I) (i : I) (e : j ≠ k) :
    draw (write k h i) j = draw h j := by standardize with e; simp [e]

open scoped Classical in
theorem row_write (k : D G) (h : Hist G I) (i : I) (j : D G) :
    row (write k h i) j = row h j := by standardize; rfl

open scoped Classical in
/-- The history with the bit `d` of the row at position `k` flipped. -/
@[internal] def flipBit (d k : D G) (h : Hist G I) : Hist G I :=
  ★[r := toggle d (row h k)](((fun j => if j = k then r else h.1 j), h.2))

open scoped Classical in
theorem row_flipBit (d k : D G) (h : Hist G I) :
    row (flipBit d k h) k = toggle d (row h k) := by standardize; simp

open scoped Classical in
theorem row_flipBit_other (d : D G) {j k : D G} (h : Hist G I) (e : j ≠ k) :
    row (flipBit d k h) j = row h j := by standardize with e; simp [e]

open scoped Classical in
theorem draw_flipBit (d k : D G) (h : Hist G I) (j : D G) :
    draw (flipBit d k h) j = draw h j := by standardize; rfl

open scoped Classical in
theorem hist_ext {h h' : Hist G I}
    (r : ∀ j, row h j = row h' j) (s : ∀ j, draw h j = draw h' j) : h = h' := by
  standardize with r s
  exact Prod.ext (funext r) (funext s)

open scoped Classical in
theorem flipBit_flipBit (d k : D G) (h : Hist G I) :
    flipBit d k (flipBit d k h) = h := by
  apply hist_ext
  · intro j
    by_cases e : j = k
    · rw [e,row_flipBit,row_flipBit,toggle_toggle]
    · rw [row_flipBit_other _ _ e,row_flipBit_other _ _ e]
  · intro j; rw [draw_flipBit,draw_flipBit]

/-! ## Checks -/

open scoped Classical in
/-- The product of copies of `V`, one for each position. -/
abbrev tuples (V : C.Obj) := Πₕ _i : D G, V

open scoped Classical in
/-- The projection of `tuples V` onto the coordinate `i`. -/
abbrev coord (V : C.Obj) (i : D G) : tuples V ⟶ₕ V :=
  Hom.eval _ i

open scoped Classical in
/-- The morphism summing the coordinates indexed by the row `r`. -/
def check (V : C.Obj) (r : Row G) : tuples V ⟶ₕ V :=
  ∑ₕ i, if i ∈ r then coord V i else 0

open scoped Classical in
@[legal] theorem legal_check : Legal (@check G _ C) := by unfold check; legal

variable {V : C.Obj}

open scoped Classical in
theorem check_mem (U : V.Sub) (r : Row G) (x : (tuples V).El ⊤)
    (hx : ∀ i, x.eval i ∈ₕ U) : check V r x ∈ₕ U := by
  rw [check, Hom.sum_apply]
  refine U.sum_mem fun i => ?_
  split
  · exact hx i
  · simp

open scoped Classical in
theorem check_toggle (V : C.Obj) (d : D G) (r : Row G) :
    check V r - check V (toggle d r) =
    if d ∈ r then coord V d else -coord V d := by
  rw [check, check, ← Hom.sum_sub, Hom.sum_eq_single d]
  · by_cases h : d ∈ r <;> simp [h,toggle_self]
  · intro j hj
    simp [toggle_other r hj]

open scoped Classical in
theorem check_toggle_ker (V : C.Obj) (d : D G) (r : Row G) :
    (check V r).ker ⊓ (check V (toggle d r)).ker ≤ (coord V d).ker := by
  rw [Sub.le_iff]
  intro x hx
  rw [Sub.mem_inf,Hom.mem_ker,Hom.mem_ker] at hx
  have h : (check V r - check V (toggle d r)) x = 0 := by
    rw [Hom.sub_apply,hx.1,hx.2,sub_self]
  rw [check_toggle] at h
  rw [Hom.mem_ker]
  split at h
  · exact h
  · rwa [Hom.neg_apply, neg_eq_zero] at h

/-! ## Columns -/

open scoped Classical in
theorem Step.before {a b : D G} (h : Step a b) : ix a < ix b := by
  standardize with h; omega

open scoped Classical in
theorem Step.change {a b : D G} (h : Step a b) {i : D G} (hi : i ≠ a) :
    ix i < ix b ↔ ix i < ix a := by
  standardize with h hi; omega

open scoped Classical in
theorem not_first (i : D G) : ¬ ix i < ix (first G) := by
  standardize; simp

open scoped Classical in
/-- The subobject of tuples whose coordinates before `d` lie in `U` and the others are zero. -/
def cols (U : V.Sub) (d : D G) : (tuples V).Sub :=
  Sub.pi fun i => if ix i < ix d then U else ⊥

open scoped Classical in
@[legal] theorem legal_cols : Legal (@cols G _ C) := by unfold cols; legal

open scoped Classical in
theorem cols_mono {U U' : V.Sub} (h : U ≤ U') (d : D G) :
    cols U d ≤ cols U' d := by
  refine Sub.pi_mono (fun i => ?_)
  split <;> simp [h]

open scoped Classical in
theorem cols_mem (U : V.Sub) (d : D G) {x : (tuples V).El ⊤}
    (hx : x ∈ₕ cols U d) (i : D G) : x.eval i ∈ₕ U := by
  rw [cols, Sub.mem_pi] at hx
  specialize hx i
  split at hx
  · exact hx
  · rw [Sub.mem_bot] at hx
    simp [hx]

open scoped Classical in
theorem cols_step (U : V.Sub) {d d' : D G} (h : Step d d') :
    cols U d' ⊓ (coord V d).ker = cols U d := by
  ext x
  rw [Sub.mem_inf, Hom.mem_ker, coord, Hom.eval_apply]
  rw [cols, cols, Sub.mem_pi, Sub.mem_pi]
  constructor
  · rintro ⟨hx,h0⟩ i
    by_cases e : i = d
    · simp [e,h0]
    · simpa only [h.change e] using hx i
  · intro hx
    have h0 : x.eval d = 0 := by simpa using hx d
    refine ⟨fun i => ?_, h0⟩
    by_cases e : i = d
    · simp [e,h0]
    · simpa only [h.change e] using hx i

open scoped Classical in
theorem cols_dim (U : V.Sub) (d : D G) :
    (cols U d).dim = pos d * U.dim := by
  refine linear (fun i => (cols U i).dim) U.dim ?_ ?_ d
  · simp [cols,not_first,Sub.pi_bot]
  · intro a b h
    have eq : (coord V a).image (cols U b) = U := by
      rw [cols, coord, Hom.image_eval_pi, ite_eq_left h.before]
    have dim := (coord V a).dim_inf_ker_add_image (cols U b)
    rw [cols_step U h, eq] at dim
    exact dim.symm

/-! ## Rows and solutions -/

open scoped Classical in
/-- The meet over positions before `k` of the constraints `B i`, with `⊤` elsewhere. -/
def constraints (B : D G → V.Sub) (k : D G) : V.Sub :=
  ⋀ₕ i, if ix i < ix k then B i else ⊤

open scoped Classical in
@[legal] theorem legal_constraints : Legal (@constraints G _ C) := by
  unfold constraints; legal

open scoped Classical in
theorem constraints_first (B : D G → V.Sub) :
    constraints B (first G) = ⊤ := by simp [constraints,not_first]

open scoped Classical in
theorem constraints_congr (k : D G) {B B' : D G → V.Sub}
    (h : ∀ i, i ≠ k → B i = B' i) :
    constraints B k = constraints B' k := by
  unfold constraints
  apply congrArg Sub.meet
  funext i
  by_cases e : i = k
  · simp [e]
  · rw [h i e]

open scoped Classical in
theorem constraints_step (B : D G → V.Sub) {k k' : D G} (s : Step k k')
    (hB : Legal B := by legal) :
    constraints B k' = constraints B k ⊓ B k := by
  ext x
  rw [Sub.mem_inf,constraints,constraints,Sub.mem_meet,Sub.mem_meet]
  constructor
  · intro h
    refine ⟨fun i => ?_, by simpa [s.before] using h k⟩
    by_cases e : i = k
    · simp [e]
    · simpa only [s.change e] using h i
  · rintro ⟨h,hk⟩ i
    by_cases e : i = k
    · simpa [e,s.before] using hk
    · simpa only [s.change e] using h i

section

variable (A : I → V.Sub) (U : V.Sub)

open scoped Classical in
/-- The subobject of tuples in `cols U d` satisfying the constraints given by the checks of the
history. -/
def K (d k : D G) (h : Hist G I) : (tuples V).Sub :=
  cols U d ⊓ constraints (fun j => (check V (row h j)).preimage (A (draw h j))) k

open scoped Classical in
/-- Response on row k. -/
def response (d k : D G) (h : Hist G I) : V.Sub :=
  (check V (row h k)).image (K A U d k h)

open scoped Classical in
/-- Residual solutions after imposing vanishing on row k. -/
def residual (d k : D G) (h : Hist G I) : (tuples V).Sub :=
  K A U d k h ⊓ (check V (row h k)).ker

end

open scoped Classical in
@[legal] theorem legal_K : Legal (@K G _ C) := by unfold K; legal
open scoped Classical in
@[legal] theorem legal_response : Legal (@response G _ C) := by unfold response; legal
open scoped Classical in
@[legal] theorem legal_residual : Legal (@residual G _ C) := by unfold residual; legal

variable (A : I → V.Sub) (U : V.Sub)

open scoped Classical in
theorem K_init (d : D G) (h : Hist G I) : K A U d (first G) h = cols U d := by
  rw [K,constraints_first,inf_top_eq]

open scoped Classical in
theorem K_mono {U U' : V.Sub} (hU : U ≤ U') (d k : D G) (h : Hist G I) :
    K A U d k h ≤ K A U' d k h :=
  inf_le_inf (cols_mono hU d) le_rfl

open scoped Classical in
theorem response_le (d k : D G) (h : Hist G I) : response A U d k h ≤ U := by
  rw [Sub.le_iff]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
  exact check_mem _ _ _ (cols_mem U d (Sub.mem_inf.mp hx).1)

open scoped Classical in
theorem residual_dim (d k : D G) (h : Hist G I) :
    (residual A U d k h).dim + (response A U d k h).dim = (K A U d k h).dim :=
  (check V (row h k)).dim_inf_ker_add_image _

open scoped Classical in
theorem response_write (d k : D G) (h : Hist G I) (i : I) :
    response A U d k (write k h i) = response A U d k h := by
  unfold response K
  rw [row_write]
  refine congrArg _ (congrArg (cols U d ⊓ ·) (constraints_congr _ (fun j hj => ?_)))
  rw [row_write,draw_write_other _ _ hj]

open scoped Classical in
theorem K_flipBit (d k t : D G) (h : Hist G I) :
    K A U d k (flipBit t k h) = K A U d k h := by
  refine congrArg (cols U d ⊓ ·) (constraints_congr _ (fun j hj => ?_))
  rw [row_flipBit_other _ _ hj,draw_flipBit]

open scoped Classical in
theorem K_col {d d' : D G} (s : Step d d') (k : D G) (h : Hist G I) :
    K A U d' k h ⊓ (coord V d).ker = K A U d k h := by
  rw [K, inf_right_comm, cols_step U s]
  rfl

open scoped Classical in
theorem row_eq (d : D G) {k k' : D G} (s : Step k k') (h : Hist G I)
    (hA : Legal A) :
    (K A U d k h).dim - (K A U d k' h).dim =
      (response A U d k h).leak (A (draw h k)) := by
  have e : K A U d k' h = K A U d k h ⊓ (check V (row h k)).preimage (A (draw h k)) := by
    rw [K,constraints_step _ s,← inf_assoc]
    rfl
  rw [e,response,Hom.leak_image]
  rfl

open scoped Classical in
theorem col_ineq {d d' : D G} (s : Step d d') (k : D G) (h : Hist G I) :
    (residual A U d' k h).dim +
      (residual A U d' k (flipBit d k h)).dim ≤
    (K A U d' k h).dim + (residual A U d k h).dim := by
  rw [add_comm (K A U d' k h).dim, ← Sub.dim_inf_add_sup]
  unfold residual
  rw [K_flipBit, row_flipBit]
  refine add_le_add (Sub.dim_mono ?_) (Sub.dim_mono (sup_le inf_le_left inf_le_left))
  refine le_inf ?_ (le_trans inf_le_left inf_le_right)
  rw [← K_col A U s]
  exact le_inf (le_trans inf_le_left inf_le_left)
    ((inf_le_inf inf_le_right inf_le_right).trans (check_toggle_ker _ _ _))

end OAI.NumberTheory.RankCircuits.SQ.HP
