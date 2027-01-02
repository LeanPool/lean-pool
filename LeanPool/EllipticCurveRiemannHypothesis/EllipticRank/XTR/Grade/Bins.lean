/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Grade.Loss

/-! # Bins of a grading -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Spacing h on [a,b]; n thresholds and k shifts. -/
structure Bins (G : Scale) where
  /-- The hypernatural number `n` of thresholds. -/
  n : ℕˢ
  /-- The positive hypernatural number `k` of shifts. -/
  k : ℕˢ
  /-- The left endpoint `a` of the binned interval. -/
  a : ℝˢ
  /-- The nonnegative spacing `h` between thresholds. -/
  h : ℝˢ
  mn : G.Mod n
  mk' : G.Mod k
  ma : G.Mod a
  mh : G.Mod h
  pos : 0 < k
  nn : 0 ≤ h

namespace Bins
variable (g : Bins G)

/-- The finite type `HFin (g.n + 1)` of rows. -/
abbrev Row := HFin (g.n+1)
/-- The finite type `HFin g.k` of shifts. -/
abbrev Shift := HFin g.k

instance : G.Small g.Row := Scale.small_hFin (by push_cast; trop [g.mn])
instance : G.Small g.Shift := Scale.small_hFin g.mk'
instance : Nonempty g.Row := by standardize; infer_instance
instance : Nonempty g.Shift := by
  have a := g.pos; standardize with a
  exact ⟨⟨0,a⟩⟩

/-- Right end. -/
def b := g.a + g.n * g.h
/-- Width allocated to one shift. -/
def error := g.h / g.k

/-- The element `G.res' g.h g.mh` of `G.R`. -/
def ht := G.res' g.h g.mh

theorem mb : G.Mod g.b := by unfold b; trop [g.ma,g.mn,g.mh]
theorem ab : g.a ≤ g.b := by unfold b; trop [g.nn]
theorem k_ge : (1:ℝˢ) ≤ g.k := by
  have h := g.pos; standardize with h; exact_mod_cast h
theorem me : G.Mod g.error := by unfold error; trop [g.k_ge,g.mh]
/-- The element `G.res' g.error g.me` of `G.R`. -/
def err := G.res' g.error g.me

theorem ht_nn : 0 ≤ g.ht := by unfold ht; rtrop [g.nn,g.mh]
theorem err_nn : 0 ≤ g.err := by unfold err error; rtrop [g.nn,g.mh,g.k_ge]

/-- Reference center for slice j (continues constant beyond last slice). -/
def center (j : ℕˢ) := g.a + (min j g.n : ℕˢ) * g.h
/-- jth threshold, j=0,...,n−1. -/
def line (p : g.Shift) (j : ℕˢ) : ℝˢ :=
  g.a + j * g.h + hval p * g.error

@[legal] theorem legal_center : Legal g.center := by unfold center; legal
@[legal] theorem legal_line : Legal g.line := by unfold line; legal

theorem center_mod (j) : G.Mod (g.center j) := by
  have : ((min j g.n : ℕˢ) : ℝˢ) ≤ g.n := by exact_mod_cast min_le_right j g.n
  unfold center; trop [g.mn,g.ma,g.mh,min_le_right j g.n]
theorem center_step (j) : g.center j ≤ g.center (j+1) := by
  unfold center
  have : ((min j g.n : ℕˢ) : ℝˢ) ≤ ((min (j+1) g.n : ℕˢ) : ℝˢ) := by
    standardize; exact_mod_cast (by omega : min j _ ≤ min (j+1) _)
  gcongr; exact g.nn

theorem error_range (p : g.Shift) : 0 ≤ (hval p : ℝˢ)*g.error ∧
    (hval p : ℝˢ)*g.error ≤ g.h := by
  have u : (hval p : ℝˢ) ≤ g.k := by standardize; exact_mod_cast p.isLt.le
  unfold error
  rw [← mul_div_assoc]
  constructor
  · trop [g.nn,g.k_ge]
  · rw [div_le_iff₀ (by trop [g.k_ge]),mul_comm g.h]
    exact mul_le_mul_of_nonneg_right u g.nn

/-- The subobject that is `⊤` for `j = 0`, the cut of `Z` at `g.line p (j - 1)` for `0 < j ≤ g.n`,
and `⊥` beyond. -/
def post (p : g.Shift) (Z : V.Flag) (j : ℕˢ) : V.Sub :=
  if j=0 then ⊤ else if j ≤ g.n then Z.cut (g.line p (j-1)) else ⊥

@[legal] theorem legal_post :
    Legal (fun V : C.Obj => g.post (V:=V)) := by unfold post; legal

theorem post_succ (p) (Z : V.Flag) (j) :
    g.post p Z (j+1) = if j < g.n then Z.cut (g.line p j) else ⊥ := by
  rw [post,ite_eq_right (by standardize; simp)]
  simp only [show (j+1 ≤ g.n) ↔ (j < g.n) by standardize; rfl,
    show j+1-1=j by standardize; omega]

/-- The slices of `V` into `g.n + 1` pieces given by `g.post p Z`. -/
def slices (p : g.Shift) (Z : V.Flag) : Slices V (g.n+1) where
  U := g.post p Z
  desc j := by
    rw [post_succ]
    split <;> try exact bot_le
    rename_i h
    rw [post,ite_eq_left h.le]
    split <;> try exact le_top
    apply Z.antitone
    unfold line; gcongr
    · exact g.nn
    · standardize; gcongr; omega
  start := by simp [post]
  stop := by simp [post_succ]
  leg := by legal

@[legal] theorem legal_slices :
    Legal (fun V : C.Obj => g.slices (V:=V)) := by unfold slices; legal

/-- The slice `i` of the slicing `g.slices p Z`. -/
abbrev part (p) (Z : V.Flag) (i : g.Row) := (g.slices p Z).slice i

@[legal] theorem legal_part :
    Legal (fun V : C.Obj => g.part (V:=V)) := by unfold part; legal

/-- The flag `Z` clamped between `g.a` and `g.b`. -/
abbrev trim (Z : V.Flag) := Z.clamp g.a g.b g.ma g.mb
@[legal] theorem legal_trim :
    Legal (fun V : C.Obj => g.trim (V:=V)) := by unfold trim; legal

theorem within (p) (Z : V.Flag) (i : g.Row) :
    (g.trim ((g.part p Z i).see Z)).Within (g.center (hval i) - g.h)
      (g.center (hval i) + g.h) := by
  have h : hval i ≤ g.n := by standardize; exact Nat.le_of_lt_succ i.isLt
  have d := g.error_range p
  unfold trim center; rw [min_eq_left h]
  constructor
  · intro t e
    have u : t ≤ g.b := by
      apply le_trans e
      unfold b
      apply le_trans (sub_le_self _ g.nn)
      gcongr
      · exact g.nn
      · exact_mod_cast h
    rw [Flag.cut_clamp,ite_eq_right u.not_gt]
    split
    · rfl
    rw [Sector.cut_see]
    apply top_unique
    rw [← Sector.up_le_up, Sector.up_down,Sector.up_top]
    apply le_trans _ le_sup_left
    refine le_inf ?_ le_rfl
    change g.post p Z (hval i) ≤ _
    rw [post,ite_eq_left h]
    split
    · rename_i f; rw [f,hnatCast_zero] at e; trop [g.nn]
    · rename_i f
      apply Z.antitone
      unfold line
      rw [show ((hval i - 1 : ℕˢ) : ℝˢ) = hval i - (1:ℝˢ) by
        standardize with f; rw [Nat.cast_sub (by omega),Nat.cast_one]]
      linarith only [e,d.1]
  · intro t e
    have u : g.a < t := by trop [g.nn]
    rw [Flag.cut_clamp,ite_eq_right u.not_ge]
    split
    · rfl
    rename_i f
    have l : hval i < g.n := by
      rcases h.lt_or_eq with l|l
      · exact l
      rw [l] at e; unfold b at f; trop [g.nn]
    rw [Sector.cut_see]
    apply bot_unique
    rw [← Sector.up_le_up, Sector.up_down,Sector.up_bot]
    refine sup_le (inf_le_left.trans ?_) le_rfl
    change _ ≤ g.post p Z (hval i + 1)
    rw [post_succ,ite_eq_left l]
    apply Z.antitone
    unfold line; linarith only [e,d.2]

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
