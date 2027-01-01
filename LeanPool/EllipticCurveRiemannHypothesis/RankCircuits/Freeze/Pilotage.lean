/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Bay

/-! # Itineraries of bays through histories and duets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Dynamo Hearth Crystal.Deck

/-- Last scored stage (>W²). -/
abbrev spanLast := powerN 0 3072

private theorem walk {A : Type} {P : ℕ → A → Prop} {f : ℕ → A → A → Prop} {N}
    (start : ∃ a, P 0 a)
    (step : ∀ i, i < N → ∀ a, P i a → ∃ b, P (i + 1) b ∧ f i a b) :
    ∃ w : ℕ → A, (∀ i ≤ N, P i (w i)) ∧ ∀ i < N, f i (w i) (w (i+1)) := by
  obtain ⟨x,h⟩ := start
  classical
  let s (i) (a) := if k : i < N ∧ P i a then (step i k.1 a k.2).choose else x
  have law i a (hi : i < N) (p : P i a) : P (i+1) (s i a) ∧ f i a (s i a) := by
    unfold s
    rw [dite_eq_left ⟨hi,p⟩]
    exact (step i hi a p).choose_spec
  let w := Nat.rec (motive:=fun _ => A) x s
  have ok i (hi : i ≤ N) : P i (w i) := by
    induction i with
    | zero => exact h
    | succ i ih => exact (law i (w i) hi (ih (by omega))).1
  exact ⟨w,ok,fun i hi => (law i _ hi (ok i hi.le)).2⟩

/-- A stopover: a pair of a history object and a duet. -/
abbrev Stopover := HistObj ×ᵢ Duet

/-- The stopover `x` is on course for bay `a`, row `r` and step `i`: `a` has it, its first duet row
is `r`, and the history length is at most `a.root.len + i`. -/
@[internal] def OnCourse (a : Bay) (r : Row) (i : ℕˢ) (x : Stopover) : Prop :=
  a.Has (ifst x) (isnd x) ∧ duetRow (isnd x) 0 = r ∧
  Hist.len (ifst x) ≤ a.root.len + i

/-- The stopover `y` follows `x` at step `i`: `y`'s history is `x`'s history extended by a pulse of
`x`'s second duet row at `i`. -/
@[internal] def Follows (i : ℕˢ) (x y : Stopover) : Prop :=
  ifst y = Hist.snoc (ifst x) (.pulse (duetRow (isnd x) 1) i)

private theorem step {a : Bay} (g : a.Good) {r i} (hi : i < spanLast + 1)
    {x} (cx : OnCourse a r i x) :
    ∃ y, OnCourse a r (i+1) y ∧ Follows i x y := by
  let h := Hist.snoc (ifst x) (.pulse (duetRow (isnd x) 1) i)
  obtain ⟨ok,rfl,len⟩ := cx
  have l : h.len ≤ a.root.len + (i+1) := by
    rw [Hist.len_snoc]; xrtrop +cash only [len]
  have w : a.Within h :=
    ⟨ok.1.1.trans (Hist.snoc_prefix ..), by xrtrop +cash only [l,hi]⟩
  have m : a.HasRow h (duetRow (isnd x) 0) :=
    ⟨w,ok.hor.2.1, by simp only [Hist.fresh_snoc, Cmd.row_pulse, ne_eq, duet_ne, not_false_eq_true,
        and_true, h]; exact ok.hor.2.2⟩
  obtain ⟨d,t,e⟩ := m.paired g
  refine ⟨ipair h d,?_,?_⟩
  · simp only [OnCourse,ifst_ipair,isnd_ipair]
    exact ⟨t, e.resolve_right (by standardize; simp [StdDuet.slot]), l⟩
  · unfold Follows; simp [h]

/-- An itinerary for a bay: a row and a log of stopovers that are on course and each follow the
previous. -/
structure Itinerary (a : Bay) where
  /-- The row of the itinerary. -/
  row : Row
  /-- The log of stopovers, indexed by natural numbers. -/
  log : ℕˢ ⟶ᵢ Stopover
  onCourse (i) : i ≤ spanLast+1 → OnCourse a row i (log i)
  follow (i) : i < spanLast+1 → Follows i (log i) (log (i+1))

theorem itinerary {a : Bay} (g : a.Good) : Nonempty (Itinerary a) := by
  obtain ⟨d,t⟩ := a.here.exists g
  let r := duetRow d 0
  have start : ∃ x, OnCourse a r 0 x :=
    ⟨ipair a.root d, by rw [OnCourse,ifst_ipair,isnd_ipair]; exact ⟨t,rfl,by xrtrop +cash⟩⟩
  have succ := fun i hi x p => @step a g r i hi x p
  obtain ⟨w,p,s⟩ : ∃ w : ℕˢ ⟶ᵢ Stopover, (∀ i ≤ spanLast+1, OnCourse a r i (w i)) ∧
      ∀ i < spanLast+1, Follows i (w i) (w (i+1)) := by
    standardize with start succ
    exact walk start succ
  exact ⟨r,w,p,s⟩

namespace Itinerary
variable {a} (I : Itinerary a)

/-- History at index i. -/
def page (i : ℕˢ) : Hist := ifst (I.log i)
/-- The duet of the stopover at step `i`. -/
def duo (i : ℕˢ) : Duet := isnd (I.log i)
@[legal] theorem legal_page : Legal I.page := by unfold page; legal
@[legal] theorem legal_duo : Legal I.duo := by unfold duo; legal

variable {i : ℕˢ}

theorem has (hi : i ≤ spanLast + 1) : a.Has (I.page i) (I.duo i) := (I.onCourse i hi).1

theorem horz (hi : i ≤ spanLast + 1) : duetRow (I.duo i) 0 = I.row := (I.onCourse i hi).2.1

theorem fresh (hi : i ≤ spanLast + 1) : (I.page i).Fresh I.row := by
  rw [← I.horz hi]; exact (I.has hi).hor.2.2

theorem advance (hi : i ≤ spanLast) :
    I.page (i+1) = (I.page i).snoc (.pulse (duetRow (I.duo i) 1) i) :=
  I.follow i (by xrtrop +cash)

end Itinerary

theorem spanLast_cast : (spanLast : ℝˢ) = W^3 := by
  rw [W, ← pow_mul, powerN_cast]

theorem clock_coast {i : ℕˢ} (hi : i ≤ spanLast) :
    |(i:ℝˢ)| ≤ 2 * W^3 := by xrtrop +cash [spanLast_cast]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
