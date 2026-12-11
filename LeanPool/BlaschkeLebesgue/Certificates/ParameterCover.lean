/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# A kernel-checkable cover of the closed completion parameter triangle

The checker bisects rational boxes. A terminal box must either be one of the
supplied boxes or have its lower corner strictly above `a+b=2/25`. The strict
test preserves the triangle boundary. No integral or derivative bounds are
part of this checker.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.ParameterCover

/-- A closed parameter rectangle with rational endpoints on both axes. -/
structure Box where
  /-- Lower endpoint on the first axis. -/
  aLo : ℚ
  /-- Upper endpoint on the first axis. -/
  aHi : ℚ
  /-- Lower endpoint on the second axis. -/
  bLo : ℚ
  /-- Upper endpoint on the second axis. -/
  bHi : ℚ
  deriving DecidableEq

/-- The two real coordinates lie inside the corresponding closed intervals. -/
def Box.Contains (q : Box) (a b : ℝ) : Prop :=
  (q.aLo : ℝ) ≤ a ∧ a ≤ (q.aHi : ℝ) ∧ (q.bLo : ℝ) ≤ b ∧ b ≤ (q.bHi : ℝ)

/-- The midpoint of the first-axis interval. -/
def Box.aMid (q : Box) : ℚ := (q.aLo + q.aHi) / 2
/-- The midpoint of the second-axis interval. -/
def Box.bMid (q : Box) : ℚ := (q.bLo + q.bHi) / 2
/-- The lower half of the rectangle after bisecting the first axis. -/
def Box.leftA (q : Box) : Box := {q with aHi := q.aMid}
/-- The upper half of the rectangle after bisecting the first axis. -/
def Box.rightA (q : Box) : Box := {q with aLo := q.aMid}
/-- The lower half of the rectangle after bisecting the second axis. -/
def Box.leftB (q : Box) : Box := {q with bHi := q.bMid}
/-- The upper half of the rectangle after bisecting the second axis. -/
def Box.rightB (q : Box) : Box := {q with bLo := q.bMid}

/-- The full square containing the admissible nonnegative deficit pairs. -/
def root : Box := ⟨0, 2 / 25, 0, 2 / 25⟩

/-- Check ordered nonnegative endpoints and the upper bound on the sum of the two deficits. -/
def Box.domainCheck (q : Box) : Bool :=
  decide (0 ≤ q.aLo ∧ q.aLo ≤ q.aHi ∧ 0 ≤ q.bLo ∧ q.bLo ≤ q.bHi ∧ q.aHi + q.bHi ≤ 17 / 200)

theorem Box.domainCheck_sound {q : Box} (h : q.domainCheck = true) {a b : ℝ} (hp : q.Contains a b) :
    0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 17 / 200 := by
  simp only [domainCheck, decide_eq_true_eq] at h
  have ha : (0 : ℝ) ≤ (q.aLo : ℝ) := (Rat.cast_nonneg (K := ℝ)).2 h.1
  have hb : (0 : ℝ) ≤ (q.bLo : ℝ) := (Rat.cast_nonneg (K := ℝ)).2 h.2.2.1
  have hab : (q.aHi : ℝ) + (q.bHi : ℝ) ≤ 17 / 200 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h.2.2.2.2
  exact ⟨ha.trans hp.1, hb.trans hp.2.2.1, (add_le_add hp.2.1 hp.2.2.2).trans hab⟩

/-- A rectangle cover certificate made from certified leaves and successive bisections. -/
inductive Tree where
  | accepted (index : ℕ)
  | outside
  | splitA (left right : Tree)
  | splitB (left right : Tree)

/-- Verify that the tree covers the input rectangle with admissible leaves or accepted boxes. -/
def check (boxes : List Box) (q : Box) : Tree → Bool
  | .accepted i => decide (boxes[i]? = some q)
  | .outside => decide (2 / 25 < q.aLo + q.bLo)
  | .splitA l r => check boxes q.leftA l && check boxes q.rightA r
  | .splitB l r => check boxes q.leftB l && check boxes q.rightB r

theorem check_sound {boxes : List Box} {q : Box} {tree : Tree} (h : check boxes q tree = true)
    {a b : ℝ} (hp : q.Contains a b) (hab : a + b ≤ 2 / 25) :
    ∃ c ∈ boxes, c.Contains a b := by
  induction tree generalizing q with
  | accepted i =>
    simp only [check, decide_eq_true_eq] at h
    exact ⟨q, List.mem_of_getElem? h, hp⟩
  | outside =>
    simp only [check, decide_eq_true_eq] at h
    have hr : (2 / 25 : ℝ) < (q.aLo : ℝ) + (q.bLo : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_add] using (Rat.cast_lt (K := ℝ)).2 h
    exact False.elim (by linarith [hp.1, hp.2.2.1])
  | splitA l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hm : a ≤ (q.aMid : ℝ)
    · exact ihl h.1 ⟨hp.1, hm, hp.2.2⟩
    · exact ihr h.2 ⟨(le_of_not_ge hm), hp.2.1, hp.2.2⟩
  | splitB l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hm : b ≤ (q.bMid : ℝ)
    · exact ihl h.1 ⟨hp.1, hp.2.1, hp.2.2.1, hm⟩
    · exact ihr h.2 ⟨hp.1, hp.2.1, le_of_not_ge hm, hp.2.2.2⟩

theorem covers_triangle {boxes : List Box} {tree : Tree} (h : check boxes root tree = true)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 / 25) :
    ∃ c ∈ boxes, c.Contains a b := by
  apply check_sound h (hab := hab)
  norm_num only [Box.Contains, root, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat]
  exact ⟨ha, by linarith, hb, by linarith⟩

end BlaschkeLebesgue.Certificates.ParameterCover
