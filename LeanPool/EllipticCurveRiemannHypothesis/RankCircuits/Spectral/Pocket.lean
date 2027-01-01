/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Fee.Hull
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.IPredSum

/-! # Pockets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth
variable {G : Scale} {A : Arena G} {V : A.Obj} {J : NSA.Obj.{0}} [G.Small J] [Nonempty J]

open IPred

open scoped Classical in
/-- Core on the portion selected by s plus a fixed basepoint. -/
def pocket (w : J → V.Pt) (b : J) (s : IPred J) :=
  core (fun j => w (if j ∈ s then j else b))

variable [A.BoxCompact]

open scoped Classical in
@[legal] theorem legal_pocket : Legal (@pocket _ A) := by unfold pocket; legal

variable {w : J → V.Pt} (l : Legal w) (b : J)
include l

open scoped Classical in
theorem pocket_iff (s) {D : V.Pt} :
    D ≤ pocket w b s ↔ ∀ j ∈ plus b s, D ≤ w j := by
  unfold pocket; rw [core_iff (by legal)]
  constructor
  · intro h j k; specialize h j
    by_cases d : j ∈ s
    · rwa [ite_eq_left d] at h
    · rwa [ite_eq_right d, ← (mem_plus.mp k).resolve_right d] at h
  · intro h j; apply h; split <;> simp [*]

open scoped Classical in
theorem pocket_le (s j) (h : j ∈ plus b s) : pocket w b s ≤ w j :=
  (pocket_iff l b s).mp le_rfl j h

open scoped Classical in
theorem pocket_glb (s) :
    IsGLB {D | ∃ j ∈ plus b s, w j = D} (pocket w b s) :=
  ⟨by rintro _ ⟨j,h,rfl⟩; exact pocket_le l b s j h,
  fun _ h => (pocket_iff l b s).mpr (fun j d => h ⟨j,d,rfl⟩)⟩

open scoped Classical in
theorem pocket_empty : pocket w b emptyP = w b :=
  le_antisymm (pocket_le l b _ b (by simp)) ((pocket_iff l b _).mpr (by simp))

open scoped Classical in
omit [A.BoxCompact] l in
theorem pocket_full : pocket w b fullP = core w := by simp [pocket]

open scoped Classical in
theorem pocket_plus (i s) :
    pocket w b (plus i s) = pocket w b s ⊓ w i := by
  apply le_antisymm
  · exact le_inf ((pocket_iff l b s).mpr (fun j d =>
      pocket_le l b _ _ (mem_plus.mpr ((mem_plus.mp d).imp_right
        (fun h => mem_plus.mpr (.inr h)))))) (pocket_le l b _ _ (by simp))
  · refine (pocket_iff l b _).mpr ?_
    intro j d
    by_cases h : j = i
    · rw [h]; exact inf_le_right
    exact inf_le_left.trans (pocket_le l b s j (by simpa [h] using d))

end OAI.NumberTheory.RankCircuits.Arena.Pt
