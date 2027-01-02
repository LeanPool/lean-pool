/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Slit
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Glaze

/-! # Tablets: traces from framed zones -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

section

open scoped Classical in
/-- Pair the chosen sector quotient with its descent relation. -/
def tablet (h : L ≤ U) : Σ Y, Trace X Y :=
  let s : X.Sector := ⟨L,U,h⟩
  ⟨s.obj,stone s⟩

open scoped Classical in
/-- The zero sub-object's object paired with the zero trace from `X`. -/
def emptyTablet (X : C.Obj) : Σ Y, Trace X Y :=
  ⟨(⊥ : X.Sub).obj,⊥⟩

open scoped Classical in
@[legal] theorem legal_tablet : Legal (@tablet G κ C) := by unfold tablet; legal
open scoped Classical in
@[legal] theorem legal_emptyTablet : Legal (@emptyTablet G κ C) := by unfold emptyTablet; legal

open scoped Classical in
theorem tablet_frames (h : L ≤ U) : Frames (tablet h).2 L U :=
  stone_frames (X := X) ⟨L,U,h⟩
open scoped Classical in
theorem dim_empty : (emptyTablet X).1.dim = 0 :=
  Sub.dim_bot

end

/-- Some `k` is paired with `(s, t)` at `p`. -/
@[internal] def Params.Wraps (z : Params) (s t p) := ∃ k, z.Pairing s t p k

@[legal] theorem Params.legal_wraps (z : Params) : Legal z.Wraps := by
  legal_intro I s hs t ht p hp
  obtain ⟨_,rfl⟩ := hs.internal
  obtain ⟨_,rfl⟩ := ht.internal
  obtain ⟨_,rfl⟩ := hp.internal
  apply (plot_prop _).mpr
  unfold IsPredicate
  standardize; exact ⟨_,fun _ => Iff.rfl⟩

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

open scoped Classical in
/-- Single-bar slot rule. If live with selected prime, sector quotient for
all modes. If not live, take the rebased middle section here instead. -/
def yTab (s p m) : Σ W, Trace (z.Y s p m) W :=
  if z.Live s then
    if z.Has p then tablet (z.knot_mono b.le ..) else emptyTablet _
  else ⟨b.sheets.Vy s.mu p,⊥⟩

open scoped Classical in
/-- Double-bar slot rule. -/
def y₂Tab (s p) : Σ W, Trace (z.Y₂ s p) W :=
  if z.Live s ∧ z.Has p then tablet (z.knot₂_mono b.le ..) else emptyTablet _

open scoped Classical in
/-- Lens rule. -/
def lensTab (s t p) : Σ W, Trace (z.Lens s t p) W :=
  if z.Wraps s t p then tablet (z.glaze_mono b.le ..) else emptyTablet _

open scoped Classical in
/-- The object component of the `yTab` table at `(s, p, m)`. -/
abbrev hot (s p m) := (b.yTab s p m).1
open scoped Classical in
/-- The object component of the `y₂Tab` table at `(s, p)`. -/
abbrev hot₂ (s p) := (b.y₂Tab s p).1
open scoped Classical in
/-- The object component of the `lensTab` table at `(s, t, p)`. -/
abbrev lens (s t p) := (b.lensTab s t p).1

open scoped Classical in
/-- The trace from `z.Y s p m` to `b.hot s p m`. -/
abbrev ry (s p m) : Trace (z.Y s p m) (b.hot s p m) := (b.yTab s p m).2
open scoped Classical in
/-- The trace from `z.Y₂ s p` to `b.hot₂ s p`. -/
abbrev ry₂ (s p) : Trace (z.Y₂ s p) (b.hot₂ s p) := (b.y₂Tab s p).2
open scoped Classical in
/-- The trace from `z.Lens s t p` to `b.lens s t p`. -/
abbrev rl (s t p) : Trace (z.Lens s t p) (b.lens s t p) := (b.lensTab s t p).2

open scoped Classical in
@[legal] theorem legal_yTab : Legal b.yTab := by unfold yTab; legal
omit [Rooted z] in
open scoped Classical in
@[legal] theorem legal_y₂Tab : Legal b.y₂Tab := by unfold y₂Tab; legal
omit [Rooted z] in
open scoped Classical in
@[legal] theorem legal_lensTab : Legal b.lensTab := by unfold lensTab; legal
open scoped Classical in
@[legal] theorem legal_hot : Legal b.hot := by unfold hot; legal
omit [Rooted z] in
open scoped Classical in
@[legal] theorem legal_hot₂ : Legal b.hot₂ := by unfold hot₂; legal
omit [Rooted z] in
open scoped Classical in
@[legal] theorem legal_lens : Legal b.lens := by unfold lens; legal
open scoped Classical in
@[legal] theorem legal_ry : Legal b.ry := by unfold ry; legal
omit [Rooted z] in
open scoped Classical in
@[legal] theorem legal_ry₂ : Legal b.ry₂ := by unfold ry₂; legal
omit [Rooted z] in
open scoped Classical in
@[legal] theorem legal_rl : Legal b.rl := by unfold rl; legal

open scoped Classical in
theorem fy {s p} (hs : z.Live s) (hp : z.Has p) (m) :
    Frames (b.ry s p m) (z.knot b.L s p m) (z.knot b.U s p m) := by
  unfold ry hot yTab
  rw [ite_eq_left hs,ite_eq_left hp]
  exact tablet_frames _

omit [Rooted z] in
open scoped Classical in
theorem fy₂ {s p} (hs : z.Live s) (hp : z.Has p) :
    Frames (b.ry₂ s p) (z.knot₂ b.L s p) (z.knot₂ b.U s p) := by
  unfold ry₂ hot₂ y₂Tab
  rw [ite_eq_left (And.intro hs hp)]
  exact tablet_frames _

omit [Rooted z] in
open scoped Classical in
theorem fl {s t p k} (h : z.Pairing s t p k) :
    Frames (b.rl s t p) (z.glaze b.L s t p) (z.glaze b.U s t p) := by
  unfold rl lens lensTab
  rw [ite_eq_left (show z.Wraps s t p from ⟨_,h⟩)]
  exact tablet_frames _

end Span

end OAI.NumberTheory.RankCircuits.Square
