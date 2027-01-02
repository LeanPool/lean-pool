/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Gunwale
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Unblemished

/-! # The avenue paver and its pin tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX

open Station.Scope Butterfly XTR

variable (z : Archive)

/-- The ferry built from a pinned and legal array of sub-objects. -/
def avenueFerry (u : Span z.E → z.rawDeck.Sub) (h : PinArray z.scope.pinTests u) :
    z.Ferry z.scope := ⟨⟨u,h.legal⟩,fun i => tight_iff.mpr (h.pinned i)⟩

@[legal] theorem legal_avenueFerry : Legal z.avenueFerry := by unfold avenueFerry; legal

variable [z.main.C.FullStock]

/-- The paver whose pins are the scope's pin tests and whose paving is given by `canal`. -/
@[implicit_reducible] def avenue : z.Paver where
  pins := z.scope.pinTests
  PureCut := z.Unblemished
  pave u h := z.canal z.scope (z.avenueFerry u h)
  pave_legal := by legal

attribute [local instance] avenue

theorem avenue_album {c : Concert} [Testable (Lane c.I XTR.lanes)] (d : Album z.main c) :
    Nonempty (z.CutRecord c) := by
  obtain ⟨b,t⟩ := z.transferredAlbum d
  exact ⟨b,t⟩

theorem avenue_OK [z.Ukulele] (s : z.HasStrings) {c} (r : z.CutRecord c) : z.PaverOK where
  pinned := by
    rintro _ ⟨_,h,rfl⟩; exact tight_iff.mp (tight_restrict h (p:=z.scope))
  pure_top := by
    have a := r.pure (tempZero _) (Classical.arbitrary _) 0
    rwa [r.book.zero,HX.Obj.Flag.cut_zero,ite_eq_left le_rfl] at a
  pure_bot := by
    have a := r.pure (tempZero _) (Classical.arbitrary _) 1
    rwa [r.book.zero,HX.Obj.Flag.cut_zero,ite_eq_right (by trop)] at a
  pave_const x h := z.canal_flat z.scope x (tight_iff.mpr (h.pinned (Classical.arbitrary _)))

  pave_dim u h := z.canal_dim z.scope (z.avenueFerry u h)
  pave_leak u v h g := z.canal_leak z.scope (z.avenueFerry u h) (z.avenueFerry v g)
  perm {u v h g} f e := z.canal_perm (z.avenueFerry u h) (z.avenueFerry v g) f e
  drive {u h} _ t e _ a b := z.canal_drive s (z.avenueFerry u h) t e a b
  project {u h} _ t e _ a b :=
    (z.canal_button z.scope (z.avenueFerry u h) t e).project a (fun i j n => by
      by_contra c; exact n (b i j c))

end OAI.NumberTheory.RankCircuits.Archive
