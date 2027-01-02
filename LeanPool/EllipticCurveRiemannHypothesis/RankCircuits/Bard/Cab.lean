/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Sound
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Cabinet.Build

/-! # Listening spectra and the harp cabinet -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally

open MW

namespace Igneous.Rack
open Spectral

variable {E : EC.Env} (r : Rack) (j : EC.Job E)
  (S I U : Type)

open scoped Classical in
/-- The shift that applies the `j`-th strum to the actor component and leaves the other components
fixed. -/
def listenShift :
    Shift (r.Registry j) (S × (r.Actor j × I) × U) r.Tile where
  go x i := (i.1, ((r.strum j).go x i.2.1.1, i.2.1.2), i.2.2)
  color i := (r.strum j).color i.2.1.1
  zero _ := by simp only [Shift.zero, Prod.mk.eta]
  add _ _ _ := by rw [Shift.add]
  inv _ _ := (r.strum j).inv _ _

variable [Fintype (S × (r.Actor j × I) × U)] [DecidableEq (S × (r.Actor j × I) × U)]

open scoped Classical in
/-- The spectrum of the listening shift, using pitch perfection of `j`. -/
def listenSpec : Spectrum j.K (S × (r.Actor j × I) × U) (r.ToneSpace j) :=
  (r.listenShift j S I U).spec (r.pitch_perfect j)

open scoped Classical in
theorem listenSpec_den :
    (r.listenSpec j S I U).den = Nat.card (r.Registry j) :=
  Nat.card_eq_fintype_card.symm

open scoped Classical in
theorem listenSpec_mat (u) :
    (r.listenSpec j S I U).mat u =
      Pas.bundle (fun _ : S => Pas.strand U (Pas.strand I (Rack.play u))) := by
  ext1 ⟨a,⟨b,c⟩,d⟩ ⟨e,⟨f,g⟩,n⟩
  change (r.listenShift j S I U).mat (r.pitch j) u _ _ = _
  rw [Shift.row, Pas.bundle_apply]
  by_cases h : a = e <;> by_cases k : c = g <;> by_cases l : d = n <;>
    simp only [h, k, l, listenShift, Prod.mk.injEq, and_true, true_and, ↓reduceIte, play_eq,
        Pas.strand_apply, Shift.row, and_false, Finset.sum_const_zero, and_self, false_and]
  congr! 7

end Igneous.Rack

namespace Harp
variable (E : EC.Env) (S I U : Obj.{0}) [s : HFinite S] [i : HFinite I] [v : HFinite U]

/-- Internal (nonstandard) version of the listening spectrum, as a cabinet rack. -/
@[internal] def listenSpec :
    Cabinet.Rack (field E) (S ×ᵢ (Actor E ×ᵢ I) ×ᵢ U) (ToneSpace E) :=
  ★[r := rack, j := job E](letI := s; letI := i; letI := v;
    @Rack.listenSpec E r j S I U (Fintype.ofFinite _) (Classical.typeDecidableEq _))

theorem listenSpec_den :
    Cabinet.den (listenSpec E S I U) = hcard (Registry E) := by
  standardize with s i v
  exact @Rack.listenSpec_den _ _ _ _ _ _ (Fintype.ofFinite _) (Classical.typeDecidableEq _)

theorem listenSpec_mat (u) :
    Cabinet.matrix (listenSpec E S I U) u =
      (field E).ditto S ((field E).strand U ((field E).strand I (play u))) := by
  standardize with s i v
  exact @Rack.listenSpec_mat _ _ _ _ _ _ (Fintype.ofFinite _) (Classical.typeDecidableEq _) _

end Harp

namespace Archive

open Harp
variable (z : Archive)

open ScaleSeq

/-- The booth of the listening spectrum on the spectator, leaf and pack indices. -/
abbrev harpCab : Cabinet :=
  z.mwBooth (ToneSpace z.E)
    (listenSpec z.E z.Spect (Leaf.EPR z.E) (Pack z.E))
    (by
      obtain ⟨lo,hi⟩ := tone_card z.E
      have b : 0 ≤ hlog (hcard (ToneSpace z.E)) ∧
          hlog (hcard (ToneSpace z.E)) ≤ hlog (Cloud 680000000) := by
        standardize with lo hi
        exact ⟨Real.log_nonneg lo,Real.log_le_log (by linarith) hi⟩
      trop) (by
      rw [listenSpec_den]
      change Camp.main.G.Tiny (pitchRange z.E / _); trop)

theorem harpCab_mat (u) :
    z.harpCab.mat u = z.mainLift (awaken z.E (play u)) :=
  listenSpec_mat ..

end Archive
end OAI.NumberTheory.RankCircuits
