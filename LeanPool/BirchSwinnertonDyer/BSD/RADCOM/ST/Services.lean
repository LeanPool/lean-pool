/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.SepTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.ExcessDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Trace
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.ActionDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Chain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Service interfaces for the phase argument -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.ST
open Filter OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Quaternion

/-- Hypothesis class supplying cheapness and negative separation for seeded phase families. -/
class CheapService : Prop where
  cheap {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)
      {w : ℝ} (hw : 0 < w) :
    R.Cheap U w (fun P => len (F.ker w P) / F.fam.ρ)
  negativeSep {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) {w : ℝ} (hw : 0 < w) :
    NegativeSep w (F.h w)

/-- Regularity approximation and kernel consequences. -/
structure Law {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop where
  layerable : Profile.Layerable F.Test
  dense : Dense {P | F.Test P}
  visible (w P) : W.Visible (F.fam.T w) (F.ker w P)
  visible_slotKer (B w P) : W.Visible (F.fam.S B w) (F.slotKer B w P)
  low (w : ℝ) (P : Profile G) :
    W.Cheap (F.fam.T w) atTop (fun n => F.ker w (P.rt (Z.tau (-n))))
  focus {w : ℝ} (hw : 0 < w) (z : Z G) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, F.Test P ∧ P.ThinAt z ε ∧ 0 < P.mass ∧
      F.h w P ≤ ↑(w * P.comass + ε * P.mass : ℝ)

/-- Hypothesis class upgrading seeded families with Haar windows to prefull ones, and deriving their
law. -/
class UpgradeService : Prop where
  prefull {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) (r : R.Haar) : F.Prefull R
  law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Prefull R) : Law F

/-- Hypothesis class: a seeded full family with a trace and minimal phase group has Haar
equidistribution. -/
class FinishService : Prop where
  haar {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) (full : F.fam.IsRF S)
      {a} (trace : R.Trace a)
      (minimal : ∀ H : QGroup, (∀ p ω, (R.h p ω : ℍ) ∈ H) → G ≤ H) :
    R.Haar

end OAI.NumberTheory.BSD.RADCOM.ST
