/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Loop.Box
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Phase
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Basic

/-! # Bridge and loop arrows of the two-crossing loop -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
  (F : PhaseRF W P G) (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ)

/-- High projector sandwiched by crossings; low to low. -/
def bridge (n : Set (Z G)) : W.C.Arr :=
  F.fam.cross p d (B.mid p d) B w ⊚
    F.loc p d (B.mid p d) w n ⊚
    F.fam.cross p d (B.early p d) (B.mid p d) w

/-- Also apply a low projector. -/
def loop (m n : Set (Z G)) : W.C.Arr :=
  F.loc p d B w m ⊚ F.bridge p d B w n

/-- Local mask commutation on bridges. -/
structure Commutes : Prop where
  commute {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 < d) (B w) {m n}
      (hm : MeasurableSet m) (hn : MeasurableSet n) :
    F.loc p d B w m ⊚ F.bridge p d B w n =
      F.bridge p d B w n ⊚ F.loc p d (B.early p d) w m

theorem bridge_on (n) :
    F.bridge p d B w n :ₒ
      (W.place p).red d (F.fam.S (B.early p d) w) ⟶
      (W.place p).red d (F.fam.S B w) := by
  unfold bridge
  exact (F.fam.cross_on ..).comp ((F.loc_on ..).comp (F.fam.cross_on ..))

@[simp] theorem src_bridge (n) :
    (F.bridge p d B w n).src = (W.place p).red d (F.fam.S (B.early p d) w) :=
  (F.bridge_on ..).src

@[simp] theorem tgt_bridge (n) :
    (F.bridge p d B w n).tgt = (W.place p).red d (F.fam.S B w) :=
  (F.bridge_on ..).tgt

theorem loop_on (m n) :
    F.loop p d B w m n :ₒ
      (W.place p).red d (F.fam.S (B.early p d) w) ⟶
      (W.place p).red d (F.fam.S B w) := by
  unfold loop
  exact (F.loc_on ..).comp (F.bridge_on ..)

@[simp] theorem src_loop (m n) :
    (F.loop p d B w m n).src = (W.place p).red d (F.fam.S (B.early p d) w) :=
  (F.loop_on ..).src

@[simp] theorem tgt_loop (m n) :
    (F.loop p d B w m n).tgt = (W.place p).red d (F.fam.S B w) :=
  (F.loop_on ..).tgt

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
