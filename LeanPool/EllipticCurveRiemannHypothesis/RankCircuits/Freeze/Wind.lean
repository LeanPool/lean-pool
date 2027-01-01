/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Cooled
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Cockpit.Pilot

/-! # Cold and hot pilots of torches -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Square

variable {z : Archive}

private theorem local_mul (s : Station) (p) (A B : s.branch) :
    s.atPrime p (A*B) = s.atPrime p A * s.atPrime p B := by standardize; rfl

private theorem local_one (s : Station) (p) : s.atPrime p 1 = 1 := by standardize; rfl

variable (T : Torch z) {u v : Swarm z}

theorem Safe.ready (h : Safe u) :
    z.main.ReadyPilot (T.branch u) :=
  ⟨h.price T,Signal.full T h⟩

open HX

namespace Torch
open HX.Obj.Iso

section

/-- The cold automorphism at slot `s`: the pilot of the torch's branch for the swarm `u`. -/
def cold (s : Slot) (u : Swarm z) : (z.main.X s).Aut :=
  z.main.pilot s (T.branch u)

@[legal] theorem legal_cold : Legal T.cold := by
  unfold cold
  legal

variable {s : Slot}

theorem cold_hom (hs : z.main.Live s) (hu : Safe u) :
    (T.cold s u).hom = z.main.br s (T.branch u) :=
  z.main.pilot_hom hs (hu.ready T)

theorem cold_one (hs : z.main.Live s) : T.cold s 1 = 1 :=
  hom_injective (by rw [cold_hom _ hs safe_one,branch_one,z.main.br_one hs]; rfl)

theorem cold_uniform_hom (hs : z.main.Live s) {w : Vibe z} (hw : Safe (uniform w)) :
    (T.cold s (uniform w)).hom = z.main.ver s (T.vertical w) := by
  rw [cold_hom _ hs hw,branch_uniform]

theorem cold_pair (hs : z.main.Live s) (hu : Safe u) (hv : Safe v) :
    (T.cold s u * T.cold s v).hom = z.main.br s (T.branch (u*v)) := by
  rw [hom_mul,cold_hom _ hs hu,cold_hom _ hs hv,branch_mul]
  exact (z.main.br_mul hs (hu.cheap T) (hv.cheap T)).symm

theorem cold_mul (hs : z.main.Live s) (hu : Safe u) (hv : Safe v) (huv : Safe (u * v)) :
    T.cold s (u*v) = T.cold s u * T.cold s v :=
  hom_injective (by rw [cold_pair _ hs hu hv,cold_hom _ hs huv])

theorem cold_comm (hs : z.main.Live s) (hu : Safe u) (hv : Safe v) :
    T.cold s u * T.cold s v = T.cold s v * T.cold s u :=
  hom_injective (by rw [cold_pair _ hs hu hv,cold_pair _ hs hv hu,
    branch_mul,branch_mul,branch_comm])

end

section

/-- The hot automorphism at slot `s`, prime `p` and mode `m`: the pilot of the branch at the prime.
-/
def hot (s : Slot) (p : HPrime) (m : Mode) (u : Swarm z) :
    (z.main.Y s p m).Aut :=
  z.main.pilotY s p m (z.main.atPrime p (T.branch u))

@[legal] theorem legal_hot : Legal T.hot := by unfold hot; legal

end
end Torch

/-- A landing at `s`, `p` and `m`: the slot is live, the prime is present and a test prime, and the
mode is a pilot mode. -/
structure Landing (z : Archive) (s : Slot) (p : HPrime) (m : Mode) : Prop where
  slot : z.main.Live s
  prime : z.main.Has p
  test : TestPrime z.E p
  mode : z.main.PilotMode m

variable {s : Slot} {p : HPrime} {m : Mode}

theorem Cooled.ready (h : Cooled p u) (hp : TestPrime z.E p) (s m) :
    z.main.ReadyPilotY s p m (z.main.atPrime p (T.branch u)) :=
  ⟨h.flies T hp s m, _,h.inv.flies T hp s m, by
    rw [← local_mul,← T.branch_mul,h.mul_inv,T.branch_one,local_one]⟩

namespace Torch
open HX.Obj.Iso

variable (d : Landing z s p m)
include d

theorem hot_hom (hu : Cooled p u) :
    (T.hot s p m u).hom = z.main.brY s p m m (T.branch u) :=
  z.main.pilotY_hom d.slot d.prime d.mode (hu.ready T d.test ..)

theorem hot_uniform_hom {w : Vibe z} (hw : Cooled p (uniform w)) :
    (T.hot s p m (uniform w)).hom = z.main.verY s p m m (T.vertical w) := by
  rw [hot_hom _ d hw,branch_uniform]

theorem hot_one : T.hot s p m 1 = 1 := by
  apply hom_injective
  rw [hot_hom _ d (safe_one.cooled d.test),branch_one]
  unfold Plates.brY
  rw [local_one,z.main.fly_one d.slot d.prime d.mode.valid]
  rfl

theorem hot_mul (hu : Cooled p u) (hv : Cooled p v) :
    T.hot s p m (u*v) = T.hot s p m u * T.hot s p m v := by
  apply hom_injective
  rw [hom_mul,hot_hom _ d (hu.mul hv),hot_hom _ d hu,hot_hom _ d hv,branch_mul]
  unfold Plates.brY
  rw [local_mul]
  exact z.main.fly_mul d.slot d.prime d.mode.valid d.mode.valid d.mode.valid
    (hu.flies T d.test ..) (hv.flies T d.test ..)

theorem hot_comm (hu : Cooled p u) (hv : Cooled p v) :
    T.hot s p m u * T.hot s p m v = T.hot s p m v * T.hot s p m u := by
  rw [← hot_mul _ d hu hv,← hot_mul _ d hv hu,show u*v=v*u by standardize; exact mul_comm ..]

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
