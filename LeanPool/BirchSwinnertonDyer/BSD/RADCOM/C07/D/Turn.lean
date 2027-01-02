/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Ops
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.CosetGauge

/-!
# Coset adjustment data for coset splitting
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {G H : QGroup} {W : Coh} {P : GoodSet}

namespace CosetGauge

/-- The relabelling of phase space given by the group map of the coset gauge. -/
def relabel (s : CosetGauge G H) : Relabel G H :=
  ⟨s.map, s.measurable_map, fun _ => rfl⟩

@[simp] theorem relabel_apply (s : CosetGauge G H) (z : Z G) :
    s.relabel z = s.map z := rfl

/-- The set of phase points whose adjustment `s.r Z.g` lies in `m`. -/
def event (s : CosetGauge G H) (m : Set G) : Set (Z G) :=
  Z.g ⁻¹' (s.r ⁻¹' m)

theorem measurableSet_event (s : CosetGauge G H) {m : Set G} (hm : MeasurableSet m) :
    MeasurableSet (s.event m) :=
  Z.measurable_g (s.measurable hm)

end CosetGauge

namespace PhaseRF

/-- Each mask about the adjusting element acts integrally on the whole restriction family. -/
def HasTurns (F : PhaseRF W P G) (s : CosetGauge G H) : Prop :=
  ∀ m : Set G, MeasurableSet m → ∃ f, F.fam.IsHom F.fam f ∧
    ∀ B w, W.η.arr (f (.slot B w)) = F.proj B w (s.event m)

end PhaseRF

end OAI.NumberTheory.BSD.RADCOM
