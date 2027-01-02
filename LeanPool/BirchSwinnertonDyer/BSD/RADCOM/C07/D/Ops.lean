/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Base
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Diagram.Ops
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Raw phase observable operations (pushforward, right tensoring, relabeling)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet MeasureTheory

variable {G H : QGroup} {W V : Coh} {P : GoodSet}

/-- Phase relabeling preserving time. -/
@[ext]
structure Relabel (G H : QGroup) where
  /-- The underlying map from raw phases over `G` to raw phases over `H`. -/
  toFun : Z G → Z H
  measurable : Measurable toFun
  time (z) : (toFun z).t = z.t

instance : CoeFun (Relabel G H) (fun _ => Z G → Z H) := ⟨Relabel.toFun⟩

attribute [fun_prop] Relabel.measurable
attribute [simp] Relabel.time

/-- The intensity pushed forward along the relabelling of phase space. -/
def Intensity.relabel (i : Intensity G) (r : Relabel G H) : Intensity H where
  μ := i.μ.map (Prod.map r id)
  marginal := by
    rw [Measure.map_map (by fun_prop) (r.measurable.prodMap measurable_id)]
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, Relabel.time, id_eq]
    exact i.marginal

namespace PhaseRF

/-- The phase family relabelled by `r`: projectors use preimages of masks and the intensity is
relabelled. -/
@[simps fam proj intensity]
def relabel (F : PhaseRF W P G) (r : Relabel G H) : PhaseRF W P H where
  fam := F.fam
  proj B w m := F.proj B w (r ⁻¹' m)
  intensity := F.intensity.relabel r
  proj_on _ _ _ := F.proj_on ..

/-- The phase family transported along the strong map `f`. -/
@[simps fam proj intensity]
def push [W.Strict] [V.Strict] (F : PhaseRF W P G) (f : W.Strong V) :
    PhaseRF V P G where
  fam := f.c.table F.fam
  proj B w m := f.g.arr (F.proj B w m)
  intensity := F.intensity
  proj_on B w m := by
    let A := V.η.ob (f.c.ob (F.fam.S B w))
    change _ :ₒ A ⟶ A
    dsimp only [A]
    rw [f.eta_ob]
    exact ⟨by simp, by simp⟩

/-- The phase family tensored on the right with the object `A`. -/
@[simps fam proj intensity]
def right [W.Strict] (F : PhaseRF W P G) (A : W.C.Ob) : PhaseRF W P G where
  fam := F.fam.right A
  proj B w m := F.proj B w m * (W.η.ob A).id
  intensity := F.intensity
  proj_on B w m := by
    let X := W.η.ob (F.fam.S B w * A)
    change _ :ₒ X ⟶ X
    dsimp only [X]
    rw [W.η.ob_mul (by wt) (by wt)]
    exact ⟨by simp, by simp⟩

end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
