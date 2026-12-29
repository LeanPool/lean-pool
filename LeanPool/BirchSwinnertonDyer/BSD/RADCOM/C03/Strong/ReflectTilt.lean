/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.StrongTilt
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.TiltCompat
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Map
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.CylinderFlag
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TensorComp
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Reflection of tensor compatibility with tilt
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

private theorem cadd_tilt {C : Sheet} [C.Length] [C.Complete]
    (D : Deg C.Cut ℝ) {U V : C.Cut} {ι : Type*} [Fintype ι]
    {x y : ι → U.Flag} {x' y' : ι → V.Flag}
    (e : U = V)
    (hx : ∀ i t, (x i).atCut t = (x' i).atCut t)
    (hy : ∀ i t, (y i).atCut t = (y' i).atCut t) :
    D.tilt (fun i => cadd (x i) (y i)) = D.tilt (fun i => cadd (x' i) (y' i)) := by
  subst V
  rw [funext fun i => atCut_ext (hx i), funext fun i => atCut_ext (hy i)]

namespace Coh.Strong

variable {W V : Coh} [W.Strict] [V.Strict] [W.Metric] [V.Metric] [V.TiltCompat]
    (F : W.Strong V)
include F

public theorem tiltCompat : W.TiltCompat where
  mul {A B} ha hb {_} x y := by
    rw [← F.slope_tilt (ha.mul hb) (W.η.ob_mulT A B),
        ← F.slope_tilt ha rfl, ← F.slope_tilt hb rfl, F.c.ob_mulT,
        ← TiltCompat.mul' (F.bundle ha) (F.bundle hb) (F.eta_ob A) (F.eta_ob B)]
    have px := Sheet.Map.via_flag (F.g.dom_all (W.η.ob A))
    have py := Sheet.Map.via_flag (F.g.dom_all (W.η.ob B))
    have p := Sheet.Map.via_flag (F.g.dom_all (W.η.ob A * W.η.ob B))
    simp only [Ob.tensorFlag, p.map_cadd]
    congr 1
    apply cadd_tilt
    · rw [F.g.ob_mulT]
    · intro i t
      rw [p.cut, Ob.atCut_lFlag, Ob.atCut_lFlag, px.cut,
        F.g.cut_mul,F.g.cut_fullT]
    · intro i t
      rw [p.cut, Ob.atCut_rFlag, Ob.atCut_rFlag, py.cut,
        F.g.cut_mul,F.g.cut_fullT]

end Coh.Strong
end OAI.NumberTheory.BSD.RADCOM
