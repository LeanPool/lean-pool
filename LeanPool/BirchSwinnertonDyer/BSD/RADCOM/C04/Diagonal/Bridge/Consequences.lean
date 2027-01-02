/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Criterion
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Wing
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.JetLaw
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.BundleSplit
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.LawConv
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Cross
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TotalTensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Interval
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Transform
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Bridge
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Geometry
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Subdivide
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.JetFinish
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Geometry.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Subdivide.Consequences

/-! # Consequences of `ThreePoint` -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

public instance provideCriterion :
    Criterion where
  diagonal := by
    intro W _ E F σ w a Ps h B hu c hc u t s d htest tests ht
    let D : Duo W E := {
      Ps := Ps
      B := B
      a := a
      c := c
      V := kites F σ w B
      H := wings W E c
      v := h.laws B
      light := ThreePoint.light h B
      h := wing_laws W E c hc
    }
    have heq : D.gen = F.dbAmbient B w c := W.η.ob_mulT ..
    rw [← heq]
    exact DuoTheory.result D hu htest.h_pos htest ht

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
