/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Higher
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Kunneth

/-! # Cohomology service discharge -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.AG

instance cohigher : Cohigher where
  flat V n _ _ := V.isBC_flat n
  field V := V.good_field
  of_fibers V := V.of_fibers
  subsingleton_of_fibers V := V.subsingleton_of_fibers
  polarized_external := Line.Polar.external
  polarized_pi := Line.polar_pi
  concentrated_external h k := Line.Concentrated.external h k
  concentrated_pi := Line.concentrated_pi
  vanishes_external _ _ h := h.elim (fun z => z.external_left _) (fun z => z.external_right _)
  vanishes_pi := Line.vanishes_pi

end OAI.NumberTheory.BSD.RADCOM.AG
