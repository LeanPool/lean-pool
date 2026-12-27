/-
Copyright (c) 2026 SigmaGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SigmaGeometry contributors
-/

module

public import LeanPool.SigmaGeometry.Geometry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The finite weighted shell quadratic form

The quadratic energy is evaluated on increments of a linear profile with a fixed gradient.
-/

namespace LeanPool.SigmaGeometry

public section

/-- The squared response on a shell to a linear profile of gradient (x, y, z). -/
@[expose] def shellQuadratic (offsets : List Vec) (x y z : Rat) : Rat :=
  sumOver (fun v => shellWeight v * (x * v.1 + y * v.2.1 + z * v.2.2) ^ 2) offsets

/-- The finite quadratic form has isotropic face and full-shell coefficients.
Each expression uses the same gradient and the declared C19 stencil weights. -/
theorem shell_quadratic_coefficients (x y z : Rat) :
    shellQuadratic faceDirs x y z = 4 * (x ^ 2 + y ^ 2 + z ^ 2) ∧
      shellQuadratic shellDirs x y z = 12 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  constructor <;>
    norm_num [shellQuadratic, sumOver, faceDirs, shellDirs, edgeDirs, shellWeight, normSq,
      List.sum_cons] <;> ring

/-- For a nonzero gradient the prescribed quadratic action puts one third
of the energy on the faces and has tangent coefficient 12/361 at mass-squared 361. -/
theorem shell_action_normalization {x y z : Rat} (h : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    shellQuadratic faceDirs x y z / shellQuadratic shellDirs x y z = 1 / 3 ∧
      shellQuadratic shellDirs x y z / (361 * (x ^ 2 + y ^ 2 + z ^ 2)) = tangentRatio := by
  rw [(shell_quadratic_coefficients x y z).1, (shell_quadratic_coefficients x y z).2]
  unfold tangentRatio
  constructor <;> grind

end

end LeanPool.SigmaGeometry
