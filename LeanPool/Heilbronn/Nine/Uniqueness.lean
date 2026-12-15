/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.Construction
public import LeanPool.Heilbronn.Common.Optimum
public import LeanPool.Heilbronn.Nine.Setup.Families
public import LeanPool.Heilbronn.Nine.Normalization.GlobalStructure
public import LeanPool.Heilbronn.Nine.Assembly.FamilyN
public import LeanPool.Heilbronn.Nine.Assembly.FamilyC1
public import LeanPool.Heilbronn.Nine.Assembly.Corners

/-!
# Nine points: uniqueness, and the optimum

Everything reduces to one statement about maximizers (`maximizer_congruent`): a configuration in
the square whose least triangle area is largest and at least `A₀` is a relabelling of the image of
the construction under a symmetry of the square. With the construction
(`Heilbronn/Nine/Construction.lean`) it gives the optimum of nine points, `optimum : Optimum 9`,
from which `Heilbronn/Common/Optimum.lean` derives the three theorems in the nine-point Palomar
entry and `LeanPool/Heilbronn/Challenge.lean`: `optimal_value`, `heilbronn_number` and
`optimal_configurations`.

`maximizer_congruent` proceeds in four steps.
* **Normalization** (`Heilbronn/Nine/Normalization/`): feasible shears, square symmetries and
  relabellings bring the maximizer into one of the five families of
  `Heilbronn/Nine/Setup/Families.lean` (`GlobalStructure.normalize`).
* **The corner families are excluded** (`Heilbronn/Nine/Assembly/FamilyC1.lean`,
  `Heilbronn/Nine/Assembly/Corners.lean`: `Assembly.isC1_exclusion`, `Assembly.c2_exclusion`,
  `Assembly.typeII_exclusion`, `Assembly.typeIII_exclusion`), with the proofs in
  `Heilbronn/Nine/C1/`, `Heilbronn/Nine/Corners/` and `Heilbronn/Nine/TypeII/`.
* **The family N is optimal** (`Heilbronn/Nine/Assembly/FamilyN.lean`: `Assembly.isN_isOptimal`),
  split by the number of boundary points: at least eight (`Heilbronn/Nine/EightBoundary/`),
  exactly seven (`Heilbronn/Nine/SevenBoundary/`) and exactly six (`Heilbronn/Nine/SixBoundary/`,
  assembled in `Heilbronn/Nine/Assembly/SixContacts.lean`). The equality cases end in the sharp
  chambers of `Heilbronn.Nine.Local.Chamber`, `Heilbronn/Nine/Sharp/` and
  `Heilbronn/Nine/Global/`.
* **Optimality transfers back** to the original configuration
(`GlobalStructure.isOptimal_of_normalizes`, part of
  `GlobalStructure.normalize`), by the strict local optimality of the construction
  (`Chamber.strict_local_max`).

The hull bounds of `Heilbronn/Nine/Hulls/` serve both the corner families and family N.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Nine

/-- **Every maximizer is the construction**: a maximizer whose least triangle area is at least
`(9√65 - 55)/320` is optimal. -/
theorem maximizer_congruent (P : Fin 9 → Point) (hP : IsMaximizer P)
    (hA : (9 * Real.sqrt 65 - 55) / 320 ≤ minTriangleArea P) : IsOptimal P := by
  have hA' : A₀ ≤ minTriangleArea P := hA
  obtain ⟨Q, -, -, -, hQmin, hQopt, -, hfam⟩ :=
    GlobalStructure.normalize hP (A₀_pos.trans_le hA')
  rw [← hQmin] at hA'
  apply hQopt
  rcases hfam with hN | hC1 | hC2 | hII | hIII
  · exact Assembly.isN_isOptimal hN hA'
  · exact (Assembly.isC1_exclusion hC1 hA').elim
  · exact (Assembly.c2_exclusion hC2 hA').elim
  · exact (Assembly.typeII_exclusion hII hA').elim
  · exact (Assembly.typeIII_exclusion hIII hA').elim

/-- **The optimum of nine points**: the value `(9√65 - 55)/320`, attained by the construction
(`minTriangleArea_optimalConfiguration`), and every maximizer congruent to the construction
(`maximizer_congruent`). -/
def optimum : Optimum 9 where
  value := (9 * Real.sqrt 65 - 55) / 320
  models := {optimalConfiguration}
  model_mem := by
    intro M hM
    rw [show M = optimalConfiguration from hM]
    exact optimalConfiguration_mem
  model_value := by
    intro M hM
    rw [show M = optimalConfiguration from hM]
    exact minTriangleArea_optimalConfiguration
  nonempty := ⟨optimalConfiguration, rfl⟩
  uniqueness := fun P hP hmax hv =>
    ⟨optimalConfiguration, rfl, maximizer_congruent P ⟨hP, hmax⟩ hv⟩

/-- **The optimal value of nine points.** The largest least triangle area of nine points in the
unit square exists and is `(9√65 - 55)/320`. -/
theorem optimal_value : IsGreatest (minAreaValues 9) ((9 * Real.sqrt 65 - 55) / 320) :=
  optimum.isGreatest (by norm_num)

/-- **The Heilbronn number of nine points**: `H₉ = (9√65 - 55)/320`. -/
theorem heilbronn_number : heilbronnNumber 9 = (9 * Real.sqrt 65 - 55) / 320 :=
  optimum.heilbronnNumber_eq (by norm_num)

/-- **The optimal configurations of nine points.** Nine points in the unit square attain
`(9√65 - 55)/320` exactly when they are congruent to the configuration of Comellas and Yebra. -/
theorem optimal_configurations (P : Fin 9 → Point) (hP : ∀ i, P i ∈ unitSquare) :
    minTriangleArea P = (9 * Real.sqrt 65 - 55) / 320 ↔
      Congruent P optimalConfiguration :=
  (optimum.iff (by norm_num) P hP).trans
    ⟨fun ⟨M, hM, h⟩ => (show M = optimalConfiguration from hM) ▸ h,
      fun h => ⟨optimalConfiguration, rfl, h⟩⟩

end Heilbronn.Nine
