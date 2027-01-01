/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.UniformLowModes

/-!
# A common threshold margin on a finite integer mode cube

When a threshold is not equal to any comparison eigenvalue in a finite
mode cube, the finitely many distances from it have a positive common
lower bound. This is the uniform margin needed to transfer the C19
per-mode remainder to a whole low-energy count.
-/

@[expose] public section

namespace WeylC19

noncomputable section

/-- Strict positivity on a finite set yields a common positive lower bound. -/
theorem finite_positive_margin {α : Type*} (modes : Finset α) (distance : α → ℝ)
    (hpositive : ∀ mode ∈ modes, 0 < distance mode) :
    ∃ margin : ℝ, 0 < margin ∧ ∀ mode ∈ modes, margin ≤ distance mode := by
  classical
  induction modes using Finset.induction_on with
  | empty =>
      refine ⟨1, by norm_num, ?_⟩
      simp
  | @insert mode modes hnot ih =>
      have htail : ∀ other ∈ modes, 0 < distance other := by
        intro other hother
        exact hpositive other (Finset.mem_insert_of_mem hother)
      obtain ⟨margin, hmargin, htailBound⟩ := ih htail
      refine ⟨min margin (distance mode),
        lt_min hmargin (hpositive mode (Finset.mem_insert_self mode modes)), ?_⟩
      intro other hother
      rcases Finset.mem_insert.mp hother with rfl | htailMem
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (htailBound other htailMem)

/-- A threshold avoiding the finitely many comparison eigenvalues has a
positive separation margin uniform over every integer mode in the cube. -/
theorem integer_cube_threshold_margin (boxLength threshold : ℝ) (cutoff : ℕ)
    (havoids : ∀ integerLabel ∈ integerCube cutoff,
      integerBoxStiffness boxLength integerLabel ≠ threshold) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ integerLabel ∈ integerCube cutoff,
        margin ≤ |integerBoxStiffness boxLength integerLabel - threshold| := by
  apply finite_positive_margin (integerCube cutoff)
    (fun integerLabel => |integerBoxStiffness boxLength integerLabel - threshold|)
  intro integerLabel hmem
  exact abs_pos.mpr (sub_ne_zero.mpr (havoids integerLabel hmem))

end
end WeylC19
