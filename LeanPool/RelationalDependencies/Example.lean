/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Fintype.Basic
public import LeanPool.RelationalDependencies.BoyceCodd

/-!
# Students, courses and teachers

A student takes a course with one teacher, and a teacher gives one course:
`{student, course} → {teacher}` and `{teacher} → {course}`. The schema violates Boyce–Codd normal
form. Splitting it along the violation gives two parts in normal form, but the first dependency
does not follow from the dependencies inside the parts (`derives_of_subset_part`,
`not_derives_after_split`): a lossless decomposition into normal form may fail to preserve the
dependencies.
-/

@[expose] public section

namespace LeanPool.RelationalDependencies

/-- The attributes of the schema. -/
inductive Enrolment
  | student
  | course
  | teacher
  deriving DecidableEq

open Enrolment

/-- The two dependencies of the schema. -/
def enrolmentDeps : List (Finset Enrolment × Finset Enrolment) :=
  [({student, course}, {teacher}), ({teacher}, {course})]

/-- The teacher determines the course but not the student. -/
theorem violates_teacher : Violates (deps enrolmentDeps) {student, course, teacher} {teacher} := by
  decide

/-- The two parts of the split are in Boyce–Codd normal form. -/
theorem bcnf_parts :
    BCNF (deps enrolmentDeps) {teacher, course} ∧ BCNF (deps enrolmentDeps) {teacher, student} := by
  decide

/-- Every dependency between attributes of one part follows from `{teacher} → {course}`. -/
theorem derives_of_subset_part :
    ∀ A ∈ [({teacher, course} : Finset Enrolment), {teacher, student}],
      ∀ X ∈ A.powerset, ∀ Y ∈ A.powerset, Derives (deps enrolmentDeps) X Y →
        Derives (deps [({teacher}, {course})]) X Y := by
  decide

/-- The dependency `{student, course} → {teacher}` does not follow from `{teacher} → {course}`. -/
theorem not_derives_after_split :
    ¬ Derives (deps [({teacher}, {course})]) {student, course} {teacher} := by
  decide

end LeanPool.RelationalDependencies
