/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Decode
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Entail

/-! # Areas of boards and owners -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

variable {i j : Owner s} {D E : Board s}

open scoped Classical in
/-- The region of stores whose owner lies in the board `D`. -/
@[internal] def Board.area (D : Board s) : Region s := ★({x | x.owner ∈ D})
open scoped Classical in
/-- The region of stores owned by `j`. -/
@[internal] def Owner.area (j : Owner s) : Region s := ({j} : Board s).area

open scoped Classical in
@[simp] theorem mem_board {x : Store s} : x ∈ D.area ↔ x.owner ∈ D := by standardize; rfl
open scoped Classical in
@[simp] theorem mem_owner {x : Store s} : x ∈ j.area ↔ x.owner = j := by simp [Owner.area]

open scoped Classical in
theorem Owner.socket_in (j : Owner s) : j.socket.range ⊆ j.area := by
  intro x m
  obtain ⟨i,rfl⟩ := j.socket.mem_range.mp m
  simp

open scoped Classical in
theorem Board.area_mono (l : D ≤ E) : D.area ⊆ E.area :=
  fun _ m => mem_board.mpr (l (mem_board.mp m))

open scoped Classical in
theorem Owner.area_in (m : j ∈ D) : j.area ⊆ D.area :=
  Board.area_mono (only_iff.mpr m)

open scoped Classical in
theorem Owner.socket_sub (m : j ∈ D) : j.socket.range ⊆ D.area :=
  fun _ v => area_in m (j.socket_in v)

open scoped Classical in
theorem Board.area_miss (n : j ∉ D) : D.area ⊆ j.areaᶜ :=
  fun _ v => mem_compl.mpr fun w => n (mem_owner.mp w ▸ mem_board.mp v)

open scoped Classical in
theorem Board.miss_socket (n : j ∉ D) : D.area ⊆ j.socket.rangeᶜ :=
  fun _ v => mem_compl.mpr fun w => mem_compl.mp (area_miss n v) (j.socket_in w)

open scoped Classical in
theorem Owner.apart (n : i ≠ j) : i.socket.Apart j.socket :=
  fun _ v => Board.miss_socket (D := {i}) (by simp [Ne.symm n]) (i.socket_in v)

open scoped Classical in
theorem Board.outside (D : Board s) : ∃ j : Owner s, j ∉ D := by
  have : ∃ j : Owner s, j.level = D.nextLevel := by
    standardize; exact ⟨⟨0,_,0,Sum.inl 0⟩,rfl⟩
  obtain ⟨j,h⟩ := this
  exact ⟨j,fun m => (Board.level_lt m).ne h⟩

open scoped Classical in
theorem Board.fresh (D : Board s) : ∃ i : Socket s, D.area ⊆ i.rangeᶜ := by
  obtain ⟨j,n⟩ := D.outside; exact ⟨_,Board.miss_socket n⟩

namespace Board

open scoped Classical in
/-- Joint guard. -/
@[internal] def jobs (D : Board s) : Guard s := splice D (opack Owner.job)

open scoped Classical in
theorem mem_jobs {c} : c ∈ D.jobs ↔ ∃ j ∈ D, c ∈ Owner.job j := by
  standardize; exact Finset.mem_biUnion

open scoped Classical in
@[simp] theorem jobs_bot : (⊥ : Board s).jobs = ⊥ := splice_bot _
open scoped Classical in
@[simp] theorem jobs_only (j : Owner s) : ({j} : Board s).jobs = j.job := by
  apply HFinset.ext; simp [mem_jobs]
open scoped Classical in
@[simp] theorem jobs_sup (D E : Board s) : (D ⊔ E).jobs = D.jobs ⊔ E.jobs := splice_sup ..

open scoped Classical in
theorem jobs_mono (l : D ≤ E) : D.jobs ≤ E.jobs := splice_mono l
open scoped Classical in
theorem le_jobs (m : j ∈ D) : j.job ≤ D.jobs := by
  rw [← jobs_only]; exact jobs_mono (only_iff.mpr m)

open scoped Classical in
/-- Closed under parents. -/
@[internal] def Closed (D : Board s) :=
  ∀ j : Owner s, j ∈ D → j.parents ≤ D

open scoped Classical in
theorem closed_bot : Closed (⊥ : Board s) := by simp [Closed]

open scoped Classical in
theorem Closed.sup (hD : D.Closed) (hE : E.Closed) : (D ⊔ E).Closed :=
  fun j m => (mem_sup.mp m).elim (fun v => (hD j v).trans le_sup_left)
    (fun v => (hE j v).trans le_sup_right)

open scoped Classical in
theorem closed_splice {I : NSA.Obj} (t : HFinset I) (f : I ⟶ᵢ HFinset (owners s))
    (h : ∀ i ∈ t, Closed (f i)) : Closed (splice t f) := by
  intro j m
  obtain ⟨k,v,w⟩ := mem_splice.mp m
  exact (h k v j w).trans (le_splice f v)

end Board

open scoped Classical in
/-- The join of the parents of `j` with the board containing only `j`. -/
@[internal] def Owner.cluster (j : Owner s) := j.parents ⊔ ({j} : Board s)

open scoped Classical in
theorem Owner.self (j : Owner s) : j ∈ j.cluster := by simp [cluster]
open scoped Classical in
theorem Board.Closed.sub (h : D.Closed) (m : j ∈ D) : j.cluster ≤ D :=
  sup_le (h _ m) (only_iff.mpr m)

open scoped Classical in
theorem Owner.closed (h : j.parents.Closed) : j.cluster.Closed := by
  intro i m
  rcases mem_sup.mp m with v|v
  · exact (h _ v).trans le_sup_left
  · obtain rfl : i = j := by simpa using v
    exact le_sup_left

open scoped Classical in
/-- Private part of job, setting the other variables to zero. -/
@[internal] def Owner.localJob (j : Owner s) : Guard s := cut j.area ▷ j.job

end OAI.NumberTheory.EllipticRank.Engine
