/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Reflection
public import LeanPool.C185WholeSquare.C185Mix.Interior

/-!
# Cascade in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Screen C185Square C185Fine C185Multi C185End
namespace C185Mix
/-- A one-edge reconstruction window with two full buffers or a short side at a boundary. -/
inductive Patch (N : ℕ) where
  | mid (a : Cut N)
  | left {k : ℕ} (a : Start N (k+21)) (short : k≤20) (boundary : onBoundary a)
  | right {k : ℕ} (a : Start N (k+21)) (short : k≤20) (boundary : onBoundary a)
variable {N : ℕ}
/-- The omitted edge restored by the reconstruction window. -/
def atEdge : Patch N → Edge N
  | .mid a => center a
  | .left a _ _ => tip a
  | .right a _ _ => trans (tip a)
/-- The full geometric support of a reconstruction window, including its omitted edge. -/
def touches (p : Patch N) (e : Edge N) : Prop :=
  match p with
  | .mid a => e ∈ range (edge N 41 a)
  | .left a _ _ => e ∈ range (edge N _ a)
  | .right a _ _ => trans e ∈ range (edge N _ a)
/-- The local screening error for a reconstruction window at scale s and tail constant c. -/
def cost (c s : ℝ) : Patch N → ℝ
  | .mid _ => err c s
  | .left _ _ _ | .right _ _ _ => errOne c s
/-- The one-edge repair kernel for the chosen interior or boundary window. -/
def drawPatch (μ : Measure ℝ) (s : ℝ) : Patch N → Field N → Field N → ℝ
  | .mid a => step a μ s
  | .left a _ _ => endStep a μ s
  | .right a _ _ => opposite a μ s
/-- Each reconstruction window avoids the omitted edges of all later repairs. -/
def legal : List (Patch N) → Prop
  | [] => True
  | a::L => (∀ b ∈ L, ¬touches a (atEdge b)) ∧ legal L
/-- Compose the one-edge repair kernels in the prescribed order. -/
def rebuild (μ : Measure ℝ) (s : ℝ) : List (Patch N) → Field N → Field N → ℝ
  | [] => delta id
  | a::L => compK (drawPatch μ s a) (rebuild μ s L)
theorem patch_rows (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (a : Patch N) :
    Rows (drawPatch μ s a) := by cases a with
  | mid a => exact step_rows a μ s
  | left a _ _ => exact end_rows a μ s
  | right a _ _ => exact opposite_rows a μ s
theorem rebuild_rows (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (L : List (Patch N)) :
    Rows (rebuild μ s L) := by
  induction L with
  | nil => exact delta_rows id
  | cons a L ih => exact compose_rows (patch_rows μ s a) ih
/-- Add the local screening error and twice the reference discrepancy for every repair. -/
def budget (d s D : ℝ) (L : List (Patch N)) := (L.map fun a => cost d s a + 2*D).sum
theorem mixed_reverse (L : List (Patch N)) (ho : legal L)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    C185Poisson.tv (fullMass N ν s) (runK (masked (L.map atEdge) ν s) (rebuild μ s L))
      ≤ budget d s (C185Poisson.tv (window ν s) (window μ s)) L := by
  induction L with
  | nil =>
    have idK : runK (fullMass N ν s) (delta id) = fullMass N ν s := by
      funext w; classical
      simp [runK,delta,Finset.sum_ite_eq',mul_ite]
    simp [rebuild,no_deletions,idK,C185Poisson.tv,budget]
  | cons a L ih =>
    have clear : ∀ e ∈ L.map atEdge, ¬touches a e := by
      intro e he; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he; exact ho.1 _ hb
    have one : C185Poisson.tv (masked (L.map atEdge) ν s)
      (runK (masked (atEdge a::L.map atEdge) ν s) (drawPatch μ s a)) ≤
        cost d s a + 2*C185Poisson.tv (window ν s) (window μ s) := by
      cases a with
      | mid a => exact interior_stage a _ clear H K hs h1 ht
      | left a h b => exact end_stage a b h _ clear H K hs h1 ht
      | right a h b => exact opposite_stage a b h _ clear H K hs h1 ht
    have v := (contraction (rebuild_rows μ s L) ((hasSum_fintype _).summable) ((hasSum_fintype
      _).summable)).trans one
    rw [List.map_cons,rebuild,compose_action (patch_rows μ s a) ((hasSum_fintype _).summable)]
    exact (finite_triangle _ _ _).trans ((add_le_add (ih ho.2) v).trans_eq (add_comm ..))
theorem mixed_information (L : List (Patch N)) (ho : legal L)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass μ]
      [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (hr : s ≤ r) (ht : s ≤ t) :
    C185Poisson.tv (fullMass N μ s) (fullMass N ν s) ≤
      C185Poisson.tv (masked (L.map atEdge) μ s) (masked (L.map atEdge) ν s) +
      budget c s 0 L + budget d s (C185Poisson.tv (window ν s) (window μ s)) L := by
  let p := runK (masked (L.map atEdge) μ s) (rebuild μ s L)
  let q := runK (masked (L.map atEdge) ν s) (rebuild μ s L)
  have a := mixed_reverse L ho H H hs h1 hr
  have zero : C185Poisson.tv (window μ s) (window μ s)=0 := by simp [C185Poisson.tv]
  rw [zero] at a
  have b := mixed_reverse L ho H K hs h1 ht
  have c' : C185Poisson.tv p q ≤ _ := contraction (rebuild_rows μ s L) ((hasSum_fintype
    _).summable) ((hasSum_fintype _).summable)
  have sym : C185Poisson.tv q (fullMass N ν s) = C185Poisson.tv (fullMass N ν s) q := by
    unfold C185Poisson.tv; congr 1; exact tsum_congr fun _ => abs_sub_comm ..
  have ab := finite_triangle (fullMass N μ s) p (fullMass N ν s)
  have bc := finite_triangle p q (fullMass N ν s)
  change C185Poisson.tv _ p ≤ _ at a
  change C185Poisson.tv _ q ≤ _ at b
  linarith only [a,b,c',ab,bc,sym]
end C185Mix
