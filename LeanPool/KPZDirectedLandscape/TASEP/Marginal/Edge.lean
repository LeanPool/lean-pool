/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints2
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Basic
import Mathlib.Probability.ConditionalProbability
import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Cancel2
import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Relaxed
import Mathlib.Order.Filter.AtTopBot.Finset

/-! Finite antisymmetric cancellation and exhaustion of the relaxed fixed-edge sum
in BFPS Lemmas 3.2 and 3.3. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem bfps_sum_interlacing_eq_sum_relaxed {N : ℕ} (t : ℝ≥0) (y x : Config N)
    (L U : ℤ) :
    (∑ A ∈ rectangleArrays N L U with arrayEdge A = x.val ∧ arrayInterlaces A,
      arrayTerminalWeight (bfpsTerminal t y) A) =
      ∑ A ∈ rectangleArrays N L U with arrayEdge A = x.val ∧ arrayRelaxed A,
        arrayTerminalWeight (bfpsTerminal t y) A := by
  let f (z : Fin N → ℤ) := (Matrix.of fun i j => bfpsTerminal t y (z i) j).det
  change (∑ A ∈ rectangleArrays N L U with arrayEdge A = x.val ∧ arrayInterlaces A,
      f (arrayTop A)) = ∑ A ∈ rectangleArrays N L U with arrayEdge A = x.val ∧ arrayRelaxed A,
        f (arrayTop A)
  apply sum_interlacing_eq_sum_relaxed x L U f
  intro i j hij z
  change ((Matrix.of fun i j => bfpsTerminal t y (z i) j).submatrix (Equiv.swap i j) id).det =
    -(Matrix.of fun i j => bfpsTerminal t y (z i) j).det
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

open Classical in
private theorem bfps_relaxed_le_coords {N : ℕ} (x : Config N) (L : ℤ)
    (hL : ∀ i, L ≤ x.val i) (A : ParticleArray N)
    (hA : arrayEdge A = x.val ∧ arrayRelaxed A) :
    ∀ n i, L ≤ A n i := by
  let e := rowTailArrayEquiv x.val
  obtain ⟨d, hd⟩ := e.surjective ⟨A, hA⟩
  have he : rowTailArray x.val d = A :=
    congrArg (fun a : {B : ParticleArray N // arrayEdge B = x.val ∧ arrayRelaxed B} => a.val) hd
  rw [← he]
  intro n i
  exact (hL (rowTailDiagonal n i).rev).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))

open Classical in
/-- The relaxed, fixed-edge rectangle sums converge to the Schütz determinant. -/
theorem tendsto_bfps_relaxed_rectangle_sum {N : ℕ} (t : ℝ≥0) (y x : Config N)
    (L : ℤ) (hL : ∀ i, L ≤ x.val i) :
    Tendsto (fun U : ℤ => ∑ A ∈ rectangleArrays N L U with arrayEdge A = x.val ∧ arrayRelaxed A,
      arrayTerminalWeight (bfpsTerminal t y) A) atTop (𝓝 (schutzDet t y x.val)) := by
  classical
  let s : Set (ParticleArray N) := {A | arrayEdge A = x.val ∧ arrayRelaxed A}
  let e : RowTailIncrements N ≃ s := rowTailArrayEquiv x.val
  let w := arrayTerminalWeight (bfpsTerminal t y)
  let rect (U : ℤ) := (rectangleArrays N L U).subtype (fun A => A ∈ s)
  have hrect : Tendsto rect atTop atTop := by
    apply Monotone.tendsto_atTop_finset
    · intro U V hUV
      apply Finset.subtype_mono
      intro A hA
      exact mem_rectangleArrays.mpr fun n i =>
        ⟨(mem_rectangleArrays.mp hA n i).1, (mem_rectangleArrays.mp hA n i).2.trans hUV⟩
    · intro A
      let a (p : Σ n : Fin N, Fin (n.val + 1)) := A.val p.1 p.2
      obtain ⟨U, hU⟩ := (Set.finite_range a).bddAbove
      refine ⟨U, Finset.mem_subtype.mpr (mem_rectangleArrays.mpr ?_)⟩
      intro n i
      exact ⟨bfps_relaxed_le_coords x L hL A.val A.prop n i, hU ⟨⟨n, i⟩, rfl⟩⟩
  have hs : HasSum (fun A : s => w A.val) (schutzDet t y x.val) :=
    e.hasSum_iff.mp (rowTail_terminal_hasSum t y x.val).1
  change Tendsto (fun v : Finset s => ∑ A ∈ v, w A.val) atTop (𝓝 (schutzDet t y x.val)) at hs
  refine (hs.comp hrect).congr (fun U => ?_)
  exact Finset.sum_subtype_eq_sum_filter _

end KPZDirectedLandscape.TASEP
