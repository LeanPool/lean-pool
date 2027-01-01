/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DGFailure

/-! # Gluing translated examples on one bounded open set -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  {t s R : ℝ} {u w : ℝ → X → ℝ} {x y : X} {D T : Set (ℝ × X)}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
namespace Packing

theorem failures [PreconnectedSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [FiniteDimensional ℝ E]
    (a : Accessible V) (b : ¬ InteriorAt V A x) (n : ℕ) :
    Nonempty (Failure V A x n) := by
  obtain ⟨r,p,k⟩ := a.window isOpen_ball (mem_ball_self (x:=x) one_pos)
  by_contra g
  apply b
  have t := top_pos n
  refine ⟨min (r/4) (topTime n / 4),n+1,by positivity,by simp,?_⟩
  filter_upwards [k] with y j
  intro t R i l u c d s w
  by_contra! h
  exact g (failure n i (le_min_iff.mp l).2
    (fun z m => j z (m.trans_lt (by linarith [(le_min_iff.mp l).1]))) c d w h)

variable (B : ∀ n : ℕ, Failure V A x n)

/-- The solution obtained by selecting the prescribed solution on each time slab. -/
def paste (t : ℝ) : X → ℝ := by
  classical
  exact if h : ∃ n, t ∈ slab n then (B h.choose).u t else 0

theorem paste_eq (n : ℕ) (j : t ∈ slab n) : paste B t = (B n).u t := by
  have a : ∃ m, t ∈ slab m := ⟨n,j⟩
  have e : a.choose = n := by
    rcases lt_trichotomy a.choose n with h|h|h
    · exact False.elim (Set.disjoint_left.mp (disjoint h) a.choose_spec j)
    · exact h
    exact False.elim (Set.disjoint_left.mp (disjoint h) j a.choose_spec)
  unfold paste
  rw [dite_eq_left a,e]

theorem paste_solution :
    let D := ⋃ n, (B n).D
    IsOpen D ∧ Bornology.IsBounded D ∧ Caloric V A (paste B) D ∧
      ∀ z ∈ D, 0 < paste B z.1 z.2 := by
  refine ⟨isOpen_iUnion (fun n => (B n).opened),?_,?_,?_⟩
  · apply ((isBounded_Ioo (0:ℝ) 3).prod (isBounded_ball (x:=x) (r:=1)) :
        Bornology.IsBounded (Ioo (0:ℝ) 3 ×ˢ ball x 1)).subset
    apply iUnion_subset
    intro n z j
    obtain ⟨k,l⟩ := (B n).inside j
    exact ⟨⟨by linarith [k.1,top_pos n],by linarith [k.2,top_le n]⟩,l⟩
  · intro z j
    obtain ⟨n,i⟩ := mem_iUnion.mp j
    exact (B n).caloric.patch (w:=paste B) (B n).opened
      (fun q m => by rw [paste_eq B n ((B n).inside m).1]) z i
  intro z j
  obtain ⟨n,i⟩ := mem_iUnion.mp j
  rw [paste_eq B n ((B n).inside i).1]
  exact (B n).positive z i

theorem Failure.center_mem {n : ℕ} (b : Failure V A x n) : (b.s,b.y) ∈ b.D :=
  b.contains (center V b.pos b.y b.window)

theorem Failure.top_mem {n : ℕ} (b : Failure V A x n) : (topTime n,b.y) ∈ b.D :=
  b.contains ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,
    (Travel.refl V b.y).lower.trans (mul_nonneg (by norm_num) b.pos.le)⟩

end Packing
end
end LiYau.VectorForm
