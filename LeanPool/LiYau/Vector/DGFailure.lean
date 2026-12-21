/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.CaloricPatch

/-! # Packing counterexamples to a uniform DG estimate into disjoint time intervals -/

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

/-- The top time of the cylinder at step `n`. -/
def topTime (n : ℕ) := (1/4:ℝ)^n
/-- The open time slab around the top time at step `n`. -/
def slab (n : ℕ) := Ioo (topTime n / 2) (2*topTime n)

theorem top_pos (n : ℕ) : 0 < topTime n := by unfold topTime; positivity
theorem top_le (n : ℕ) : topTime n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem top_zero : Tendsto topTime atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem disjoint {i j : ℕ} (h : i < j) : Disjoint (slab i) (slab j) := by
  have b : topTime j ≤ topTime (i+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have k : topTime (i+1) = topTime i / 4 := by unfold topTime; rw [pow_succ]; ring
  exact Set.disjoint_left.mpr fun _ l r => by linarith [l.1,r.2]

theorem within_slab {n : ℕ} (p : 0 < R) (q : R ≤ topTime n / 4)
    (j : t ∈ Icc (topTime n - (2 * R) ^ 2) (topTime n)) : t ∈ slab n := by
  have k := top_pos n
  exact ⟨by nlinarith [j.1,top_le n],by linarith [j.2]⟩

/-- A positive caloric function and cylinder witnessing failure of a uniform comparison at
step `n`. -/
structure Failure (V : ι → Field I X) (A : ι → X → ℝ) (x : X) (n : ℕ) where
  /-- The spatial center of the failure cylinder. -/
  y : X
  /-- The positive radius parameter of the failure cylinder. -/
  R : ℝ
  pos : 0 < R
  small : R ≤ topTime n / 4
  /-- The earlier time witnessing the failed comparison. -/
  s : ℝ
  window : s ∈ Ioo (topTime n - R^2 / 4) (topTime n - R^2/16)
  /-- The caloric function witnessing the failure. -/
  u : ℝ → X → ℝ
  /-- The open space-time domain of the witness. -/
  D : Set (ℝ × X)
  opened : IsOpen D
  contains : travelCylinder V (topTime n) y (2*R) ⊆ D
  inside : D ⊆ slab n ×ˢ ball x 1
  caloric : Caloric V A u D
  positive : ∀ q ∈ D, 0 < u q.1 q.2
  violation : (n+1 : ℝ) * u (topTime n) y <
    u s y + R * ∑ i, |horizontal (V i) (u s) y|

theorem center (V : ι → Field I X) (p : 0 < R) (y : X)
    (b : s ∈ Ioo (t - R ^ 2 / 4) (t - R ^ 2 / 16)) :
    (s,y) ∈ travelCylinder V t y (2*R) := by
  refine ⟨⟨by nlinarith [b.1],by nlinarith [b.2]⟩,?_⟩
  exact (Travel.refl V y).lower.trans (by positivity)

theorem failure (n : ℕ) (p : 0 < R) (q : R ≤ topTime n / 4)
    (m : ∀ z, duration V y z ≤ 2 * R → z ∈ ball x 1)
    (c : Caloric V A u (travelCylinder V t y (2 * R)))
    (d : ∀ z ∈ travelCylinder V t y (2 * R), 0 ≤ u z.1 z.2)
    (l : s ∈ Ioo (t - R ^ 2 / 4) (t - R ^ 2 / 16))
    (v : (n + 1 : ℝ) * u t y < u s y + R * ∑ i, |horizontal (V i) (u s) y|) :
    Nonempty (Failure V A x n) := by
  let T := topTime n
  have a : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (n+1:ℝ)*(u t y + ε) < u s y + ε + R * ∑ i, |horizontal (V i) (u s) y| := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    unfold Filter.Eventually
    apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    simpa using v
  obtain ⟨ε,k,b⟩ := (a.and self_mem_nhdsWithin).exists
  change 0 < ε at b
  let w := fun r z => u (r+(t-T)) z + ε
  have j := (c.translate T).plus ε
  have e (z) (i : z ∈ travelCylinder V T y (2*R)) : 0 < w z.1 z.2 :=
    add_pos_of_nonneg_of_pos (d (z.1+(t-T),z.2)
      ⟨⟨by dsimp; linarith [i.1.1],by dsimp; linarith [i.1.2]⟩,i.2⟩) b
  obtain ⟨B,o,h,r,f,g⟩ := j.positive_open e
    (isOpen_Ioo.prod isOpen_ball : IsOpen (slab n ×ˢ ball x 1))
    (fun z i => ⟨within_slab p q i.1,m z.2 i.2⟩)
  refine ⟨y,R,p,q,s-(t-T),⟨by unfold T; linarith [l.1],by unfold T; linarith [l.2]⟩,
    w,B,o,h,r,f,g,?_⟩
  have L := (c.joint (center V p y l)).space
  change (n+1 : ℝ) * w T y < _
  simpa only [w,add_sub_cancel,sub_add_cancel,horizontal_plus _ L] using k

end Packing
end
end LiYau.VectorForm
