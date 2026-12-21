/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DGPaste
public import LeanPool.LiYau.Vector.DGDimensions

/-! # The uniform DG bound from separate orders for an individual solution -/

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

/-- The two consequences of DG08, Theorem 1.1 at orders (0,0) and (1,0),
for an individual positive solution. The constants may depend on the open
set and on the solution. Only the center of the inner spatial ball is used. -/
def DGOrders (V : ι → Field I X) (A : ι → X → ℝ) :=
  ∀ D : Set (ℝ × X), IsOpen D → Bornology.IsBounded D → ∀ u,
    Caloric V A u D → (∀ z ∈ D, 0 < u z.1 z.2) →
    ∃ r C : ℝ, 0 < r ∧ ∀ y t R, 0 < R → R ≤ r →
      travelCylinder V t y (2*R) ⊆ D →
      ∀ s ∈ Ioo (t - R^2/4) (t - R^2/16),
        u s y ≤ C * u t y ∧ ∀ i, |horizontal (V i) (u s) y| ≤ (C/R) * u t y

open Packing

theorem DGOrders.uniform [PreconnectedSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [FiniteDimensional ℝ E]
    (g : DGOrders V A) (a : Accessible V) (x : X) : InteriorAt V A x := by
  by_contra h
  let B := fun n => Classical.choice (failures a h n)
  obtain ⟨o,b,c,p⟩ := paste_solution B
  obtain ⟨r,C,l,k⟩ := g _ o b _ c p
  let L := C + Fintype.card ι * C
  have q : ∀ᶠ n : ℕ in atTop, L < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop L)
  obtain ⟨n,j,m⟩ := (q.and (top_zero.eventually (gt_mem_nhds l))).exists
  have t := k (B n).y (topTime n) (B n).R (B n).pos
    ((B n).small.trans (by linarith [top_pos n]))
    ((B n).contains.trans (subset_iUnion (fun i => (B i).D) n)) (B n).s (B n).window
  rw [paste_eq B n (t:=(B n).s) ((B n).inside (B n).center_mem).1,
    paste_eq B n (t:=topTime n) ((B n).inside (B n).top_mem).1] at t
  have H := (B n).positive _ (B n).top_mem
  change 0 < (B n).u (topTime n) (B n).y at H
  apply (B n).violation.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show L ≤ (n:ℝ)+1 by linarith) H.le)
  apply (add_le_add t.1 (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t.2 i)) (B n).pos.le)).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,L]
  have i := (B n).pos.ne'
  field_simp
  exact le_of_eq (by ring)

/-- Euclidean input with no uniformity across solutions or domains. -/
def DG08 (E α : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype α] :=
  3 ≤ Module.finrank ℝ E → ∀ W : α → Field 𝓘(ℝ,E) E,
    BoundedSystem W → UniformRank W → DGOrders W (euclideanCorrection W)

theorem DG08.input [FiniteDimensional ℝ E] (g : DG08 E ι) : DGInput E ι :=
  fun l W b r a => (g l W b r).uniform a

end
end LiYau.VectorForm
