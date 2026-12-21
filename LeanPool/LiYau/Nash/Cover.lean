/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Volume

/-! # Finite covers with uniformly bounded overlap at a doubling scale -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R t r s M : ℝ} {x y o : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [GeodesicSpace X] in
theorem finite_net (o : X) (r : ℝ) (hs : 0 < s) :
    ∃ S : Finset X, (↑S : Set X) ⊆ closedBall o r ∧
      (↑S : Set X).Pairwise (fun a b => s ≤ dist a b) ∧
      ∀ y ∈ ball o r, ∃ a ∈ S, y ∈ ball a s := by
  classical
  obtain ⟨A,hA,hp,h⟩ := exists_maximal_separated (closedBall o r) hs
  obtain ⟨T,k⟩ := (isCompact_closedBall o r).elim_finite_subcover (fun a : A => ball (a:X) s)
    (fun _ => isOpen_ball) (by
      intro y hy
      obtain ⟨a,i,j⟩ := h y hy
      exact mem_iUnion.mpr ⟨⟨a,i⟩,j⟩)
  let S := T.image Subtype.val
  have i : (↑S : Set X) ⊆ A := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  refine ⟨S,i.trans hA,hp.mono i,?_⟩
  intro y hy
  obtain ⟨a,ha,hya⟩ := mem_iUnion₂.mp (k (ball_subset_closedBall hy))
  exact ⟨a,Finset.mem_image_of_mem _ ha,hya⟩

omit [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
theorem packing (hc : 1 ≤ c) (D : G.rowVolume R c) (hs : 0 < s) (j : s ≤ R)
    {S : Finset X} (hp : (↑S : Set X).Pairwise (fun a b => s ≤ dist a b))
    (i : ∀ a ∈ S, x ∈ ball a s) : (S.card:ℝ) ≤ c^3 :=
  G.toBallData.packing hc D hs j hp i

end ShortTimeKernel
end
end LiYau
