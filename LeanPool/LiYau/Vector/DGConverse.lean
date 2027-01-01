/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DGOrders

/-! # Uniform interior bounds over compact sets of centers -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}


/-- A center gradient bound uniform over sufficiently small travel cylinders. -/
def CenterBound (V : ι → Field I X) (A : ι → X → ℝ) (x : X) (r C : ℝ) :=
  ∀ t R : ℝ, 0 < R → R ≤ r →
    ∀ u : ℝ → X → ℝ, Caloric V A u (travelCylinder V t x (2*R)) →
      (∀ q ∈ travelCylinder V t x (2*R), 0 ≤ u q.1 q.2) →
      ∀ s ∈ Ioo (t - R^2/4) (t - R^2/16),
        u s x + R * (∑ i, |horizontal (V i) (u s) x|) ≤ C * u t x

theorem CenterBound.weaken {a B : ℝ} (g : CenterBound V A x r C) (j : a ≤ r) (l : C ≤ B) :
    CenterBound V A x a B := by
  intro t R p i u c n s hs
  have v : (t,x) ∈ travelCylinder V t x (2*R) :=
    ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,(Travel.refl V x).lower.trans (by positivity)⟩
  exact (g t R p (i.trans j) u c n s hs).trans (mul_le_mul_of_nonneg_right l (n _ v))

theorem compact_centers (k : IsCompact K) (l : ∀ x ∈ K, InteriorAt V A x) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ x ∈ K, CenterBound V A x r C := by
  apply k.induction_on (p:=fun L => ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ x ∈ L, CenterBound V A x r C)
    (by exact ⟨1,1,one_pos,le_rfl,by simp⟩)
  · rintro s t i ⟨r,C,p,q,m⟩
    exact ⟨r,C,p,q,fun x j => m x (i j)⟩
  · rintro s t ⟨r,C,p,q,m⟩ ⟨a,B,j,d,g⟩
    refine ⟨min r a,max C B,lt_min p j,q.trans (le_max_left _ _),fun x h => ?_⟩
    rcases h with i|i
    · exact (m x i).weaken (min_le_left _ _) (le_max_left _ _)
    exact (g x i).weaken (min_le_right _ _) (le_max_right _ _)
  intro x i
  obtain ⟨r,C,p,q,g⟩ := l x i
  exact ⟨{y | CenterBound V A y r C},mem_nhdsWithin_of_mem_nhds g,r,C,p,q,fun _ j => j⟩

theorem dg_orders [ProperSpace X] (g : ∀ x, InteriorAt V A x) : DGOrders V A := by
  intro D _ b u c p
  have k := (isCompact_of_isClosed_isBounded isClosed_closure b.closure).image
    (continuous_snd (X:=ℝ) (Y:=X))
  obtain ⟨r,C,h,_,l⟩ := compact_centers k (fun x _ => g x)
  refine ⟨r,C,h,fun y t R j m e s hs => ?_⟩
  have a : (t,y) ∈ travelCylinder V t y (2*R) :=
    ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,(Travel.refl V y).lower.trans (by positivity)⟩
  have v : (s,y) ∈ travelCylinder V t y (2*R) :=
    ⟨⟨by nlinarith [hs.1],by nlinarith [hs.2]⟩,a.2⟩
  have z := l y ⟨(t,y),subset_closure (e a),rfl⟩ t R j m u (c.mono e)
    (fun z hz => (p z (e hz)).le) s hs
  have w (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ |horizontal (V i) (u s) y| := abs_nonneg _
  refine ⟨(le_add_of_nonneg_right (mul_nonneg j.le (Finset.sum_nonneg w))).trans z,fun i => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀' j]
  exact ((mul_le_mul_of_nonneg_left (Finset.single_le_sum w (Finset.mem_univ i)) j.le).trans
    (le_add_of_nonneg_left (p _ (e v)).le)).trans z

theorem dg_orders_iff [ProperSpace X] [PreconnectedSpace X] [SecondCountableTopology X]
    [FiniteDimensional ℝ E] (a : Accessible V) :
    DGOrders V A ↔ ∀ x, InteriorAt V A x :=
  ⟨fun h => h.uniform a,dg_orders⟩

end VectorForm
end
end LiYau
