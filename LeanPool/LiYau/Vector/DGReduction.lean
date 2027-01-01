/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DGExtension
public import LeanPool.LiYau.Vector.PatchInterior
public import LeanPool.LiYau.Vector.Euclidean
public import LeanPool.LiYau.Vector.BracketAccessible

/-! # Reduction of the Euclidean interior estimate to bounded uniform systems -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E} {K : Set E}

/-- The correction given by the negative Euclidean divergence of the field. -/
def euclideanCorrection (V : ι → Field J E) (i : ι) (x : E) :=
  -divE (coordinateWord V (.leaf i)) x

theorem Agrees.correction {β : Type*} {W : ι ⊕ β → Field J E}
    (h : Agrees V W K) (o : IsOpen K) (x : E) (i : x ∈ K) (j : ι) :
    euclideanCorrection W (.inl j) x = euclideanCorrection V j x := by
  unfold euclideanCorrection divE
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have g : coeff (coordinateWord W (.leaf (.inl j))) l =ᶠ[𝓝 x]
      coeff (coordinateWord V (.leaf j)) l := by
    filter_upwards [o.mem_nhds i] with y u
    have e : coordinateWord W (.leaf (.inl j)) y = coordinateWord V (.leaf j) y :=
      (h y u).1 j
    simp [coeff,e]
  rw [g.fderiv_eq]

theorem UniformRank.rank (h : UniformRank V) (x : E) : BracketRank V x := by
  classical
  obtain ⟨S,c,p,k⟩ := h
  apply bracketRank_iff.mpr
  change Submodule.span ℝ (range (fun w => coordinateWord V w x)) = ⊤
  by_contra b
  obtain ⟨l,m,g⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr b)
  let L := l.toContinuousLinearMap
  have j : L ≠ 0 := fun e => m (by ext v; exact DFunLike.congr_fun e v)
  have f (w) : L (coordinateWord V w x) = 0 := g (Submodule.subset_span (mem_range_self w))
  have o := k x L
  simp only [f,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at o
  exact (mul_pos p (pow_pos (norm_pos_iff.mpr j) 2)).not_ge o

variable [Fintype ι]

/-- The extension is only used near the chosen point. The radius is allowed
to shrink with the point, as in the DG appendix. -/
theorem dg_reduce_at (A : Accessible V) (x : E) {r : ℝ} (p : 0 < r)
    (b : ∀ y ∈ ball x (2 * r), BracketRank V y)
    (d : ∀ W : ι ⊕ Fin (Module.finrank ℝ E) → Field J E,
      BoundedSystem W → UniformRank W → Accessible W → InteriorAt W (euclideanCorrection W) x) :
    InteriorAt V (euclideanCorrection V) x := by
  let D := Module.finBasis ℝ E
  obtain ⟨W,c,u,a,e⟩ := dg_extension A D D.span_eq x p b
  have h : Agrees V W (ball x r) := fun y i => e y (ball_subset_closedBall i)
  have g := d W c u a
  exact h.interior A a isOpen_ball (mem_ball_self p) (h.correction isOpen_ball) g

theorem dg_reduce (A : Accessible V) (b : ∀ x, BracketRank V x)
    (d : ∀ W : ι ⊕ Fin (Module.finrank ℝ E) → Field J E,
      BoundedSystem W → UniformRank W → Accessible W →
        ∀ x, InteriorAt W (euclideanCorrection W) x) :
    ∀ x, InteriorAt V (euclideanCorrection V) x := by
  intro x
  apply dg_reduce_at A x one_pos (fun y _ => b y)
  exact fun W k u a => d W k u a x

end
end LiYau.VectorForm
