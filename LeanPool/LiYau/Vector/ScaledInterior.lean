/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ScaledPath
public import LeanPool.LiYau.Parabolic.PositiveScales

/-! # Interior estimates from a single model at unit scale -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → Field 𝓘(ℝ, E) E} {W : ι → Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
open Parabolic

theorem ScaledMap.estimate (d : ScaledMap V W φ a) (p : 0 < a)
    (h : Accessible V) (l : Accessible W) (v : euclideanCorrection V = 0)
    {C : ℝ} (g : ScaleBound V x 1 C)
    (c : Caloric W 0 u (travelCylinder W t (φ x) (2 * a)))
    (n : ∀ q ∈ travelCylinder W t (φ x) (2 * a), 0 ≤ u q.1 q.2)
    (b : s ∈ Ioo (t - a ^ 2 / 4) (t - a ^ 2 / 16)) :
    u s (φ x) + a * (∑ i, |horizontal (W i) (u s) (φ x)|) ≤ C * u t (φ x) := by
  have j := d.cylinder p h l t x
  have k := d.caloric c j
  unfold ScaleBound at g
  rw [v] at g
  have q : 0 < a^2 := by positivity
  have w : s/a^2 ∈ Ioo (t/a^2-1^2/4) (t/a^2-1^2/16) := by
    constructor
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ q,add_mul,div_mul_cancel₀ _ q.ne']
      linarith [b.1]
    rw [lt_sub_iff_add_lt,lt_div_iff₀ q,add_mul,div_mul_cancel₀ _ q.ne']
    linarith [b.2]
  have z := g _ _ k (fun y i => n _ (j y i)) _ w
  simp only [Function.comp_apply,mul_div_cancel₀ _ q.ne',one_mul] at z
  have m : (s,φ x) ∈ travelCylinder W t (φ x) (2*a) :=
    ⟨⟨by nlinarith [b.1],by nlinarith [b.2]⟩,(Travel.refl W _).lower.trans (by positivity)⟩
  have e := (c.joint m).space
  change CMDiffAt ∞ (u s) (φ x) at e
  simp only [fun i => d.first i e,abs_mul,abs_of_pos p,← Finset.mul_sum] at z
  exact z

theorem model_interior [Nontrivial E] (b : ∀ y, BracketRank V y)
    (v : euclideanCorrection V = 0) (l : Accessible W)
    (f : ∀ y : F, ∀ a : ℝ, 0 < a → ∃ φ : E → F, ScaledMap V W φ a ∧ φ 0 = y) :
    ∀ x, InteriorAt W 0 x := by
  let _ := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have h := euclidean_accessible (Measure.addHaar : Measure E) b
  obtain ⟨C,j,g⟩ := positive_scales b (isCompact_singleton (x:=((0:E),(1:ℝ))))
    (by simp)
  have q : ScaleBound V 0 1 C := g (0,1) (mem_singleton _)
  intro x
  refine ⟨1,C,one_pos,j,Eventually.of_forall ?_⟩
  intro y t a p _ u c n s w
  obtain ⟨φ,d,rfl⟩ := f y a p
  exact d.estimate (x:=0) (t:=t) (s:=s) (u:=u) p h l v q c n w

end
end LiYau.VectorForm
