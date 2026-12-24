/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Flat

/-! # Uniform positive lower bounds on a neighborhood of the diagonal -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}
local notation "D" => ℝ × X

local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {x : X} {U B : Set X} {r a t : ℝ}
  {p : P → ℝ → X → X → ℝ}
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable (k : IsCompact A) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))
  (b : ∀ l ∈ A, ∀ x, BracketRank (Y l) x)
  (e : ∀ l ∈ A, Evolution ν (Y l) (p l))
include k c b e

theorem core (x : X) (j : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ l ∈ A, ∀ t ∈ Icc a 1, ∀ z y, y ∈ closedBall x 1 →
      |p l t z y - p l t z x| ≤ C * ‖y-x‖ := by
  let G := Icc a 1 ×ˢ closedBall x 1
  obtain ⟨C,h,m⟩ := pole_estimate k c b e
    (isOpen_Ioo.prod isOpen_univ) (isCompact_Icc.prod (isCompact_closedBall x 1))
    (Set.prod_mono (Icc_subset_Ioo j (by norm_num : (1:ℝ)<2)) (subset_univ _))
    (by norm_num : (0:ℝ) ≤ 2) (Set.prod_mono Ioo_subset_Icc_self (subset_univ _))
    (F:=univ) (fun _ _ v => (lt_irrefl (0:ℝ)) v.1.1) 1
  refine ⟨C,h,fun l hl t ht z y hy => ?_⟩
  have g : Convex ℝ G := (convex_Icc _ _).prod (convex_closedBall _ _)
  have f : ∀ u ∈ G, DifferentiableAt ℝ (causal (p l) z) u := by
    intro u hu
    have H := e l hl
    have r : ((0:ℝ),z) ∉ Ioi (0:ℝ) ×ˢ univ := fun i => (lt_irrefl (0:ℝ)) i.1
    exact (off_pole (b l hl) H.mass H.pole H.smooth z (isOpen_Ioi.prod isOpen_univ) r u
      ⟨j.trans_le hu.1.1,mem_univ _⟩).differentiableAt (by simp)
  have q : ∀ u ∈ G, ‖fderiv ℝ (causal (p l) z) u‖ ≤ C := by
    intro u hu
    simpa only [norm_iteratedFDeriv_one] using m l hl z (mem_univ _) u hu
  have r := g.norm_image_sub_le_of_norm_fderiv_le f q (x:=(t,x)) (y:=(t,y))
    ⟨ht,mem_closedBall_self zero_le_one⟩ ⟨ht,hy⟩
  simpa [causal,j.trans_le ht.1,Prod.norm_def] using r

theorem core_lower (x : X) {d : ℝ} (g : 0 < d) (j : 0 < a)
    (q : r ≤ 1) (m : ∀ l ∈ A, ∀ t ∈ Ioc 0 r, 4 * d ≤ p l t x x) :
    ∃ W ∈ 𝓝 x, ∀ l ∈ A, ∀ t ∈ Icc a r, ∀ y ∈ W, ∀ z ∈ W, 2*d ≤ p l t y z := by
  obtain ⟨C,h,t⟩ := core k c b e x j
  refine ⟨closedBall x (min 1 (d/C)),closedBall_mem_nhds x (by positivity),?_⟩
  intro l hl s hs y hy z hz
  have r₁ := j.trans_le hs.1
  have u (v w : X) (i : w ∈ closedBall x (min 1 (d/C))) : p l s v x - p l s v w ≤ d := by
    rw [mem_closedBall,dist_eq_norm,le_min_iff] at i
    have f := abs_le.mp (t l hl s ⟨hs.1,hs.2.trans q⟩ v w
      (by rw [mem_closedBall,dist_eq_norm];exact i.1))
    linarith [(le_div_iff₀ h).mp i.2]
  have z₁ := u y z hz
  rw [(e l hl).symm s r₁ y x] at z₁
  linarith [u x y hy,m l hl s ⟨r₁,hs.2⟩]

end
end LiYau.Varying
