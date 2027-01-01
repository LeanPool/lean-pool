/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.FixedBracket

/-! # The DG interior estimate on comparable positive radii -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]

local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable {p : ℝ → X → X → ℝ}
variable {x : X} {t a r R : ℝ} {U : Set X} {f : X → ℝ}
local notation "A" => euclideanCorrection Y

/-- A scale-local bound for the earlier value and horizontal gradient by the later center
value. -/
def ScaleBound (Y : ι → Field 𝓘(ℝ, X) X) (x : X) (R C : ℝ) :=
  ∀ t : ℝ, ∀ w, Caloric Y (euclideanCorrection Y) w (travelCylinder Y t x (2*R)) →
    (∀ z ∈ travelCylinder Y t x (2*R), 0 ≤ w z.1 z.2) →
    ∀ s ∈ Ioo (t - R^2/4) (t - R^2/16),
      w s x + R * (∑ i, |horizontal (Y i) (w s) x|) ≤ C * w t x

omit [MeasurableSpace X] [BorelSpace X] in
theorem comparable [Nontrivial X] (b : ∀ x, BracketRank Y x) (x : X) (j : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ r ∈ Icc R (2*R), ScaleBound Y y r C := by
  let _ := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have h := euclidean_accessible (Measure.addHaar : Measure X) b
  let U := {z | duration Y x z ≤ R}
  have i : U ∈ 𝓝 x := by
    filter_upwards [h x R j] with z hz
    obtain ⟨s,m,t⟩ := hz
    exact t.lower.trans m.le
  obtain ⟨B,m,k,C,p,L⟩ := fixed_bracket b i (by positivity : 0 < R^2/16)
    (by positivity : 0 < 2*R^2) (by nlinarith : R^2 < 2*R^2)
  refine ⟨(1+2*R)*C,by positivity,?_⟩
  filter_upwards [m] with y hy
  intro r hr t w c n s hs
  have d : R^2 ≤ r^2 := pow_le_pow_left₀ j.le hr.1 _
  have f : r^2 ≤ (2*R)^2 := pow_le_pow_left₀ (j.le.trans hr.1) hr.2 _
  have e : ∀ z ∈ Icc (-(2*R^2)) 0 ×ˢ U, (z.1+t,z.2) ∈ travelCylinder Y t y (2*r) := by
    intro z hz
    refine ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,?_⟩
    change duration Y y z.2 ≤ _
    refine (h.duration_triangle y x z.2).trans ?_
    rw [h.duration_symm y x]
    exact (add_le_add (show duration Y x y ≤ R from k hy) hz.2).trans (by linarith [hr.1])
  have v := L _ (shift c t e) (fun z hz => n _ (e z hz)) (s-t)
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ y hy y hy
  simp only [sub_add_cancel,zero_add] at v
  have g : 0 ≤ w s y := n (s,y)
    ⟨⟨by linarith [hs.1,sq_nonneg r],by linarith [hs.2,sq_nonneg r]⟩,by
      change duration Y y y ≤ _
      rw [h.duration_zero]; linarith [hr.1]⟩
  have o : 0 ≤ ∑ i, |horizontal (Y i) (w s) y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left v j.le,mul_le_mul_of_nonneg_right hr.2 o,mul_nonneg j.le g]

end
end LiYau.VectorForm.Parabolic
