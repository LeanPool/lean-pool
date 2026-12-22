/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ScaledMap

/-! # Projection of subunit curves and backward cylinders -/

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

theorem ScaledMap.speed (d : ScaledMap V W φ a) (p : 0 < a) {v : TangentSpace J x}
    (j : SpeedLE V x v r) : SpeedLE W (φ x) (mfderiv J L φ x v) (a*r) := by
  intro ξ m
  have b := j (a⁻¹ • ξ.comp (mfderiv J L φ x)) (by
    change (∑ i, (a⁻¹ * ξ (mfderiv J L φ x ((V i).val x)))^2) ≤ 1
    simp only [d.push,map_smul,smul_eq_mul,inv_mul_cancel_left₀ p.ne']
    exact m)
  change |a⁻¹ * ξ (mfderiv J L φ x v)| ≤ r at b
  simp only [abs_mul,abs_inv,abs_of_pos p] at b
  exact (inv_mul_le_iff₀ p).mp b

theorem ScaledMap.path (d : ScaledMap V W φ a) (p : 0 < a)
    {γ : ℝ → E} {σ : ℝ → ℝ} (c : ACPath V γ σ s t) :
    ACPath W (φ ∘ γ) (fun z => a*σ z) s t := by
  refine ⟨c.ordered,d.smooth.continuous.comp_continuousOn c.continuous,
    fun n ψ h => c.ac n (ψ ∘ φ) (h.comp d.smooth),c.integrable.const_mul _,?_⟩
  filter_upwards [c.speed] with z hz i
  obtain ⟨v,j,k⟩ := hz i
  refine ⟨_,?_,d.speed p k⟩
  have h := (((d.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z j)
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro scalar
  change ℝ at scalar
  change mfderiv J L φ (γ z) (scalar • v) = scalar • mfderiv J L φ (γ z) v
  rw [map_smul]

variable [FiniteDimensional ℝ F]

theorem ScaledMap.duration_le (d : ScaledMap V W φ a) (p : 0 < a)
    (h : Accessible V) (l : Accessible W) (x y : E) :
    duration W (φ x) (φ y) ≤ a * duration V x y := by
  apply (div_le_iff₀' p).mp
  apply (h.infimum x y).2
  intro r j
  obtain ⟨γ,k,b,c⟩ := Travel.ac j
  rw [div_le_iff₀' p]
  have g := d.path p k
  refine (l.subunit (φ x) (φ y)).1
    ⟨φ ∘ γ,fun _ => a*r,?_,congrArg φ b,congrArg φ c,by
      simp⟩
  apply @ACPath.mk F F F ι _ _ _ _ l.metric _ _ _ W (φ ∘ γ) (fun _ => a*r) 0 1
  · exact g.ordered
  · exact g.continuous
  · exact g.ac
  · exact g.integrable
  · exact g.speed

theorem ScaledMap.cylinder (d : ScaledMap V W φ a) (p : 0 < a)
    (h : Accessible V) (l : Accessible W) (t : ℝ) (x : E) :
    ∀ q ∈ travelCylinder V (t/a^2) x (2*1),
      (a^2*q.1,φ q.2) ∈ travelCylinder W t (φ x) (2*a) := by
  rintro ⟨s,y⟩ ⟨⟨b,c⟩,j⟩
  have g : 0 < a^2 := by positivity
  change t/a^2 - (2*1)^2 ≤ s at b
  have u := (div_le_iff₀ g).mp (sub_le_iff_le_add.mp b)
  refine ⟨⟨?_,(le_div_iff₀' g).mp c⟩,(d.duration_le p h l x y).trans ?_⟩
  · change t - (2*a)^2 ≤ a^2*s
    linarith
  change duration V x y ≤ 2*1 at j
  nlinarith

end
end LiYau.VectorForm
