/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.WindowSquare

/-! # The generalized curvature-dimension window estimate by energy comparison -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s
local notation "Y" => VectorForm.horizontal
variable [I.Boundaryless]
open Curvature Curvature.Calculus
variable {u F : ℝ → X → ℝ} {a b t R N c ρ κ : ℝ}
  {Z : DiffusionSymbol I X}
local notation "𝒟" => A.calculus s Z
local notation "g₀" => fun r => log ∘ u r
local notation "Q" => quantity 𝒟 (g₀) a b R c
variable (h : Smooth I (Ioi 0) u) (p : ∀ t > 0, ∀ x, 0 < u t x)
  (e : ∀ t > 0, timeD u t = A.operator s (u t))
include h p e
variable (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD R ρ κ N)
  (n : 0 < N) (v : 0 < c) (l : b = 1 + κ / c) (k : 3 * c = 2 * ρ)
include j cd n v l k
variable [CompleteSpace X] {P : ℝ → X → X → ℝ} (m : A.SubunitDistance)
  (q : SmoothKernel I P)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel P)
  (mass : ∀ t > 0, ∀ x, (∫ y, P t x y ∂μ) = 1)
  (w : A.Controlled Z u)
include m w

theorem energy_window (r₀ : A.HeatEnergy Z μ u) (i : 0 < a) (r : a < t) (x : X) :
    (Q) t x ≤ loss b N R (t-a) := by
  have := s.locallyFinite
  obtain ⟨M,j'⟩ := w a t i r
  obtain ⟨B,hB,z⟩ := coefficient_bound a t b N R c M
  have f := weighted_smooth A s a b R N c Z h p e
  obtain ⟨D,mD,B'⟩ := window_coefficients a t b R c
  obtain ⟨C,y⟩ := ((r₀.1.add r₀.2.1).add r₀.2.2) a t i r
  let W := fun r y => u r y * ((Q) r y - loss b N R (r-a))
  let L := 3*D*max M 1
  have P : 0 ≤ L := mul_nonneg (by positivity) (zero_le_one.trans (le_max_right _ _))
  have J : Icc a t ⊆ Ioi 0 := fun _ hr => i.trans_le hr.1
  have H := Comparison.majorized A s m isOpen_Ioi f J r.le
    (by intro y; simp [quantity,timeWeight,loss])
    (fun _ hr y => subcaloric A s h p e j cd n v l k i hr.1 y)
    (M:=B) (B:=L*C) (by
      intro r hr
      have g : Continuous (fun x => max (W r x) 0) :=
        (f.slice (J hr)).continuous.max continuous_const
      refine ⟨_,g,fun x => le_max_left _ _,?_,?_⟩
      · intro x
        obtain ⟨a',b',c',d'⟩ := j' r hr x
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le (z r hr _ _ _ _ a' b' c' d') hB) 2
      have b (x) := window_square A s h p n i hr.1 mD (B' r hr).1 (B' r hr).2.1
        (B' r hr).2.2 x (j' r hr x).2.1 (j' r hr x).2.2.1
      have G := (y r hr).1.const_mul L
      have a : Integrable (fun x => (max (W r x) 0)^2) μ := G.mono'
        (g.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
          exact b x)
      refine ⟨a,(integral_mono a G b).trans ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (y r hr).2 P) x
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right H (p _ (i.trans r) x))
end DiffusionSymbol
end
end LiYau
