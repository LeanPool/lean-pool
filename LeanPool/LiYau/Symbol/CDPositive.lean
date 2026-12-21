/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Shift

/-! # Removing a positive regularization from the two-gradient estimate -/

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
  (mass : (∀ t > 0, ∀ x, (∫ y, P t x y ∂μ) = 1) ∨ A.HeatEnergy Z μ u)
  {B : ℝ} (y : ∀ t > 0, ∀ x, |u t x| ≤ B ∧ |timeD u t x| ≤ B)
  (w : ∀ a T : ℝ, 0 < a → a < T → ∃ M : ℝ, ∀ t ∈ Icc a T, ∀ x,
    A.pair (u t) (u t) x ≤ M ∧ Z.pair (u t) (u t) x ≤ M)
include m q K mass y w
open FormData.IsDirichlet.Kernel

theorem cd_positive (i : 0 < t) (x : X) :
    A.pair (log ∘ u t) (log ∘ u t) x + c*t * Z.pair (log ∘ u t) (log ∘ u t) x ≤
      BG.coeff b R t * timeD (g₀) t x + BG.errorTerm b N R t := by
  let T := 𝓝[>] (0:ℝ)
  let F := fun (D : DiffusionSymbol I X) ε =>
    D.pair (u t) (u t) x / (u t x + ε)^2
  have conv (D : DiffusionSymbol I X) : Tendsto (F D) T
      (𝓝 (D.pair (log ∘ u t) (log ∘ u t) x)) := by
    rw [D.log_energy (h.slice i) (p t i)]
    have z : ContinuousAt (F D) 0 :=
      continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
        (show (u t x + 0)^2 ≠ 0 by simpa using (p _ i x).ne')
    simpa [F] using z.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have G : Tendsto (fun ε => timeD u t x / (u t x + ε)) T (𝓝 (timeD (g₀) t x)) := by
    have r := ((timeD_has (h t i x)).log (p _ i x).ne').deriv
    have z : ContinuousAt (fun ε => timeD u t x / (u t x + ε)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (show u t x + 0 ≠ 0 by simpa using (p _ i x).ne')
    simpa [timeD,r] using z.continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply le_of_tendsto_of_tendsto ((conv A).add ((conv Z).const_mul (c*t)))
    ((G.const_mul _).add_const _)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have a : 0 < ε := hε
  have z (r) (i : 0 < r) (y) : 0 < shift u ε r y := add_pos (p _ i y) a
  have E (r) (i : 0 < r) : timeD (shift u ε) r = A.operator s (shift u ε r) := by
    rw [shift_time h _ i,e _ i]
    exact (A.op_translate s (h.slice i) ε).symm
  have C := shift_controlled A h (fun r i y => (p r i y).le) y w a
  have U := shift_smooth h ε
  have H' : (∀ t > 0, ∀ x, (∫ y, P t x y ∂μ) = 1) ∨ A.HeatEnergy Z μ (shift u ε) := by
    refine mass.imp_right fun H => ?_
    have transport {f g : ℝ → X → ℝ} (b : FiniteSize μ f) (j : ∀ t > 0, g t = f t) :
        FiniteSize μ g := by
      intro r t hr i
      obtain ⟨B,h⟩ := b r t hr i
      refine ⟨B,fun s hs => ?_⟩
      rw [j s (hr.trans_le hs.1)]
      exact h s hs
    refine ⟨transport H.1 (fun t ht => funext (A.shift_energy (h.slice ht) ε)),
      transport H.2.1 (fun t ht => funext (Z.shift_energy (h.slice ht) ε)),
      transport H.2.2 (fun t ht => ?_)⟩
    rw [shift_time h ε ht]
  have L := cd_estimate A s U z E j cd n v l k m q K H' C i x
  have R' (D : DiffusionSymbol I X) :
      D.pair (log ∘ shift u ε t) (log ∘ shift u ε t) x = F D ε := by
    rw [D.log_energy (U.slice i) (z _ i),show shift u ε t = (fun y => u t y + ε) from rfl,
      D.shift_energy (h.slice i)]
  have H : timeD (fun r => log ∘ shift u ε r) t x = timeD u t x / (u t x + ε) := by
    exact ((timeD_has (U t i x)).log (z _ i x).ne').deriv.trans
      (by rw [shift_time h ε i];rfl)
  rw [R',R',H] at L
  exact L

end DiffusionSymbol
end
end LiYau
