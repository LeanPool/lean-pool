/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Dilation
public import LeanPool.LiYau.Vector.LocalLY

/-! # Parabolic dilation preserves the equation and rescales the logarithmic inequality -/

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
variable {φ ψ : X → X} {a δ M : ℝ}

/-- Pullback of a solution by the spatial map with the accompanying quadratic time change. -/
def rescale (φ : X → X) (a : ℝ) (u : ℝ → X → ℝ) (s : ℝ) (y : X) :=
  u (a^2 * s) (φ y)

theorem Scales.caloric (d : Scales V φ a) (c : Caloric V 0 u D)
    (j : ∀ q ∈ T, (a ^ 2 * q.1, φ q.2) ∈ D) : Caloric V 0 (rescale φ a u) T := by
  let L : ℝ × X → ℝ × X := fun z => (a^2*z.1,φ z.2)
  have l : ContMDiff P P ∞ L :=
    (contMDiff_const.mul contMDiff_fst).prodMk (d.smooth.comp contMDiff_snd)
  intro q i
  filter_upwards [(l.continuous.tendsto q).eventually (c _ (j q i)).eventually_nhds]
    with ⟨s,y⟩ h
  have b : Joint I u (a^2 * s) (φ y) := h.mono fun _ hz => hz.1
  have z : ContMDiffAt P S ∞ u.uncurry (L (s,y)) := b.self_of_nhds
  refine ⟨z.comp (s,y) (l (s,y)),?_⟩
  have e := (b.time.comp s ((hasDerivAt_id' s).const_mul (a^2))).deriv
  rw [mul_one,mul_comm,show dt u (a^2 * s) (φ y) = _ from h.self_of_nhds.2,
    ← d.second b] at e
  exact e

theorem Scales.point (d : Scales V φ a) (p : 0 < a) (l : 0 < R)
    (c : Joint I u (a ^ 2 * s) (φ x)) (h : 0 < u (a ^ 2 * s) (φ x))
    (q : PointLY V (rescale φ a u) s x R δ M) :
    PointLY V u (a^2 * s) (φ x) (a*R) δ M := by
  have b := (c.time.log h.ne').comp s ((hasDerivAt_id' s).const_mul (a^2))
  have g : deriv (fun z => Real.log (rescale φ a u z x)) s =
      a^2 * deriv (fun z => Real.log (u z (φ x))) (a^2*s) := by
    rw [(c.time.log h.ne').deriv,mul_comm]
    simpa only [mul_one,rescale,Function.comp_def] using b.deriv
  have e : horizontalPair V (Real.log ∘ rescale φ a u s) (Real.log ∘ rescale φ a u s) x =
      a^2 * horizontalPair V (Real.log ∘ u (a^2*s)) (Real.log ∘ u (a^2*s)) (φ x) := by
    simp only [horizontalPair,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have k : CMDiffAt ∞ (Real.log ∘ u (a^2*s)) (φ x) :=
      (Real.contDiffAt_log.mpr h.ne').contMDiffAt.comp _ c.space
    change horizontal (V i) ((Real.log ∘ u (a^2*s)) ∘ φ) x *
      horizontal (V i) ((Real.log ∘ u (a^2*s)) ∘ φ) x = _
    rw [d.first i k]
    ring
  unfold PointLY at *
  rw [e,g] at q
  rw [le_div_iff₀ (by positivity)] at q ⊢
  convert q using 1
  ring

end VectorForm
end
end LiYau
