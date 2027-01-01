/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketSpan
public import LeanPool.LiYau.Vector.TravelDistance

/-! # Tangency to a local parameter slice passes to all brackets -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {u w : E} {ψ : E → X}
open VectorField
local notation "J" => 𝓘(ℝ,E)
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)

theorem slice_derivative {F : E → E} (a : u ∈ P) (b : w ∈ P)
    (h : ∀ᶠ z in 𝓝 u, z ∈ P → F z ∈ P) : fderiv ℝ F u w ∈ P := by
  by_cases d : DifferentiableAt ℝ F u
  · have l : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u
    have d₀ : HasFDerivAt F (fderiv ℝ F u) (u + (0 : ℝ) • w) := by
      simpa using d.hasFDerivAt
    have m : HasDerivAt (F ∘ fun t : ℝ => u + t • w) (fderiv ℝ F u w) 0 :=
      d₀.comp_hasDerivAt _ l
    apply P.isClosed_of_finiteDimensional.mem_of_tendsto m.tendsto_slope_zero
    have e : Tendsto (fun t : ℝ => u + t • w) (𝓝[≠] 0) (𝓝 u) := by
      simpa using l.continuousAt.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
    filter_upwards [e.eventually h] with t ht
    simpa [Function.comp_def] using
      P.smul_mem t⁻¹ (P.sub_mem (ht (P.add_mem a (P.smul_mem t b))) (h.self_of_nhds a))
  rw [fderiv_zero_of_not_differentiableAt d]
  exact P.zero_mem

omit [Fintype ι] in
theorem slice_word (c : ∀ᶠ z in 𝓝 u, ContMDiffAt J I ∞ ψ z)
    (h : ∀ i, ∀ᶠ z in 𝓝 u, z ∈ P → mpullback J I ψ (V i).val z ∈ P)
    (b : Word ι) : ∀ᶠ z in 𝓝 u, z ∈ P → mpullback J I ψ (b.eval V).val z ∈ P := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  induction b with
  | leaf i => exact h i
  | bracket a b ha hb =>
    filter_upwards [c,eventually_eventually_nhds.mpr ha,eventually_eventually_nhds.mpr hb]
      with z d i j
    intro k
    simp only [Word.eval,lie]
    rw [mpullback_mlieBracket (((a.eval V).property _).mdifferentiableAt (by simp))
      (((b.eval V).property _).mdifferentiableAt (by simp)) d (by simp),
      ← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    let left (q : E) : E := mpullback J I ψ (a.eval V).val q
    let right (q : E) : E := mpullback J I ψ (b.eval V).val q
    change lieBracketWithin ℝ left right univ z ∈ P
    rw [lieBracketWithin_univ]
    exact P.sub_mem (slice_derivative k (i.self_of_nhds k) j)
      (slice_derivative k (j.self_of_nhds k) i)


omit [Fintype ι] in
theorem slice_top (a : u ∈ P) (c : ∀ᶠ z in 𝓝 u, ContMDiffAt J I ∞ ψ z)
    (d : (mfderiv J I ψ u).IsInvertible) (j : BracketRank V (ψ u))
    (h : ∀ i, ∀ᶠ z in 𝓝 u, z ∈ P → mpullback J I ψ (V i).val z ∈ P) :
    P = ⊤ := by
  let L : TangentSpace I (ψ u) →L[ℝ] E := (mfderiv J I ψ u).inverse
  have b : ⊤ ≤ P.comap L.toLinearMap := by
    rw [← bracketRank_iff.mp j]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact (slice_word c h w).self_of_nhds a
  apply top_unique
  intro v _
  have g : L (mfderiv J I ψ u v) ∈ P := b (show mfderiv J I ψ u v ∈ (⊤ : Submodule ℝ
    (TangentSpace I (ψ u))) from Submodule.mem_top)
  have e : L (mfderiv J I ψ u v) = v := d.inverse_apply_eq.mpr rfl
  rwa [e] at g

end VectorForm
end
end LiYau
