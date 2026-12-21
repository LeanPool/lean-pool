/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Expansion

/-! # Removing the lower time face of a classical cylinder -/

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

/-- The pointwise logarithmic Li–Yau inequality with inverse-time coefficient `M`. -/
def LogBound (V : ι → Field I X) (u : ℝ → X → ℝ) (t : ℝ) (x : X) (δ M : ℝ) :=
  horizontalPair V (Real.log ∘ u t) (Real.log ∘ u t) x -
    δ * deriv (fun s => Real.log (u s x)) t ≤ M / t

theorem initial_face (p : 0 < t)
    (j : ∀ R > 0, R ^ 2 < t → PointLY V u t x R δ M) : LogBound V u t x δ M := by
  apply ge_of_tendsto (f:=fun r : ℝ => M / r)
    (tendsto_const_nhds.div (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Iio t) (a:=t)))
      p.ne')
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds p)]
    with r hr h
  have e : 0 < r := h
  have z := j (√r) (by positivity) (by rw [sq_sqrt e.le]; exact hr)
  unfold PointLY at z
  rwa [sq_sqrt e.le] at z

theorem AllScales.classical (j : AllScales V δ M) {T : ℝ}
    (c : Caloric V 0 u (Ioo 0 T ×ˢ univ)) (h : ∀ s ∈ Ioo 0 T, ∀ y, 0 < u s y)
    (i : t ∈ Ioo 0 T) (x : X) : LogBound V u t x δ M := by
  apply initial_face i.1
  intro R l e
  have k : cyl t x R ⊆ Ioo 0 T ×ˢ univ := by
    intro z hz
    exact ⟨⟨lt_of_lt_of_le (sub_pos.mpr e) hz.1.1,hz.1.2.trans_lt i.2⟩,mem_univ _⟩
  exact j x R l t u (c.mono k) fun z hz => h _ (k hz).1 _

theorem homogeneous [LocallyCompactSpace X] [I.Boundaryless] {o : X}
    (d : Expands V o) (e : SubunitDistance V) (l : LocalInterior V 0) :
    ProperSpace X ∧ ∃ δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales V δ M ∧
      ∀ T : ℝ, ∀ u, Caloric V 0 u (Ioo 0 T ×ˢ univ) →
        (∀ s ∈ Ioo 0 T, ∀ y, 0 < u s y) → ∀ t ∈ Ioo 0 T, ∀ x, LogBound V u t x δ M := by
  obtain ⟨δ,M,j,k,b⟩ := d.all_scales e l.local_ly
  exact ⟨d.proper e,δ,M,j,k,b,fun _ _ c h _ i x => b.classical c h i x⟩

end VectorForm
end
end LiYau
