/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.DriftCompare

/-! # An interior estimate from smooth scaled fields with arbitrary smooth drift -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → VectorForm.Field 𝓘(ℝ, E) E} {W : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

variable {U : Set E} {A : ι → E → ℝ} {B : ι → F → ℝ}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] {G : Set P} {Y : P → ι → VectorForm.Field 𝓘(ℝ, E) E}
variable (k : IsCompact G) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × E => ((Y z.1 i).val z.2 : E)))
  (b : ∀ α ∈ G, BracketRank (Y α) x)
include k c b
variable {M : P → ι → E → ℝ} {y : F}
  (d : ∀ i, ContDiff ℝ ∞ (fun z : P × E => M z.1 i z.2))
include d

omit [FiniteDimensional ℝ P] in
theorem smooth_comparison (D : Set E) (n : D ∈ 𝓝 x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ α ∈ G, Compare (Y α) (M α) x D C := by
  have h (α : P) (i : ι) : ContDiff ℝ ∞ (M α i) :=
    (d i).comp (contDiff_const.prodMk contDiff_id)
  let Z (α) := drift (Y α) (h α)
  have f (i) : ContDiff ℝ ∞ (fun z : P × (E × ℝ) => ((Z z.1 i).val z.2 : E × ℝ)) := by
    rcases i with i|⟨⟩
    · have a : ContDiff ℝ ∞ (fun z : P × (E × ℝ) => (z.1,z.2.1)) :=
        contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
      exact ((c i).comp a).prodMk ((((correction_smooth c i).sub (d i)).comp a).mul
        (contDiff_snd.comp contDiff_snd))
    exact contDiff_const (c:=((0:E),(1:ℝ)))
  obtain ⟨C,j,g⟩ := comparison k f (fun α a => drift_rank (h α) (b α a))
    (D ×ˢ univ) (prod_mem_nhds n univ_mem)
  exact ⟨C,j,fun α a => Compare.descend (h α) (mem_of_mem_nhds n) (g α a)⟩

theorem interior_at (m : U ∈ 𝓝 x) (q : 0 < r)
    (g : ∀ᶠ z in 𝓝 y, ∀ a : ℝ, 0 < a → a ≤ r →
      ∃ α ∈ G, ∃ φ : E → F, Zoom (Y α) W φ a U ∧ φ x = z ∧
        ∀ i w, w ∈ U → M α i w = a * B i (φ w)) :
    InteriorAt W B y :=
  criterion k c b m q (smooth_comparison k c b d) g
end
end LiYau.Varying
