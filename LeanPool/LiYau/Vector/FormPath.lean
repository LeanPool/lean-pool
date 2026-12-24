/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import LeanPool.LiYau.Vector.Caloric
public import LeanPool.LiYau.Smooth.L2

/-! # Smooth compactly supported paths in the closed graph form -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem form_path (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (V : ι → Field I X)
    (c : ContMDiff P S ∞ u.uncurry) (k : IsCompact K)
    (z : ∀ s, ∀ y ∉ K, u s y = 0) :
    ∃ a : ℝ → Space μ V, ContDiff ℝ ∞ a ∧ ∀ s, ⇑((form μ V).j (a s)) =ᵐ[μ] u s := by
  have b (s : ℝ) (x : X) : Joint I u s x := Eventually.of_forall c
  have h (s) : CMDiff ∞ (u s) := fun y => (b s y).space
  have m (s) : tsupport (u s) ⊆ K :=
    closure_minimal (fun y hy => by_contra fun j => hy (z s y j)) k.isClosed
  choose a e using fun s => smooth_mem μ V (h s)
    (k.of_isClosed_subset (isClosed_tsupport _) (m s))
  refine ⟨a,?_,fun s => e s none⟩
  have l : ContDiffOn ℝ ∞ (fun s => (a s).val) univ := by
    apply (contDiffOn_piLp 2).mpr
    intro j
    apply compact_L2_smooth (I:=I) (f:=fun s => component V (u s) j) isOpen_univ k _ _
      (fun s _ => e s j)
    · intro s _ y
      cases j with
      | none => exact c _
      | some w => exact ((b s y).diff (V w)).self_of_nhds
    · intro s _ y hy
      cases j with
      | none => exact z s y hy
      | some w => exact off (V w) (mt (@m s y) hy)
  exact contDiffOn_univ.mp (((graph μ V).orthogonalProjectionOnto.contDiff.comp_contDiffOn l).congr
    fun s _ => (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (a s)).symm)

theorem form_path_deriv {a : ℝ → Space μ V}
    (c : ContMDiff P S ∞ u.uncurry) (k : IsCompact K)
    (z : ∀ s, ∀ y ∉ K, u s y = 0) (l : ContDiff ℝ ∞ a)
    (e : ∀ s, ⇑((form μ V).j (a s)) =ᵐ[μ] u s) (t : ℝ) :
    ⇑((form μ V).j (deriv a t)) =ᵐ[μ] dt u t := by
  have b (s : ℝ) (x : X) : Joint I u s x := Eventually.of_forall c
  have h : CMDiff ∞ (dt u t) := fun y => (b t y).dt.space
  have g (y : X) (hy : y ∉ K) : dt u t y = 0 :=
    (b t y).time.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => z s y hy))
  have p := h.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2)
    (HasCompactSupport.of_support_subset_isCompact k (fun y hy => by_contra fun j => hy (g y j)))
  have d := compact_L2_deriv (f:=u) (g:=dt u) (v:=fun s => (form μ V).j (a s))
    isOpen_univ (mem_univ t) k (fun y _ => (b t y).dt.self_of_nhds.continuousAt)
    (fun s _ y _ => (b s y).time) (fun s _ => z s) g (fun s _ => e s) p.coeFn_toLp
  have r := (form μ V).j.hasFDerivAt.comp_hasDerivAt t
    (l.differentiable (by simp) t).hasDerivAt
  rw [r.unique d]
  exact p.coeFn_toLp

end VectorForm
end
end LiYau
