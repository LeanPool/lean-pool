/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.TestPath

/-! # Pairing time-dependent tests with a local form representative -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable {J L : Set ℝ} {O U : Set X} {u w : ℝ → X → ℝ}
include B

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem test_pair {a : ℝ → Space μ V} {v : Space μ V} {K : Set X}
    (c : ContMDiff P S ∞ w.uncurry) (k : IsCompact K)
    (z : ∀ s, ∀ y ∉ K, w s y = 0)
    (l : ContDiff ℝ ∞ a) (e : ∀ s, ⇑((form μ V).j (a s)) =ᵐ[μ] w s)
    (j : ∀ᵐ y ∂μ, y ∈ K → (form μ V).j v y = f y) :
    (form μ V).timeTest a t v =
      ∫ y, (dt w t y + laplace V A (w t) y) * f y ∂μ := by
  let R := form μ V
  have b : CMDiff ∞ (w t) := fun y => (c (t,y)).comp y
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have p : tsupport (w t) ⊆ K :=
    closure_minimal (fun y hy => by_contra fun m => hy (z _ y m)) k.isClosed
  have r : HasCompactSupport (w t) := k.of_isClosed_subset (isClosed_tsupport _) p
  have h := form_path_deriv c k z l e t
  have m := (Lp.memLp (R.j v)).integrable_mul (Lp.memLp (R.j (deriv a t)))
  have n := (laplace_mem V A B b r).integrable_mul (Lp.memLp (R.j v))
  rw [FormData.timeTest_apply,FormData.mass_eq,(hV).symm,by_parts V A B b r (e t),
    sub_neg_eq_add]
  refine (integral_add m n).symm.trans ?_
  simp only [Pi.mul_apply,R]
  apply integral_congr_ae
  filter_upwards [h,j] with y hy hz
  rw [hy,add_mul,mul_comm _ (dt w t y)]
  by_cases i : y ∈ K
  · rw [hz i]
  have d : dt w t y = 0 := by
    unfold dt
    simp_rw [z _ y i]
    exact deriv_const _ _
  rw [laplace_off V A (mt (@p y) i),d,zero_mul,zero_mul]

end VectorForm
end
end LiYau
