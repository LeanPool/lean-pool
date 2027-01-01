/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Gamma
public import LeanPool.LiYau.Lie.GammaSmooth

/-! # Local identification and the smooth dual lower bound -/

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
  [μ.Regular] (D : HasAdjoints μ V)
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D


open FormData.IsDirichlet.HorizontalForm (smooth_bump)

theorem gamma_compact (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    (hV).localGamma dV f =ᵐ[μ] horizontalPair V f f := by
  obtain ⟨a,r⟩ := smooth_mem μ V c k
  have e : ⇑((form μ V).j a) =ᵐ[μ] f := r none
  refine ((hV).localGamma_global dV e).trans ?_
  have t (j : ι) : ⇑(read μ V (some j) a) =ᵐ[μ] horizontal (V j) f := r _
  filter_upwards [gamma D a,ae_all_iff.mpr t] with x hx hy
  rw [hx]
  exact Finset.sum_congr rfl fun j _ => by rw [hy,sq]

theorem gamma_smooth (c : CMDiff ∞ f) :
    (hV).localGamma dV f =ᵐ[μ] horizontalPair V f f := by
  have q (n : ℕ) : ∀ᵐ x ∂μ, x ∈ compactCovering X n → (hV).localGamma dV f x
    = horizontalPair V f f x := by
    obtain ⟨g,U,i,k,o,p,j⟩ := smooth_bump I (isCompact_compactCovering X n)
    have e : EqOn f (g*f) U := by
      intro x hx
      rw [Pi.mul_apply,show g x = 1 from j hx,one_mul]
    have l := (hV).localGamma_local dV o (f:=f) (g:=g*f) (c:=0)
      (Eventually.of_forall fun x hx => by rw [e hx,add_zero])
    filter_upwards [(ae_restrict_iff' o.measurableSet).mp l,gamma_compact D (i.mul c) k.mul_right]
      with x hx hy hz
    rw [hx (p hz),hy]
    have a : f =ᶠ[𝓝 x] g*f := Filter.mem_of_superset (o.mem_nhds (p hz)) (fun _ hw => e hw)
    simp only [horizontalPair,horizontal_congr _ a]
  filter_upwards [ae_all_iff.mpr q] with x hx
  obtain ⟨n,hn⟩ :=
    mem_iUnion.mp (show x ∈ ⋃ n, compactCovering X n by rw [iUnion_compactCovering];trivial)
  exact hx n hn

theorem smooth_admissible (u : CMDiff ∞ f) (q : ∀ y, horizontalPair V f f y ≤ 1) :
    (hV).Admissible dV f := by
  refine ⟨u.continuous,?_,(gamma_smooth D u).mono fun x hx => hx.trans_le (q x)⟩
  intro x _
  obtain ⟨φ,U,c,k,o,j,l⟩ := smooth_bump I (isCompact_singleton (x:=x))
  obtain ⟨a,e⟩ := smooth_mem μ V (c.mul u) k.mul_right
  refine ⟨U,o,j (mem_singleton _),a,?_⟩
  have p : ⇑((form μ V).j a) =ᵐ[μ] φ*f := e none
  filter_upwards [p] with y hy hz
  rw [hy,Pi.mul_apply,show φ y = 1 from l hz,one_mul]

end VectorForm
end
end LiYau
