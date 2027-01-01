/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.CD.Quantity
public import LeanPool.LiYau.CD.Maximum
public import LeanPool.LiYau.BG.Poincare

/-! # The two-gradient Baudoin–Garofalo bound on compact spaces -/

@[expose] public section

open Set Filter Topology Real
open scoped Manifold ContDiff
namespace LiYau.Curvature
noncomputable section
variable {X : Type*} [MetricSpace X]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I ∞ X]
local notation "Fn" => X → ℝ
variable {J : Set ℝ} {u g : ℝ → X → ℝ} {s t a b N R c κ ρ : ℝ} {x : X}

namespace Calculus
variable {D : Calculus I X}



theorem LogHeat.joint (h : D.LogHeat J g) (o : IsOpen J) (i : Icc a t ⊆ J)
    (b R c : ℝ) :
    ContinuousOn (D.quantity g a b R c).uncurry (Icc a t ×ˢ univ) := by
  rintro ⟨s,x⟩ hs
  have j := i hs.1
  have a₁ : ContinuousAt (fun z : ℝ × X => (z.1-a)^2) (s,x) := by fun_prop
  have a₂ : ContinuousAt (fun z : ℝ × X => c*(z.1-a)^3) (s,x) := by fun_prop
  have a₃ : ContinuousAt (fun z : ℝ × X => -timeWeight b R (z.1-a)) (s,x) := by
    unfold timeWeight; fun_prop
  exact (((a₁.mul (D.G_smooth o h.1 s j x).continuousAt).add
    (a₂.mul (D.Z_smooth o h.1 s j x).continuousAt)).add
    (a₃.mul (h.1.time s j x).continuousAt)).continuousWithinAt

variable [CompactSpace X]
theorem LogHeat.window (h : D.LogHeat J g) (o : IsOpen J) (u : D.Commutes)
    (cd : D.CD R ρ κ N) (n : 0 < N) (p : 0 < c) (j : b = 1 + κ / c) (k : 3 * c = 2 * ρ)
    (l : Icc a t ⊆ J) (i : a < t) (x : X) :
    D.quantity g a b R c t x ≤ loss b N R (t-a) := by
  have f (s) (z : s ∈ Ioc a t) := l (Ioc_subset_Icc_self z)
  exact maximum_bound (D:=D) (g:=g) (h.joint o l b R c)
    (fun s z => h.space o (f s z) _ _ _ _) (fun s z => h.1.slice (f s z))
    (by simp [quantity,timeWeight]) (fun s z => h.bound o u cd n p j k (f s z) z.1) i x

open FormData.IsDirichlet.Kernel.BG

theorem LogHeat.estimate (h : D.LogHeat (Ioi 0) g) (u : D.Commutes)
    (cd : D.CD R ρ κ N) (n : 0 < N) (p : 0 < c) (j : b = 1 + κ / c) (k : 3 * c = 2 * ρ)
    (i : 0 < t) (x : X) :
    D.G (g t) (g t) x + c*t * D.Z (g t) (g t) x ≤
      coeff b R t * timeD g t x + errorTerm b N R t := by
  have q : ∀ᶠ a in 𝓝[>] (0:ℝ), D.quantity g a b R c t x ≤ loss b N R (t-a) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds i)] with a ha y
    exact h.window isOpen_Ioi u cd n p j k (fun _ z => mem_Ioi.mpr ((show 0
      < a from ha).trans_le z.1)) y x
  have v : Continuous (fun a => D.quantity g a b R c t x) := by
    simp only [quantity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,timeWeight]
    fun_prop
  have w : Continuous (fun a => loss b N R (t-a)) := by unfold loss;fun_prop
  have y := le_of_tendsto_of_tendsto (v.continuousWithinAt (x:=0) (s:=Ioi 0))
    (w.continuousWithinAt (x:=0) (s:=Ioi 0)) q
  simp only [quantity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_zero,timeWeight,loss] at y
  unfold coeff errorTerm
  field_simp
  apply le_of_mul_le_mul_left _ i
  linarith only [y]

end Calculus
end
end LiYau.Curvature
