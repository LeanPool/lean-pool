/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LargeCut
public import LeanPool.LiYau.Form.KernelPair

/-! # The product of a spatial cutoff and a heat kernel row -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable {χ g : X → ℝ} {M r : ℝ} {z : X}

theorem SpatialCut.multiplier (q : h.SpatialCut d z r M χ g) :
    ∃ B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ u, ⇑(B u) =ᵐ[μ] fun x => χ x * u x := by
  have b (x : X) : |χ x| ≤ 1 := by rw [abs_of_nonneg (q.range x).1]; exact (q.range x).2
  have p (u : Lp ℝ 2 μ) := mul_mem_L2 q.cont.measurable.aestronglyMeasurable
    (Eventually.of_forall b) (Lp.memLp u)
  let A (u : Lp ℝ 2 μ) := (p u).toLp _
  have E (u : Lp ℝ 2 μ) : ⇑(A u) =ᵐ[μ] fun x => χ x * u x := (p u).coeFn_toLp
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := A
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [E (u+v),E u,E v,Lp.coeFn_add u v,Lp.coeFn_add (A u) (A v)]
        with x a i j e k
      rw [a,k,Pi.add_apply,i,j,e,Pi.add_apply,mul_add]
    map_smul' := by
      intro t u
      apply Lp.ext
      filter_upwards [E (t • u),E u,Lp.coeFn_smul t u,Lp.coeFn_smul t (A u)] with x a i j e
      simp [a,e,i,j,mul_left_comm] }
  refine ⟨L.mkContinuous 1 ?_,E⟩
  intro u
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [E u] with x hx
  change ‖A u x‖ ≤ _
  rw [hx,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (b x)

namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p) {t : ℝ}

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem row_laplacian (ht : 0 < t) (x : X) :
    D.Laplacian (p t x) ⇑(D.j (K.formRow 1 t x)) := by
  refine ⟨K.formRow 0 t x,_,?_,EventuallyEq.rfl,?_⟩
  · rw [K.j_formRow 0 ht]
    simpa [rowD] using K.row_ae ht x
  · rw [K.j_formRow 0 ht,K.j_formRow 1 ht]
    exact K.rowD_operator 0 ht x

theorem cut_row_laplacian (q : h.SpatialCut d z r M χ g) (R : RowBound p)
    (ht : 0 < t) (x : X) :
    D.Laplacian (fun y => χ y * p t x y) (fun y =>
      χ y * D.j (K.formRow 1 t x) y + p t x y * g y + 2*h.localBilin d χ (p t x) y) := by
  obtain ⟨N,b⟩ := R t ht x
  exact h.laplacian_product d q.lap (K.row_laplacian h ht x)
    (M := 1) (fun y => by rw [abs_of_nonneg (q.range y).1]; exact (q.range y).2)
    (N := N) (fun y => by rw [abs_of_pos (K.pos _ ht x y)]; exact b y) q.grad
end Kernel
end
end LiYau.FormData.IsDirichlet
