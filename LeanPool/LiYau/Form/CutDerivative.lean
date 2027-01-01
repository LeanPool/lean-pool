/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutRow

/-! # The derivative of the localized backward heat pairing -/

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

namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c : ℝ} {U : Set X}
  {B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {f : ℝ → F}

theorem cut_derivative (q : h.SpatialCut d z r M χ g) (R : RowBound p)
    (e : ∀ u, ⇑(B u) =ᵐ[μ] fun x => χ x * u x)
    {J : Set ℝ} (P : D.SmoothPatch J U f) (j : tsupport χ ⊆ U)
    (hs : s ∈ J) (st : s < t) (x : X) :
    ∃ w : Lp ℝ 2 μ, (⇑w =ᵐ[μ] fun y =>
      p (t-s) x y * g y + 2*h.localBilin d χ (p (t-s) x) y) ∧
      HasDerivAt (fun u => inner ℝ (D.j (f u)) (B (K.row (t-u) x)))
        (inner ℝ (D.j (f s)) w) s := by
  have ht := sub_pos.mpr st
  obtain ⟨a,v,ea,ev,u,eu,H⟩ := K.cut_row_laplacian h d q R ht x
  have i := h.injective eu
  subst u
  have E : D.j a = B (K.row (t-s) x) := by
    apply Lp.ext
    filter_upwards [ea,e _,K.row_ae ht x] with y hy hy' hy''
    rw [hy,hy',hy'']
  have T : D.Test U a := by
    refine ⟨tsupport χ,q.compact,j,?_⟩
    filter_upwards [ea] with y hy hy'
    rw [hy,image_eq_zero_of_notMem_tsupport hy',zero_mul]
  have F := (P.2 _ hs).2 a T
  rw [h.symm,H,inner_neg_left] at F
  change inner ℝ (D.j a) (D.j (deriv f s)) + _ = 0 at F
  rw [E,← real_inner_comm (B _),← real_inner_comm v,← sub_eq_add_neg,sub_eq_zero] at F
  refine ⟨v - B (D.j (K.formRow 1 (t-s) x)),?_,?_⟩
  · filter_upwards [Lp.coeFn_sub v (B (D.j (K.formRow 1 (t-s) x))),ev,
      e (D.j (K.formRow 1 (t-s) x))] with y hy hy' hy''
    rw [hy,Pi.sub_apply,hy',hy'']
    ring
  · have l : HasDerivAt (fun u => K.row (t-u) x) (- D.j (K.formRow 1 (t-s) x)) s := by
      simpa [Function.comp_def] using (K.row_derivative ht x).scomp s
        ((hasDerivAt_id' s).const_sub t)
    have w := (D.j.hasFDerivAt.comp_hasDerivAt s (P.1 s).hasDerivAt).inner ℝ
      (B.hasFDerivAt.comp_hasDerivAt s l)
    simp only [Function.comp_apply,map_neg,inner_neg_right] at w
    rw [inner_sub_right,← F,sub_eq_add_neg]
    simpa only [add_comm] using w
end Kernel
end
end LiYau.FormData.IsDirichlet
