/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutRow
public import LeanPool.LiYau.Form.Elliptic

/-! # Testing a local elliptic chain against a truncated heat row -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
namespace Kernel
variable (K : h.Kernel p)
variable {r t : ℝ} {o x : X} {U : Set X} {a : ℕ → F} {χ g : X → ℝ}
  {B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- Pair the chosen member of the form chain with the transformed row at squared time. -/
def chainRow (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (a : ℕ → F) (i : ℕ) (s : ℝ) (x : X) :=
  inner ℝ (D.j (a i)) (B (K.row (s^2) x))

include K in
theorem chainRow_deriv (q : h.SpatialCut d o r M χ g) (R : RowBound p)
    (e : ∀ u, ⇑(B u) =ᵐ[μ] fun x => χ x * u x)
    (P : a ∈ D.chains U) (j : tsupport χ ⊆ U)
    (ht : 0 < t) (x : X) (i : ℕ) :
    ∃ w : Lp ℝ 2 μ, (⇑w =ᵐ[μ] fun y =>
      p (t^2) x y * g y + 2*h.localBilin d χ (p (t^2) x) y) ∧
      HasDerivAt (fun s => K.chainRow h B a i s x)
        (2*t*(K.chainRow h B a (i+1) t x - inner ℝ (D.j (a i)) w)) t := by
  have ht' : 0 < t^2 := by positivity
  obtain ⟨b,v,ea,ev,u,eu,H⟩ := K.cut_row_laplacian h d q R ht' x
  have I := h.injective eu
  subst u
  have E : D.j b = B (K.row (t^2) x) := by
    apply Lp.ext
    filter_upwards [ea,e _,K.row_ae ht' x] with y hy hy' hy''
    rw [hy,hy',hy'']
  have T : D.Test U b := by
    refine ⟨tsupport χ,q.compact,j,?_⟩
    filter_upwards [ea] with y hy hy'
    rw [hy,image_eq_zero_of_notMem_tsupport hy',zero_mul]
  have F := P i b T
  rw [h.symm,H,inner_neg_left] at F
  change inner ℝ (D.j b) (D.j (a (i+1))) + _ = 0 at F
  rw [E,← real_inner_comm (B _),← real_inner_comm v,← sub_eq_add_neg,sub_eq_zero] at F
  refine ⟨v - B (D.j (K.formRow 1 (t^2) x)),?_,?_⟩
  · filter_upwards [Lp.coeFn_sub v (B (D.j (K.formRow 1 (t^2) x))),ev,
      e (D.j (K.formRow 1 (t^2) x))] with y hy hy' hy''
    rw [hy,Pi.sub_apply,hy',hy'']
    ring
  have a' := (hasDerivAt_const (t^2) (D.j (a i))).inner ℝ
    (B.hasFDerivAt.comp_hasDerivAt (t^2) (K.row_derivative ht' x))
  rw [inner_zero_left,add_zero] at a'
  unfold chainRow
  rw [inner_sub_right,F,sub_sub_cancel,mul_comm]
  have derivativeSquare : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  simpa [Function.comp_def] using a'.comp_of_eq t derivativeSquare rfl

end Kernel
end
end LiYau.FormData.IsDirichlet
