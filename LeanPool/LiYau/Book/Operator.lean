/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Residual
public import LeanPool.LiYau.Book.Dirichlet
public import LeanPool.LiYau.Form.HeatUniqueness

/-! # The reflected rows solve the operator evolution of the closed form -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

theorem row_operator (p : 2 ≤ N) (h : 0 < t) (x : Point N d) :
    (form N d).HasOperator (row t x) (-((dt_mem p h x).toLp _)) := by
  obtain ⟨w,j,e⟩ := row_domain p h x
  refine ⟨w,j,?_⟩
  let D := form N d
  let y := (dt_mem p h x).toLp _
  have E (a : Space N d) (m : a.val ∈ core N d) :
      D.energy w a = inner ℝ (-y) (D.j a) := by
    obtain ⟨f,⟨K,l⟩,k,(r : ⇑(D.j a) =ᵐ[μ N d] f),
      (s : ⇑(slopeL N d a) =ᵐ[μ N d] grad f)⟩ := m
    rw [inner_neg_left]
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm,show D.energy w a = _ from pairing w a,L2.inner_def,L2.inner_def,
      ← integral_add (L2.integrable_inner (𝕜 := ℝ) y (D.j a))
        (L2.integrable_inner (𝕜 := ℝ) (slopeL N d w) (slopeL N d a))]
    refine Eq.trans ?_ (weak_equation p h x l k)
    apply integral_congr_ae
    have dty : ⇑y =ᵐ[μ N d] dt t x := (dt_mem p h x).coeFn_toLp
    filter_upwards [dty,r,s,e] with z hz hr hs he
    rw [hz,hr,hs,he,Real.inner_apply,errorTerm]
  intro a
  obtain ⟨u,m,l⟩ := seq a
  apply tendsto_nhds_unique_of_eventuallyEq (((D.energy w).continuous.tendsto a).comp l)
    ((tendsto_const_nhds (x := -y)).inner ((D.j.continuous.tendsto a).comp l))
  exact Eventually.of_forall fun n => E (u n) (m n)

theorem evolve [NeZero N] (p : 2 ≤ N) (a : 0 < s) (b : 0 < t) (x : Point N d) :
    (dirichlet N d).heat t (row s x) = row (s+t) x := by
  have l : s < s+t := by linarith
  have e := (dirichlet N d).strong_unique (u := fun r => row r x) l
    (fun r hr => (row_derivative p (a.trans_le hr.1) x).continuousAt.continuousWithinAt)
    (fun r hr => ⟨_,row_operator p (a.trans hr.1) x,by
      rw [neg_neg];exact row_derivative p (a.trans hr.1) x⟩)
  rwa [add_sub_cancel_left] at e

end
end LiYau.Book
