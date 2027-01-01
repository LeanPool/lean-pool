/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Induction

/-! # The scale-uniform Euclidean estimate at arbitrary bracket rank -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

local notation "Z" => (Axis ι N → ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E} {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → Axis ι N → ℝ}

variable {f : F → F} {y : F}

variable (h : ScaledMap U fields φ 1) (e : φ 0 = 0)
local notation "P" => F × ℝ

variable {G H : F × ℝ → E → F} {m : ℕ}

local notation "Ψ" => series V φ id N
variable (b : ∀ x, BracketRank U x)

theorem interior (r : BracketRank V y) {A : ι → F → ℝ}
    (d : ∀ i, ContDiff ℝ ∞ (A i)) : InteriorAt V A y := by
  obtain ⟨w,j⟩ := r
  let n := Finset.univ.sup (fun i => (w i).length)
  have l (i) : (w i).length ≤ n := Finset.le_sup (f:=fun i => (w i).length) (Finset.mem_univ _)
  change LinearIndependent ℝ (fun i => coordinateWord V (w i) y) at j
  obtain ⟨S,inst,U,φ,b,h,e⟩ := model ι n
  let ψ := series V φ id n
  have c := smooth_series V h.smooth.contDiff (f:=id) contDiff_id n
  have g := expansion h e b V (m:=n) (by omega)
  choose R t q using fun i => field_error h (m:=n) le_rfl g i
  refine Varying.approximate (R:=fun p i => R i p) c t ?_ w (fun i => (l i).trans (Nat.le_succ n))
    (j.span_eq_top_of_card_eq_finrank' (by simp)) (b 0) (series_origin e V id n) d
  intro p i z
  have a := q i p z
  simp only [along,fderiv_id,ContinuousLinearMap.id_apply,horizontal] at a
  rw [← a,add_comm]
  exact sub_add_cancel _ _

theorem orders (r : ∀ x, BracketRank V x) {A : ι → F → ℝ} (d : ∀ i, ContDiff ℝ ∞ (A i)) :
    DGOrders V A :=
  dg_orders (fun x => interior (r x) d)

theorem dg08 (F ι : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Fintype ι] : DG08 F ι :=
  fun _ V _ r => orders r.rank (euclideanCorrection_smooth V)

end
end LiYau.Signature
