/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import LeanPool.LiYau.Levi.Slice
public import LeanPool.LiYau.Growth.Detector

/-! # Boundedness on invariant subquotients and restrictions -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {S T : Submodule ℝ E} {p : E →L[ℝ] F} {s : F →L[ℝ] E}
variable {A : G →L[ℝ] E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
open LiYau.Rotation

/-- The operator family preserves each submodule of the proposed splitting. -/
structure Block (A : G →L[ℝ] E →L[ℝ] E) (S T : Submodule ℝ E) : Prop where
  upper : ∀ i, Preserves (A i) S
  lower : ∀ i, Preserves (A i) T
  bound : ∀ w ∈ S, ∃ C, ∀ l, ‖T.mkQ (word A l w)‖ ≤ C

omit [FiniteDimensional ℝ G]

theorem stable_word (a : ∀ x, Preserves (A x) S) (l : List (ℝ × G)) :
    Preserves (word A l) S := by
  induction l with
  | nil => exact fun _ j => j
  | cons o l ih => exact fun _ j => (a o.2).flow o.1 _ (ih _ j)

theorem slice_word (h : Slice S T p s) (a : ∀ x, Preserves (A x) S)
    (b : ∀ x, Preserves (A x) T) (l : List (ℝ × G)) {w : E} (j : w ∈ S) :
    word (action A p s) l (p w) = p (word A l w) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨t,i⟩ := o
    let x := word A l w
    change exp (t • action A p s i) (word (action A p s) l (p w)) = p (exp (t • A i) x)
    rw [ih]
    have z := exp_unique (A:=action A p s i) (f:=fun r => p (exp (r • A i) x)) (fun r => by
      rw [h.project (b i) ((a i).flow r _ (stable_word a l _ j))]
      exact p.hasFDerivAt.comp_hasDerivAt r (exp_deriv (A i) x r)) t
    simpa [x] using! z.symm

theorem Block.slice (a : Block A S T) (h : Slice S T p s) : Bounded (action A p s) := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let : IsClosed (T : Set E) := T.isClosed_of_finiteDimensional
  let q := (T.liftQ p.toLinearMap (show T ≤ p.toLinearMap.ker from h.kills)).toContinuousLinearMap
  have b (x) : ∃ C : ℝ, ∀ l, ‖word (action A p s) l x‖ ≤ C := by
    obtain ⟨C,j⟩ := a.bound _ (h.into x)
    refine ⟨‖q‖*C,fun l => ?_⟩
    rw [← h.cancel x,slice_word h a.upper a.lower l (h.into x)]
    exact (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (j l) (norm_nonneg _))
  obtain ⟨C,c⟩ := banach_steinhaus b
  exact ⟨|C|+1,by positivity,fun l => (c l).trans (by linarith [le_abs_self C])⟩

theorem restrict_bound {ι : Type*} {f : ι → E} {U : Submodule ℝ E}
    (j : ∀ i, f i ∈ U) (b : ∃ C, ∀ i, ‖T.mkQ (f i)‖ ≤ C) :
    ∃ B, ∀ i, ‖(U ⊓ T).mkQ (f i)‖ ≤ B := by
  have k (D : Submodule ℝ E) (e : U ⊓ T ≤ D) (q : ∃ C, ∀ i, ‖D.mkQ (f i)‖ ≤ C)
      (v : E) (y : v ∉ D) :
      ∃ g : E →L[ℝ] ℝ, g v ≠ 0 ∧ (∀ w ∈ U ⊓ T, g w = 0) ∧ ∃ C, ∀ i, ‖g (f i)‖ ≤ C := by
    let : IsClosed (D : Set E) := D.isClosed_of_finiteDimensional
    have m := mt (Submodule.Quotient.mk_eq_zero D).mp y
    obtain ⟨g,_,z⟩ := exists_dual_vector ℝ (D.mkQ v) (norm_ne_zero_iff.mpr m)
    obtain ⟨C,c⟩ := q
    refine ⟨g.comp D.mkQ.toContinuousLinearMap,?_,fun w i => ?_,‖g‖*C,fun i =>
      (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (c i) (norm_nonneg _))⟩
    · exact z.symm ▸ norm_ne_zero_iff.mpr m
    · change g (D.mkQ w) = 0
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero D).mpr (e i),map_zero]
  apply Growth.modulo
  intro v n
  by_cases a : v ∈ U
  · exact k T inf_le_right b v (fun z => n ⟨a,z⟩)
  exact k U inf_le_left ⟨0,fun i => by
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr (j i),norm_zero]⟩ v a


theorem Block.restrict (a : Block A S T) {U : Submodule ℝ E} (u : ∀ i, Preserves (A i) U) :
    Block A (U ⊓ S) (U ⊓ T) := by
  refine ⟨fun i x j => ⟨u i x j.1,a.upper i x j.2⟩,
    fun i x j => ⟨u i x j.1,a.lower i x j.2⟩,fun w j => ?_⟩
  exact restrict_bound (fun l => stable_word u l w j.1) (a.bound w j.2)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [FiniteDimensional ℝ E] in
theorem word_comp (f : D →L[ℝ] G) (l : List (ℝ × D)) :
    word (A.comp f) l = word A (l.map (Prod.map id f)) := by
  simp [word,Function.comp_def]

omit [FiniteDimensional ℝ E] in
theorem Block.comp (h : Block A S T) (f : D →L[ℝ] G) : Block (A.comp f) S T := by
  refine ⟨fun i => h.upper (f i),fun i => h.lower (f i),fun w j => ?_⟩
  obtain ⟨C,c⟩ := h.bound w j
  exact ⟨C,fun l => by rw [word_comp]; exact c _⟩

end
end LiYau.Levi
