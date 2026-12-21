/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import LeanPool.LiYau.Levi.Fixed
public import LeanPool.LiYau.Rotation.Flow

/-! # Bounded products of infinitesimal actions -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {ι : Type*} {A : ι → E →L[ℝ] E} {B : ι → F →L[ℝ] F}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : CompleteSpace F := FiniteDimensional.completeSpace ℝ F

open Metric
/-- Multiply the operator exponentials specified by the list of scaled generators. -/
def word (A : ι → E →L[ℝ] E) (l : List (ℝ × ι)) : Op :=
  (l.map fun p => exp (p.1 • A p.2)).prod

/-- A uniform positive bound on the operator norms of all exponential words. -/
def Bounded (A : ι → E →L[ℝ] E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l, ‖word A l‖ ≤ C

/-- Reverse an exponential word and negate each generator time. -/
def rev (l : List (ℝ × ι)) := l.reverse.map fun p => (-p.1,p.2)

section
omit [FiniteDimensional ℝ E]

@[simp] theorem word_nil (A : ι → E →L[ℝ] E) : word A [] = 1 := rfl
@[simp] theorem word_cons (A : ι → E →L[ℝ] E) (t : ℝ) (i : ι) (l : List (ℝ × ι)) :
    word A ((t,i)::l) = exp (t • A i) * word A l := rfl

theorem word_append (A : ι → E →L[ℝ] E) (l k : List (ℝ × ι)) :
    word A (l++k) = word A l * word A k := by simp [word]

@[simp] theorem rev_cons (t : ℝ) (i : ι) (l : List (ℝ × ι)) :
    rev ((t,i)::l) = rev l ++ [(-t,i)] := by simp [rev]

@[simp] theorem rev_rev (l : List (ℝ × ι)) : rev (rev l) = l := by
  simp [rev,List.map_reverse,Function.comp_def]

end

theorem word_inv (A : ι → E →L[ℝ] E) (l : List (ℝ × ι)) :
    word A (rev l) * word A l = 1 := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  induction l with
  | nil => simp [rev]
  | cons p l ih =>
    obtain ⟨t,i⟩ := p
    rw [rev_cons,word_append,word_cons,word_nil,mul_one,word_cons,mul_assoc,
      ← mul_assoc (exp _),neg_smul,← exp_add_of_commute (Commute.neg_left (Commute.refl (t • A i))),
      neg_add_cancel,exp_zero,one_mul,ih]

private theorem close_apply {D : Type*} [TopologicalSpace D] {s : Set D} {x : D}
    {p : D → Prop} (h : ∀ a ∈ s, p a) (c : IsClosed {a | p a}) (j : x ∈ closure s) : p x :=
  closure_minimal (show s ⊆ {a | p a} from fun a => h a) c j

theorem Bounded.fixedPoint (h : Bounded A) {D : Set E} (d : IsClosed D) (c : Convex ℝ D)
    (p : D.Nonempty) (k : ∀ i, ∀ t : ℝ, MapsTo (exp (t • A i) : Op) D D) :
    ∃ x ∈ D, ∀ i, A i x = 0 := by
  obtain ⟨C,j,h⟩ := h
  let : ProperSpace (Op) := FiniteDimensional.proper ℝ (Op)
  let S := closure (range (word A))
  have s : IsCompact S := (isCompact_closedBall (0:Op) C).of_isClosed_subset isClosed_closure
    (closure_minimal (by rintro _ ⟨l,rfl⟩; simpa using h l) Metric.isClosed_closedBall)
  have m (a) (ha : a ∈ S) (b) (hb : b ∈ S) : a*b ∈ S := by
    refine close_apply (p:=fun x => x*b ∈ S) (fun u i => ?_)
      (isClosed_closure.preimage (continuous_mul_const b)) ha
    obtain ⟨l,rfl⟩ := i
    exact map_mem_closure (continuous_const.mul continuous_id) hb
      (by rintro _ ⟨n,rfl⟩;exact ⟨l++n,word_append _ _ _⟩)
  have u (a) (ha : a ∈ S) : Function.Injective a := by
    intro x y e
    have r : ‖x-y‖ ≤ C*‖a (x-y)‖ := by
      refine close_apply (p:=fun z : Op => ‖x-y‖ ≤ C*‖z (x-y)‖) ?_
        (isClosed_le continuous_const (by fun_prop)) ha
      rintro _ ⟨l,rfl⟩
      have q := (word A (rev l)).le_opNorm (word A l (x-y))
      change ‖(word A (rev l) * word A l) (x-y)‖ ≤ _ at q
      rw [word_inv] at q
      exact q.trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))
    simpa [map_sub,e,sub_eq_zero] using r
  have b (a) (ha : a ∈ S) : MapsTo a D D := by
    intro x hx
    refine close_apply (p:=fun z : Op => z x ∈ D) ?_ (d.preimage (by fun_prop)) ha
    rintro _ ⟨l,rfl⟩
    induction l with
    | nil => exact hx
    | cons o l ih => exact k o.2 o.1 ih
  obtain ⟨x,hx,v⟩ := fixed s (subset_closure ⟨[],rfl⟩) m u d c p b
  refine ⟨x,hx,fun i => ?_⟩
  have l (t : ℝ) : exp (t • A i) x = x :=
    v _ (subset_closure ⟨[(t,i)],by simp⟩)
  have z := (Rotation.exp_line (A i) x 0).unique
    ((hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq (Eventually.of_forall l))
  simpa using! z

theorem Bounded.reduce (h : Bounded A) (U : Submodule ℝ E)
    (b : ∀ i, Rotation.Preserves (A i) U) {x : E} (j : ∀ i, A i x ∈ U) :
    ∃ y, y-x ∈ U ∧ ∀ i, A i y = 0 := by
  let D := {y : E | y-x ∈ U}
  have d : IsClosed D := U.isClosed_of_finiteDimensional.preimage (continuous_sub_right x)
  have c : Convex ℝ D := by
    intro u i v k a b _ _ l
    change a • u + b • v - x ∈ U
    convert U.add_mem (U.smul_mem a (show u-x ∈ U from i))
      (U.smul_mem b (show v-x ∈ U from k)) using 1
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,l,one_smul]
  refine h.fixedPoint d c ⟨x,by simp [D]⟩ (fun i t y k => ?_)
  have p := (b i).flow t _ k
  rw [map_sub] at p
  simpa only [sub_add_sub_cancel] using! U.add_mem p (Rotation.flow_fixed (b i) (j i) t)

end
end LiYau.Levi
