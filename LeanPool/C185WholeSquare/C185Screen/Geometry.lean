/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Window

/-!
# Screening geometry

Show the splice preserves the exterior and exchanges the omitted letter.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
variable {I : Type*} (p : Fin 42 ↪ I)
/-- Sites off the path together with its two endpoints. -/
def Protected (i : I) : Prop := ∀ j : Fin 42, p j = i → j.val=0 ∨ j.val=41
/-- The statistic is determined by the protected sites. -/
def Exterior {V : Type*} (v : (I → ℝ) → V) := ∀ x y, (∀ i, Protected p i → x i=y i) → v x=v y
theorem splice_exterior {V : Type*} (v : (I → ℝ) → V) (hv : Exterior p v)
    (t : Fin 10 × Fin 10) (z : Pair I) : v (changePair p t z).1 = v z.1 := by
  classical
  apply hv; intro i hi
  have h : ¬inside p (cut false t.1) (cut true t.2) i := by
    rintro ⟨j,hj,h1,h2⟩; specialize hi j hj
    simp [cut,offset] at h1 h2; omega
  simp [changePair,splice,h]
theorem splice_center (s : ℝ) (t : Fin 10 × Fin 10) (z : Pair I) :
    letter p s (changePair p t z).1 20 = letter p s z.2 20 := by
  classical
  have h (e : ℕ) (he : e=20 ∨ e=21) : inside p (cut false t.1) (cut true t.2) (p (ix e)) := by
    refine ⟨ix e,rfl,?_⟩; simp [cut,offset,ix]; omega
  simp [letter,changePair,splice,h 20 (Or.inl rfl),h 21 (Or.inr rfl)]
theorem measurable_letter (s : ℝ) (e : ℕ) : Measurable (fun x => letter p s x e) := by
  unfold letter C185Square.code
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    measurable_const measurable_const
theorem measurable_buf (s : ℝ) : Measurable (buf p s) :=
  Measurable.of_eval fun b => Measurable.of_eval fun j => measurable_letter p s (offset b+j.val)
theorem measurable_piece (s : ℝ) (t : Fin 10 × Fin 10) : MeasurableSet (piece p s t) := by
  classical
  have okM (b : Bool) (j : Fin 10) : MeasurableSet {z | safe (side p b) s z j} := by
    simp only [safe,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter; intro _
    exact (measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le measurable_const (by fun_prop))
  let F (b : Bool) (z : Pair I) (j : Fin 10) := decide (safe (side p b) s z j)
  have hF (b : Bool) : Measurable (F b) := by
    apply Measurable.of_eval; intro j
    have eq : (fun z => F b z j) = (fun z => if safe (side p b) s z j then true else false) := by
      funext z
      by_cases h : safe (side p b) s z j <;> simp [F, h]
    rw [eq]; exact Measurable.ite (okM b j) measurable_const measurable_const
  let D (a : Fin 10) := {y : Fin 10 → Bool | chosen {j | y j=true}=some a}
  have eq : piece p s t = (F false ⁻¹' D t.1) ∩ (F true ⁻¹' D t.2) := by
    ext z; simp [F,D,piece,ok]
  rw [eq]
  exact (hF false (Set.to_countable _).measurableSet).inter
    (hF true (Set.to_countable _).measurableSet)
theorem no_piece (s : ℝ) : (⋃ t, piece p s t)ᶜ ⊆
    {z | ¬∃ j, safe (side p false) s z j} ∪ {z | ¬∃ j, safe (side p true) s z j} := by
  classical
  intro z hz; by_contra! H
  have hL : (ok p s z false).Nonempty := not_not.mp (fun h => H (Or.inl (fun j hj => h ⟨j,hj⟩)))
  have hR : (ok p s z true).Nonempty := not_not.mp (fun h => H (Or.inr (fun j hj => h ⟨j,hj⟩)))
  exact hz (mem_iUnion.mpr ⟨(hL.choose,hR.choose),by simp [piece,chosen,hL,hR]⟩)
end C185Screen
