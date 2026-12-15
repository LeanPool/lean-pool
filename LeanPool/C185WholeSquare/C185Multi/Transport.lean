/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Information

/-!
# Transport in multi
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Fine
namespace C185Multi
variable {X Y Z A Ω : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [MeasurableSpace Ω]
/-- The point-mass kernel that sends x to d x. -/
def delta (d : X → Y) (x : X) (y : Y) : ℝ := by classical exact if d x=y then 1 else 0
/-- Push a real-valued mass function forward along a deterministic map. -/
def push (d : X → Y) (u : X → ℝ) := runK u (delta d)
/-- Joint mass obtained by multiplying the input mass by its conditional sample kernel. -/
def lift (u : X → ℝ) (K : X → A → ℝ) (p : X × A) := u p.1*K p.1 p.2
omit [Fintype X] in
theorem delta_rows (d : X → Y) : Rows (delta d) := by
  classical
  intro x; constructor
  · intro y; unfold delta; split <;> norm_num
  · simp [delta]
omit [Fintype Y] in
private theorem push_eq [DecidableEq Y] (d : X → Y) (u : X → ℝ) (y : Y) :
    push d u y = ∑ x, if d x=y then u x else 0 := by
  classical
  simp [push,runK,delta,mul_ite]
omit [Fintype X] [Fintype Y] in
theorem push_contract [Finite X] [Finite Y] (d : X → Y) (u v : X → ℝ) :
    C185Poisson.tv (push d u) (push d v) ≤ C185Poisson.tv u v := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact contraction (delta_rows _) ((hasSum_fintype _).summable) ((hasSum_fintype _).summable)
omit [Fintype X] [Fintype Y] in
theorem push_observe [Finite X] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X)
    (hf : ∀ x, MeasurableSet (f ⁻¹' {x})) (d : X → Y) :
    push d (law P f) = law P (d ∘ f) := by
  classical
  let _ := Fintype.ofFinite X
  funext y
  let T := Finset.univ.filter fun x => d x=y
  have eq : (d ∘ f) ⁻¹' {y} = f ⁻¹' (↑T : Set _) := by ext; simp [T]
  rw [push_eq,law,eq,← sum_measureReal_preimage_singleton T (fun x _ => hf x)]
  simp [T,Finset.sum_filter,law]
omit [Fintype X] [Fintype Y] [Fintype A] in
theorem push_after_lift [Finite X] [Finite A] (d : X → Y) (u : X → ℝ) (K : Y → A → ℝ) :
    push (fun z : X × A => (d z.1,z.2)) (lift u (K ∘ d)) = lift (push d u) K := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite A
  funext p; rcases p with ⟨y,a⟩
  rw [push_eq,lift,push_eq,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  by_cases h : d x=y
  · simp [lift,h]
  · simp [h]
/-- Draw an auxiliary value from the kernel and map the input and draw to the output. -/
def draw (f : X × A → Z) (K : X → A → ℝ) (x : X) (z : Z) :=
  ∑ a, K x a * delta f (x,a) z
omit [Fintype X] in
theorem draw_rows (f : X × A → Z) {K : X → A → ℝ} (h : Rows K) : Rows (draw f K) := by
  intro x
  exact compose_rows (K := fun _ : Unit => K x) (L := fun a => delta f (x,a))
    (fun _ => h x) (fun a => delta_rows f (x,a)) ()
omit [Fintype X] [Fintype Z] in
theorem draw_action [Finite X] (f : X × A → Z) (u : X → ℝ) (K : X → A → ℝ) :
    runK u (draw f K) = push f (lift u K) := by
  let _ := Fintype.ofFinite X
  funext z
  simp [push,runK,tsum_fintype,Fintype.sum_prod_type,draw,Finset.mul_sum,lift,mul_assoc]
end C185Multi
