/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B167.MarkedKernel

/-! Count one genuine directed internal edge in the original stopped
microscopic race. The record, every hold and the killing exit are
unmodified, and all interior jump counts are exhausted. -/

@[expose] public section
namespace U12B167
open A62U12.Ideal A62U12.Flow MeasureTheory Matrix Set
open A62U12.Path hiding flux
open scoped Matrix.Norms.Operator ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)
local notation "Y" => Inside d

/-- Count occurrences of the specified directed transition along a timed route. -/
def edgeCount (a b : Y) : Y→List (ℝ×Y)→ℕ
  | _,[]=>0
  | x,(_,w)::ls=>(if x=a ∧ w=b then 1 else 0)+edgeCount a b w ls

/-- Matrix retaining only the rate of one designated directed edge. -/
def oneMark (a b : Y) : Mat Y := fun x y=>if x=a ∧ y=b then C.rate a b else 0

/-- Lift a jump-to-state matrix to two layers to mark traversals of the chosen edge. -/
def withMark (a b w : Y) : Mat (Y⊕Y) :=
  marked (jumpTo C d w) (fun x y=>if y=w then oneMark C d a b x y else 0)

/-- Pay zero on the first layer and the supplied terminal payoff on the second. -/
def payoff (v : Y → ℝ) : Y⊕Y→ℝ := Sum.elim (fun _=>0) v

/-- Evaluate a two-layer matrix from the unmarked initial layer against the marked payoff. -/
def scan (x : Y) (v : Y → ℝ) : Mat (Y⊕Y)→L[ℝ]ℝ := LinearMap.toContinuousLinearMap
  {toFun := fun M=>testM M (payoff d v) (Sum.inl x)
   map_add' := by intro A B;simp [testM,add_mul,Finset.sum_add_distrib]
   map_smul' := by intro a A;simp [testM,Finset.mul_sum,mul_assoc,mul_add]}

theorem sum_marked (a b : Y) :
    layer (frozen C d)+(∑ w,withMark C d a b w)=
      marked (killedQ (priorPass C d)) (oneMark C d a b) := by
  rw [←split_killed C d]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [layer, marked, withMark, Matrix.sum_apply, Matrix.fromBlocks]

theorem layer_test_left (t : ℝ) (g : Y ⊕ Y → ℝ) (x : Y) :
    testM (propM (layer (frozen C d)) t) g (Sum.inl x) =
      Real.exp (-exits C x * t) * g (Sum.inl x) := by
  rw [prop_layer, frozen_form]
  simp [layer, testM, diagonal_apply, ite_mul]

theorem layer_test_right (t : ℝ) (g : Y ⊕ Y → ℝ) (x : Y) :
    testM (propM (layer (frozen C d)) t) g (Sum.inr x) =
      Real.exp (-exits C x * t) * g (Sum.inr x) := by
  rw [prop_layer, frozen_form]
  simp [layer, testM, diagonal_apply, ite_mul]

theorem jump_test_left (a b w x : Y) (g : Y ⊕ Y → ℝ) :
    testM (withMark C d a b w) g (Sum.inl x) =
      C.rate x w * g (Sum.inl w) +
        (if x = a ∧ w = b then C.rate x w else 0) * g (Sum.inr w) := by
  simp only [withMark, marked, testM, Fintype.sum_sum_type, Matrix.fromBlocks,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, jumpTo, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  unfold oneMark
  split
  · rename_i h
    rw [h.1, h.2]
  · simp

theorem jump_test_right (a b w x : Y) (g : Y ⊕ Y → ℝ) :
    testM (withMark C d a b w) g (Sum.inr x) = C.rate x w * g (Sum.inr w) := by
  simp [withMark, marked, testM, Fintype.sum_sum_type, Matrix.fromBlocks, jumpTo, ite_mul]

/-- For each literal microscopic trace, the upper-right component
retains its exact original probability density times its count. -/
theorem route_counts (a b x : Y) (r : ℝ) (ls : List (ℝ × Y)) :
    let V:=payoff d (outPay C d (fun _=>1))
    let F:=stratumM (layer (frozen C d)) (withMark C d a b) r ls
    testM F V (Sum.inr x)=silentRoute C d (fun _=>1) r x ls ∧
    testM F V (Sum.inl x)=silentRoute C d (fun _=>1) r x ls*(edgeCount d a b x ls :ℝ) := by
  induction ls generalizing x with
  | nil =>
    simp only [stratumM,layer_test_right,layer_test_left,payoff,Sum.elim_inl,Sum.elim_inr,
      silentRoute,edgeCount,Nat.cast_zero,mul_zero,and_self]
  | cons z ls ih =>
    rcases z with ⟨s,w⟩
    have hh := ih w
    dsimp only at hh ⊢
    simp only [stratumM,test_mul,layer_test_left,layer_test_right,jump_test_left,jump_test_right,
      hh.1,hh.2,silentRoute,edgeCount,Nat.cast_add]
    constructor
    · ring
    · split <;> simp <;> ring

/-- Exit density weighted by the number of traversals of one selected internal edge. -/
def countDensity (a b x : Y) (t : ℝ) : ℝ :=
  scan d x (outPay C d (fun _=>1))
    (propM (marked (killedQ (priorPass C d)) (oneMark C d a b)) t)

theorem exhausted_count_density (a b x : Y) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ n,positiveSimplex n t (fun ls r=>ENNReal.ofReal
      (silentRoute C d (fun _=>1) r x ls*(edgeCount d a b x ls:ℝ))))=
      ENNReal.ofReal (countDensity C d a b x t) := by
  have eq (ls : List (ℝ×Y)) (r : ℝ) :
    scan d x (outPay C d (fun _=>1)) (stratumM (layer (frozen C d)) (withMark C d a b) r ls)=
      silentRoute C d (fun _=>1) r x ls*(edgeCount d a b x ls:ℝ) :=
    (route_counts C d a b x r ls).2
  have pos (ls : List (ℝ×Y)) (r : ℝ) :
      0≤scan d x (outPay C d (fun _=>1))
        (stratumM (layer (frozen C d)) (withMark C d a b) r ls) := by
    rw [eq]
    exact mul_nonneg (silentRoute_nonneg C d (fun _=>zero_le_one) r x ls) (Nat.cast_nonneg _)
  simp_rw [←eq]
  rw [exhausted_positive_test _ _ t ht _ pos,sum_marked]
  rfl

theorem marked_entry (a b x j : Y) (t s : ℝ) :
    (propM (killedQ (priorPass C d)) s*oneMark C d a b*
      propM (killedQ (priorPass C d)) (t-s)) x j=
        liveK C d s x a*C.rate a b*liveK C d (t-s) b j := by
  rw [Matrix.mul_apply]
  have eq (i : Y) :
      (propM (killedQ (priorPass C d)) s*oneMark C d a b) x i=
        if i=b then liveK C d s x a*C.rate a b else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : i=b
    · subst i
      simp [oneMark,mul_ite,liveK]
    · simp [oneMark,h]
  simp [eq,ite_mul,liveK]

theorem count_density_convolution (a b x : Y) (t : ℝ) :
    countDensity C d a b x t =
      ∫ s in 0..t, (liveK C d s x a * C.rate a b) * exitD C d (fun _ => 1) (t - s) b := by
  unfold countDensity
  change testM _ (payoff d (outPay C d (fun _ => 1))) (Sum.inl x) = _
  simp only [testM, Fintype.sum_sum_type, payoff, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, zero_add, marked_duhamel, marked_entry]
  have cont (j : Y) :
    Continuous (fun s => liveK C d s x a * C.rate a b * liveK C d (t - s) b j) :=
    ((live_cont C d x a).mul continuous_const).mul
      ((live_cont C d b j).comp (continuous_const.sub continuous_id))
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [←
    intervalIntegral.integral_finsetSum (f := fun (j : Y) s =>
      liveK C d s x a * C.rate a b * liveK C d (t - s) b j * outPay C d (fun _ => 1) j)
      (fun j _ => ((cont j).mul continuous_const).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  unfold exitD outPay
  simp only [Finset.mul_sum, mul_one, mul_assoc]

theorem count_density_nn (a b x : Y) {t : ℝ} (ht : 0 ≤ t) :
    0≤countDensity C d a b x t := by
  rw [count_density_convolution]
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  have e := (success_le_exit (pointPass C d b) (fun _ _=>1)
    (fun _ _=>⟨zero_le_one,le_rfl⟩) (t-s) (sub_nonneg.mpr hs.2)).1
  rw [←exitD_point] at e
  exact mul_nonneg (mul_nonneg (killed_kernel_nonneg (priorPass C d) hs.1 x a) (C.nonneg ..)) e


end
end U12B167
