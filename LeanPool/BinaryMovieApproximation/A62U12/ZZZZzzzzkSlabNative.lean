/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzjSplitOrigin

/-! Supports the binary-movie formalization, beginning with `slab`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
/-- Ordinary-origin double integral. The residual is p; the backward age a
must put the *total* A duration (not either half) in (u,v]. -/
def slab (u v : ℝ) (w y : X → ℝ) :=
  ∫ p in 0..u,∫ a in (u-p)..(v-p),∑ x : Inside (opp b),
    C.π x*exitD (reversedRival C) (opp b) w a x*exitD C (opp b) y p x
theorem slab_folds (u v : ℝ) (w y : X → ℝ) :
    slab C b u v w y =
      u *
        ∑ j : Inside (opp b),
          C.π j * visit (reversedRival C) (opp b) u v w j * outPay C (opp b) y j := by
  let d := opp b
  let H (t : ℝ) := ∑ j : Inside d, C.π j * exitD (reversedRival C) d w t j * outPay C d y j
  have eq (p : ℝ) : (∫ a in (u - p)..(v - p), H (p + a)) = ∫ a in u..v, H a := by
    rw [intervalIntegral.integral_comp_add_left]; simp
  unfold slab; simp_rw [two_sided_split]
  change (∫ p in 0..u, ∫ a in (u - p)..(v - p), H (p + a)) = _
  simp only [eq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  congr 1
  unfold H;
  rw [intervalIntegral.integral_finsetSum (f := fun (j : Inside d) t =>
      C.π j * exitD (reversedRival C) d w t j * outPay C d y j)
      (fun j _ =>
        ((continuous_const.mul (exitD_cont (reversedRival C) d w j)).mul
              continuous_const).intervalIntegrable
          ..)]
  apply Finset.sum_congr rfl; intro j _
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, visit_at]
omit [DecidableEq X] in
/-- Pair the same flux across the two different state subtypes. -/
theorem crossing_bilinear (g y : X → ℝ) :
    (∑ j : Inside (opp b),C.π j*g j*outPay C (opp b) y j)=
    ∑ i : Inside b,(∑ j : X,(if b j then 0 else flux C j i)*g j)*y i := by
  have first (j : Inside (opp b)) : outPay C (opp b) y j=∑ i : Inside b,C.rate j i*y i := by
    rw [binary_sum b (fun i : X => C.rate j i*y
      i)];unfold outPay;apply Finset.sum_congr rfl;intro i _;cases e : b i <;> simp [opp,e]
  have second (i : Inside b) : (∑ j : X,(if b j then 0 else flux C j i)*g j)=
        ∑ j : Inside (opp b),flux C j i*g j := by
    rw [binary_sum (opp b) (fun j : X => flux C j i*g
      j)];apply Finset.sum_congr rfl;intro j _;cases e : b j <;> simp [opp,e]
  simp_rw [first,second,Finset.mul_sum,Finset.sum_mul];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;unfold flux;ring
theorem center_transfer {g : X → ℝ} (hg : ∀ x, g x ∈ Icc 0 1) (w : X → ℝ) (l r : ℝ) :
    (∑ i : Inside b, (∑ j : X, (if b j then 0 else flux C j i) * g j) * visit C b l r w i) =
      ∫ t in l..r,
        successDensity (palmPass C b (fun j _ => g j) (fun j _ => hg j)) (fun _ e => w e) t := by
  let P := palmPass C b (fun j _ => g j) (fun j _ => hg j)
  have eq (t : ℝ) :
    successDensity P (fun _ e => w e) t = ∑ i : Inside b, P.a i * exitD C b w t i := by
    change
      (∑ j : Inside b,
          ∑ e : X,
            (∑ i : Inside b, P.a i * liveK C b t i j) * (if b e then 0 else C.rate j e) *
              w e) =
        _
    simp_rw [exitD_pay]
    have fact (j : Inside b) :
      (∑ e : X,
          (∑ i : Inside b, P.a i * liveK C b t i j) * (if b e then 0 else C.rate j e) * w e) =
        (∑ i : Inside b, P.a i * liveK C b t i j) * outPay C b w j :=
      by simp only [outPay, Finset.mul_sum, mul_assoc]
    simp_rw [fact, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
  change _ = ∫ t in l..r, successDensity P (fun _ e => w e) t
  simp_rw [eq];
  rw [intervalIntegral.integral_finsetSum (f := fun (i : Inside b) t =>
      P.a i * exitD C b w t i)
      (fun i _ => (continuous_const.mul (exitD_cont C b w i)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul, visit_at]; rfl
/-- Exact closure of the native marked-density identity from the ordinary
forward/reversed *one-sided* exit records. Neither Palm intensity nor gate
weights are adjustable parameters. -/
theorem slab_native {u v z : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (k : ℕ) (l r : ℝ) :
    let V:=reversedRival C
    let g:=nearGate V b u v z k
    let f:=nearGate C b u v z k
    slab C b u v (farGate V b u v z k) (visit C b l r f)=
      u*(∫ t in l..r,successDensity (palmPass C b (fun j _ => g j)
        (fun j _ => near_bounds V b hu hv hz k j)) (fun _ e => f e) t) := by
  dsimp only;rw [slab_folds,crossing_bilinear]
  rw [←center_transfer C b (near_bounds (reversedRival C) b hu hv hz k)]
  rfl
end A62U12.Ideal
