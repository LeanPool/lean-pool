/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZUEntropyGauge

/-! The reduced boundary log charges only raw terminal, start and register
probabilities; no h, mark-mass, stationary-mass or individual physical rate
lower bound occurs. Distinct register support separates the two edge types. -/

@[expose] public section
noncomputable section
namespace A62U12.Physical
open A62U12.Palm A62U12.Stopped
variable {W M L : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
omit [∀ m l, DecidableEq (X m l)] in
theorem reg_le_one (u v : W) : A.reg u v ≤ 1 :=
  (Finset.single_le_sum (s:=Finset.univ) (fun j _ => A.reg0 u j)
    (Finset.mem_univ v)).trans_eq (A.row1 u)
omit [∀ m l, DecidableEq (X m l)] in
theorem initial_le_one (x : Site A) : initial A x ≤ 1 :=
  (Finset.single_le_sum (s:=Finset.univ) (fun j _ => (A.D _ _).startNonneg j)
    (Finset.mem_univ x.2)).trans_eq (A.D _ _).unitStart
theorem inner_nonneg (x y : Site A) : 0 ≤ baseInner A x y := by
  unfold baseInner; split <;> first | exact q_nonneg _ _ _ | exact le_rfl
theorem inner_eq_zero_of_ne {x y : Site A} (ne : x.1 ≠ y.1) : baseInner A x y=0 := by
  simp [baseInner,Ne.symm ne]
omit [∀ m l, DecidableEq (X m l)] in
theorem rawCross_pos {x y : Site A} (hb : 0 < score A x) (ha : 0 < initial A y)
    (hr : 0 < A.reg x.1.1 y.1.1) : 0 < rawCross A x y :=
  div_pos (mul_pos (mul_pos hb hr) ha) (A.ppos _)
omit [∀ m l, DecidableEq (X m l)] in
theorem cross_numerator_log {x y : Site A} (hb : 0 < score A x) (ha : 0 < initial A y)
    (hr : 0 < A.reg x.1.1 y.1.1) :
    Real.log (rawCross A x y) = Real.log (score A x) + Real.log (A.reg x.1.1 y.1.1)
      + Real.log (initial A y) - Real.log (prob A y) := by
  unfold prob
  rw [rawCross,prob,Real.log_div (mul_pos (mul_pos hb hr) ha).ne' (A.ppos _).ne',
    Real.log_mul (mul_pos hb hr).ne' ha.ne',Real.log_mul hb.ne' hr.ne']

/-- Primitive reciprocal edges and row probabilities. A missing register edge
is allowed in both directions; no erroneous log cost on a zero-rate edge. -/
structure Bounds (c a b r : ℝ) : Prop where
  noLoop : ∀ u, A.reg u u = 0
  edgeRev : ∀ x y, 0 < baseInner A x y → 0 < baseInner A y x
  edgeLog : ∀ x y, 0 < baseInner A x y → affinity (baseInner A) x y ≤ c
  aPos : ∀ x, 0 < initial A x
  bPos : ∀ x, 0 < score A x
  bOne : ∀ x, score A x ≤ 1
  aLog : ∀ x, -a ≤ Real.log (initial A x)
  bLog : ∀ x, -b ≤ Real.log (score A x)
  regRev : ∀ u v, 0 < A.reg u v → 0 < A.reg v u
  regLog : ∀ u v, 0 < A.reg u v → -r ≤ Real.log (A.reg u v)

variable {A} {c a b r : ℝ}
theorem edge_budget (H : Bounds A c a b r) (x y : Site A) :
    (0 < raw A x y → 0 < raw A y x) ∧
    physical A x y * residual A x y ≤ c * inner A x y + (a+b+r) * cross A x y := by
  by_cases same : x.1.1 = y.1.1
  · have z (x y : Site A) (h : x.1.1=y.1.1) : rawCross A x y=0 ∧ cross A x y=0 := by
      simp [rawCross,cross,h,H.noLoop]
    have e := z x y same; have f := z y x same.symm
    have pp : prob A x = prob A y := by simp [prob,same]
    simp only [raw,e.1,e.2,f.1,add_zero,physical,residual,pp,sub_self,mul_zero]
    refine ⟨H.edgeRev _ _,?_⟩
    by_cases hi : 0 < baseInner A x y
    · have bound := H.edgeLog _ _ hi
      have he : affinity (raw A) x y = affinity (baseInner A) x y := by simp [affinity,raw,e.1,f.1]
      rw [he,mul_comm c]
      exact mul_le_mul_of_nonneg_left bound (div_nonneg (mul_nonneg hi.le (pot_pos A _).le)
        (pot_pos A _).le)
    · have zz := (le_of_not_gt hi).antisymm (inner_nonneg A x y)
      simp [inner,zz]
  · have ss : x.1 ≠ y.1 := fun h => same (congrArg Prod.fst h)
    have z := inner_eq_zero_of_ne A ss; have f := inner_eq_zero_of_ne A ss.symm
    simp only [raw,z,f,zero_add]
    by_cases hxy : 0 < A.reg x.1.1 y.1.1
    · have hyx := H.regRev _ _ hxy
      have hp := rawCross_pos A (H.bPos x) (H.aPos y) hxy
      have hq := rawCross_pos A (H.bPos y) (H.aPos x) hyx
      refine ⟨fun _ => hq,?_⟩
      have e : residual A x y ≤ a+b+r := by
        simp only [residual,affinity,raw,z,f,zero_add,Real.log_div hp.ne' hq.ne',
          cross_numerator_log A (H.bPos x) (H.aPos y) hxy,
          cross_numerator_log A (H.bPos y) (H.aPos x) hyx]
        linarith only [H.aLog x,H.bLog y,H.regLog _ _ hyx,
          Real.log_nonpos (H.bPos x).le (H.bOne x),
          Real.log_nonpos (H.aPos y).le (initial_le_one A y),
          Real.log_nonpos hxy.le (reg_le_one A _ _)]
      have cr : 0 ≤ cross A x y := by
        unfold cross Machine.entry Branch.start Branch.exit
        exact mul_nonneg (mul_nonneg (div_nonneg (H.bPos x).le (pot_pos A _).le) hxy.le)
          (div_nonneg (mul_nonneg (H.aPos y).le (pot_pos A _).le) (A.ppos _).le)
      simp only [physical,inner,z,zero_mul,zero_div,zero_add,mul_zero]
      rw [mul_comm (a+b+r)]; exact mul_le_mul_of_nonneg_left e cr
    · have hzero := (le_of_not_gt hxy).antisymm (A.reg0 _ _)
      simp [physical,inner,z,rawCross,cross,hzero]

theorem stationary_entropy_budget (H : Bounds A c a b r) :
    sigma A ≤ c * traffic A + (a+b+r) := by
  have h := edge_budget H
  rw [entropy_reduction A (fun x y => (h x y).1)]
  calc
    _ ≤ ∑ x, rho A x * ∑ y, (c*inner A x y+(a+b+r)*cross A x y) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ => (h x y).2) (A.pi_nonneg _ _ _)
    _ = c*traffic A + (a+b+r)*(∑ x, rho A x * ∑ y, cross A x y) := by
      have scal (s : ℝ) (f : Site A → Site A → ℝ) :
          (∑ x, rho A x * ∑ y, s*f x y) = s*(∑ x, rho A x * ∑ y, f x y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [←Finset.mul_sum]; ring
      simp only [Finset.sum_add_distrib,mul_add,scal,traffic]
    _ = _ := by rw [unit_boundary_traffic,mul_one]
end A62U12.Physical
