/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzsMeasuredJoin

/-! Supports the binary-movie formalization, beginning with `closedPass`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped ENNReal
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- View the rival as a passage on all its states with no external exit labels. -/
def closedPass : Passage X Empty where
  q:=C.rate
  a:=C.π
  out:=fun _ e => nomatch e
  q0:=C.nonneg
  a0 i:=(C.positive i).le
  out0 _i e:=nomatch e
/-- Generator obtained from the full-state passage of the rival. -/
def generatorQ := killedQ (closedPass C)
theorem generator_entry (i j : X) : generatorQ C i j=C.rate i j-(if i=j then exits C i else
    0) := by simp [generatorQ,closedPass,killedQ,loss,exits]
theorem generator_sums (i : X) :
    (∑ j,generatorQ C i j)=0 ∧ (∑ j,C.π j*generatorQ C j i)=0 := by
  simp only [generator_entry,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,exits,Finset.mul_sum,C.stationary,sub_self,and_self]
theorem native_flow (t : ℝ) (ht : 0 ≤ t) (i : X) :
    (∀ j, 0 ≤ propM (generatorQ C) t i j) ∧
      (∑ j, propM (generatorQ C) t i j) = 1 ∧
        (∑ j, C.π j * propM (generatorQ C) t j i) = C.π i := by
  refine ⟨fun j => killed_kernel_nonneg (closedPass C) ht i j, ?_, ?_⟩
  · let f (s : ℝ) := ∑ j, propM (generatorQ C) s i j
    have der (s : ℝ) : HasDerivAt f 0 s := by
      have D := hasDerivAt_exp_smul_const (generatorQ C) s
      have h :=
        HasDerivAt.fun_sum (u := Finset.univ)
          (fun j _ => hasDerivAt_pi.mp (hasDerivAt_pi.mp D i) j)
      change HasDerivAt f _ s at h; convert h using 1
      change 0 = ∑ j, (propM (generatorQ C) s * generatorQ C) i j
      simp only [Matrix.mul_apply]; rw [Finset.sum_comm];
      simp only [← Finset.mul_sum, fun j => (generator_sums C j).1, mul_zero,
        Finset.sum_const_zero]
    have mon := monotone_of_hasDerivAt_nonneg der (fun _ => le_rfl)
    have ant := antitone_of_hasDerivAt_nonpos der (fun _ => le_rfl)
    have eq : f t = f 0 := (ant ht).antisymm (mon ht)
    simpa [f, propM, Matrix.one_apply] using eq
  · let f (s : ℝ) := ∑ j, C.π j * propM (generatorQ C) s j i
    have der (s : ℝ) : HasDerivAt f 0 s := by
      have D := hasDerivAt_exp_smul_const' (generatorQ C) s
      have h :=
        HasDerivAt.fun_sum (u := Finset.univ)
          (fun j _ => (hasDerivAt_pi.mp (hasDerivAt_pi.mp D j) i).const_mul (C.π j))
      change HasDerivAt f _ s at h; convert h using 1
      change 0 = ∑ j, C.π j * (generatorQ C * propM (generatorQ C) s) j i
      simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm];
      simp only [← Finset.sum_mul, fun j => (generator_sums C j).2, zero_mul,
        Finset.sum_const_zero]
    have mon := monotone_of_hasDerivAt_nonneg der (fun _ => le_rfl)
    have ant := antitone_of_hasDerivAt_nonpos der (fun _ => le_rfl)
    have eq : f t = f 0 := (ant ht).antisymm (mon ht)
    simpa [f, propM, Matrix.one_apply, mul_ite] using eq
/-- Use stationary weights for the initial state and the propagator for later transitions. -/
def rivalStep (p : Option (ℝ × X)) (t : ℝ) (i : X) :=
  match p with
  | none => ENNReal.ofReal (C.π i)
  | some (s,j) => ENNReal.ofReal (propM (generatorQ C) (t-s) j i)
/-- Consistent finite-state skeleton induced by the rival’s stationary continuous-time
generator. -/
def rivalSkeleton : Skeleton X where
  step:=rivalStep C
  norm p t h:=by
    cases p with
    | none => change (∑ i,ENNReal.ofReal (C.π i))=1;rw [←ENNReal.ofReal_sum_of_nonneg
        (fun i _ => (C.positive i).le),C.norm,ENNReal.ofReal_one]
    | some s => obtain ⟨a,j⟩:=s;obtain ⟨pos,row,
        _⟩:=native_flow C (t-a) (sub_nonneg.mpr (h a j rfl)) j
                change (∑ y,ENNReal.ofReal (propM _ _ j
                  y))=1;rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => pos i),row,ENNReal.ofReal_one]
  merge p t u z h tu:=by
    let G : Mat X:=generatorQ C
    have pos (i j : X):= (native_flow C (u-t) (sub_nonneg.mpr tu) i).1 j
    cases p with
    | none =>
      change (∑ i,ENNReal.ofReal (C.π i)*ENNReal.ofReal (propM G (u-t) i z))=ENNReal.ofReal (C.π z)
      simp_rw [←ENNReal.ofReal_mul (C.positive _).le]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (C.positive i).le
        (pos i z)),(native_flow C _ (sub_nonneg.mpr tu) z).2.2]
    | some s =>
      obtain ⟨a,x⟩:=s;have nn:= (native_flow C (t-a) (sub_nonneg.mpr (h a x rfl)) x).1
      change (∑ i,ENNReal.ofReal (propM G (t-a) x i)*ENNReal.ofReal (propM G
        (u-t) i z))=ENNReal.ofReal (propM G (u-a) x z)
      calc
        _=∑ i,ENNReal.ofReal (propM G (t-a) x i*propM G
          (u-t) i z) := Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (nn i)).symm
        _=ENNReal.ofReal ((propM G (t-a)*propM G (u-t)) x z) := (ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (nn i) (pos i z))).symm
        _=_ := by
          have add:=exp_time_add G (t-a) (u-t)
          rw [show t-a+(u-t)=u-a by ring] at add
          exact congrArg ENNReal.ofReal (congrFun (congrFun add.symm x) z)
theorem rival_instant (t : ℝ) (x y : X) : (rivalSkeleton C).step (some
    (t,x)) t y=if x=y then 1 else 0 := by
  change ENNReal.ofReal (propM _ (t-t) x y)=_;by_cases h : x=y <;> simp [propM,h]
end A62U12.Ideal
