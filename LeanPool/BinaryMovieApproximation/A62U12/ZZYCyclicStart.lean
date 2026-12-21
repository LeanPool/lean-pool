/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZXPoissonFlow
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ7ConcreteLift
public import LeanPool.BinaryMovieApproximation.A62U12.ZZISmoothSampler

/-! Match the signed-site convention and the independently contaminated
initial distribution, not just a clean unwrapped increment law. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open Matrix NormedSpace A62U12.Accuracy A62U12.Mark
open scoped Matrix.Norms.Operator NNReal
/-- Twice the maximal signed displacement at this level; the ring has one more site. -/
abbrev widthN (B i : ℕ) := 2*(B*4^i)
/-- Residue ring of odd size used for the level-`i` clock. -/
abbrev Cycle (B i : ℕ) := ZMod (widthN B i+1)
/-- Residue corresponding to zero signed displacement in the level ring. -/
def center (B i : ℕ) : Cycle B i := (B*4^i : ℕ)
theorem site_repr (B i n m : ℕ) : (site B i n m :
    Cycle B i)=center B i+(n:Cycle B i)-(m:Cycle B i) := by
  let z : ℤ := (n:ℤ)-m+(B*4^i:ℕ)
  have hv := ZMod.val_intCast (n:=widthN B i+1) z
  have e : ((z : Cycle B i)) = center B i+(n:Cycle B i)-(m:Cycle B
    i) := by dsimp [z,center];push_cast;ring
  rw [←e]
  apply Fin.ext
  change (z % (2*((B*4^i:ℕ):ℤ)+1)).toNat = _
  have hn : (((widthN B i+1:ℕ):ℤ))=2*((B*4^i:ℕ):ℤ)+1 := by simp [widthN]
  rw [hn] at hv
  exact (congrArg Int.toNat hv).symm
/-- Biased nearest-neighbor generator on the ring at work scale `4ⁱ`. -/
def ringQ (B i : ℕ) := bias (X:=Cycle B i) (4^i) 1
/-- Initial row mixing a point at the center with a small uniform background. -/
def initial (B J i : ℕ) (x : Cycle B i) : ℝ :=
  mix (Physical.d (4*J)) (if x=center B i then 1 else 0) (1/(widthN B i+1:ℕ))
theorem cycle_kernel (B i : ℕ) (t : ℝ≥0) (x y : Cycle B i) :
    exp ((t:ℝ) • ringQ B i) x y = atom B i t (center B i+y-x) := by
  let f (z : Cycle B i) := bit (z=y)
  have eq := biased_poisson ((4^i:ℕ):ℝ≥0) t (1 : Cycle B i) f x
  have lhs : testM (exp ((t:ℝ) • ringQ B i)) f x = exp ((t:ℝ) • ringQ B i) x y := by
    simp [testM,f,bit,mul_ite]
  rw [←lhs];convert eq using 1
  · simp [ringQ]
  · unfold atom E;congr 1;funext n m
    rw [site_repr];dsimp only [f];congr 1
    simp only [nsmul_eq_mul,mul_one,mul_neg]
    change ((center B i+(n:Cycle B i)-(m:Cycle B i)=center B i+y-x) = (x+(n:Cycle B i)+
      -(m:Cycle B i)=y));apply propext;constructor <;> intro e <;> linear_combination e
theorem uniform_shift (B i : ℕ) (t : ℝ≥0) (y : Cycle B i) :
    offset B i t y=1/(widthN B i+1:ℕ) := by
  change (∑ k : Cycle B i,∑ v : Cycle B i,if v+k=y then atom B i t v else 0)/(widthN B i+1:ℕ)=_
  rw [Finset.sum_comm]
  have h (v : Cycle B i) : (∑ k : Cycle B i,if v+k=y then atom B i t v else 0)=atom B i t v := by
    have hi (k : Cycle B i) : v+k=y ↔ k=y-v := by constructor <;> intro e <;> linear_combination e
    simp [hi]
  simp only [h];congr 1;exact (atom_law B i t).2
theorem cp7_coordinate (B J i : ℕ) (t : ℝ≥0) (y : Cycle B i) :
    (∑ x,initial B J i x*exp ((t:ℝ) • ringQ B i) x y) = law B J i t y := by
  let e : Cycle B i ≃ Cycle B i :=
    { toFun := fun x => center B i+y-x
      invFun := fun x => center B i+y-x
      left_inv := by intro x;exact sub_sub_cancel _ _
      right_inv := by intro x;exact sub_sub_cancel _ _ }
  have su : (∑ x : Cycle B i, atom B i t (center B i+y-x))=1 :=
    (e.sum_comp (atom B i t)).trans (atom_law B i t).2
  simp only [initial,law,mix,cycle_kernel,uniform_shift,add_mul,Finset.sum_add_distrib,
    mul_assoc,←Finset.mul_sum,ite_mul,one_mul,zero_mul]
  simp [su]
end A62U12.Flow
