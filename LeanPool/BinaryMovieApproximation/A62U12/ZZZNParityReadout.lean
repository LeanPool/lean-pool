/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZMShiftingRegister

/-! Exact finite two-color register for arbitrary positive stencil order.
A word is a vector of binary digits. The centered 2k-word window gives
the left/right parity readout, with matching distance/digit coordinates. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Mark A62U12.Physical A62U12.Flow
theorem uniform_image {Z T : Type*} [AddCommGroup Z] [AddCommGroup T] [Fintype Z] [Fintype T]
    [DecidableEq T] (f : Z →+ T) (hf : Function.Surjective f) (j : T) :
    (∑ z,if f z=j then unif Z else 0)=unif T := by
  let m (a : T) := ∑ z,if f z=a then unif Z else 0
  have flat (b : T) : m b=m j := by
    obtain ⟨z,e⟩ := hf (j-b)
    apply Fintype.sum_equiv (Equiv.addRight z)
    intro x
    change (if f x=b then unif Z else 0)=(if f (x+z)=j then unif Z else 0)
    have E : b+(j-b)=j := by abel
    have D : f x+(j-b)=j ↔ f x=b := ⟨fun h => add_right_cancel (h.trans E.symm),fun h => h ▸ E⟩
    simp only [map_add,e,D]
  have total : (∑ b,m b)=1 := by dsimp [m];rw [Finset.sum_comm];simpa only [Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] using unif_sum Z
  simp_rw [flat] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  exact (eq_div_iff (show (Fintype.card
    T:ℝ)≠0 by positivity)).mpr (by simpa [mul_comm,m] using total)
/-- Word of `k+1` binary coordinates with entries in the two-element residue ring. -/
abbrev Word (k : ℕ) := Fin (k+1)→ZMod 2
/-- Sliding buffer of `2k+2` binary words. -/
abbrev Buffer (k : ℕ) := Fin (2*k+1+1)→Word k
/-- The false phase emits a word and the true phase emits one parity bit. -/
def alphabet (k : ℕ) : Bool→Type
  | false => Word k
  | true => ZMod 2
instance (k : ℕ) (b : Bool) : Fintype
    (alphabet k b) := by cases b <;> unfold alphabet <;> infer_instance
instance (k : ℕ) (b : Bool) : DecidableEq
    (alphabet k b) := by cases b <;> unfold alphabet <;> infer_instance
/-- Index `k` in the sliding buffer. -/
def mid (k : ℕ) : Fin (2*k+1+1) := ⟨k,by omega⟩
/-- Additive map returning the word at the designated middle index. -/
def centerWord (k : ℕ) : Buffer k→+Word k where
  toFun x := x (mid k)
  map_zero' := rfl
  map_add' _ _ := rfl
/-- Left buffer index `k-j` contributing to parity coordinate `j`. -/
def left (k : ℕ) (j : Fin (k + 1)) : Fin (2*k+1+1) := ⟨k-j.val,by omega⟩
/-- Right buffer index `k+1+j` paired with the left index for parity coordinate `j`. -/
def right (k : ℕ) (j : Fin (k + 1)) : Fin (2*k+1+1) := ⟨k+1+j.val,by omega⟩
/-- Additive parity of the paired word coordinates across the buffer. -/
def parity (k : ℕ) : Buffer k→+ZMod 2 where
  toFun x := ∑ j : Fin (k+1), (x (left k j) j+x (right k j) j)
  map_zero' := by simp
  map_add' x y := by
    change (∑ j : Fin (k+1),((x (left k j) j+y (left k j) j)+(x (right k j) j+y
      (right k j) j)))=(∑ j,(x (left k j) j+x (right k j) j))+(∑ j,(y (left k j) j+y (right k j) j))
    rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _;abel
theorem parity_onto (k : ℕ) : Function.Surjective (parity k) := by
  intro b
  let seed : Buffer k := fun i j => if j=0 ∧ i=mid k then b else 0
  refine ⟨seed,?_⟩;change (∑ j,(seed (left k j) j+seed (right k j) j))=_
  rw [Finset.sum_eq_single 0]
  · have a : left k 0=mid k := by apply Fin.ext;simp [left,mid]
    have c : right k 0≠mid k := by intro h;have := congrArg Fin.val h;simp [right,mid] at this
    simp [seed,a,c]
  · intro j _ n;simp [seed,n]
  · simp
/-- Read the center word or the paired parity according to the phase bit. -/
def readMark (k : ℕ) (b : Bool) : Buffer k→alphabet k b :=
  match b with
  | false => centerWord k
  | true => parity k
theorem read_fiber (k : ℕ) (b : Bool) (j : alphabet k b) :
    (∑ z : Buffer k,if readMark k b z=j then unif (Buffer k) else 0)=unif (alphabet k b) := by
  cases b
  · exact uniform_image (centerWord k) (fun t => ⟨fun _ => t,rfl⟩) j
  · exact uniform_image (parity k) (parity_onto k) j
/-- Package the register’s phase with the corresponding word or parity output. -/
def tagged (k : ℕ) (z : Bool × Buffer k) : Sigma (alphabet k) := ⟨z.1,readMark k z.1 z.2⟩
theorem tagged_fiber (k : ℕ) (j : Sigma (alphabet k)) :
    (∑ z,if tagged k z=j then palmRow (Buffer k) z else 0)=(1/2:ℝ)*unif (alphabet k j.1) := by
  rcases j with ⟨b,j⟩
  rw [Fintype.sum_prod_type,Finset.sum_eq_single b]
  · rw [←read_fiber k b j,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro x _
    simp [tagged,palmRow,mul_ite]
  · intro c _ ne;apply Finset.sum_eq_zero;intro x _
    have d : tagged k (c,x)≠⟨b,j⟩ := fun h => ne (congrArg Sigma.fst h)
    simp [d]
  · simp
/-- Alternating refreshed register calibrated to uniform mark marginals in both phases. -/
def wordRegister (k J : ℕ) (g : (c : Bool) → ℝ → alphabet k c → ℝ)
    (cal : ∀ c j, target (g c) j = unif (alphabet k c)) :
    Register (Bool×Buffer k) (Sigma (alphabet k)) (joint (fun _ => 1/2) g) where
  m := tagged k
  ν := palmRow (Buffer k)
  R := move (appendPerm (2*k+1) (Word k)) J
  ν0 _ := mul_nonneg (by norm_num) (unif_pos _).le
  ν1 := by rw [Fintype.sum_prod_type];simp only [palmRow,←Finset.mul_sum,unif_sum,
      mul_one,Fintype.sum_bool];norm_num
  r0 x := (move_prob _ _ x).1
  r1 x := (move_prob _ _ x).2
  inv := move_invariant _ _
  fiber j := by rw [tagged_fiber];simp [joint,cal]
end A62U12.Family
