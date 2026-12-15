/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadRegisters
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Radix arithmetic for head registers

Holzer (2002), Theorem 6, reverse inclusion. Digits are little-endian;
the same lemmas apply to an arbitrary positive base and the empty
digit vector. Reflection of all digits converts borrow into carry.
-/

@[expose] public section



namespace Agafonov.Holzer

open scoped BigOperators

/-- Positional value of a bounded digit vector (Holzer, Theorem 6). -/
def headRadixValue (b : ℕ) {d : ℕ} (v : Fin d → Fin b) : ℕ :=
  ∑ j : Fin d, ((v j).val * b^j.val)

/-- The empty vector represents zero (Holzer, Theorem 6). -/
theorem headRadixValue_nil (b : ℕ) (v : Fin 0 → Fin b) :
    headRadixValue b v = 0 := by
  simp [headRadixValue]

/-- Peeling off the least significant digit (Holzer, Theorem 6). -/
theorem headRadixValue_cons (b : ℕ) {d : ℕ}
    (v : Fin (d + 1) → Fin b) :
    headRadixValue b v = (v 0).val + b*headRadixValue b (fun j => v j.succ) := by
  unfold headRadixValue
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ]
  apply congrArg (fun x : ℕ => (v 0).val+x)
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

/-- Every canonical digit vector is strictly below its capacity
(Holzer, Theorem 6). -/
theorem headRadixValue_bound {b : ℕ} (_hb : 0 < b) {d : ℕ}
    (v : Fin d → Fin b) : headRadixValue b v < b^d := by
  induction d with
  | zero => simp [headRadixValue_nil]
  | succ d ih =>
      rw [headRadixValue_cons, pow_succ']
      have htail := ih (fun j => v j.succ)
      have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt htail)
      have hlow := (v 0).isLt
      rw [Nat.mul_succ] at hmul
      omega

/-- The low digit is the remainder, and the tail is the quotient
(Holzer, Theorem 6). -/
theorem headRadixValue_divmod {b : ℕ} (hb : 0 < b) {d : ℕ}
    (v : Fin (d + 1) → Fin b) :
    headRadixValue b v % b = (v 0).val ∧
    headRadixValue b v / b = headRadixValue b (fun j => v j.succ) := by
  rw [headRadixValue_cons]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (v 0).isLt]
  · rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (v 0).isLt, Nat.zero_add]

/-- Every number below capacity has a canonical digit representation
(Holzer, Theorem 6). -/
theorem headRadixValue_exists {b : ℕ} (hb : 0 < b) (d x : ℕ)
    (hx : x < b ^ d) :
    ∃ v : Fin d → Fin b, headRadixValue b v=x := by
  induction d generalizing x with
  | zero =>
      have hzero : x=0 := by
        rw [pow_zero] at hx
        omega
      exact ⟨Fin.elim0,(headRadixValue_nil b _).trans hzero.symm⟩
  | succ d ih =>
      have hdiv : x/b < b^d := (Nat.div_lt_iff_lt_mul hb).2 (by
        rw [← pow_succ]
        exact hx)
      obtain ⟨u,hu⟩ := ih (x/b) hdiv
      let v : Fin (d+1) → Fin b :=
        Fin.cases (⟨x%b,Nat.mod_lt _ hb⟩ : Fin b) u
      have hlow : (v 0).val=x%b := rfl
      have htail : (fun j : Fin d => v j.succ)=u := by
        funext j
        change Fin.cases (⟨x%b,Nat.mod_lt _ hb⟩ : Fin b) u j.succ=u j
        rw [Fin.cases_succ]
      refine ⟨v,?_⟩
      rw [headRadixValue_cons,hlow,htail,hu]
      exact Nat.mod_add_div x b

/-- The j-th canonical digit is obtained by division by the place
value followed by remainder (Holzer, Theorem 6). -/
theorem headRadixValue_digit {b : ℕ} (hb : 0 < b) {d : ℕ}
    (v : Fin d → Fin b) (j : Fin d) :
    (headRadixValue b v / b^j.val)%b=(v j).val := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.val_zero,pow_zero,Nat.div_one] using
          (headRadixValue_divmod hb v).1
      · rw [Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
          (headRadixValue_divmod hb v).2]
        exact ih (fun u => v u.succ) i

/-- Canonical digits are determined by the represented number
(Holzer, Theorem 6). -/
theorem headRadixValue_injective {b : ℕ} (hb : 0 < b) (d : ℕ) :
    Function.Injective (headRadixValue b (d := d)) := by
  induction d with
  | zero =>
      intro u v _
      funext i
      exact Fin.elim0 i
  | succ d ih =>
      intro u v h
      obtain ⟨hu,hu'⟩ := headRadixValue_divmod hb u
      obtain ⟨hv,hv'⟩ := headRadixValue_divmod hb v
      have hlow : u 0 = v 0 :=
        Fin.ext (hu.symm.trans ((congrArg (fun x => x%b) h).trans hv))
      have htail : (fun j : Fin d => u j.succ) = fun j : Fin d => v j.succ :=
        ih (hu'.symm.trans ((congrArg (fun x => x/b) h).trans hv'))
      funext i
      refine Fin.cases hlow (fun j => congrFun htail j) i

/-- Zero is represented exactly by zero digits (Holzer, Theorem 6). -/
theorem headRadixValue_zero_iff {b : ℕ} (hb : 0 < b) {d : ℕ}
    (v : Fin d → Fin b) :
    headRadixValue b v = 0 ↔ ∀ j, (v j).val = 0 := by
  let z : Fin d → Fin b := fun _ => ⟨0,hb⟩
  have hz : headRadixValue b z = 0 := by simp [headRadixValue,z]
  constructor
  · intro h j
    have he := headRadixValue_injective hb d (h.trans hz.symm)
    exact congrArg Fin.val (congrFun he j)
  · intro h
    have he : v = z := funext (fun j => Fin.ext (h j))
    rw [he,hz]

/-- Geometric sum of maximal digits (Holzer, Theorem 6). -/
theorem headRadixValue_max {b : ℕ} (hb : 0 < b) (d : ℕ) :
    headRadixValue b (fun _ : Fin d => (⟨b-1,by omega⟩ : Fin b)) + 1 = b^d := by
  induction d with
  | zero => simp [headRadixValue_nil]
  | succ d ih =>
      rw [headRadixValue_cons,pow_succ']
      change (b-1) + b*headRadixValue b (fun _ : Fin d =>
        (⟨b-1,by omega⟩ : Fin b)) + 1 = b*b^d
      rw [← ih,Nat.mul_succ]
      omega

/-- Full capacity minus one is represented exactly by maximal digits
(Holzer, Theorem 6). -/
theorem headRadixValue_full_iff {b : ℕ} (hb : 0 < b) {d : ℕ}
    (v : Fin d → Fin b) :
    headRadixValue b v+1 = b^d ↔ ∀ j, (v j).val+1 = b := by
  let z : Fin d → Fin b := fun _ => ⟨b-1,by omega⟩
  have hz : headRadixValue b z+1 = b^d := headRadixValue_max hb d
  constructor
  · intro h j
    have he : headRadixValue b v = headRadixValue b z := by omega
    have hv := congrArg Fin.val (congrFun (headRadixValue_injective hb d he) j)
    change (v j).val = b-1 at hv
    omega
  · intro h
    have he : v = z := by
      funext j
      apply Fin.ext
      have hj := h j
      change (v j).val = b-1
      omega
    rw [he,hz]

/-- Reflect a digit in the maximal digit, retaining the same base
(Holzer, Theorem 6). -/
def headRadixOrient {b : ℕ} (up : Bool) (a : Fin b) : Fin b :=
  if up then a else ⟨b-1-a.val,by have h := a.isLt; omega⟩

/-- Reflection is its own inverse (Holzer, Theorem 6). -/
theorem headRadixOrient_involutive {b : ℕ} (up : Bool) (a : Fin b) :
    headRadixOrient up (headRadixOrient up a) = a := by
  cases up with
  | true => rfl
  | false =>
      apply Fin.ext
      have ha := a.isLt
      change b-1-(b-1-a.val) = a.val
      omega

/-- The value of the reflected vector is capacity minus one minus
the original value (Holzer, Theorem 6). -/
theorem headRadixValue_reflect {b : ℕ} (hb : 0 < b) {d : ℕ}
    (v : Fin d → Fin b) :
    headRadixValue b (fun j => headRadixOrient false (v j)) +
      headRadixValue b v + 1 = b^d := by
  have he : headRadixValue b (fun j => headRadixOrient false (v j)) +
      headRadixValue b v =
      headRadixValue b (fun _ : Fin d => (⟨b-1,by omega⟩ : Fin b)) := by
    unfold headRadixValue
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Nat.add_mul]
    apply congrArg (fun a : ℕ => a*b^j.val)
    have hj := (v j).isLt
    change b-1-(v j).val+(v j).val = b-1
    omega
  rw [he]
  exact headRadixValue_max hb d

/-- One carry balance identifies the modular increment and its flag
(Holzer, Theorem 6). -/
theorem headRadix_inc_balance {U x y : ℕ} {f : Bool}
    (hx : x < U) (hy : y < U)
    (h : y + (if f then U else 0) = x + 1) :
    f = decide (x+1=U) ∧ y = (x+1)%U := by
  cases f with
  | false =>
      change y+0 = x+1 at h
      have hlt : x+1 < U := by omega
      exact ⟨by simp [ne_of_lt hlt],by rw [Nat.mod_eq_of_lt hlt]; omega⟩
  | true =>
      change y+U = x+1 at h
      have he : x+1=U := by omega
      have hz : y=0 := by omega
      exact ⟨by simp [he],by rw [he,Nat.mod_self]; exact hz⟩

/-- One borrow balance identifies modular decrement, including zero
and capacity one (Holzer, Theorem 6). -/
theorem headRadix_dec_balance {U x y : ℕ} {f : Bool}
    (hx : x < U) (hy : y < U)
    (h : y + 1 = x + (if f then U else 0)) :
    f = decide (x=0) ∧ y = (x+(U-1))%U := by
  cases f with
  | false =>
      change y+1 = x+0 at h
      have hn : x ≠ 0 := by omega
      have he : x+(U-1) = y+U := by omega
      exact ⟨by simp [hn],by
        calc
          y = y % U := (Nat.mod_eq_of_lt hy).symm
          _ = (y+U)%U := by simp
          _ = _ := congrArg (fun a : ℕ => a%U) he.symm⟩
  | true =>
      change y+1 = x+U at h
      have hz : x=0 := by omega
      have he : y=U-1 := by omega
      have hlt : U-1<U := by omega
      exact ⟨by simp [hz],by rw [hz,Nat.zero_add,Nat.mod_eq_of_lt hlt]; exact he⟩

/-- The head-register value agrees with the bounded digit sum
(Holzer, Theorem 6). -/
theorem headRegValue_bound {k d n : ℕ} (R : HeadReg k d) (p : HeadPos k n) :
    headRegValue R p < headCap n d :=
  headRadixValue_bound (Nat.succ_pos (n+1)) (fun j => p (R j))

/-- Register zero is exactly the all-Left condition (Holzer, Theorem 6). -/
theorem headRegValue_zero_iff {k d n : ℕ} (R : HeadReg k d) (p : HeadPos k n) :
    headRegValue R p=0 ↔ ∀ j, (p (R j)).val=0 :=
  headRadixValue_zero_iff (Nat.succ_pos (n+1)) (fun j => p (R j))

/-- Register full is exactly the all-Right condition (Holzer, Theorem 6). -/
theorem headRegValue_full_iff {k d n : ℕ} (R : HeadReg k d) (p : HeadPos k n) :
    headRegValue R p+1=headCap n d ↔ ∀ j, (p (R j)).val+1=n+2 :=
  headRadixValue_full_iff (Nat.succ_pos (n+1)) (fun j => p (R j))

/-- A register value and the outside frame identify every physical
head position (Holzer, Theorem 6). -/
theorem headRegValue_frame_unique {k d n : ℕ} (R : HeadReg k d)
    (p u v : HeadPos k n)
    (hu : HeadFrame (headRegHeads R) p u)
    (hv : HeadFrame (headRegHeads R) p v)
    (he : headRegValue R u = headRegValue R v) : u=v := by
  have hd : (fun j => u (R j)) = fun j => v (R j) :=
    headRadixValue_injective (Nat.succ_pos (n+1)) d he
  funext i
  by_cases hi : i ∈ headRegHeads R
  · obtain ⟨j,rfl⟩ := hi
    exact congrFun hd j
  · exact (hu i hi).trans (hv i hi).symm

end Agafonov.Holzer
