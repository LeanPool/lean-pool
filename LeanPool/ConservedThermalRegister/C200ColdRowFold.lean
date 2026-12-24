/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdCellCircuit

/-! # Linear traversal of the actual distinct signed sites for cold-table normalization -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource Finset
/-- A concrete site list, not a classical enumeration requiring a search. -/
def signedSites (b : ℕ) : List (Sites b) :=
  none ::
    ((List.ofFn (fun (i : Fin b) => some (i, true))) ++
      (List.ofFn (fun (i : Fin b) => some (i, false))))
@[simp]
theorem signedSites_len (b : ℕ) : (signedSites b).length = 2 * b + 1 := by
  simp [signedSites]
  omega
theorem signedSites_sum {b : ℕ} (f : Sites b → ℕ) : ((signedSites b).map f).sum = ∑ i, f i :=
  by
  simp only [signedSites, List.map_cons, List.map_append, List.map_ofFn, List.sum_cons,
    List.sum_append, List.sum_ofFn, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib, Function.comp_apply]
/-- Predictable traversal: one ripple addition and one width mask per element. -/
def sumWords (w : ℕ) : List (List Bool) → EndpointWord
  | [] => ⟨[], 0⟩
  | a :: as =>
    let s := sumWords w as
    let z := plus a s.bits false
    ⟨z.1.take w, s.pay + z.2 + 2 * (w + 1)⟩
/-- Exact sum of true word inputs and linear number of fixed-width additions. -/
theorem sumWords_ok {w : ℕ} (as : List (List Bool)) (width : ∀ a ∈ as, a.length ≤ w)
    (fit : (as.map value).sum < 2 ^ w) :
    let z := sumWords w as
    value z.bits = (as.map value).sum ∧
      z.bits.length ≤ w ∧ z.pay ≤ as.length * (8 * (w + 1)) :=
  by
  induction as with
  | nil => simp [sumWords, value]
  | cons a as ih =>
    have aw : a.length ≤ w := width _ (by simp)
    have rest : ∀ c ∈ as, c.length ≤ w := fun c hc => width c (List.mem_cons_of_mem a hc)
    have hf : value a + (as.map value).sum < 2 ^ w := fit
    obtain ⟨eq, wl, cost⟩ := ih rest ((Nat.le_add_left ..).trans_lt hf)
    let v := sumWords w as; let z := plus a v.bits false
    have pp := plus_spec a v.bits false
    have vz : value z.1 = value a + (as.map value).sum := by
      rw [show value z.1 = _ from pp.1, show value v.bits = _ from eq]; rfl
    have pg : z.2 ≤ 6 * w := by
      rw [show z.2 = _ from pp.2.2]
      exact Nat.mul_le_mul_left _ (max_le aw wl)
    change
      value (z.1.take w) = _ ∧
        (z.1.take w).length ≤ w ∧ v.pay + z.2 + 2 * (w + 1) ≤ (as.length + 1) * (8 * (w + 1))
    rw [mask_value, vz, Nat.mod_eq_of_lt hf]
    refine ⟨rfl, by simp, ?_⟩
    change v.pay ≤ _ at cost; nlinarith only [cost, pg]
/-- All native exponential output bit lists already obey the common fixed grid's width. -/
theorem nativeExpTape_width {x : ℚ} {H p : ℕ} (up : Bool) :
    (nativeExpTape H p x up).bits.length ≤ p + (p + 1) + 4 + 1 :=
  by
  dsimp only [nativeExpTape]; split
  · simp only
    generalize (if up then shortTicks p else 0) = n
    have wl (w n : ℕ) : (word w n).length = w := by
      induction w generalizing n with
      | zero => rfl
      | succ k ih => simp [word, ih]
    rw [wl]
  · dsimp only [kernelTape, restoreTape]
    rw [Function.iterate_succ_apply']; dsimp [squarer]; split <;> simp
end C200.Coding.InnerBits
