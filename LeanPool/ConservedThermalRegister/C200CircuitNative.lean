/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CircuitDP
public import LeanPool.ConservedThermalRegister.C200CachedPhysical

/-! # Actual cold-input bit-circuit at the native logarithmic geometry -/

@[expose] public section

namespace C200.Coding.InnerBits
open Resource InnerScan Finset U3

/-- Explicit zero/positive/negative raw-digit list, with no general finite-set order oracle.
-/
def digitList (p : ℕ) : List (Sites p) :=
  none ::
    ((List.ofFn fun i : Fin p => some (i, true)) ++
      (List.ofFn fun i : Fin p => some (i, false)))

/-- The circuit's physical loop visits every actual raw signed digit exactly once. -/
theorem digitList_spec (p : ℕ) :
    (digitList p).length = 2 * p + 1 ∧
      ∀ f : Sites p → ℕ, ((digitList p).map f).sum = ∑ x, f x :=
  by
  constructor
  · simp [digitList]; omega
  · intro f
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp [digitList, sum_add_distrib, Fin.sum_ofFn, Function.comp_def]

/-- At positive valid temperature boxes the cached rows are exactly normalized,
regardless of whether the error schedule uses this particular precision. -/
theorem memo_mass {R : ℕ} (B : Fin R → ℕ → Box) (u T : Fin R → ℝ) (b : ℕ)
    (valid : ∀ j, (B j b).Valid (u j) (T j) ((1 / 2 : ℚ) ^ b)) (lo : ∀ j, 0 < (B j b).cold)
    (hi : ∀ j, 0 < (B j b).hot) (j : Fin R) : ∑ x, memoTicks B b j x = 2 ^ b :=
  by
  let cell := nativeCell (B j b) b b
  have range (i) := nativeCell_valid (valid j) (lo j) b b i
  have upper (i : Sites b) : 0 ≤ (cell i).2 := by
    exact_mod_cast (Real.exp_pos _).le.trans (range i).2
  have order (i : Sites b) : max 0 (cell i).1 ≤ (cell i).2 := by
    exact max_le (upper i) (by exact_mod_cast (range i).1.trans (range i).2)
  have part : 0 < partitionUp b cell := by
    unfold partitionUp
    exact add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg (fun i _ => upper i))
  simpa [memoTicks, buildColdRow_eq (lo j) (hi j), cell] using
    filled_mass (N := 2 ^ b) cell part order

/-- Finite width simultaneously holding the per-site digit and final joint
numerator, even if the block happens to have no sites. -/
def jointWidth (b L R : ℕ) :=
  b + L * (R * b) + 1

/-- Physical-input gate implementation: the Gaussian integer rows are cached
and converted once into bounded bit registers before the repeated convolutions. -/
def nativeBitDP {R k : ℕ} (L b : ℕ) (name : Fin R → ℕ → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :=
  let h := jointWidth b L R
  let a := memoTicks name b
  let words := Vector.ofFn fun j : Fin R => SiteArray.build (fun i => word h (a j i))
  bitDP (nativeAlphabet L k) h (digitList b) R (fun j => words[j].get)
    (scalarShift blank read site) L

/-- True arithmetic result for each integer numerator, not just a congruence.
The gate count is polynomial in the input depth at the original code schedule. -/
theorem native_bitDP_exact {R k : ℕ} (L b : ℕ) (name : Fin R → ℕ → Box) (u T : Fin R → ℝ)
    (valid : ∀ j, (name j b).Valid (u j) (T j) ((1 / 2 : ℚ) ^ b))
    (lo : ∀ j, 0 < (name j b).cold) (hi : ∀ j, 0 < (name j b).hot) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :
    let h := jointWidth b L R
    let A := nativeAlphabet L k
    let q := numDP A R (memoTicks name b) (scalarShift blank read site) L
    let out := nativeBitDP L b name blank read
    (∀ i : Fin A.size, value out.1[i] = q[i] ∧ out.1[i].length ≤ h) ∧
      out.2 ≤ L * (R * (A.size * ((2 * b + 1) * macPrice h))) :=
  by
  intro h A q out
  let a := memoTicks name b
  have norm := memo_mass name u T b valid lo hi
  let words := Vector.ofFn fun j : Fin R => SiteArray.build (fun i => word h (a j i))
  have wp (j : Fin R) (x : Sites b) :
    value (words[j].get x) = a j x ∧ (words[j].get x).length = h :=
    by
    have le : a j x ≤ 2 ^ b := by
      rw [← norm j]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
    have lt : (2 : ℕ) ^ b < 2 ^ h :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp [h, jointWidth]; omega)
    simpa [words] using word_spec h (a j x) (le.trans_lt lt)
  have hh : 0 < h := by dsimp [h, jointWidth]; omega
  obtain ⟨spec, price⟩ :=
    bitDP_spec A hh (digitList b) (digitList_spec b).2 R (fun j => words[j].get) a
      (fun j x => ⟨by rw [(wp j x).1], (wp j x).2.le⟩) (scalarShift blank read site) L
  refine
    ⟨?_, by simpa only [out, nativeBitDP, words, a, A, h, (digitList_spec b).1] using price⟩
  intro i
  have fits := numerator_bits A R a (fun _ => b) norm (scalarShift blank read site) L i
  have qfit : q[i] < 2 ^ h :=
    fits.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by simp [h, jointWidth]))
  exact
    ⟨(spec i).1.eq_of_lt_of_lt
        ((value_fits _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (spec i).2)) qfit,
      (spec i).2⟩

end C200.Coding.InnerBits
