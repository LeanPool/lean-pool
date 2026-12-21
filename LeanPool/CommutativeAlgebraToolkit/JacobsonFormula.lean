/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.RingTheory.Derivation.Lie
import TauCeti.RingTheory.Derivation.Basic

/-!
# Jacobson's formula

Let `p` be a prime and `R` an associative ring in which `p = 0`. For `a, b : R`,
`(a + b)ᵖ = aᵖ + bᵖ + ∑_{i=1}^{p-1} sᵢ(a, b)`, where `i sᵢ(a, b)` is the coefficient of
`t^{i-1}` in `ad(t a + b)^{p-1}(a)` (`JacobsonFormula.add_pow_eq_add_sum_lieTerm`). Each
`sᵢ(a, b)` is a Lie polynomial in `a` and `b`: it lies in every additive subgroup closed under
brackets containing `a` and `b` (`JacobsonFormula.lieTerm_mem`), and it is natural for additive
bracket-preserving maps (`JacobsonFormula.lieTerm_map`). The formula is the identity behind the
`p`-th power map of a restricted Lie algebra; Mathlib has it only for commuting `a` and `b`
(`add_pow_char_of_commute`).

The proof works in `R[t]`: `sᵢ(a, b)` is the coefficient of `tⁱ` in `(t a + b)ᵖ`
(`JacobsonFormula.lieTerm_eq_coeff`), because the derivative in `t` of `(t a + b)ᵖ` is
`∑ᵢ qⁱ a q^{p-1-i} = ad(q)^{p-1}(a)` for `q = t a + b`, by Leibniz's rule in characteristic `p`;
evaluating at `t = 1` gives the formula.

As an application, for derivations `D, D'` of a commutative algebra `A` of characteristic `p`,
`Dᵖ` is again a derivation (`Derivation.powChar`), and
`(D + D')ᵖ = Dᵖ + D'ᵖ + ∑ sᵢ(D, D')` as derivations, the `sᵢ` computed with the bracket of
derivations (`Derivation.powChar_add`).

This file adapts the general algebra from GrothendieckArchivesProofs. The two source files
develop [Jacobson's formula][jacobson-source] and the
[characteristic-`p` Leibniz calculations][leibniz-source].

[jacobson-source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/d8e27f9833054b5b0081982e9064b2d3ba01b553/Grothendieck/AlgebraicGeometry/Folder93Jacobson.lean
[leibniz-source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/d8e27f9833054b5b0081982e9064b2d3ba01b553/Grothendieck/AlgebraicGeometry/Folder93.lean

## Main statements

* `JacobsonFormula.adCoeff`: the coefficient of `tᵏ` in `ad(t a + b)ⁿ (a)`, by recursion.
* `JacobsonFormula.lieTerm`: Jacobson's Lie polynomials `sᵢ(a, b)`.
* `JacobsonFormula.add_pow_eq_add_sum_lieTerm`: Jacobson's formula.
* `Derivation.powChar_add`: Jacobson's formula for derivations.

## References

* N. Jacobson, *Lie algebras*, Interscience (1962), chapter V, § 7.
* N. Katz, « Nilpotent connections and the monodromy theorem », Publ. Math. IHÉS 39 (1970),
  equations (5.0.2) and (5.2.6), here in the algebraic setting of commutative algebras of
  characteristic `p`.
-/

@[expose] public section

namespace JacobsonFormula

open Finset Polynomial

section Lie

variable {L : Type*} [AddMonoid L] [Bracket L L] {L' : Type*} [AddMonoid L'] [Bracket L' L']

/-- The coefficient of `tᵏ` in `ad(t a + b)ⁿ (a)`, by the recursion
`cₙ₊₁,ₖ = [b, cₙₖ] + [a, cₙ,ₖ₋₁]`. -/
def adCoeff (a b : L) : ℕ → ℕ → L
  | 0, 0 => a
  | 0, _ + 1 => 0
  | n + 1, 0 => ⁅b, adCoeff a b n 0⁆
  | n + 1, k + 1 => ⁅b, adCoeff a b n (k + 1)⁆ + ⁅a, adCoeff a b n k⁆

/-- Jacobson's Lie polynomials `sᵢ(a, b) = i⁻¹ · [t^{i-1}] ad(t a + b)^{p-1}(a)`, the inverse of
`i` taken modulo `p`. -/
def lieTerm (p : ℕ) (a b : L) (i : ℕ) : L :=
  ((i : ZMod p)⁻¹).val • adCoeff a b (p - 1) (i - 1)

/-- An additive bracket-preserving map commutes with `adCoeff`. -/
theorem adCoeff_map (f : L →+ L') (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (a b : L) :
    ∀ n k, f (adCoeff a b n k) = adCoeff (f a) (f b) n k
  | 0, 0 => rfl
  | 0, _ + 1 => map_zero f
  | n + 1, 0 => by rw [adCoeff, adCoeff, hf, adCoeff_map f hf a b n 0]
  | n + 1, k + 1 => by
    rw [adCoeff, adCoeff, map_add, hf, hf, adCoeff_map f hf a b n (k + 1),
      adCoeff_map f hf a b n k]

/-- Naturality of the `sᵢ`: `f (sᵢ(a, b)) = sᵢ(f a, f b)` for `f` additive and
bracket-preserving. -/
theorem lieTerm_map (f : L →+ L') (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (p : ℕ) (a b : L)
    (i : ℕ) : f (lieTerm p a b i) = lieTerm p (f a) (f b) i := by
  rw [lieTerm, lieTerm, map_nsmul, adCoeff_map f hf]

/-- `adCoeff a b n k` lies in any additive submonoid closed under brackets containing `a` and
`b`. -/
theorem adCoeff_mem (H : AddSubmonoid L) (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ ∈ H) {a b : L}
    (ha : a ∈ H) (hb : b ∈ H) : ∀ n k, adCoeff a b n k ∈ H
  | 0, 0 => ha
  | 0, _ + 1 => H.zero_mem
  | n + 1, 0 => hH _ hb _ (adCoeff_mem H hH ha hb n 0)
  | n + 1, k + 1 =>
    H.add_mem (hH _ hb _ (adCoeff_mem H hH ha hb n (k + 1)))
      (hH _ ha _ (adCoeff_mem H hH ha hb n k))

/-- The `sᵢ` are Lie polynomials: `sᵢ(a, b)` lies in every additive submonoid closed under
brackets that contains `a` and `b`. -/
theorem lieTerm_mem (H : AddSubmonoid L) (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ ∈ H) {a b : L}
    (ha : a ∈ H) (hb : b ∈ H) (p i : ℕ) : lieTerm p a b i ∈ H :=
  H.nsmul_mem (adCoeff_mem H hH ha hb _ _) _

end Lie

section CharLemmas

variable {R : Type*} [Semiring R] (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0)
include hR

/-- If `p = 0` in `R`, then `p.choose k • z = 0` for `0 < k < p`. -/
theorem nsmul_choose_eq_zero {k : ℕ} (hk0 : k ≠ 0) (hkp : k < p) (z : R) :
    p.choose k • z = 0 := by
  obtain ⟨j, hj⟩ := Nat.Prime.dvd_choose_self hp.out hk0 hkp
  rw [nsmul_eq_mul, hj, Nat.cast_mul, hR, zero_mul, zero_mul]

/-- If `p = 0` in `R`, then `i` times a representative of `i⁻¹ mod p` is `1` in `R`. -/
theorem natCast_mul_inv_val (i : ℕ) (hi0 : 0 < i) (hip : i < p) :
    ((i * ((i : ZMod p)⁻¹).val : ℕ) : R) = 1 := by
  have hz : ((i : ZMod p)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hi0 h) (by omega)
  have h1 : ((i * ((i : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hz]
  have hmod : (i * ((i : ZMod p)⁻¹).val) % p = 1 := by
    rw [← ZMod.val_natCast, h1, ZMod.val_one]
  rw [← Nat.div_add_mod (i * ((i : ZMod p)⁻¹).val) p, hmod, Nat.cast_add, Nat.cast_mul, hR,
    zero_mul, zero_add, Nat.cast_one]

private theorem sum_antidiagonal_choose_eq_endpoints (f : ℕ → ℕ → R) :
    (∑ ij ∈ antidiagonal p, p.choose ij.1 • f ij.1 ij.2) = f 0 p + f p 0 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.choose i • f i j),
    sum_range_succ', sum_eq_single (p - 1)]
  · simp [Nat.sub_add_cancel (Nat.Prime.one_le hp.out), add_comm]
  · intro k hk hne
    have hklt := mem_range.mp hk
    exact nsmul_choose_eq_zero p hR (Nat.succ_ne_zero k) (by omega) _
  · intro h
    exact (h (mem_range.mpr (Nat.sub_lt hp.out.pos Nat.one_pos))).elim

end CharLemmas

section Leibniz

variable {A R : Type*} [Semiring R] (M : A → R) (D : A → A) (L : R)
  (hL : ∀ c, L * M c = M c * L + M (D c))
include hL

/-- Leibniz's rule for `Lⁿ` against a family `M c` with `[L, M c] = M (D c)`. -/
theorem pow_mul_eq_sum (n : ℕ) (c : A) :
    L ^ n * M c = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (M (D^[ij.1] c) * L ^ ij.2) := by
  have key : ∀ x j, L * (M x * L ^ j) = M x * L ^ (j + 1) + M (D x) * L ^ j := fun x j => by
    rw [← mul_assoc, hL, add_mul, mul_assoc, ← pow_succ']
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => M (D^[i] c) * L ^ j) n, pow_succ',
      mul_assoc, ih, mul_sum]
    simp only [mul_smul_comm, key, smul_add, sum_add_distrib, Function.iterate_succ_apply']
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

variable (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0)
include hR

/-- In characteristic `p`, `[Lᵖ, M c] = M (Dᵖ c)`. -/
theorem pow_char_mul (c : A) : L ^ p * M c = M c * L ^ p + M (D^[p] c) := by
  rw [pow_mul_eq_sum M D L hL]
  simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using
    sum_antidiagonal_choose_eq_endpoints p hR (fun i j => M (D^[i] c) * L ^ j)

/-- In characteristic `p`, `∑ᵢ Lⁱ (M c) L^{p-1-i} = M (D^{p-1} c)`. -/
theorem sum_pow_mul_pow (c : A) :
    ∑ i ∈ range p, L ^ i * M c * L ^ (p - 1 - i) = M (D^[p - 1] c) := by
  have hs : ∀ n k, ∑ i ∈ range n, i.choose k = n.choose (k + 1) := fun n k => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  have step : ∀ i ∈ range p, L ^ i * M c * L ^ (p - 1 - i) =
      ∑ k ∈ range p, i.choose k • (M (D^[k] c) * L ^ (p - 1 - k)) := by
    intro i hi
    rw [mem_range] at hi
    rw [pow_mul_eq_sum M D L hL, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k j => i.choose k • (M (D^[k] c) * L ^ j)), sum_mul]
    symm
    rw [← sum_subset (range_subset_range.2 (by omega : i + 1 ≤ p)) fun k _ hk => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), zero_smul]]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [smul_mul_assoc, mul_assoc, ← pow_add]
    congr 3
    omega
  rw [sum_congr rfl step, sum_comm]
  simp_rw [← sum_smul, hs]
  rw [sum_eq_single (p - 1)]
  · simp [Nat.sub_add_cancel (Nat.Prime.one_le hp.out)]
  · intro k hk hne
    exact nsmul_choose_eq_zero p hR (Nat.succ_ne_zero k) (by simp at hk; omega) _
  · intro h; simp at h; have := (Nat.Prime.one_le hp.out); omega

end Leibniz

section Ring

variable {R : Type*} [Ring R]

/-- `adCoeff a b n k` is the coefficient of `tᵏ` in `ad(t a + b)ⁿ (a)`, computed in `R[t]`. -/
theorem coeff_iterate_lie (a b : R) :
    ∀ n k, ((⁅C b + X * C a, ·⁆)^[n] (C a)).coeff k = adCoeff a b n k
  | 0, 0 => by simp [adCoeff]
  | 0, k + 1 => by simp [adCoeff]
  | n + 1, k => by
    set P := (⁅C b + X * C a, ·⁆)^[n] (C a) with hP
    have hX : P * (X * C a) = X * (P * C a) := by
      rw [← mul_assoc, ← mul_assoc, (commute_X P).eq]
    rw [Function.iterate_succ_apply', ← hP, Ring.lie_def, add_mul, mul_add, hX, mul_assoc]
    rcases k with _ | k
    · rw [adCoeff, ← coeff_iterate_lie a b n 0, ← hP, Ring.lie_def]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_mul_C, coeff_X_mul_zero, add_zero]
    · rw [adCoeff, ← coeff_iterate_lie a b n (k + 1), ← coeff_iterate_lie a b n k, ← hP,
        Ring.lie_def, Ring.lie_def]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_mul_C, coeff_X_mul]
      abel

variable (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0)
include hR

/-- The derivative in `t` of `(t a + b)ᵖ` is `ad(t a + b)^{p-1}(a)`. -/
theorem derivative_pow (a b : R) :
    derivative ((C b + X * C a) ^ p) = (⁅C b + X * C a, ·⁆)^[p - 1] (C a) := by
  set q : R[X] := C b + X * C a
  have hdpow : ∀ n, derivative (q ^ n) = ∑ i ∈ range n, q ^ i * C a * q ^ (n - 1 - i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have dq : derivative q = C a := by simp [q]
      rw [pow_succ, derivative_mul, ih, dq, sum_range_succ, sum_mul]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
      · rw [mem_range] at hi
        rw [mul_assoc, ← pow_succ, show n - 1 - i + 1 = n + 1 - 1 - i by omega]
      · simp
  have hP : ((p : ℕ) : R[X]) = 0 := by rw [← map_natCast C, hR, C_0]
  rw [hdpow]
  exact sum_pow_mul_pow id (⁅q, ·⁆) q (fun c => by simp [Ring.lie_def]) p hP (C a)

/-- `i sᵢ(a, b)` is the coefficient of `t^{i-1}` in `ad(t a + b)^{p-1}(a)`. -/
theorem natCast_mul_lieTerm (a b : R) (i : ℕ) (hi0 : 0 < i) (hip : i < p) :
    (i : R) * lieTerm p a b i = adCoeff a b (p - 1) (i - 1) := by
  rw [lieTerm, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, natCast_mul_inv_val p hR i hi0 hip,
    one_mul]

/-- `sᵢ(a, b)` is the coefficient of `tⁱ` in `(t a + b)ᵖ`, for `1 ≤ i ≤ p - 1`. -/
theorem lieTerm_eq_coeff (a b : R) (i : ℕ) (hi0 : 0 < i) (hip : i < p) :
    lieTerm p a b i = ((C b + X * C a) ^ p).coeff i := by
  have hd := congrArg (·.coeff (i - 1)) (derivative_pow p hR a b)
  simp only [coeff_derivative, coeff_iterate_lie, Nat.sub_add_cancel hi0] at hd
  rw [lieTerm, ← hd, nsmul_eq_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hi0, ← mul_assoc,
    (Nat.cast_commute _ _).eq, mul_assoc, ← Nat.cast_mul, mul_comm,
    natCast_mul_inv_val p hR i hi0 hip, mul_one]

/-- **Jacobson's formula**: in a ring with `p = 0`, `p` prime,
`(a + b)ᵖ = aᵖ + bᵖ + ∑_{i=1}^{p-1} sᵢ(a, b)`, the `sᵢ` Lie polynomials in `a` and `b`. -/
theorem add_pow_eq_add_sum_lieTerm (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p + ∑ i ∈ Ico 1 p, lieTerm p a b i := by
  set q : R[X] := C b + X * C a with hq
  have hp1 := hp.out.one_lt
  have hdeg : q.natDegree ≤ 1 := by
    rw [hq, X_mul, add_comm]; exact natDegree_linear_le (a := a) (b := b)
  have hdegp : (q ^ p).natDegree < p + 1 :=
    Nat.lt_succ_of_le (natDegree_pow_le.trans (by nlinarith))
  have ev : ∀ x : R, (∀ r, Commute r x) → eval x (q ^ p) = (b + a * x) ^ p := by
    intro x hx
    change eval₂RingHom' (RingHom.id _) x hx (q ^ p) = _
    rw [map_pow]
    change (eval₂ (RingHom.id _) x (C b + X * C a)) ^ p = _
    rw [eval₂_add, eval₂_C, eval₂_X_mul, eval₂_C, RingHom.id_apply, RingHom.id_apply]
  have h1 := ev 1 fun r => Commute.one_right r
  rw [eval_eq_sum_range' hdegp, mul_one] at h1
  simp only [one_pow, mul_one] at h1
  have h0 : (q ^ p).coeff 0 = b ^ p := by
    rw [coeff_zero_eq_eval_zero, ev 0 fun r => Commute.zero_right r, mul_zero, add_zero]
  have hpp : (q ^ p).coeff p = a ^ p := by
    have hc := coeff_pow_of_natDegree_le (m := p) hdeg
    rw [mul_one] at hc
    rw [hc, hq]
    simp
  rw [add_comm a b, ← h1, sum_range_succ, hpp, sum_range_eq_add_Ico _ hp.out.pos, h0,
    sum_congr rfl fun i hi => (lieTerm_eq_coeff p hR a b i (mem_Ico.mp hi).1
      (mem_Ico.mp hi).2).symm]
  abel

end Ring

end JacobsonFormula

namespace Derivation

open JacobsonFormula

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
  (p : ℕ) [hp : Fact p.Prime] [CharP A p]

omit hp in
/-- In characteristic `p`, the natural number `p` vanishes in `Module.End R A`. -/
theorem natCast_char_end : ((p : ℕ) : Module.End R A) = 0 := by
  ext x
  rw [natCast_apply_eq_smul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    LinearMap.zero_apply]

/-- In characteristic `p`, the iterate `Dᵖ` of a derivation satisfies Leibniz's rule. -/
theorem iterate_char_leibniz (D : Derivation R A A) (x y : A) :
    D^[p] (x * y) = x * D^[p] y + D^[p] x * y := by
  rw [D.iterate_apply_mul]
  exact sum_antidiagonal_choose_eq_endpoints p (CharP.cast_eq_zero A p)
    (fun i j => D^[i] x * D^[j] y)

/-- In characteristic `p`, the `p`-th power `Dᵖ` of a derivation, as a derivation. -/
def powChar (D : Derivation R A A) : Derivation R A A :=
  Derivation.mk' ((D : Module.End R A) ^ p) fun x y => by
    simp only [pow_apply_eq_iterate, coeFn_coe, iterate_char_leibniz, smul_eq_mul]
    ring

@[simp]
theorem powChar_apply (D : Derivation R A A) (x : A) : D.powChar p x = D^[p] x := by
  simp [powChar, pow_apply_eq_iterate]

/-- **Jacobson's formula for derivations**: in characteristic `p`,
`(D + D')ᵖ = Dᵖ + D'ᵖ + ∑_{i=1}^{p-1} sᵢ(D, D')` as derivations, each `sᵢ(D, D')` an iterated
bracket of derivations. -/
theorem powChar_add (D D' : Derivation R A A) :
    (D + D').powChar p = D.powChar p + D'.powChar p + ∑ i ∈ Finset.Ico 1 p, lieTerm p D D' i := by
  let toEnd : Derivation R A A →+ Module.End R A :=
    AddMonoidHom.mk' (fun D => (D : Module.End R A)) fun _ _ => rfl
  have h := add_pow_eq_add_sum_lieTerm p (natCast_char_end (R := R) p) (toEnd D) (toEnd D')
  simp only [← lieTerm_map toEnd (fun _ _ => commutator_coe_linear_map), ← map_sum,
    ← map_add] at h
  ext c
  have hc := LinearMap.congr_fun h c
  simp only [pow_apply_eq_iterate, LinearMap.add_apply] at hc
  rw [powChar_apply, add_apply, add_apply, powChar_apply, powChar_apply]
  exact hc

end Derivation
