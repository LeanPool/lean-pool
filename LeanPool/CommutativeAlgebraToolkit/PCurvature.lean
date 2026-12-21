/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import LeanPool.CommutativeAlgebraToolkit.JacobsonFormula
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.IntervalCases

/-!
# Connections and their `p`-curvature

Let `A` be a commutative ring of prime characteristic `p` and `M` an `A`-module. A
**connection** `∇` on `M` attaches to every derivation `D` of `A` an additive endomorphism `∇_D`
of `M` satisfying Leibniz's rule `∇_D (c • m) = c • ∇_D m + D c • m`, additively and `A`-linearly
in `D` (`Connection`). Since `Dᵖ` is again a derivation (`Derivation.powChar`), the
**`p`-curvature** `ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}` is defined (`Connection.pCurvature`). This file proves
the three basic properties of `ψ` of Katz (5.2):

* `ψ(D)` is `A`-linear (`Connection.pCurvature_apply_smul`, `Connection.pCurvatureLinear`);
* `ψ(f D) = fᵖ ψ(D)` (`Connection.pCurvature_smul`), from **Hochschild's formula**
  `(f D)ᵖ = fᵖ Dᵖ + (f D)^{p-1}(f) D` (`HochschildFormula.mul_pow_char`,
  `Derivation.powChar_smul`);
* `ψ(D + D') = ψ(D) + ψ(D')` for an integrable connection (`Connection.pCurvature_add`), from
  Jacobson's formula (`JacobsonFormula.add_pow_eq_add_sum_lieTerm`).

The module is arbitrary (no finiteness or projectivity), derivations are absolute (over `ℤ`; an
`R`-linear derivation restricts to one), and no integrability is assumed except for additivity.

Hochschild's formula is proved in any ring `R` with a ring map `S : A → R` and an element `N`
with `N S(c) = S(c) N + S(D c)`, so it applies at once to `End(A)` and to `End(M)`. Expanding
`(S f · N)ⁿ = ∑ₖ S(aₙₖ) Nᵏ` with coefficients `aₙₖ ∈ A` given by a recursion in `f` and `D`
(`HochschildFormula.coeff`), the middle coefficients `a_{p,k}`, `2 ≤ k < p`, vanish
(`HochschildFormula.coeff_char_eq_zero`). This is read off in a model, the coefficient sequences
of `A[X]` with `N = D + d/dX`, where the powers of `N` are independent over `A`.

This file adapts general algebra developed in GrothendieckArchivesProofs while formalising
Grothendieck's notes (folder 93 of the Montpellier fonds): the
[connections][connections-source], [Hochschild's formula][hochschild-source] and
[additivity][jacobson-source] files.

[connections-source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/04ecf6d330320a4209fff67a7b16aeac2c27f4aa/Grothendieck/AlgebraicGeometry/Folder93Connections.lean
[hochschild-source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/04ecf6d330320a4209fff67a7b16aeac2c27f4aa/Grothendieck/AlgebraicGeometry/Folder93Hochschild.lean
[jacobson-source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/04ecf6d330320a4209fff67a7b16aeac2c27f4aa/Grothendieck/AlgebraicGeometry/Folder93Jacobson.lean

## Main statements

* `Connection`, `Connection.IsIntegrable`, `Connection.pCurvature`.
* `HochschildFormula.mul_pow_char`, `Derivation.powChar_smul`: Hochschild's formula.
* `Connection.pCurvature_apply_smul`, `Connection.pCurvature_smul`, `Connection.pCurvature_add`.

## References

* N. Katz, « Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin », Publ. Math. IHÉS 39 (1970), § 5.
* G. Hochschild, « Simple algebras with purely inseparable splitting fields of exponent 1 »,
  Trans. Amer. Math. Soc. 79 (1955), 477–489.
-/

@[expose] public section

open Finset

namespace Connection

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

local notation "σ" => Module.toModuleEnd ℤ (S := A) M

/-- `N` is a connection along `δ`: `N (c • m) = c • N m + δ c • m`. -/
def IsAlong (δ : A → A) (N : Module.End ℤ M) : Prop :=
  ∀ (c : A) (m : M), N (c • m) = c • N m + δ c • m

variable {δ : A → A} {N : Module.End ℤ M}

/-- Leibniz's rule as an identity of operators: `N ∘ c = c ∘ N + δ c`. -/
theorem IsAlong.comm (h : IsAlong δ N) (c : A) : N * σ c = σ c * N + σ (δ c) := by
  ext m
  simp [h c m]

/-- A connection along `δ` commutes with the scalars killed by `δ`. -/
theorem IsAlong.commute (h : IsAlong δ N) {c : A} (hc : δ c = 0) : Commute N (σ c) := by
  have := h.comm c
  rwa [hc, map_zero, add_zero] at this

variable (A) in
/-- In characteristic `p`, the integer `p` acts by zero on an `A`-module. -/
theorem natCast_end_eq_zero (p : ℕ) [CharP A p] : ((p : ℕ) : Module.End ℤ M) = 0 := by
  ext m
  rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]
  rfl

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **The `p`-curvature is `A`-linear**: if `N` is a connection along `D` and `N'` one along
`Dᵖ`, then `Nᵖ - N'` commutes with the scalars. -/
theorem IsAlong.pow_sub_apply_smul (D : Derivation ℤ A A) {N N' : Module.End ℤ M}
    (hN : IsAlong D N) (hN' : IsAlong (D^[p]) N') (c : A) (m : M) :
    (N ^ p - N') (c • m) = c • (N ^ p - N') m := by
  have h := congrArg (· m)
    (JacobsonFormula.pow_char_mul σ D N hN.comm p (natCast_end_eq_zero A p) c)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, Module.toModuleEnd_apply,
    DistribSMul.toLinearMap_apply] at h
  simp only [LinearMap.sub_apply, h, hN' c m, smul_sub]
  abel

end Connection

namespace HochschildFormula

variable {A : Type*} [CommRing A] (f : A) (D : Derivation ℤ A A)

/-- The coefficients of `(f D)ⁿ = ∑ₖ aₙₖ Dᵏ`: `a₀₀ = 1` and
`aₙ₊₁,ₖ = f D(aₙₖ) + f aₙ,ₖ₋₁`. -/
def coeff : ℕ → ℕ → A
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => f * D (coeff n 0)
  | n + 1, k + 1 => f * D (coeff n (k + 1)) + f * coeff n k

theorem coeff_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → coeff f D n k = 0
  | 0, k, h => by simp [coeff, Nat.pos_iff_ne_zero.mp h]
  | n + 1, k + 1, h => by
    simp [coeff, coeff_eq_zero_of_lt (n := n) (k := k + 1) (by omega),
      coeff_eq_zero_of_lt (n := n) (k := k) (by omega)]

theorem coeff_self : ∀ n : ℕ, coeff f D n n = f ^ n
  | 0 => by simp [coeff]
  | n + 1 => by
    simp [coeff, coeff_eq_zero_of_lt f D (Nat.lt_succ_self n), coeff_self n, pow_succ']

theorem coeff_succ_zero : ∀ n : ℕ, coeff f D (n + 1) 0 = 0
  | 0 => by simp [coeff]
  | n + 1 => by rw [coeff.eq_2, coeff_succ_zero n, map_zero, mul_zero]

theorem coeff_succ_one : ∀ n : ℕ, coeff f D (n + 1) 1 = (fun c => f * D c)^[n] f
  | 0 => by simp [coeff]
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← coeff_succ_one n, coeff.eq_3, coeff_succ_zero, mul_zero,
      add_zero]

section Expansion

variable {R : Type*} [Ring R] (S : A →+* R) (N : R)
  (hN : ∀ c, N * S c = S c * N + S (D c))
include hN

/-- **Expansion of `(f N)ⁿ`.** If `N S(c) = S(c) N + S(D c)`, then
`(S f · N)ⁿ = ∑ₖ S(aₙₖ) Nᵏ`. -/
theorem pow_eq_sum (n : ℕ) :
    (S f * N) ^ n = ∑ k ∈ range (n + 1), S (coeff f D n k) * N ^ k := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have h0 : coeff f D n (n + 1) = 0 := coeff_eq_zero_of_lt f D (Nat.lt_succ_self n)
    have hterm : ∀ k, S f * N * (S (coeff f D n k) * N ^ k) =
        S (f * coeff f D n k) * N ^ (k + 1) + S (f * D (coeff f D n k)) * N ^ k := by
      intro k
      rw [pow_succ', mul_assoc, ← mul_assoc N, hN, map_mul, map_mul]
      simp only [add_mul, mul_add, mul_assoc]
    rw [pow_succ', ih, mul_sum, sum_congr rfl fun k _ => hterm k, sum_add_distrib,
      sum_range_succ' (fun k => S (coeff f D (n + 1) k) * N ^ k)]
    simp only [coeff, map_add, add_mul, sum_add_distrib]
    rw [sum_range_succ (fun k => S (f * D (coeff f D n (k + 1))) * N ^ (k + 1)),
      sum_range_succ' (fun k => S (f * D (coeff f D n k)) * N ^ k), h0]
    simp only [map_zero, mul_zero, zero_mul, add_zero, pow_zero]
    abel

end Expansion

section Commutator

variable {R : Type*} [Ring R]

/-- If `T μ = μ T + Z`, then `Tⁿ⁺¹ μ = μ Tⁿ⁺¹ + ∑ᵢ Tⁱ Z Tⁿ⁻ⁱ`. -/
theorem pow_succ_mul_eq_add_sum (T μ Z : R) (h : T * μ = μ * T + Z) (n : ℕ) :
    T ^ (n + 1) * μ = μ * T ^ (n + 1) + ∑ i ∈ range (n + 1), T ^ i * Z * T ^ (n - i) := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [pow_succ' T (n + 1), mul_assoc, ih, mul_add, ← mul_assoc, h, sum_range_succ' _ (n + 1),
      mul_sum, add_mul]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right, pow_succ', mul_assoc]
    abel

/-- If `N μ = μ N + 1`, then `Nᵏ⁺¹ μ = μ Nᵏ⁺¹ + (k + 1) Nᵏ`. -/
theorem pow_succ_mul_of_mul_eq (N μ : R) (h : N * μ = μ * N + 1) (k : ℕ) :
    N ^ (k + 1) * μ = μ * N ^ (k + 1) + (k + 1) • N ^ k := by
  rw [pow_succ_mul_eq_add_sum N μ 1 h k]
  congr 1
  simp only [mul_one, ← pow_add]
  rw [sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (by simp at hi; omega)], sum_const,
    card_range]

/-- The commutator with `μ` of `∑ₖ S(bₖ) Nᵏ`, when `N μ = μ N + 1` and `μ` commutes with `S`. -/
theorem sum_mul_eq (S : A →+* R) (N μ : R) (h : N * μ = μ * N + 1)
    (hμ : ∀ c, S c * μ = μ * S c) (b : ℕ → A) (n : ℕ) :
    (∑ k ∈ range (n + 1), S (b k) * N ^ k) * μ =
      μ * (∑ k ∈ range (n + 1), S (b k) * N ^ k) +
        ∑ j ∈ range n, S ((j + 1) • b (j + 1)) * N ^ j := by
  have term : ∀ j, S (b (j + 1)) * N ^ (j + 1) * μ =
      μ * (S (b (j + 1)) * N ^ (j + 1)) + S ((j + 1) • b (j + 1)) * N ^ j := by
    intro j
    rw [mul_assoc, pow_succ_mul_of_mul_eq N μ h, mul_add, ← mul_assoc, hμ, mul_assoc, map_nsmul,
      mul_smul_comm, smul_mul_assoc]
  rw [sum_range_succ', add_mul, sum_mul, mul_add, mul_sum, sum_congr rfl fun j _ => term j,
    sum_add_distrib]
  simp only [pow_zero, mul_one, hμ]
  abel

end Commutator

section Model

/-! The model: `ℕ → A`, read as `A[X]` by coefficients, with `N = D + d/dX` and `μ = X ·`. -/

local notation "σ" => Module.toModuleEnd ℤ (S := A) (ℕ → A)

/-- `N = D + d/dX` on the coefficient sequences of `A[X]`. -/
def modelN : Module.End ℤ (ℕ → A) :=
  (AddMonoidHom.mk' (fun (g : ℕ → A) i => D (g i) + ((i : A) + 1) * g (i + 1)) fun g h => by
    funext i; simp only [Pi.add_apply, map_add]; ring).toIntLinearMap

/-- `μ = X ·` on the coefficient sequences of `A[X]`. -/
def modelShift : Module.End ℤ (ℕ → A) :=
  (AddMonoidHom.mk' (fun (g : ℕ → A) i => if i = 0 then 0 else g (i - 1)) fun g h => by
    funext i; by_cases hi : i = 0 <;> simp [hi]).toIntLinearMap

theorem modelN_apply (g : ℕ → A) (i : ℕ) :
    modelN D g i = D (g i) + ((i : A) + 1) * g (i + 1) := rfl

theorem modelShift_apply (g : ℕ → A) (i : ℕ) :
    (modelShift : Module.End ℤ (ℕ → A)) g i = if i = 0 then 0 else g (i - 1) := rfl

theorem modelN_isAlong : Connection.IsAlong D (modelN D) := by
  intro c g
  funext i
  simp only [modelN_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Derivation.leibniz]
  ring

theorem modelN_mul_shift : modelN D * modelShift = modelShift * modelN D + 1 := by
  ext g i
  rcases i with _ | i
  · simp [modelN_apply, modelShift_apply]
  · simp only [mul_apply_eq_comp, modelN_apply, modelShift_apply, LinearMap.add_apply,
      one_apply_eq_self, Pi.add_apply, Nat.add_sub_cancel, add_eq_zero, one_ne_zero,
      and_false, ↓reduceIte]
    push_cast
    ring

theorem smul_mul_shift (c : A) : σ c * modelShift = modelShift * σ c := by
  ext g i
  simp only [mul_apply_eq_comp, Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply,
    Pi.smul_apply, modelShift_apply]
  split_ifs <;> simp

/-- The constant polynomial `1`, killed by `N`. -/
def vacuum : ℕ → A := fun i => if i = 0 then 1 else 0

theorem modelN_vacuum : modelN D (vacuum : ℕ → A) = 0 := by
  funext i
  by_cases hi : i = 0 <;> simp [modelN_apply, vacuum, hi]

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

omit [CharP A p] in
/-- In characteristic `p`, `z * n = 0` with `0 < n < p` forces `z = 0`. -/
theorem eq_zero_of_mul_natCast {R : Type*} [Ring R] (hR : (p : R) = 0) {n : ℕ} (hn0 : 0 < n)
    (hnp : n < p) {z : R} (h : z * n = 0) : z = 0 := by
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.coprime_of_lt_prime hn0.ne' hnp hp.out).symm (Nat.Prime.one_lt hp.out)
  have h1 : ((n * k : ℕ) : R) = 1 := by
    rw [← Nat.div_add_mod (n * k) p, hk, Nat.cast_add, Nat.cast_mul, hR, zero_mul, zero_add,
      Nat.cast_one]
  rw [← mul_one z, ← h1, Nat.cast_mul, ← mul_assoc, h, zero_mul]

/-- **Independence of the powers of `N` in the model**: if `∑_{j<n} S(bⱼ) Nʲ = 0` with `n ≤ p`,
all `bⱼ` vanish. -/
theorem model_indep : ∀ (n : ℕ), n ≤ p → ∀ (b : ℕ → A),
    ∑ j ∈ range n, σ (b j) * modelN D ^ j = 0 → ∀ j < n, b j = 0
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, hn, b, h, j, hj => by
    have hb0 : b 0 = 0 := by
      have h1 := congrArg (fun φ : Module.End ℤ (ℕ → A) => φ vacuum 0) h
      simp only [sum_range_succ', LinearMap.add_apply, LinearMap.sum_apply,
        mul_apply_eq_comp, pow_succ, modelN_vacuum, map_zero, sum_const_zero, zero_add,
        pow_zero, Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply, Pi.smul_apply,
        vacuum, ↓reduceIte, smul_eq_mul, mul_one, LinearMap.zero_apply, Pi.zero_apply] at h1
      exact h1
    have hc := sum_mul_eq σ (modelN D) modelShift (modelN_mul_shift D) smul_mul_shift b n
    rw [h, zero_mul, mul_zero, zero_add] at hc
    have ih := model_indep n (by omega) (fun j => (j + 1) • b (j + 1)) hc.symm
    rcases j with _ | j
    · exact hb0
    · have := ih j (by omega)
      rw [nsmul_eq_mul, mul_comm] at this
      exact eq_zero_of_mul_natCast p (CharP.cast_eq_zero A p) (Nat.succ_pos j) (by omega) this

/-- **The middle coefficients of `(f D)ᵖ` vanish** in characteristic `p`: `a_{p,k} = 0` for
`2 ≤ k < p`. -/
theorem coeff_char_eq_zero {k : ℕ} (hk : 2 ≤ k) (hkp : k < p) : coeff f D p k = 0 := by
  set N := modelN D
  set μ : Module.End ℤ (ℕ → A) := modelShift
  have hN : ∀ c, N * σ c = σ c * N + σ (D c) := (modelN_isAlong D).comm
  have hT : ∀ c, σ f * N * σ c = σ c * (σ f * N) + σ (f * D c) := by
    intro c
    rw [mul_assoc, hN, mul_add, ← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc, map_mul]
  have hTμ : σ f * N * μ = μ * (σ f * N) + σ f := by
    rw [mul_assoc, modelN_mul_shift, mul_add, mul_one, ← mul_assoc, smul_mul_shift, mul_assoc]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  have hR : ((p : ℕ) : Module.End ℤ (ℕ → A)) = 0 := Connection.natCast_end_eq_zero A p
  have htele := pow_succ_mul_eq_add_sum (σ f * N) μ (σ f) hTμ (p - 1)
  rw [hp1, JacobsonFormula.sum_pow_mul_pow σ (fun c => f * D c) (σ f * N) hT p hR f] at htele
  rw [pow_eq_sum f D σ N hN, sum_mul_eq σ N μ (modelN_mul_shift D) (fun c => smul_mul_shift c),
    add_right_inj, ← coeff_succ_one, hp1] at htele
  have hz := model_indep D p p le_rfl
    (fun j => (j + 1) • coeff f D p (j + 1) - if j = 0 then coeff f D p 1 else 0) (by
      change ∑ j ∈ range p,
        σ ((j + 1) • coeff f D p (j + 1) - if j = 0 then coeff f D p 1 else 0) * N ^ j = 0
      simp only [map_sub, sub_mul, sum_sub_distrib, htele, apply_ite σ, map_zero, ite_mul,
        zero_mul, sum_ite_eq', mem_range, hp.out.pos, ↓reduceIte, pow_zero, mul_one, sub_self])
    (k - 1) (by omega)
  have hk1 : k - 1 + 1 = k := by omega
  simp only [hk1, show k - 1 ≠ 0 by omega, ↓reduceIte, sub_zero, nsmul_eq_mul] at hz
  rw [mul_comm] at hz
  exact eq_zero_of_mul_natCast p (CharP.cast_eq_zero A p) (by omega) hkp hz

end Model

section Formula

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **Hochschild's formula.** In characteristic `p`, for `N` with `N S(c) = S(c) N + S(D c)` in
any ring, `(S f · N)ᵖ = S(fᵖ) Nᵖ + S((f D)^{p-1} f) N`. -/
theorem mul_pow_char {R : Type*} [Ring R] (S : A →+* R) (N : R)
    (hN : ∀ c, N * S c = S c * N + S (D c)) :
    (S f * N) ^ p = S (f ^ p) * N ^ p + S ((fun c => f * D c)^[p - 1] f) * N := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  have hterm : ∀ k ∈ range (p + 1), S (coeff f D p k) * N ^ k =
      (if k = p then S (f ^ p) * N ^ p else 0) +
        (if k = 1 then S ((fun c => f * D c)^[p - 1] f) * N else 0) := by
    intro k hk
    rw [mem_range] at hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · have h0 := coeff_succ_zero f D (p - 1)
        rw [hp1] at h0
        simp [h0, hp.out.ne_zero.symm]
      · have h1 := coeff_succ_one f D (p - 1)
        rw [hp1] at h1
        simp [h1, hp.out.one_lt.ne]
    · rcases Nat.lt_or_ge k p with hkp | hkp
      · simp [coeff_char_eq_zero f D p hk2 hkp, hkp.ne, show k ≠ 1 by omega]
      · rw [show k = p by omega]
        simp [coeff_self, hp.out.one_lt.ne']
  rw [pow_eq_sum f D S N hN, sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp [hp.out.pos]

end Formula

end HochschildFormula

namespace Derivation

variable {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **Hochschild's formula for derivations**: in characteristic `p`,
`(f D)ᵖ = fᵖ Dᵖ + ((f D)^{p-1} f) D` as derivations. -/
theorem powChar_smul (f : A) (D : Derivation ℤ A A) :
    (f • D).powChar p = f ^ p • D.powChar p + ((fun x => f * D x)^[p - 1] f) • D := by
  have hN : ∀ c, (D : Module.End ℤ A) * Module.toModuleEnd ℤ (S := A) A c =
      Module.toModuleEnd ℤ A c * (D : Module.End ℤ A) + Module.toModuleEnd ℤ A (D c) :=
    Connection.IsAlong.comm (δ := D) fun c m => by
      change D (c * m) = c * D m + D c * m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  have hfD : ⇑(f • D) = fun x => f * D x := by
    funext x
    simp
  ext c
  have h := LinearMap.congr_fun
    (HochschildFormula.mul_pow_char f D p (Module.toModuleEnd ℤ A) (D : Module.End ℤ A) hN) c
  simp only [pow_apply_eq_iterate, LinearMap.add_apply, mul_apply_eq_comp,
    Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply, smul_eq_mul, coeFn_coe] at h
  simp only [powChar_apply, add_apply, smul_apply, smul_eq_mul, hfD]
  exact h

end Derivation

/-- A **connection** on an `A`-module `M`: an additive, `A`-linear map `D ↦ ∇_D` from the
derivations of `A` to the additive endomorphisms of `M`, each `∇_D` satisfying Leibniz's rule
`∇_D (c • m) = c • ∇_D m + D c • m`. -/
structure Connection (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M] where
  /-- The covariant derivative `D ↦ ∇_D`. -/
  toFun : Derivation ℤ A A → Module.End ℤ M
  /-- Leibniz's rule for each `∇_D`. -/
  isAlong : ∀ D : Derivation ℤ A A, Connection.IsAlong D (toFun D)
  /-- `∇` is additive in the derivation. -/
  map_add : ∀ D D' : Derivation ℤ A A, toFun (D + D') = toFun D + toFun D'
  /-- `∇` is `A`-linear in the derivation. -/
  map_smul : ∀ (c : A) (D : Derivation ℤ A A),
    toFun (c • D) = Module.toModuleEnd ℤ (S := A) M c * toFun D

namespace Connection

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

instance : CoeFun (Connection A M) fun _ => Derivation ℤ A A → Module.End ℤ M :=
  ⟨Connection.toFun⟩

variable (nabla : Connection A M)

theorem apply_zero : nabla 0 = 0 := by
  have h := nabla.map_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- A connection is **integrable** (flat) if `∇_{[D, D']} = [∇_D, ∇_{D'}]`. -/
def IsIntegrable : Prop := ∀ D D' : Derivation ℤ A A, nabla ⁅D, D'⁆ = ⁅nabla D, nabla D'⁆

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- The **`p`-curvature** `ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}`. -/
def pCurvature (D : Derivation ℤ A A) : Module.End ℤ M := nabla D ^ p - nabla (D.powChar p)

theorem pCurvature_def (D : Derivation ℤ A A) :
    nabla.pCurvature p D = nabla D ^ p - nabla (D.powChar p) := rfl

/-- **The `p`-curvature `ψ(D)` is `A`-linear.** -/
theorem pCurvature_apply_smul (D : Derivation ℤ A A) (c : A) (m : M) :
    nabla.pCurvature p D (c • m) = c • nabla.pCurvature p D m := by
  have h := nabla.isAlong (D.powChar p)
  have hD : ⇑(D.powChar p) = D^[p] := funext (Derivation.powChar_apply p D)
  rw [hD] at h
  exact IsAlong.pow_sub_apply_smul p D (nabla.isAlong D) h c m

/-- The `p`-curvature `ψ(D)` as an `A`-linear endomorphism of `M`. -/
def pCurvatureLinear (D : Derivation ℤ A A) : M →ₗ[A] M where
  toFun := nabla.pCurvature p D
  map_add' := _root_.map_add _
  map_smul' := nabla.pCurvature_apply_smul p D

@[simp]
theorem pCurvatureLinear_apply (D : Derivation ℤ A A) (m : M) :
    nabla.pCurvatureLinear p D m = nabla.pCurvature p D m := rfl

/-- **`ψ(f D) = fᵖ ψ(D)`**: the `p`-curvature is `p`-linear in the derivation (Katz, 5.2), for
any connection. -/
theorem pCurvature_smul (f : A) (D : Derivation ℤ A A) :
    nabla.pCurvature p (f • D) =
      Module.toModuleEnd ℤ (S := A) M (f ^ p) * nabla.pCurvature p D := by
  simp only [pCurvature, nabla.map_smul, Derivation.powChar_smul, nabla.map_add,
    HochschildFormula.mul_pow_char f D p (Module.toModuleEnd ℤ M) _ (nabla.isAlong D).comm,
    mul_sub]
  abel

/-- **Additivity of the `p`-curvature** (Katz, 5.2): for an integrable connection,
`ψ(D + D') = ψ(D) + ψ(D')`. -/
theorem pCurvature_add (hint : nabla.IsIntegrable) (D D' : Derivation ℤ A A) :
    nabla.pCurvature p (D + D') = nabla.pCurvature p D + nabla.pCurvature p D' := by
  let φ : Derivation ℤ A A →+ Module.End ℤ M := AddMonoidHom.mk' nabla.toFun nabla.map_add
  have hR : ((p : ℕ) : Module.End ℤ M) = 0 := natCast_end_eq_zero A p
  have hsum : nabla (∑ i ∈ Ico 1 p, JacobsonFormula.lieTerm p D D' i) =
      ∑ i ∈ Ico 1 p, JacobsonFormula.lieTerm p (nabla D) (nabla D') i := by
    have hmap : ∀ i, nabla (JacobsonFormula.lieTerm p D D' i) =
        JacobsonFormula.lieTerm p (nabla D) (nabla D') i := fun i =>
      JacobsonFormula.lieTerm_map φ hint p D D' i
    rw [← sum_congr rfl fun i _ => hmap i]
    exact map_sum φ _ _
  simp only [pCurvature, nabla.map_add, Derivation.powChar_add, hsum,
    JacobsonFormula.add_pow_eq_add_sum_lieTerm p hR (nabla D) (nabla D')]
  abel

end Connection
