/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Filtration
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic

/-!
# Chebotarev's theorem on the minors of the Fourier matrix of prime order

Let `p` be a prime and `ζ` a primitive `p`-th root of unity in a field of characteristic zero.
Every square minor of the Fourier matrix `(ζ^{ij})_{0 ≤ i, j < p}` is nonzero
(`IsPrimitiveRoot.det_pow_mul_ne_zero`): for injective `a, b : Fin n → Fin p`, the matrix
`(ζ^{a_i b_j})` is invertible. This gives the prime case of Grothendieck's question to Kostant
on Borel subgroups through tori in apposition in `PGL_p` (hexagon:2612.01515, Proposition 2.2).

The proof follows Frenkel's reduction and descent (arXiv:math/0312398). The finite-field step
uses the Vandermonde argument from the [upstream formalization][chebotarev] in place of the
degree induction in Frenkel's Lemma 2. Work in the Noetherian domain `R = ℤ[X]/(Φ_p)`, which
embeds in the field by `X ↦ ζ` (`toField`, `toField_injective`). Reduction `ψ : R → 𝔽_p` sends
`X ↦ 1` (`toZMod`) and has kernel `𝔭 = (X − 1)` (`mem_span_of_toZMod_eq_zero`). If `M c = 0` for the
matrix `M = (X^{a_i b_j})` over `R`, the polynomial `f = Σ_j c_j T^{b_j}` vanishes at the `n`
distinct points `X^{a_i}`, so `Π_i (T − X^{a_i})` divides `f`; reducing by `ψ`, `(T − 1)^n` divides
`Σ_j ψ(c_j) T^{b_j}` in `𝔽_p[T]`. Applying `T d/dT` `k < n` times and evaluating at `1` gives
`Σ_j ψ(c_j) b_j^k = 0`, a Vandermonde system with distinct nodes `b_j` in `𝔽_p`, so every
`ψ(c_j)` is `0` (`eq_zero_of_X_sub_one_pow_dvd`). Then `c = (X − 1) c'` with `M c' = 0`, and by
induction every `c_j` lies in every power of `𝔭`; Krull's intersection theorem gives `c = 0`.

This file adapts the [Chebotarev formalization][chebotarev] by placing the result in the
`IsPrimitiveRoot` namespace. The application to Grothendieck's question to Kostant is in
`LeanPool.NumberTheoryToolkit.ToriInApposition`.

[chebotarev]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/c7f0f48b85c87136f4d6f754b9061e1da4a380f3/Literature/RepresentationTheory/Alderliefste2612_01515Chebotarev.lean

## Main statements

* `IsPrimitiveRoot.Chebotarev.eq_zero_of_X_sub_one_pow_dvd`: over `𝔽_p`, a polynomial
  `Σ_{j < n} c_j T^{b_j}` with distinct exponents `b_j < p` divisible by `(T − 1)^n` is zero.
* `IsPrimitiveRoot.det_pow_mul_ne_zero`: Chebotarev's theorem.
-/

@[expose] public section

open Polynomial

namespace IsPrimitiveRoot.Chebotarev

/-! ### The `𝔽_p` lemma -/

section ThetaLemma

variable {S : Type*} [CommRing S]

/-- The operator `T d/dT`. -/
noncomputable def theta (f : S[X]) : S[X] := X * derivative f

theorem theta_C_mul_X_pow (s : S) (b : ℕ) :
    theta (C s * X ^ b) = C (s * (b : S)) * X ^ b := by
  rcases b with _ | b
  · simp [theta]
  · simp only [theta, derivative_C_mul_X_pow, Nat.add_sub_cancel, map_mul, map_natCast]
    ring

theorem theta_iterate_sum {n : ℕ} (c : Fin n → S) (b : Fin n → ℕ) (k : ℕ) :
    theta^[k] (∑ j, C (c j) * X ^ b j) = ∑ j, C (c j * (b j : S) ^ k) * X ^ b j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, theta, derivative_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := theta_C_mul_X_pow (c j * (b j : S) ^ k) (b j)
    rw [theta] at this
    rw [this, pow_succ, mul_assoc]

theorem X_sub_one_pow_dvd_theta {m : ℕ} {f : S[X]} (h : (X - C 1) ^ (m + 1) ∣ f) :
    (X - C 1) ^ m ∣ theta f :=
  Dvd.dvd.mul_left (by simpa using pow_sub_one_dvd_derivative_of_pow_dvd h) X

theorem X_sub_one_pow_dvd_theta_iterate {n : ℕ} {f : S[X]} (h : (X - C 1) ^ n ∣ f) :
    ∀ k ≤ n, (X - C 1) ^ (n - k) ∣ theta^[k] f := by
  intro k
  induction k with
  | zero => intro _; simpa using h
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply']
    apply X_sub_one_pow_dvd_theta
    rw [show n - (k + 1) + 1 = n - k by omega]
    exact ih (by omega)

end ThetaLemma

variable {p : ℕ} [hp : Fact p.Prime]

/-- Over `𝔽_p`, a polynomial `Σ_{j < n} c_j T^{b_j}` with distinct exponents `b_j < p` divisible by
`(T − 1)^n` is zero. -/
theorem eq_zero_of_X_sub_one_pow_dvd {n : ℕ} (c : Fin n → ZMod p) (b : Fin n → Fin p)
    (hb : Function.Injective b) (h : (X - C 1) ^ n ∣ ∑ j, C (c j) * X ^ (b j : ℕ)) : c = 0 := by
  set v : Fin n → ZMod p := fun j => ((b j : ℕ) : ZMod p)
  have hv : Function.Injective v := by
    intro i j hij
    apply hb
    apply Fin.ext
    have := (ZMod.natCast_eq_natCast_iff' (b i : ℕ) (b j : ℕ) p).1 hij
    rwa [Nat.mod_eq_of_lt (b i).isLt, Nat.mod_eq_of_lt (b j).isLt] at this
  have hk : ∀ k : Fin n, ∑ j, c j * v j ^ (k : ℕ) = 0 := by
    intro k
    have hd := X_sub_one_pow_dvd_theta_iterate h k k.isLt.le
    have h1 : (X - C (1 : ZMod p)) ∣ theta^[k] (∑ j, C (c j) * X ^ (b j : ℕ)) :=
      (dvd_pow_self _ (by omega)).trans hd
    rw [dvd_iff_isRoot, IsRoot, theta_iterate_sum] at h1
    simpa [eval_finsetSum, v] using h1
  exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv hk

/-! ### The ring `ℤ[X]/(Φ_p)` -/

/-- `ℤ[ζ] = ℤ[X]/(Φ_p)`. -/
abbrev R (p : ℕ) := AdjoinRoot (cyclotomic p ℤ)

theorem prime_cyclotomic : Prime (cyclotomic p ℤ) :=
  (cyclotomic.irreducible hp.out.pos).prime

noncomputable instance : IsDomain (R p) := AdjoinRoot.isDomain_of_prime prime_cyclotomic

theorem root_isPrimitiveRoot : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic p ℤ)) p := by
  have coefficient_injective :=
    AdjoinRoot.of.injective_of_degree_ne_zero (degree_cyclotomic_pos p ℤ hp.out.pos).ne'
  let : CharZero (R p) := charZero_of_injective_ringHom coefficient_injective
  apply (isRoot_cyclotomic_iff_charZero hp.out.pos).1
  simpa only [map_cyclotomic] using AdjoinRoot.isRoot_root (cyclotomic p ℤ)

theorem eval₂_cyclotomic_one : eval₂ (Int.castRingHom (ZMod p)) 1 (cyclotomic p ℤ) = 0 := by
  rw [← (Int.castRingHom (ZMod p)).map_one, eval₂_hom, eval_one_cyclotomic_prime]
  simp

/-- `ψ : ℤ[ζ] → 𝔽_p`, `ζ ↦ 1`. -/
noncomputable def toZMod : R p →+* ZMod p :=
  AdjoinRoot.lift (Int.castRingHom (ZMod p)) 1 eval₂_cyclotomic_one

@[simp] theorem toZMod_root : toZMod (AdjoinRoot.root (cyclotomic p ℤ)) = 1 :=
  AdjoinRoot.lift_root _

theorem toZMod_mk (g : ℤ[X]) :
    toZMod (AdjoinRoot.mk (cyclotomic p ℤ) g) = ((g.eval 1 : ℤ) : ZMod p) := by
  rw [toZMod, AdjoinRoot.lift_mk, ← (Int.castRingHom (ZMod p)).map_one, eval₂_hom]
  rfl

/-- The ideal `𝔭 = (ζ − 1)`. -/
noncomputable abbrev 𝔭 (p : ℕ) : Ideal (R p) := Ideal.span {AdjoinRoot.root (cyclotomic p ℤ) - 1}

omit hp in
theorem mk_sub_eval_mem (g : ℤ[X]) :
    AdjoinRoot.mk (cyclotomic p ℤ) g - ((g.eval 1 : ℤ) : R p) ∈ 𝔭 p := by
  have hroot : IsRoot (g - C (g.eval 1)) 1 := by simp
  obtain ⟨q, hq⟩ : X - C 1 ∣ g - C (g.eval 1) := dvd_iff_isRoot.2 hroot
  rw [Ideal.mem_span_singleton']
  refine ⟨AdjoinRoot.mk _ q, ?_⟩
  have := congrArg (AdjoinRoot.mk (cyclotomic p ℤ)) hq
  simp only [map_sub, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one] at this
  rw [mul_comm, ← this]
  simp

theorem natCast_p_mem : ((p : ℤ) : R p) ∈ 𝔭 p := by
  have h := mk_sub_eval_mem (p := p) (cyclotomic p ℤ)
  rw [AdjoinRoot.mk_self, eval_one_cyclotomic_prime, zero_sub] at h
  simpa using (𝔭 p).neg_mem h

theorem mem_span_of_toZMod_eq_zero {r : R p} (hr : toZMod r = 0) : r ∈ 𝔭 p := by
  induction r using AdjoinRoot.induction_on with
  | ih g =>
    rw [toZMod_mk, ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
    obtain ⟨t, ht⟩ := hr
    have h1 := mk_sub_eval_mem (p := p) g
    have h2 : ((g.eval 1 : ℤ) : R p) ∈ 𝔭 p := by
      rw [ht, Int.cast_mul]
      exact Ideal.mul_mem_right _ _ natCast_p_mem
    simpa using (𝔭 p).add_mem h1 h2

theorem 𝔭_ne_top : 𝔭 p ≠ ⊤ := by
  intro h
  have h1 : (1 : R p) ∈ 𝔭 p := h ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
  have := congrArg toZMod ha
  simp at this

theorem root_sub_one_ne_zero : AdjoinRoot.root (cyclotomic p ℤ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (root_isPrimitiveRoot.ne_one hp.out.one_lt)

/-! ### The descent -/

/-- The matrix `(X^{a_i b_j})` over `ℤ[ζ]`. -/
noncomputable def fourierMinor {n : ℕ} (a b : Fin n → Fin p) : Matrix (Fin n) (Fin n) (R p) :=
  Matrix.of fun i j => AdjoinRoot.root (cyclotomic p ℤ) ^ ((a i : ℕ) * (b j : ℕ))

theorem toZMod_eq_zero_of_mulVec_eq_zero {n : ℕ} {a b : Fin n → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) {c : Fin n → R p}
    (hc : (fourierMinor a b).mulVec c = 0) (j : Fin n) : toZMod (c j) = 0 := by
  set x := AdjoinRoot.root (cyclotomic p ℤ)
  set f : (R p)[X] := ∑ j, C (c j) * X ^ (b j : ℕ)
  have hroot : ∀ i, f.eval (x ^ (a i : ℕ)) = 0 := by
    intro i
    have := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, fourierMinor, Matrix.of_apply, Pi.zero_apply] at this
    simp only [f, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
  have hinj : Function.Injective fun i => x ^ (a i : ℕ) := by
    intro i i' h
    apply ha
    exact Fin.ext (root_isPrimitiveRoot.pow_inj (a i).isLt (a i').isLt h)
  have hdvd : (Finset.univ.val.map fun i => X - C (x ^ (a i : ℕ))).prod ∣ f := by
    by_cases hf : f = 0
    · rw [hf]; exact dvd_zero _
    rw [show (Finset.univ.val.map fun i => X - C (x ^ (a i : ℕ))) =
      ((Finset.univ.val.map fun i => x ^ (a i : ℕ)).map fun r => X - C r) by
        rw [Multiset.map_map]; rfl]
    rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hf]
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hinj Finset.univ.nodup)]
    intro r hr
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (mem_roots hf).2 (hroot i)
  have hmap := Polynomial.map_dvd toZMod hdvd
  have hprod : Polynomial.map toZMod ((Finset.univ.val.map fun i => X - C (x ^ (a i : ℕ))).prod) =
      (X - C 1) ^ n := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    simp [x]
  have hf : Polynomial.map toZMod f = ∑ j, C (toZMod (c j)) * X ^ (b j : ℕ) := by
    simp [f, Polynomial.map_sum]
  rw [hprod, hf] at hmap
  have := eq_zero_of_X_sub_one_pow_dvd (fun j => toZMod (c j)) b hb hmap
  exact congrFun this j

theorem mem_pow_of_mulVec_eq_zero {n : ℕ} {a b : Fin n → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) (k : ℕ) :
    ∀ c : Fin n → R p, (fourierMinor a b).mulVec c = 0 → ∀ j, c j ∈ 𝔭 p ^ k := by
  induction k with
  | zero => intro c _ j; simp
  | succ k ih =>
    intro c hc
    have hmem : ∀ j, ∃ d, d * (AdjoinRoot.root (cyclotomic p ℤ) - 1) = c j := fun j =>
      Ideal.mem_span_singleton'.1
        (mem_span_of_toZMod_eq_zero (toZMod_eq_zero_of_mulVec_eq_zero ha hb hc j))
    choose d hd using hmem
    have hc' : (fourierMinor a b).mulVec d = 0 := by
      have hcd : c = (AdjoinRoot.root (cyclotomic p ℤ) - 1) • d := by
        funext j; simp [← hd j, mul_comm]
      rw [hcd, Matrix.mulVec_smul] at hc
      exact (smul_eq_zero.1 hc).resolve_left (root_sub_one_ne_zero)
    intro j
    rw [← hd j, pow_succ]
    exact Ideal.mul_mem_mul (ih d hc' j) (Ideal.mem_span_singleton_self _)

theorem det_fourierMinor_ne_zero {n : ℕ} {a b : Fin n → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) : (fourierMinor a b).det ≠ 0 := by
  intro h
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hc0
  funext j
  have : c j ∈ ⨅ k : ℕ, 𝔭 p ^ k :=
    Ideal.mem_iInf.2 fun k => mem_pow_of_mulVec_eq_zero ha hb k c hc j
  have h0 := Ideal.iInf_pow_eq_bot_of_isDomain (𝔭 p) 𝔭_ne_top
  exact Ideal.mem_bot.1 (h0.le this)

/-! ### The embedding into a field -/

variable {K : Type*} [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
include hζ

omit [CharZero K] in
theorem eval₂_cyclotomic_zeta : eval₂ (Int.castRingHom K) ζ (cyclotomic p ℤ) = 0 := by
  rw [← eval_map, map_cyclotomic_int]
  exact (hζ.isRoot_cyclotomic hp.out.pos)

/-- The embedding `ℤ[ζ] → K`, `X ↦ ζ`. -/
noncomputable def toField : R p →+* K :=
  AdjoinRoot.lift (Int.castRingHom K) ζ (eval₂_cyclotomic_zeta hζ)

omit [CharZero K] in
@[simp] theorem toField_root : toField hζ (AdjoinRoot.root (cyclotomic p ℤ)) = ζ :=
  AdjoinRoot.lift_root _

theorem toField_injective : Function.Injective (toField hζ) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  induction r using AdjoinRoot.induction_on with
  | ih g =>
    rw [toField, AdjoinRoot.lift_mk] at hr
    rw [AdjoinRoot.mk_eq_zero, cyclotomic_eq_minpoly hζ hp.out.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.out.pos) (by rwa [aeval_def])

end IsPrimitiveRoot.Chebotarev

open IsPrimitiveRoot.Chebotarev in
/-- **Chebotarev's theorem.** For `p` prime and `ζ` a primitive `p`-th root of unity in a field of
characteristic zero, every square minor of the Fourier matrix `(ζ^{ij})_{0 ≤ i, j < p}` is
nonzero. -/
theorem IsPrimitiveRoot.det_pow_mul_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {n : ℕ} {a b : Fin n → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ ((a i : ℕ) * (b j : ℕ))).det ≠ 0 := by
  have : (Matrix.of fun i j => ζ ^ ((a i : ℕ) * (b j : ℕ))) =
      (fourierMinor a b).map (toField hζ) := by
    ext i j
    simp [fourierMinor]
  rw [this]
  change ((toField hζ).mapMatrix (fourierMinor a b)).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff _ (toField_injective hζ)).2 (det_fourierMinor_ne_zero ha hb)
