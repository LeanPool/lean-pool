/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import LeanPool.CommutativeAlgebraToolkit.PCurvature
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Cartier's spanning criterion for connections

Let `A` be a commutative ring of prime characteristic `p` with a finite family of derivations
`Dᵢ` such that `Dᵢᵖ = 0`, and coordinates `xⱼ` with `Dᵢ xⱼ = δᵢⱼ`. For pairwise commuting
connections `Nᵢ` along these derivations on an `A`-module `M`,
`Connection.span_horizontal_eq_top_iff` says that all `Nᵢᵖ` vanish precisely when the common
horizontal sections `{m | ∀ i, Nᵢ m = 0}` span `M` over `A`. The module may be arbitrary.
For an integrable connection and pairwise commuting `Dᵢ`,
`Connection.pCurvature_eq_zero_iff_span_horizontal_eq_top` states the same criterion in terms
of the `p`-curvature along the chosen derivations.

The proof uses the local projector construction in Katz's Theorem 5.1. If `∇ᵖ = 0` and
`D x = 1`, Cartier's projector
`P = ∑_{k<p} (-x)ᵏ/k! ∇ᵏ` lands in the horizontal sections (`CartierDescent.mul_projector`), and
the truncated Taylor formula `∑_{j<p} xʲ/j! P ∇ʲ = 1` (`CartierDescent.sum_mul_projector_mul_pow`)
expresses every section through horizontal ones. Both are identities in an arbitrary ring of
operators. The projector along `xⱼ` commutes with `∇ᵢ` for `i ≠ j`, so one descends one variable
at a time.

This file adapts general algebra developed in GrothendieckArchivesProofs while formalising
Grothendieck's notes (folder 93 of the Montpellier fonds): the
[rank-one projector][projector-source] and the [descent in several variables][descent-source].

[projector-source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/04ecf6d330320a4209fff67a7b16aeac2c27f4aa/Grothendieck/AlgebraicGeometry/Folder93.lean#L1429-L1616
[descent-source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/04ecf6d330320a4209fff67a7b16aeac2c27f4aa/Grothendieck/AlgebraicGeometry/Folder93Connections.lean

## Main statements

* `CartierDescent.projector`, `CartierDescent.mul_projector`,
  `CartierDescent.sum_mul_projector_mul_pow`.
* `Connection.IsAlong.span_horizontal_eq_top` gives spanning along one derivation.
* `Connection.span_horizontal_eq_top_iff` gives the spanning criterion for a finite family.
* `Connection.pCurvature_eq_zero_iff_span_horizontal_eq_top` gives the criterion for an
  integrable `Connection`.

## References

* N. Katz, « Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin », Publ. Math. IHÉS 39 (1970), Theorem 5.1.
* P. Cartier, « Une nouvelle opération sur les formes différentielles », C. R. Acad. Sci. Paris
  244 (1957), 426–428.
-/

@[expose] public section

open Finset Polynomial

namespace CartierDescent

variable {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]

omit hp in
theorem isUnit_natCast_of_coprime {m : ℕ} (h : m.Coprime p) : IsUnit (m : A) := by
  simpa using (ZMod.unitOfCoprime m h).isUnit.map (ZMod.castHom (dvd_refl p) A)

theorem isUnit_factorial {k : ℕ} (hk : k < p) : IsUnit (k.factorial : A) :=
  isUnit_natCast_of_coprime p <| (Nat.coprime_comm.1 <|
    (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => by
      have := (Nat.Prime.dvd_factorial hp.out).1 h; omega)

/-- `1/k!`, meaningful for `k < p`. -/
noncomputable def invFactorial (k : ℕ) : A := Ring.inverse (k.factorial : A)

theorem invFactorial_mul {k : ℕ} (hk : k < p) : invFactorial k * (k.factorial : A) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_factorial p hk)

omit [CharP A p] in
theorem invFactorial_zero : invFactorial 0 = (1 : A) := by simp [invFactorial]

theorem succ_mul_invFactorial {k : ℕ} (hk : k + 1 < p) :
    ((k + 1 : ℕ) : A) * invFactorial (k + 1) = invFactorial k := by
  have h1 := invFactorial_mul (A := A) p hk
  have h0 := invFactorial_mul (A := A) p (k := k) (by omega)
  rw [Nat.factorial_succ, Nat.cast_mul] at h1
  linear_combination (invFactorial k) * h1 - (((k + 1 : ℕ) : A) * invFactorial (k + 1)) * h0

theorem invFactorial_mul_invFactorial {i j : ℕ} (hij : i + j < p) :
    invFactorial i * invFactorial j = ((i + j).choose j : A) * invFactorial (i + j) := by
  have hi := invFactorial_mul (A := A) p (k := i) (by omega)
  have hj := invFactorial_mul (A := A) p (k := j) (by omega)
  have hm := invFactorial_mul (A := A) p hij
  have hf : (((i + j).choose j : ℕ) : A) * i.factorial * j.factorial = (i + j).factorial := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_choose_mul_factorial_mul_factorial]
  linear_combination (-(invFactorial i * invFactorial j)) * hm
    + (-(invFactorial i * invFactorial j * invFactorial (i + j))) * hf
    + (((i + j).choose j : A) * invFactorial (i + j) * invFactorial j * j.factorial) * hi
    + (((i + j).choose j : A) * invFactorial (i + j)) * hj

/-- The truncated exponentials `exp(xT)` and `exp(-xT)` are inverse modulo `Tᵖ`. -/
theorem exp_mul_exp (x : A) :
    ∃ r : A[X], (∑ j ∈ range p, monomial j (x ^ j * invFactorial j)) *
      (∑ k ∈ range p, monomial k ((-x) ^ k * invFactorial k)) = 1 + r * X ^ p := by
  obtain ⟨r, hr⟩ : X ^ p ∣ (∑ j ∈ range p, monomial j (x ^ j * invFactorial j)) *
      (∑ k ∈ range p, monomial k ((-x) ^ k * invFactorial k)) - 1 := by
    refine X_pow_dvd_iff.2 fun m hm => ?_
    simp only [coeff_sub, coeff_mul, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
      sum_ite_eq', mem_range, coeff_one]
    have hs : ∑ ij ∈ antidiagonal m, (if ij.1 < p then x ^ ij.1 * invFactorial ij.1 else 0) *
        (if ij.2 < p then (-x) ^ ij.2 * invFactorial ij.2 else 0) =
        (∑ ij ∈ antidiagonal m, m.choose ij.1 • (x ^ ij.1 * (-x) ^ ij.2)) * invFactorial m := by
      rw [sum_mul]
      refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
      obtain rfl : i + j = m := mem_antidiagonal.1 hij
      simp only [show i < p by omega, show j < p by omega, ↓reduceIte, nsmul_eq_mul]
      rw [mul_mul_mul_comm, invFactorial_mul_invFactorial p hm, Nat.choose_symm_add]; ring
    rw [hs, ← (Commute.all x (-x)).add_pow', add_neg_cancel]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [invFactorial_zero]
    · simp [hm0.ne', zero_pow hm0.ne']
  exact ⟨r, by rw [mul_comm r]; linear_combination hr⟩

theorem derivation_invFactorial (D : Derivation ℤ A A) {k : ℕ} (hk : k < p) :
    D (invFactorial k) = 0 := by
  have h := congrArg D (invFactorial_mul (A := A) p hk)
  rw [Derivation.leibniz, Derivation.map_natCast, Derivation.map_one_eq_zero, smul_zero,
    zero_add, smul_eq_mul] at h
  linear_combination (invFactorial k) * h - D (invFactorial k) * invFactorial_mul (A := A) p hk

theorem derivation_neg_pow_mul_invFactorial (D : Derivation ℤ A A) (x : A) (hx : D x = 1)
    {k : ℕ} (hk : k + 1 < p) :
    D ((-x) ^ (k + 1) * invFactorial (k + 1)) = -((-x) ^ k * invFactorial k) := by
  rw [Derivation.leibniz, derivation_invFactorial p D hk, Derivation.leibniz_pow, map_neg, hx]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [← succ_mul_invFactorial p hk]; push_cast; ring

variable {E : Type*} [Ring E] (S : A →+* E) (D : Derivation ℤ A A) (N : E) (x : A)

/-- **Cartier's projector** `P = ∑_{k<p} (-x)ᵏ/k! ∇ᵏ` onto the horizontal sections. -/
noncomputable def projector : E := ∑ k ∈ range p, S ((-x) ^ k * invFactorial k) * N ^ k

variable {S D N x}

/-- If `∇ᵖ = 0` and `D x = 1`, then `∇ ∘ P = 0`: the projector takes horizontal values. -/
theorem mul_projector (hN : ∀ c, N * S c = S c * N + S (D c)) (hx : D x = 1)
    (hNp : N ^ p = 0) : N * projector p S N x = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  have hD : ∀ k ∈ range q, S (D ((-x) ^ (k + 1) * invFactorial (k + 1))) * N ^ (k + 1) =
      -(S ((-x) ^ k * invFactorial k) * N ^ (k + 1)) := fun k hk => by
    rw [derivation_neg_pow_mul_invFactorial p D x hx (by simp at hk; omega), map_neg, neg_mul]
  simp only [projector, mul_sum, ← mul_assoc, hN, add_mul, sum_add_distrib]
  rw [hq, sum_range_succ (fun k => S ((-x) ^ k * invFactorial k) * N * N ^ k),
    sum_range_succ' (fun k => S (D ((-x) ^ k * invFactorial k)) * N ^ k), sum_congr rfl hD,
    sum_neg_distrib]
  simp only [mul_assoc, ← pow_succ', ← hq, hNp, mul_zero, pow_zero, mul_one, invFactorial_zero,
    mul_one, Derivation.map_one_eq_zero, map_zero, add_zero]
  abel

/-- **Taylor's formula**: `∑_{j<p} xʲ/j! P ∇ʲ = 1` when `∇ᵖ = 0`. -/
theorem sum_mul_projector_mul_pow (hNp : N ^ p = 0) :
    ∑ j ∈ range p, S (x ^ j * invFactorial j) * projector p S N x * N ^ j = 1 := by
  obtain ⟨r, hr⟩ := exp_mul_exp (A := A) p x
  have h : ∑ j ∈ range p, S (x ^ j * invFactorial j) * projector p S N x * N ^ j =
      ((∑ j ∈ range p, monomial j (x ^ j * invFactorial j)) *
        (∑ k ∈ range p, monomial k ((-x) ^ k * invFactorial k))).eval₂ S N := by
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial, eval₂_finsetSum, eval₂_monomial, projector,
      mul_sum, sum_mul, map_mul, pow_add, mul_assoc]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [← pow_add, ← pow_add, add_comm]
  rw [h, hr, eval₂_add, eval₂_one, eval₂_mul_noncomm, eval₂_X_pow, hNp, mul_zero, add_zero]
  intro k; rw [coeff_X_pow]; split_ifs <;> simp

end CartierDescent

namespace Connection

open CartierDescent

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
  (p : ℕ) [hp : Fact p.Prime] [CharP A p]

local notation "σ" => Module.toModuleEnd ℤ (S := A) M

/-- **Cartier descent along one derivation.** If `N` is a connection along `D`, `D x = 1` and
`Nᵖ = 0`, then `m = ∑_{j<p} xʲ/j! wⱼ` with `wⱼ = P Nʲ m` horizontal. -/
theorem IsAlong.horizontal_decomposition {N : Module.End ℤ M} (D : Derivation ℤ A A) (x : A)
    (hx : D x = 1) (hN : IsAlong D N) (hNp : N ^ p = 0) (m : M) :
    ∑ j ∈ range p, (x ^ j * invFactorial j) • (projector p σ N x * N ^ j) m = m ∧
      ∀ j, N ((projector p σ N x * N ^ j) m) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · have h := congrArg (· m) (sum_mul_projector_mul_pow p (S := σ) (x := x) hNp)
    simp only [LinearMap.sum_apply, mul_apply_eq_comp, one_apply_eq_self] at h
    exact h
  · have h := congrArg (· ((N ^ j) m)) (mul_projector p (D := D) hN.comm hx hNp)
    simpa [mul_assoc] using h

/-- The horizontal sections of a connection along `D` span `M` when `D x = 1` and `Nᵖ = 0`. -/
theorem IsAlong.span_horizontal_eq_top {N : Module.End ℤ M} (D : Derivation ℤ A A) (x : A)
    (hx : D x = 1) (hN : IsAlong D N) (hNp : N ^ p = 0) :
    Submodule.span A {m : M | N m = 0} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun m => ?_
  rw [← (hN.horizontal_decomposition p D x hx hNp m).1]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ((hN.horizontal_decomposition p D x hx hNp m).2 j))

section Several

variable {ι : Type*} [DecidableEq ι] (D : ι → Derivation ℤ A A) (x : ι → A)
  (hx : ∀ i j, D i (x j) = if j = i then 1 else 0) (N : ι → Module.End ℤ M)
  (hN : ∀ i, IsAlong (D i) (N i)) (hcomm : ∀ i j, Commute (N i) (N j))

include hx hN hcomm in
/-- `Nᵢ` commutes with Cartier's projector along `xⱼ`, `j ≠ i`. -/
theorem commute_projector {i j : ι} (hij : j ≠ i) :
    Commute (N i) (projector p σ (N j) (x j)) := by
  refine Commute.sum_right _ _ _ fun k hk => ?_
  refine Commute.mul_right ((hN i).commute ?_) ((hcomm i j).pow_right k)
  rw [Derivation.leibniz, derivation_invFactorial p (D i) (by simpa using hk),
    Derivation.leibniz_pow, map_neg, hx i j]
  simp [hij]

include hx hN hcomm in
/-- The sections horizontal for `Nᵢ`, `i ∈ s`, span `M` if every `Nᵢᵖ = 0`. -/
theorem span_horizontal_finset_eq_top (hNp : ∀ i, N i ^ p = 0) (s : Finset ι) :
    Submodule.span A {m : M | ∀ i ∈ s, N i m = 0} = ⊤ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    refine eq_top_iff.2 (ih ▸ Submodule.span_le.2 fun h hh => ?_)
    have hjj : D j (x j) = 1 := by simp [hx]
    rw [← ((hN j).horizontal_decomposition p (D j) (x j) hjj (hNp j) h).1]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ((hN i).horizontal_decomposition p (D i) (x i) hjj (hNp i) h).2 k
    · have hne : j ≠ i := fun h' => hj (h' ▸ hi)
      have hc : Commute (N i) (projector p σ (N j) (x j) * N j ^ k) :=
        (commute_projector p D x hx N hN hcomm hne).mul_right ((hcomm i j).pow_right k)
      rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hh i hi, map_zero]

omit [DecidableEq ι] in
include hN in
/-- The easy direction: if the common horizontal sections span `M` and `(D i)ᵖ = 0`, then
`Nᵢᵖ = 0`. -/
theorem pow_eq_zero_of_span_horizontal_eq_top (i : ι) (hD : ∀ y, (D i)^[p] y = 0)
    (hspan : Submodule.span A {m : M | ∀ i, N i m = 0} = ⊤) : N i ^ p = 0 := by
  have hcomm' := fun c => JacobsonFormula.pow_char_mul σ (D i) (N i) (hN i).comm p
    (natCast_end_eq_zero A p) c
  ext m
  have hm : m ∈ Submodule.span A {m : M | ∀ i, N i m = 0} := hspan ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    simp [hq, pow_succ, mul_apply_eq_comp, hy i]
  | zero => simp
  | add y z _ _ hy hz => simp_all
  | smul c y _ hy =>
    have h := congrArg (· y) (hcomm' c)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, Module.toModuleEnd_apply,
      DistribSMul.toLinearMap_apply, hD, zero_smul, add_zero] at h
    simp only [LinearMap.zero_apply] at hy ⊢
    rw [h, hy, smul_zero]

include hx hN hcomm in
/-- For a finite family of pairwise commuting connections `Nᵢ` along derivations `Dᵢ` with
`Dᵢᵖ = 0` and `Dᵢ xⱼ = δᵢⱼ`, all `Nᵢᵖ` vanish iff the common horizontal sections span `M`. -/
theorem span_horizontal_eq_top_iff [Finite ι] (hD : ∀ i y, (D i)^[p] y = 0) :
    (∀ i, N i ^ p = 0) ↔ Submodule.span A {m : M | ∀ i, N i m = 0} = ⊤ := by
  have := Fintype.ofFinite ι
  refine ⟨fun hNp => ?_, fun hspan i =>
    pow_eq_zero_of_span_horizontal_eq_top p D N hN i (hD i) hspan⟩
  simpa using span_horizontal_finset_eq_top p D x hx N hN hcomm hNp univ

end Several

/-- Let `∇` be an integrable connection on `M` and `Dᵢ` a finite family of pairwise commuting
derivations with `Dᵢᵖ = 0` and `Dᵢ xⱼ = δᵢⱼ`. The `p`-curvatures `ψ(Dᵢ)` all vanish iff the
sections killed by every `∇_{Dᵢ}` span `M`. -/
theorem pCurvature_eq_zero_iff_span_horizontal_eq_top {ι : Type*} [DecidableEq ι] [Finite ι]
    (nabla : Connection A M) (hint : nabla.IsIntegrable) (D : ι → Derivation ℤ A A) (x : ι → A)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0) (hD : ∀ i y, (D i)^[p] y = 0)
    (hDcomm : ∀ i j, ⁅D i, D j⁆ = 0) :
    (∀ i, nabla.pCurvature p (D i) = 0) ↔
      Submodule.span A {m : M | ∀ i, nabla (D i) m = 0} = ⊤ := by
  have hp0 : ∀ i, (D i).powChar p = 0 := fun i => by
    ext y
    simp [hD]
  have hψ : ∀ i, nabla.pCurvature p (D i) = nabla (D i) ^ p := fun i => by
    rw [pCurvature_def, hp0, nabla.apply_zero, sub_zero]
  have hcomm : ∀ i j, Commute (nabla (D i)) (nabla (D j)) := fun i j => by
    have h := hint (D i) (D j)
    rw [hDcomm, nabla.apply_zero, Ring.lie_def, eq_comm, sub_eq_zero] at h
    exact h
  simp only [hψ]
  exact span_horizontal_eq_top_iff p D x hx (fun i => nabla (D i)) (fun i => nabla.isAlong (D i))
    hcomm hD

end Connection
