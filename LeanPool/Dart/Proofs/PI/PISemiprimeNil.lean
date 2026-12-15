/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100138
public import LeanPool.Dart.Proofs.RingTheorems.T100029
public import LeanPool.Dart.Proofs.RingProperties.P17.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.PI.PISurjective
public import LeanPool.Dart.Proofs.Radicals.Amitsur
public import LeanPool.Dart.Proofs.RingTheorems.T100015

/-! # Semiprime PI rings have no nonzero nil one-sided ideals; `R[X]` is semiprimitive

**Theorem** (`PISemiprimeNil.eq_zero_of_mul_left_closed`, `…_right_closed`).  In a semiprime ring
satisfying a polynomial identity (DaRT's monic `P51`), every nil left ideal and every nil right
ideal is zero — in fact every set of nilpotent elements closed under left (resp. right)
multiplication by `R` is `{0}` or empty.
(J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, AMS GSM 30 (2001),
Cor. 13.2.6(i), deduced there from the Köthe-type Thm. 13.2.5 by induction on the degree.)
More generally, in **any** PI ring a nil one-sided ideal lies in the prime radical
(`mem_primeRadical_of_mul_left_closed`/`_right_closed`; MR 13.2.6(ii)).

**Route here** (no central polynomials, no Kurosch/Levitzki local nilpotence):

1. **Levitzki–Herstein lemma** (McConnell–Robson, Lemma 2.3.2(iii)): in a semiprime ring with
   ACC on left annihilators, a set `S` of nilpotents closed under right multiplication is `0`.
   Pick `0 ≠ a ∈ S` with `l(a)` maximal;
   for `x ∈ R` let `c = a x ∈ S` and `k ≥ 1` minimal with `c^{k+1} = 0`.  Then
   `b = c^k = a (x c^{k-1}) ∈ S \ 0` has `l(b) ⊇ l(a)`, so `l(b) = l(a)`; but `c ∈ l(b)`, so
   `c a = a x a = 0` for all `x`, and `a = 0` by semiprimeness.  The mirror statement (left
   multiplication, ACC on right annihilators) is the same lemma in `Rᵐᵒᵖ`.
2. A **prime** PI ring is left and right Goldie (`T100138`, Posner–Rowen, here without central
   polynomials), so step 1 applies on both sides.
3. Each `R ⧸ P` (`P` prime) is prime PI, where the image of `S` is again a nil one-sided-closed
   set, hence `0`.  So `S ⊆ ⋂ P = primeRadical R`, which is `0` for semiprime `R`
   (`primeRadical_eq_bot_iff_P11`).

**Corollary** (`PISemiprimeNil.jacobson_polynomial_eq_bot`, `P6_polynomial`; MR 13.2.7).  For a
semiprime PI ring `R`, `R[X]` is semiprimitive, hence (Kaplansky, `T100015`) a subdirect product of
simple Artinian rings `R[X] ⧸ ann(R[X] ⧸ M)` (`exists_P4_quotient_polynomial`).
Amitsur (`Amitsur.C_coeff_mem_jacobson`,
`Amitsur.isNilpotent_of_C_mem_jacobson`): `N = {a | C a ∈ J(R[X])}` is a nil left ideal of `R`
containing every coefficient of every element of `J(R[X])`; by the theorem `N = 0`.
-/

@[expose] public section



universe u

namespace DartLean

namespace PISemiprimeNil

open MulOpposite

variable {R : Type u} [Ring R]

/-! ### The Levitzki–Herstein lemma -/

/-- **Levitzki–Herstein lemma** (McConnell–Robson, Lemma 2.3.2(iii)).  In a semiprime ring with
ACC on left annihilators, a set `S` of nilpotent elements with `S R ⊆ S` is contained in `{0}`. -/
theorem eq_zero_of_mul_right_closed_of_acc (hR : P11 R)
    (hacc : WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X})
    {S : Set R} (hS : ∀ a ∈ S, ∀ x : R, a * x ∈ S) (hnil : ∀ a ∈ S, IsNilpotent a) :
    ∀ a ∈ S, a = 0 := by
  classical
  by_contra! hne
  obtain ⟨a₀, ha₀S, ha₀⟩ := hne
  let F : Set {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} :=
    {I | ∃ b ∈ S, b ≠ 0 ∧ I.val = leftAnnihilator {b}}
  have hF : F.Nonempty := ⟨⟨leftAnnihilator {a₀}, _, rfl⟩, a₀, ha₀S, ha₀, rfl⟩
  obtain ⟨m, ⟨a, haS, ha0, hm⟩, hmax⟩ := (@wellFounded_gt _ _ hacc).has_min F hF
  apply ha0
  refine hR a fun x => ?_
  have hcS : a * x ∈ S := hS a haS x
  obtain ⟨n, hn⟩ := hnil _ hcS
  have hex : ∃ k, (a * x) ^ (k + 1) = 0 := ⟨n, pow_eq_zero_of_le (Nat.le_succ n) hn⟩
  have hk : (a * x) ^ (Nat.find hex + 1) = 0 := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, zero_add, pow_one] at hk
    rw [hk, zero_mul]
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hb0 : (a * x) ^ (j + 1) ≠ 0 := Nat.find_min hex (by omega)
  have hbeq : (a * x) ^ (j + 1) = a * (x * (a * x) ^ j) := by
    rw [pow_succ', mul_assoc]
  have hbS : (a * x) ^ (j + 1) ∈ S := by rw [hbeq]; exact hS a haS _
  have hle : leftAnnihilator {a} ≤ leftAnnihilator {(a * x) ^ (j + 1)} := by
    intro r hr
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq] at hr ⊢
    rw [hbeq, ← mul_assoc, hr, zero_mul]
  have hcmem : a * x ∈ leftAnnihilator {(a * x) ^ (j + 1)} := by
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    rw [← pow_succ', ← hj, hk]
  by_contra hca
  apply hmax ⟨leftAnnihilator {(a * x) ^ (j + 1)}, _, rfl⟩ ⟨_, hbS, hb0, rfl⟩
  change m.val < leftAnnihilator {(a * x) ^ (j + 1)}
  rw [hm]
  refine lt_of_le_of_ne hle fun heq => hca ?_
  rw [← heq] at hcmem
  simpa using hcmem

/-- Mirror of the Levitzki–Herstein lemma: ACC on left annihilators of `Rᵐᵒᵖ` (= right
annihilators of `R`) kills nil sets with `R S ⊆ S`. -/
theorem eq_zero_of_mul_left_closed_of_acc (hR : P11 R)
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // ∃ X : Set Rᵐᵒᵖ, I = leftAnnihilator X})
    {S : Set R} (hS : ∀ a ∈ S, ∀ x : R, x * a ∈ S) (hnil : ∀ a ∈ S, IsNilpotent a) :
    ∀ a ∈ S, a = 0 := by
  intro a ha
  have := eq_zero_of_mul_right_closed_of_acc (P11.symmetric hR) hacc (S := op '' S)
    (by
      rintro _ ⟨b, hb, rfl⟩ x
      exact ⟨x.unop * b, hS b hb _, rfl⟩)
    (by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := hnil b hb
      exact ⟨n, by rw [← op_pow, hn, op_zero]⟩)
    (op a) ⟨a, ha, rfl⟩
  simpa using this

/-! ### Prime PI rings -/

/-- In a prime PI ring, a nil set closed under right multiplication is `0`. -/
theorem eq_zero_of_mul_right_closed_of_P9 (hp : P9 R) (hpi : P51 R)
    {S : Set R} (hS : ∀ a ∈ S, ∀ x : R, a * x ∈ S) (hnil : ∀ a ∈ S, IsNilpotent a) :
    ∀ a ∈ S, a = 0 :=
  eq_zero_of_mul_right_closed_of_acc (T29 hp) (T100138 ⟨hp, hpi⟩).1.2 hS hnil

/-- In a prime PI ring, a nil set closed under left multiplication is `0`. -/
theorem eq_zero_of_mul_left_closed_of_P9 (hp : P9 R) (hpi : P51 R)
    {S : Set R} (hS : ∀ a ∈ S, ∀ x : R, x * a ∈ S) (hnil : ∀ a ∈ S, IsNilpotent a) :
    ∀ a ∈ S, a = 0 :=
  eq_zero_of_mul_left_closed_of_acc (T29 hp) (T100138 ⟨hp, hpi⟩).2.2 hS hnil

/-! ### Semiprime PI rings -/

/-- **McConnell–Robson 13.2.6(ii), left-handed**: in any PI ring, a set of nilpotents closed under
left multiplication lies in the prime radical (its image in each prime PI factor `R ⧸ P` is
`0`). -/
theorem mem_primeRadical_of_mul_left_closed (hpi : P51 R)
    {S : Set R} (hS : ∀ a ∈ S, ∀ x : R, x * a ∈ S) (hnil : ∀ a ∈ S, IsNilpotent a) :
    ∀ a ∈ S, a ∈ primeRadical R := by
  intro a ha
  refine mem_primeRadical.mpr fun P hP => ?_
  let π := Ideal.Quotient.mk P.asIdeal
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := eq_zero_of_mul_left_closed_of_P9 ((prime_quotient_iff P).mpr hP.2)
    (P51.P51_of_surjective π hπ hpi) (S := π '' S)
    (by
      rintro _ ⟨b, hb, rfl⟩ y
      obtain ⟨x, rfl⟩ := hπ y
      exact ⟨x * b, hS b hb x, map_mul π x b⟩)
    (by
      rintro _ ⟨b, hb, rfl⟩
      exact (hnil b hb).map π)
    (π a) ⟨a, ha, rfl⟩
  rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at this

/-- **McConnell–Robson 13.2.6(ii), right-handed**: in any PI ring, a set of nilpotents closed
under right multiplication lies in the prime radical. -/
theorem mem_primeRadical_of_mul_right_closed (hpi : P51 R)
    {S : Set R} (hS : ∀ a ∈ S, ∀ x : R, a * x ∈ S) (hnil : ∀ a ∈ S, IsNilpotent a) :
    ∀ a ∈ S, a ∈ primeRadical R := by
  intro a ha
  refine mem_primeRadical.mpr fun P hP => ?_
  let π := Ideal.Quotient.mk P.asIdeal
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := eq_zero_of_mul_right_closed_of_P9 ((prime_quotient_iff P).mpr hP.2)
    (P51.P51_of_surjective π hπ hpi) (S := π '' S)
    (by
      rintro _ ⟨b, hb, rfl⟩ y
      obtain ⟨x, rfl⟩ := hπ y
      exact ⟨b * x, hS b hb x, map_mul π b x⟩)
    (by
      rintro _ ⟨b, hb, rfl⟩
      exact (hnil b hb).map π)
    (π a) ⟨a, ha, rfl⟩
  rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at this

/-- **Semiprime PI rings have no nonzero nil left ideals** (McConnell–Robson 13.2.6(i), mirrored;
elementwise form: a set of nilpotents closed under left multiplication by `R` is `0`). -/
theorem eq_zero_of_mul_left_closed (hR : P11 R) (hpi : P51 R)
    {S : Set R} (hS : ∀ a ∈ S, ∀ x : R, x * a ∈ S) (hnil : ∀ a ∈ S, IsNilpotent a) :
    ∀ a ∈ S, a = 0 := by
  intro a ha
  have hrad := mem_primeRadical_of_mul_left_closed hpi hS hnil a ha
  rw [(primeRadical_eq_bot_iff_P11).mpr hR] at hrad
  simpa using hrad

/-- **Semiprime PI rings have no nonzero nil right ideals** (McConnell–Robson 13.2.6(i);
elementwise form). -/
theorem eq_zero_of_mul_right_closed (hR : P11 R) (hpi : P51 R)
    {S : Set R} (hS : ∀ a ∈ S, ∀ x : R, a * x ∈ S) (hnil : ∀ a ∈ S, IsNilpotent a) :
    ∀ a ∈ S, a = 0 := by
  intro a ha
  have hrad := mem_primeRadical_of_mul_right_closed hpi hS hnil a ha
  rw [(primeRadical_eq_bot_iff_P11).mpr hR] at hrad
  simpa using hrad

/-- A nil left ideal of a semiprime PI ring is zero. -/
theorem eq_bot_of_isNilpotent (hR : P11 R) (hpi : P51 R) (L : Submodule R R)
    (hL : ∀ a ∈ L, IsNilpotent a) : L = ⊥ :=
  (Submodule.eq_bot_iff L).mpr fun a ha =>
    eq_zero_of_mul_left_closed hR hpi (S := L) (fun _ hb x => L.smul_mem x hb) hL a ha

/-- A nil two-sided ideal of a semiprime PI ring is zero: the upper nilradical vanishes. -/
theorem twoSidedIdeal_eq_bot_of_isNilpotent (hR : P11 R) (hpi : P51 R) (I : TwoSidedIdeal R)
    (hI : ∀ a ∈ I, IsNilpotent a) : I = ⊥ := by
  refine le_antisymm (fun a ha => ?_) bot_le
  rw [TwoSidedIdeal.mem_bot]
  exact eq_zero_of_mul_left_closed hR hpi (S := (I : Set R))
    (fun b hb x => I.mul_mem_left x b hb) hI a ha

/-! ### `R[X]` is semiprimitive -/

open Polynomial

/-- **McConnell–Robson 13.2.7(i)** (left-handed form): if `R` has no nonzero nil left ideals then
`J(R[X]) = 0`.  By Amitsur, `{a | C a ∈ J(R[X])}` is a nil left ideal containing every coefficient
of every element of `J(R[X])`. -/
theorem jacobson_polynomial_eq_bot_of_nil
    (h : ∀ L : Submodule R R, (∀ a ∈ L, IsNilpotent a) → L = ⊥) :
    Ring.jacobson R[X] = ⊥ := by
  let N : Submodule R R :=
    { carrier := {a | C a ∈ Ring.jacobson R[X]}
      zero_mem' := by simp
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact add_mem ha hb
      smul_mem' := fun x b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hb ⊢
        exact (Ring.jacobson R[X]).mul_mem_left _ hb }
  have hN : N = ⊥ := h N fun b hb => Amitsur.isNilpotent_of_C_mem_jacobson hb
  refine (Submodule.eq_bot_iff _).mpr fun f hf => AddMonoidAlgebra.ext <| Finsupp.ext fun i => ?_
  have hi : f.coeff i ∈ N := Amitsur.C_coeff_mem_jacobson hf i
  rw [hN] at hi
  simpa using hi

/-- **McConnell–Robson 13.2.7(ii)**: for a semiprime PI ring `R`, `J(R[X]) = 0`. -/
theorem jacobson_polynomial_eq_bot (hR : P11 R) (hpi : P51 R) : Ring.jacobson R[X] = ⊥ :=
  jacobson_polynomial_eq_bot_of_nil (eq_bot_of_isNilpotent hR hpi)

/-- `PROP_000006` (semiprimitive) for `R[X]`, `R` semiprime PI. -/
theorem P6_polynomial (hR : P11 R) (hpi : P51 R) : P6 R[X] :=
  jacobson_polynomial_eq_bot hR hpi

/-! ### `R[X]` is a subdirect product of simple Artinian rings -/

/-- **Kaplansky on a primitive factor**: for a PI ring `S` and a maximal left ideal `M`,
`S ⧸ ann(S ⧸ M)` is simple Artinian. -/
theorem P4_quotient_annihilator {S : Type u} [Ring S] (h : P51 S) {M : Ideal S}
    (hM : M.IsMaximal) : P4 (S ⧸ Module.annihilator S (S ⧸ M)) := by
  let A := S ⧸ Module.annihilator S (S ⧸ M)
  let _ : Module A (S ⧸ M) := Module.quotientAnnihilator
  have hsS : IsSimpleModule S (S ⧸ M) := (isSimpleModule_iff_isCoatom).mpr hM.out
  have hs : IsSimpleModule A (S ⧸ M) := by
    have : RingHomSurjective (Ideal.Quotient.mk (Module.annihilator S (S ⧸ M))) :=
      ⟨Ideal.Quotient.mk_surjective⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator S (S ⧸ M)).semilinearMap Function.bijective_id).mp hsS
  have hfaith : FaithfulSMul A (S ⧸ M) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m => ?_)
    have := hab m
    change a • m = b • m at this
    rw [sub_smul, this, sub_self]
  have h74 : P74.left A := ⟨S ⧸ M, inferInstance, inferInstance, hs, hfaith⟩
  exact Kaplansky.P4_of_P74_of_P51 h74
    (P51.P51_of_surjective _ Ideal.Quotient.mk_surjective h)

/-- In a semiprimitive PI ring `S`, every nonzero element survives in some simple Artinian
factor `S ⧸ ann(S ⧸ M)`: `S` is a subdirect product of simple Artinian rings. -/
theorem exists_P4_quotient_of_jacobson_eq_bot {S : Type u} [Ring S] (h : P51 S)
    (hJ : Ring.jacobson S = ⊥) {f : S} (hf : f ≠ 0) :
    ∃ M : Ideal S, M.IsMaximal ∧ f ∉ Module.annihilator S (S ⧸ M) ∧
      P4 (S ⧸ Module.annihilator S (S ⧸ M)) := by
  have hfJ : f ∉ Ring.jacobson S := by rw [hJ]; simpa using hf
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at hfJ
  push Not at hfJ
  obtain ⟨M, hM, hfM⟩ := hfJ
  refine ⟨M, hM, fun hann => hfM ?_, P4_quotient_annihilator h hM⟩
  have := Module.mem_annihilator.mp hann (Submodule.Quotient.mk 1)
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at this
  exact this

/-- **Semiprime PI ⟹ `R[X]` is a subdirect product of simple Artinian (primitive PI) rings**
(McConnell–Robson 13.2.7(ii) + Kaplansky): every nonzero `f ∈ R[X]` survives in some simple
Artinian factor `R[X] ⧸ ann(R[X] ⧸ M)`. -/
theorem exists_P4_quotient_polynomial (hR : P11 R) (hpi : P51 R) {f : R[X]} (hf : f ≠ 0) :
    ∃ M : Ideal R[X], M.IsMaximal ∧ f ∉ Module.annihilator R[X] (R[X] ⧸ M) ∧
      P4 (R[X] ⧸ Module.annihilator R[X] (R[X] ⧸ M)) :=
  exists_P4_quotient_of_jacobson_eq_bot (P51.P51_polynomial hpi)
    (jacobson_polynomial_eq_bot hR hpi) hf

end PISemiprimeNil

end DartLean
