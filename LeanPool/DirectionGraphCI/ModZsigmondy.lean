/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! # Primitive prime divisors in the direction-graph argument -/

@[expose] public section

open scoped ArithmeticFunction.Moebius

namespace MPY2612Sec1.Zsigmondy

section RadicalAndOrderHelpers

/-- Product of distinct prime factors of `m` (`rad(0) = 1`). -/
def natRadical (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

theorem natRadical_ne_zero (m : ℕ) : natRadical m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem factorization_natRadical (m q : ℕ) :
    (natRadical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := by
  classical
  unfold natRadical
  rw [Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  simp only [Finsupp.finsetSum_apply]
  split_ifs with hq
  · rw [Finset.sum_eq_single q]
    · exact (Nat.prime_of_mem_primeFactors hq).factorization_self
    · intro p hp hpq
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      rw [hp_pr.factorization, Finsupp.single_eq_of_ne (Ne.symm hpq)]
    · intro hnot; exact absurd hq hnot
  · refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hpq : p = q
    · subst hpq; exact absurd hp hq
    · have hp_pr := Nat.prime_of_mem_primeFactors hp
      rw [hp_pr.factorization, Finsupp.single_eq_of_ne (Ne.symm hpq)]

theorem squarefree_natRadical (m : ℕ) : Squarefree (natRadical m) := by
  rw [Nat.squarefree_iff_factorization_le_one (natRadical_ne_zero m)]
  intro p
  rw [factorization_natRadical]
  split_ifs <;> omega

theorem natRadical_dvd_self (m : ℕ) : natRadical m ∣ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact dvd_zero _
  · rw [← Nat.factorization_le_iff_dvd (natRadical_ne_zero m) hm]
    intro p
    rw [factorization_natRadical]
    split_ifs with hp
    · rw [Nat.mem_primeFactors] at hp
      exact Nat.Prime.dvd_iff_one_le_factorization hp.1 hm |>.mp hp.2.1
    · exact Nat.zero_le _

theorem dvd_natRadical_iff_of_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ∣ natRadical m ↔ p ∣ m :=
  ⟨fun h => h.trans (natRadical_dvd_self m),
   fun h => Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hm⟩)⟩

theorem dvd_natRadical_of_dvd_of_squarefree {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hsf : Squarefree d) : d ∣ natRadical m := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
  rw [← Nat.factorization_le_iff_dvd hd0 (natRadical_ne_zero m)]
  intro p
  rw [factorization_natRadical]
  split_ifs with hp
  · exact (Nat.squarefree_iff_factorization_le_one hd0).mp hsf p
  · have hpm : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    have hdm := (Nat.factorization_le_iff_dvd hd0 hm).mpr hd p
    omega

theorem natRadical_eq_one_iff_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    natRadical m = 1 ↔ m = 1 := by
  refine ⟨fun h1 => ?_, fun h1 => by simp [natRadical, h1]⟩
  by_contra hm1
  have hp : m.minFac.Prime := Nat.minFac_prime hm1
  have hdvd : m.minFac ∣ natRadical m :=
    (dvd_natRadical_iff_of_prime hp hm).mpr (Nat.minFac_dvd m)
  rw [h1] at hdvd
  exact hp.not_dvd_one hdvd

theorem dvd_pow_sub_one_iff_orderOf_zmod_dvd {ℓ a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    ℓ ∣ a ^ n - 1 ↔ orderOf (a : ZMod ℓ) ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow n a ha), Nat.cast_pow,
    Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

theorem orderOf_zmod_dvd_sub_one {ℓ a : ℕ} [Fact ℓ.Prime] (ha : ¬ ℓ ∣ a) :
    orderOf (a : ZMod ℓ) ∣ ℓ - 1 :=
  ZMod.orderOf_dvd_card_sub_one (mt (ZMod.natCast_eq_zero_iff a ℓ).mp ha)

theorem not_dvd_orderOf_zmod {ℓ a : ℕ} [hℓ : Fact ℓ.Prime] (ha : ¬ ℓ ∣ a) :
    ¬ ℓ ∣ orderOf (a : ZMod ℓ) := fun h => by
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.out.one_lt)
    (h.trans (orderOf_zmod_dvd_sub_one ha))
  have hlt := hℓ.out.one_lt
  omega

end RadicalAndOrderHelpers

section CyclotomicEval

open Finset Polynomial ArithmeticFunction

/-- The absolute value of the `n`th cyclotomic polynomial evaluated at `a`. -/
noncomputable def cyclotomicEval (n a : ℕ) : ℕ :=
  ((cyclotomic n ℤ).eval (a : ℤ)).natAbs

theorem cyclotomicEval_def (n a : ℕ) :
    cyclotomicEval n a = ((cyclotomic n ℤ).eval (a : ℤ)).natAbs :=
  rfl

theorem intCast_cyclotomicEval {n a : ℕ} (ha : 1 ≤ a) :
    (cyclotomicEval n a : ℤ) = (cyclotomic n ℤ).eval (a : ℤ) := by
  rw [cyclotomicEval_def, Int.natAbs_of_nonneg (cyclotomic_nonneg n (by exact_mod_cast ha))]

theorem realCast_cyclotomicEval {n a : ℕ} (ha : 1 ≤ a) :
    (cyclotomicEval n a : ℝ) = (cyclotomic n ℝ).eval (a : ℝ) := by
  rw [← Int.cast_natCast, intCast_cyclotomicEval ha]
  simpa using (cyclotomic.eval_apply (a : ℤ) n (Int.castRingHom ℝ)).symm

theorem cyclotomicEval_pos {n a : ℕ} (ha : 1 < a) : 0 < cyclotomicEval n a := by
  rw [← Int.ofNat_lt, intCast_cyclotomicEval ha.le]
  exact cyclotomic_pos' n (by exact_mod_cast ha)

theorem cyclotomicEval_ne_zero {n a : ℕ} (ha : 1 < a) : cyclotomicEval n a ≠ 0 :=
  (cyclotomicEval_pos ha).ne'

theorem prod_cyclotomicEval_eq_pow_sub_one {n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a) :
    ∏ d ∈ n.divisors, cyclotomicEval d a = a ^ n - 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_prod, Nat.cast_sub (Nat.one_le_pow n a ha)]
  simp only [intCast_cyclotomicEval ha, Nat.cast_pow, Nat.cast_one]
  simpa [eval_prod] using congr_arg (eval (a : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)

theorem cyclotomicEval_dvd_pow_sub_one {d n a : ℕ} (hd : d ∣ n) (ha : 1 ≤ a) :
    cyclotomicEval d a ∣ a ^ n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, Nat.sub_self]
    exact dvd_zero _
  · rw [← prod_cyclotomicEval_eq_pow_sub_one (Nat.pos_of_ne_zero hn) ha]
    exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hd, hn⟩)

theorem multiplicity_pow_sub_one_eq_sum_cyclotomicEval {ℓ n a : ℕ} [Fact ℓ.Prime]
    (hn : 0 < n) (ha : 1 < a) :
    multiplicity ℓ (a ^ n - 1) = ∑ d ∈ n.divisors, multiplicity ℓ (cyclotomicEval d a) := by
  have hℓ : ℓ.Prime := Fact.out
  rw [← prod_cyclotomicEval_eq_pow_sub_one hn ha.le, ← Nat.factorization_def _ hℓ,
    Nat.factorization_prod_apply (fun d _ => cyclotomicEval_ne_zero ha)]
  exact sum_congr rfl fun d _ => Nat.factorization_def _ hℓ

theorem multiplicity_cyclotomicEval_eq_sum_moebius {ℓ n a : ℕ} [Fact ℓ.Prime]
    (hn : 0 < n) (ha : 1 < a) :
    (multiplicity ℓ (cyclotomicEval n a) : ℤ) =
      ∑ d ∈ n.divisors, μ d * (multiplicity ℓ (a ^ (n / d) - 1) : ℤ) := by
  have hsum : ∀ m > 0, ∑ d ∈ m.divisors, (multiplicity ℓ (cyclotomicEval d a) : ℤ) =
      (multiplicity ℓ (a ^ m - 1) : ℤ) :=
    fun m hm => by exact_mod_cast (multiplicity_pow_sub_one_eq_sum_cyclotomicEval hm ha).symm
  rw [← (sum_eq_iff_sum_smul_moebius_eq (R := ℤ)).mp hsum n hn,
    Nat.sum_divisorsAntidiagonal fun x y => μ x • (multiplicity ℓ (a ^ y - 1) : ℤ)]
  simp

theorem disjoint_divisors_image_mul_prime_of_not_dvd {p s' : ℕ} (hps' : ¬ p ∣ s') :
    Disjoint s'.divisors (s'.divisors.image (p * ·)) := by
  rw [Finset.disjoint_left]; rintro x hx hv
  rcases mem_image.mp hv with ⟨d, _, rfl⟩
  exact hps' ((dvd_mul_right p d).trans ( Nat.dvd_of_mem_divisors hx))

theorem divisors_mul_prime_of_not_dvd {p s' : ℕ} (hp : p.Prime) (hps' : ¬ p ∣ s') :
    (p * s').divisors = s'.divisors ∪ s'.divisors.image (p * ·) := by
  have hs'0 : s' ≠ 0 := fun h => hps' (h ▸ dvd_zero p)
  ext x
  simp only [Nat.mem_divisors, mem_union, mem_image, ne_eq, mul_eq_zero, hp.ne_zero, hs'0, or_self,
    not_false_eq_true, and_true]
  refine ⟨fun h => ?_, fun h => h.elim (dvd_mul_of_dvd_right · p) fun ⟨d, hd, hx⟩ =>
    hx ▸ mul_dvd_mul_left p hd⟩
  by_cases hpx : p ∣ x
  · rcases hpx with ⟨d, rfl⟩; exact Or.inr ⟨d, (mul_dvd_mul_iff_left hp.ne_zero).mp h, rfl⟩
  · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left h)

theorem sum_divisors_mul_prime_moebius_zsmul {A : Type*} [AddCommGroup A] {p s' : ℕ}
    (hp : p.Prime) (hps' : ¬ p ∣ s') (f : ℕ → A) (n : ℕ) :
    ∑ d ∈ (p * s').divisors, μ d • f (n / d) =
      ∑ d ∈ s'.divisors, μ d • (f (n / d) - f (n / (p * d))) := by
  rw [divisors_mul_prime_of_not_dvd hp hps',
    sum_union (disjoint_divisors_image_mul_prime_of_not_dvd hps'),
    sum_image (fun x _ y _ h => mul_left_cancel₀ hp.ne_zero h), ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hcop := (hp.coprime_iff_not_dvd.mpr hps').coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp, neg_one_mul,
    neg_zsmul, zsmul_sub, sub_eq_add_neg]

private lemma sum_divisors_mul_prime_moebius_multiplicity {ℓ p s' n a : ℕ}
    (hp : p.Prime) (hps' : ¬ p ∣ s') :
    ∑ d ∈ (p * s').divisors, μ d * (multiplicity ℓ (a ^ (n / d) - 1) : ℤ) =
      ∑ d ∈ s'.divisors,
        μ d * ((multiplicity ℓ (a ^ (n / d) - 1) : ℤ) -
          (multiplicity ℓ (a ^ (n / (p * d)) - 1) : ℤ)) := by
  simpa [zsmul_eq_mul] using sum_divisors_mul_prime_moebius_zsmul hp hps'
    (fun k => (multiplicity ℓ (a ^ k - 1) : ℤ)) n

theorem sub_one_pow_totient_lt_cyclotomicEval {n a : ℕ} (hn : 1 < n) (ha : 1 < a) :
    (a - 1) ^ n.totient < cyclotomicEval n a := by
  have h1 : ((a : ℝ) - 1) ^ n.totient < (Polynomial.cyclotomic n ℝ).eval (a : ℝ) :=
    Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hn (by exact_mod_cast ha)
  have hsub : (((a - 1) ^ n.totient : ℕ) : ℝ) = ((a : ℝ) - 1) ^ n.totient := by
    rw [Nat.cast_pow, Nat.cast_sub ha.le, Nat.cast_one]
  rw [← realCast_cyclotomicEval ha.le, ← hsub] at h1
  exact_mod_cast h1

end CyclotomicEval

section LiftingTheExponent

open Finset

private lemma emultiplicity_int_eq_padicValInt {ℓ : ℕ} [Fact ℓ.Prime] {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (ℓ : ℤ) z = padicValInt ℓ z := by
  rw [← Int.emultiplicity_natAbs, padicValInt,
    ← multiplicity_eq_emultiplicity (Int.natAbs_ne_zero.mpr hz)]

private lemma padicValInt_eq_of_emultiplicity_eq {ℓ : ℕ} [Fact ℓ.Prime] {z : ℤ} {e : ℕ}
    (h : emultiplicity (ℓ : ℤ) z = e) : padicValInt ℓ z = e := by
  have hz : z ≠ 0 := by rintro rfl; simp [emultiplicity_zero_right] at h
  rw [emultiplicity_int_eq_padicValInt hz] at h; exact_mod_cast h

private lemma sub_one_ne_zero_of_padicValInt_eq {ℓ e : ℕ} {n : ℤ} (he : 0 < e)
    (hn : padicValInt ℓ (n - 1) = e) : n - 1 ≠ 0 :=
  fun h => he.ne' (hn.symm.trans (by rw [h, padicValInt.zero]))

private lemma dvd_sub_one_of_padicValInt_eq {ℓ e : ℕ} {n : ℤ} (he : 0 < e)
    (hn : padicValInt ℓ (n - 1) = e) : (ℓ : ℤ) ∣ n - 1 := by
  by_contra h; exact he.ne' (hn.symm.trans (padicValInt.eq_zero_of_not_dvd h))

theorem not_dvd_geom_sum_of_dvd_sub_one {ℓ k : ℕ} {b : ℤ}
    (hdvd : (ℓ : ℤ) ∣ b - 1) (hk : ¬ ℓ ∣ k) : ¬ (ℓ : ℤ) ∣ ∑ i ∈ range k, b ^ i := by
  intro hsum
  have hsub_dvd : (ℓ : ℤ) ∣ ∑ i ∈ range k, (b ^ i - 1) :=
    dvd_sum fun i _ => hdvd.trans (by simpa using sub_dvd_pow_sub_pow b 1 i)
  have heq : (∑ i ∈ range k, b ^ i) - ∑ i ∈ range k, (b ^ i - 1) = (k : ℤ) := by
    rw [← sum_sub_distrib]; simp
  exact hk (Int.natCast_dvd_natCast.mp (heq ▸ dvd_sub hsum hsub_dvd))

theorem padicValInt_pow_sub_one_of_not_dvd {ℓ e k : ℕ} {n : ℤ} (hℓ : ℓ.Prime) (he : 0 < e)
    (hn : padicValInt ℓ (n - 1) = e) (hk : ¬ ℓ ∣ k) : padicValInt ℓ (n ^ k - 1) = e := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hn0 := sub_one_ne_zero_of_padicValInt_eq he hn
  have hndvd := not_dvd_geom_sum_of_dvd_sub_one (dvd_sub_one_of_padicValInt_eq he hn) hk
  have hgeom_ne : (∑ i ∈ range k, n ^ i) ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  rw [← geom_sum_mul n k, padicValInt.mul hgeom_ne hn0, padicValInt.eq_zero_of_not_dvd hndvd,
    zero_add, hn]

theorem padicValInt_pow_sub_one_of_odd {ℓ e k : ℕ} {n : ℤ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (he : 0 < e) (hn : padicValInt ℓ (n - 1) = e) (hk : multiplicity ℓ k = 1) :
    padicValInt ℓ (n ^ k - 1) = e + 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hn0 := sub_one_ne_zero_of_padicValInt_eq he hn
  have hdvd := dvd_sub_one_of_padicValInt_eq he hn
  have hndvd : ¬ (ℓ : ℤ) ∣ n := fun h => by
    have h1 : (ℓ : ℤ) ∣ n - (n - 1) := dvd_sub h hdvd
    rw [sub_sub_cancel] at h1; exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hk0 : k ≠ 0 := fun h0 => by simp [h0] at hk
  apply padicValInt_eq_of_emultiplicity_eq
  have hpow := Int.emultiplicity_pow_sub_pow hℓ hodd hdvd hndvd k
  rw [one_pow, emultiplicity_int_eq_padicValInt hn0, ← multiplicity_eq_emultiplicity hk0,
    hn, hk] at hpow
  exact hpow

private lemma multiplicity_pow_sub_one_eq_of_padicValInt {ℓ e k n m : ℕ} (he : 0 < e)
    (hn : multiplicity ℓ (n - 1) = e)
    (hint : padicValInt ℓ ((n : ℤ) - 1) = e → padicValInt ℓ ((n : ℤ) ^ k - 1) = m) :
    multiplicity ℓ (n ^ k - 1) = m := by
  have hn1 : 1 ≤ n := by
    rcases n with _ | n
    · simp at hn; omega
    · omega
  have hres := hint (by
    rw [← Nat.cast_one, ← Int.ofNat_sub hn1, padicValInt.of_nat, hn])
  rwa [← Nat.cast_pow, ← Nat.cast_one, ← Int.ofNat_sub (Nat.one_le_pow k n hn1),
    padicValInt.of_nat] at hres

theorem multiplicity_pow_sub_one_of_not_dvd {ℓ e k n : ℕ} (hℓ : ℓ.Prime) (he : 0 < e)
    (hn : multiplicity ℓ (n - 1) = e) (hk : ¬ ℓ ∣ k) : multiplicity ℓ (n ^ k - 1) = e :=
  multiplicity_pow_sub_one_eq_of_padicValInt he hn (padicValInt_pow_sub_one_of_not_dvd hℓ he · hk)

theorem multiplicity_pow_sub_one_of_odd {ℓ e k n : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (he : 0 < e) (hn : multiplicity ℓ (n - 1) = e) (hk : multiplicity ℓ k = 1) :
    multiplicity ℓ (n ^ k - 1) = e + 1 :=
  multiplicity_pow_sub_one_eq_of_padicValInt he hn
    (padicValInt_pow_sub_one_of_odd hℓ hodd he · hk)

end LiftingTheExponent

section RadicalValuation

open Finset Polynomial ArithmeticFunction

private lemma multiplicity_pos_of_dvd {ℓ m : ℕ} [Fact ℓ.Prime] (hm : m ≠ 0) (h : ℓ ∣ m) :
    0 < multiplicity ℓ m :=
  one_le_multiplicity_of_dvd hm h

theorem not_dvd_of_dvd_pow_sub_one {ℓ n a : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (ha : 1 ≤ a) (hdiv : ℓ ∣ a ^ n - 1) : ¬ ℓ ∣ a := fun hℓa => by
  have h2 : ℓ ∣ a ^ n - (a ^ n - 1) := Nat.dvd_sub (dvd_pow hℓa hn.ne') hdiv
  rw [Nat.sub_sub_self (Nat.one_le_pow n a ha)] at h2; exact hℓ.not_dvd_one h2

theorem orderOf_zmod_dvd_of_dvd_pow_sub_one {ℓ n a : ℕ} (ha : 1 ≤ a)
    (hdiv : ℓ ∣ a ^ n - 1) : orderOf (a : ZMod ℓ) ∣ n :=
  (dvd_pow_sub_one_iff_orderOf_zmod_dvd ha n).mp hdiv

theorem orderOf_zmod_pos_of_dvd_pow_sub_one {ℓ n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a)
    (hdiv : ℓ ∣ a ^ n - 1) : 0 < orderOf (a : ZMod ℓ) :=
  Nat.pos_of_dvd_of_pos (orderOf_zmod_dvd_of_dvd_pow_sub_one ha hdiv) hn

private lemma dvd_pow_sub_one_of_dvd_cyclotomicEval {ℓ n a : ℕ} (ha : 1 ≤ a)
    (h : ℓ ∣ cyclotomicEval n a) : ℓ ∣ a ^ n - 1 :=
  h.trans (cyclotomicEval_dvd_pow_sub_one dvd_rfl ha)

private lemma div_orderOf_zmod_ne_zero {ℓ n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a)
    (hdiv : ℓ ∣ a ^ n - 1) : n / orderOf (a : ZMod ℓ) ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd hn (orderOf_zmod_dvd_of_dvd_pow_sub_one ha hdiv))
    (orderOf_zmod_pos_of_dvd_pow_sub_one hn ha hdiv)).ne'

theorem multiplicity_cyclotomicEval_eq_sum_radical_divisors {ℓ n a : ℕ} [Fact ℓ.Prime]
    (hn : 0 < n) (ha : 1 < a) (hdiv : ℓ ∣ a ^ n - 1) :
    (multiplicity ℓ (cyclotomicEval n a) : ℤ) =
      ∑ d ∈ (natRadical (n / orderOf (a : ZMod ℓ))).divisors,
        μ d * (multiplicity ℓ (a ^ (n / d) - 1) : ℤ) := by
  have ha1 : 1 ≤ a := ha.le
  set k := orderOf (a : ZMod ℓ)
  have hkdvd : k ∣ n := (dvd_pow_sub_one_iff_orderOf_zmod_dvd ha1 n).mp hdiv
  have hnk0 := div_orderOf_zmod_ne_zero hn ha.le hdiv
  rw [multiplicity_cyclotomicEval_eq_sum_moebius hn ha]; symm
  refine sum_subset (Nat.divisors_subset_of_dvd hn.ne'
    ((natRadical_dvd_self _).trans (Nat.div_dvd_of_dvd hkdvd))) fun d hd hds => ?_
  by_cases hsf : Squarefree d
  · have hd_not_dvd : ¬ d ∣ n / k := fun h =>
      hds (Nat.mem_divisors.mpr ⟨dvd_natRadical_of_dvd_of_squarefree hnk0 h hsf,
        natRadical_ne_zero _⟩)
    have hk_not_dvd : ¬ k ∣ n / d := fun h => hd_not_dvd <| by
      rwa [Nat.dvd_div_iff_mul_dvd hkdvd, mul_comm,
        ← Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd)]
    have hℓ_not_dvd := mt (dvd_pow_sub_one_iff_orderOf_zmod_dvd ha1 (n / d)).mp hk_not_dvd
    rw [multiplicity_eq_zero_of_not_dvd hℓ_not_dvd, Nat.cast_zero, mul_zero]
  · rw [moebius_eq_zero_of_not_squarefree hsf, zero_mul]

theorem eq_of_prime_dvd_div_orderOf_of_dvd_cyclotomicEval {ℓ p n a : ℕ} (hℓ : ℓ.Prime)
    (hp : p.Prime) (hn : 0 < n) (ha : 1 < a) (hℓ_cyc : ℓ ∣ cyclotomicEval n a)
    (hp_dvd : p ∣ n / orderOf (a : ZMod ℓ)) : p = ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ha1 : 1 ≤ a := ha.le
  have hdiv := dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le hℓ_cyc
  have hkdvd := (dvd_pow_sub_one_iff_orderOf_zmod_dvd ha1 n).mp hdiv
  have hnk0 := div_orderOf_zmod_ne_zero hn ha.le hdiv
  rcases (dvd_natRadical_iff_of_prime hp hnk0).mpr hp_dvd with ⟨s', hs'⟩
  have hps' : ¬ p ∣ s' := fun h => by
    have hsq := squarefree_natRadical (n / orderOf (a : ZMod ℓ)) p
    rw [hs'] at hsq; exact hp.not_isUnit (hsq (mul_dvd_mul_left p h))
  by_contra hpℓ
  have hval := multiplicity_cyclotomicEval_eq_sum_radical_divisors hn ha hdiv
  rw [hs', sum_divisors_mul_prime_moebius_multiplicity hp hps'] at hval
  have hzero : ∀ d ∈ s'.divisors,
      (multiplicity ℓ (a ^ (n / d) - 1) : ℤ) -
        (multiplicity ℓ (a ^ (n / (p * d)) - 1) : ℤ) = 0 := by
    intro d hd
    have hpd_nk : p * d ∣ n / orderOf (a : ZMod ℓ) :=
      (hs' ▸ mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd)).trans (natRadical_dvd_self _)
    have hpd_n : p * d ∣ n := hpd_nk.trans (Nat.div_dvd_of_dvd hkdvd)
    have hk_npd : orderOf (a : ZMod ℓ) ∣ n / (p * d) := by
      rw [Nat.dvd_div_iff_mul_dvd hpd_n, mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hkdvd).mp hpd_nk
    have hℓ_npd := (dvd_pow_sub_one_iff_orderOf_zmod_dvd ha1 (n / (p * d))).mpr hk_npd
    have hnpd_pos : 0 < n / (p * d) :=
      Nat.div_pos (Nat.le_of_dvd hn hpd_n) (Nat.mul_pos hp.pos (Nat.pos_of_mem_divisors hd))
    have he_pos := multiplicity_pos_of_dvd
      (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hnpd_pos.ne' ha)) hℓ_npd
    have hnd_eq : a ^ (n / d) = (a ^ (n / (p * d))) ^ p := by
      have hdp_n : d * p ∣ n := mul_comm p d ▸ hpd_n
      have hp_nd : p ∣ n / d := (Nat.dvd_div_iff_mul_dvd (dvd_of_mul_right_dvd hdp_n)).mpr hdp_n
      rw [← pow_mul, mul_comm p d, ← Nat.div_div_eq_div_mul, Nat.div_mul_cancel hp_nd]
    have hnot_dvd : ¬ ℓ ∣ p := fun h => hpℓ ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h).symm
    rw [hnd_eq, multiplicity_pow_sub_one_of_not_dvd hℓ he_pos rfl hnot_dvd, sub_self]
  rw [sum_eq_zero fun d hd => by rw [hzero d hd, mul_zero]] at hval
  have hpos := multiplicity_pos_of_dvd (cyclotomicEval_ne_zero ha) hℓ_cyc
  omega

theorem radical_div_orderOf_eq_self_of_dvd_of_dvd_cyclotomicEval {ℓ n a : ℕ} (hℓ : ℓ.Prime)
    (hn : 0 < n) (ha : 1 < a) (hℓ_cyc : ℓ ∣ cyclotomicEval n a) (hℓn : ℓ ∣ n) :
    natRadical (n / orderOf (a : ZMod ℓ)) = ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ha1 : 1 ≤ a := ha.le
  have hdiv := dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le hℓ_cyc
  have hna := not_dvd_of_dvd_pow_sub_one hℓ hn ha.le hdiv
  have hkdvd := (dvd_pow_sub_one_iff_orderOf_zmod_dvd ha1 n).mp hdiv
  have hnk0 := div_orderOf_zmod_ne_zero hn ha.le hdiv
  set k := orderOf (a : ZMod ℓ)
  have hℓ_nk : ℓ ∣ n / k :=
    (hℓ.coprime_iff_not_dvd.mpr (not_dvd_orderOf_zmod hna)).dvd_of_dvd_mul_right
      ((Nat.div_mul_cancel hkdvd).symm ▸ hℓn)
  have hpf : (n / k).primeFactors = {ℓ} := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hnk0, not_false_eq_true, and_true, mem_singleton]
    exact ⟨fun ⟨hp, hp_dvd⟩ =>
      eq_of_prime_dvd_div_orderOf_of_dvd_cyclotomicEval hℓ hp hn ha hℓ_cyc hp_dvd,
      fun h => h ▸ ⟨hℓ, hℓ_nk⟩⟩
  simp only [natRadical, hpf, Finset.prod_singleton]

theorem multiplicity_cyclotomicEval_eq_one_of_odd_of_dvd {ℓ n a : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hn : 0 < n) (ha : 1 < a) (hℓ_cyc : ℓ ∣ cyclotomicEval n a) (hℓn : ℓ ∣ n) :
    multiplicity ℓ (cyclotomicEval n a) = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ha1 : 1 ≤ a := ha.le
  have hdiv := dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le hℓ_cyc
  have hna := not_dvd_of_dvd_pow_sub_one hℓ hn ha.le hdiv
  set k := orderOf (a : ZMod ℓ)
  have hkdvd : k ∣ n := (dvd_pow_sub_one_iff_orderOf_zmod_dvd ha1 n).mp hdiv
  have hrad := radical_div_orderOf_eq_self_of_dvd_of_dvd_cyclotomicEval hℓ hn ha hℓ_cyc hℓn
  have hval := multiplicity_cyclotomicEval_eq_sum_radical_divisors hn ha hdiv
  rw [hrad, ← mul_one ℓ, sum_divisors_mul_prime_moebius_multiplicity hℓ hℓ.not_dvd_one] at hval
  simp only [mul_one, Nat.divisors_one, sum_singleton, ArithmeticFunction.moebius_apply_one,
    Nat.div_one, one_mul] at hval
  have hk_nℓ : k ∣ n / ℓ :=
    (hℓ.coprime_iff_not_dvd.mpr (not_dvd_orderOf_zmod hna)).symm.dvd_of_dvd_mul_left
      ((Nat.mul_div_cancel' hℓn).symm ▸ hkdvd)
  have hℓ_anℓ := (dvd_pow_sub_one_iff_orderOf_zmod_dvd ha1 (n / ℓ)).mpr hk_nℓ
  have hanℓ_pos : 0 < n / ℓ := Nat.div_pos (Nat.le_of_dvd hn hℓn) hℓ.pos
  have he_pos := multiplicity_pos_of_dvd
    (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hanℓ_pos.ne' ha)) hℓ_anℓ
  have hself : multiplicity ℓ ℓ = 1 := Nat.multiplicity_self hℓ.one_lt
  have hcong := multiplicity_pow_sub_one_of_odd hℓ hodd he_pos rfl hself
  rw [← pow_mul, Nat.div_mul_cancel hℓn] at hcong; omega

theorem cyclotomicEval_two_pow_succ {t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) :
    cyclotomicEval (2 ^ (t + 1)) a = (a ^ (2 ^ (t - 1))) ^ 2 + 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [intCast_cyclotomicEval ha, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := Nat.exists_eq_add_of_le' ht
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    eval_add, eval_pow, eval_one, eval_X, Nat.add_sub_cancel]
  push_cast; ring

theorem multiplicity_two_cyclotomicEval_le_one_of_dvd {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a)
    (h2n : 2 ∣ n) : multiplicity 2 (cyclotomicEval n a) ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h2_cyc : 2 ∣ cyclotomicEval n a
  · have hn0 : 0 < n := by omega
    have hna := not_dvd_of_dvd_pow_sub_one Nat.prime_two hn0 ha.le
      (dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le h2_cyc)
    have hk1 : orderOf (a : ZMod 2) = 1 := Nat.dvd_one.mp (orderOf_zmod_dvd_sub_one hna)
    have hrad := radical_div_orderOf_eq_self_of_dvd_of_dvd_cyclotomicEval
      Nat.prime_two hn0 ha h2_cyc h2n
    rw [hk1, Nat.div_one] at hrad
    have hpf : n.primeFactors = {2} := by
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, hn0.ne', not_false_eq_true, and_true, mem_singleton]
      exact ⟨fun ⟨hp, hpn⟩ => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hrad ▸ (dvd_natRadical_iff_of_prime hp hn0.ne').mpr hpn),
        fun h => h ▸ ⟨Nat.prime_two, h2n⟩⟩
    have hn_pow : n = 2 ^ n.factorization 2 := by
      have h := Nat.prod_primeFactors_pow_factorization hn0.ne'
      rwa [hpf, prod_singleton] at h
    have hr2 : 2 ≤ n.factorization 2 := by
      by_contra! hr
      have hfac := n.factorization 2
      interval_cases n.factorization 2 <;> omega
    obtain ⟨t, ht, ht1⟩ : ∃ t, n.factorization 2 = t + 1 ∧ 1 ≤ t :=
      ⟨n.factorization 2 - 1, by omega, by omega⟩
    rw [hn_pow, ht, cyclotomicEval_two_pow_succ ht1 ha.le]
    by_contra! hgt
    have h4 : 2 ^ 2 ∣ (a ^ 2 ^ (t - 1)) ^ 2 + 1 :=
      (multiplicity_dvd_iff_le (by positivity)).mpr hgt
    obtain ⟨m, hm⟩ : Odd (a ^ 2 ^ (t - 1)) :=
      (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hna)).pow
    have hodd_b : Odd (a ^ 2 ^ (t - 1) : ℤ) := ⟨m, by exact_mod_cast hm⟩
    have hmod := Int.sq_emod_four_eq_one_of_odd hodd_b
    have h4_int : (4 : ℤ) ∣ (a ^ 2 ^ (t - 1) : ℤ) ^ 2 + 1 := by exact_mod_cast h4
    omega
  · rw [multiplicity_eq_zero_of_not_dvd h2_cyc]; omega

theorem multiplicity_cyclotomicEval_le_one_of_dvd {ℓ n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a)
    (hℓ : ℓ.Prime) (hℓn : ℓ ∣ n) : multiplicity ℓ (cyclotomicEval n a) ≤ 1 := by
  rcases hℓ.eq_two_or_odd' with rfl | hodd
  · exact multiplicity_two_cyclotomicEval_le_one_of_dvd hn ha hℓn
  · by_cases hℓ_cyc : ℓ ∣ cyclotomicEval n a
    · exact (multiplicity_cyclotomicEval_eq_one_of_odd_of_dvd hℓ hodd (by omega) ha hℓ_cyc hℓn).le
    · rw [multiplicity_eq_zero_of_not_dvd hℓ_cyc]; omega

end RadicalValuation

section ZsigmondyPrimes

/-- `IsZsigmondyPrime a n p`: `1 ≤ a`, `0 < n`, `p` prime, `p ∣ a ^ n - 1`, and
`∀ k, 0 < k → k < n → ¬ p ∣ a ^ k - 1`. -/
def IsZsigmondyPrime (a n p : ℕ) : Prop :=
  1 ≤ a ∧ 0 < n ∧ p.Prime ∧ p ∣ a ^ n - 1 ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ a ^ k - 1

theorem isZsigmondyPrime_two_two_three : IsZsigmondyPrime 2 2 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro k hk0 hk2
  have hk1 : k = 1 := by omega
  subst hk1
  decide

namespace IsZsigmondyPrime
variable {a n p : ℕ}

theorem one_le (h : IsZsigmondyPrime a n p) : 1 ≤ a := h.1
theorem pos (h : IsZsigmondyPrime a n p) : 0 < n := h.2.1
theorem prime (h : IsZsigmondyPrime a n p) : p.Prime := h.2.2.1
theorem dvd (h : IsZsigmondyPrime a n p) : p ∣ a ^ n - 1 := h.2.2.2.1
theorem not_dvd_of_lt {k : ℕ} (h : IsZsigmondyPrime a n p) (hk0 : 0 < k) (hkn : k < n) :
    ¬ p ∣ a ^ k - 1 := h.2.2.2.2 k hk0 hkn

theorem not_dvd_base (h : IsZsigmondyPrime a n p) : ¬ p ∣ a :=
  not_dvd_of_dvd_pow_sub_one h.prime h.pos h.one_le h.dvd

end IsZsigmondyPrime

theorem isZsigmondyPrime_iff_orderOf_eq_of_pos {a n p : ℕ} (ha : 1 ≤ a) (hn : 0 < n)
    (hp : p.Prime) : IsZsigmondyPrime a n p ↔ orderOf (a : ZMod p) = n := by
  have hiff : ∀ k : ℕ, p ∣ a ^ k - 1 ↔ (a : ZMod p) ^ k = 1 := fun k => by
    rw [dvd_pow_sub_one_iff_orderOf_zmod_dvd ha, orderOf_dvd_iff_pow_eq_one]
  rw [IsZsigmondyPrime, orderOf_eq_iff hn]
  exact ⟨fun ⟨_, _, _, hdvd, hnot⟩ =>
      ⟨(hiff n).mp hdvd, fun k hkn hk0 => mt (hiff k).mpr (hnot k hk0 hkn)⟩,
    fun ⟨hpow, hnot⟩ =>
      ⟨ha, hn, hp, (hiff n).mpr hpow, fun k hk0 hkn => mt (hiff k).mp (hnot k hkn hk0)⟩⟩

theorem isZsigmondyPrime_iff_isPrimitiveRoot_of_pos {a n p : ℕ} (ha : 1 ≤ a) (hn : 0 < n)
    (hp : p.Prime) : IsZsigmondyPrime a n p ↔ IsPrimitiveRoot (a : ZMod p) n := by
  rw [isZsigmondyPrime_iff_orderOf_eq_of_pos ha hn hp, IsPrimitiveRoot.iff_orderOf]

namespace IsZsigmondyPrime
variable {a n p : ℕ}

theorem orderOf_eq (h : IsZsigmondyPrime a n p) : orderOf (a : ZMod p) = n :=
  (isZsigmondyPrime_iff_orderOf_eq_of_pos h.one_le h.pos h.prime).mp h

theorem dvd_sub_one (h : IsZsigmondyPrime a n p) : n ∣ p - 1 := by
  have : Fact p.Prime := ⟨h.prime⟩
  rw [← h.orderOf_eq]
  exact orderOf_zmod_dvd_sub_one h.not_dvd_base

theorem lt_prime (h : IsZsigmondyPrime a n p) : n < p := by
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h.prime.one_lt) h.dvd_sub_one
  have hp2 := h.prime.two_le
  omega

theorem two_lt_of_two_le (h : IsZsigmondyPrime a n p) (hn : 2 ≤ n) : 2 < p :=
  lt_of_le_of_lt hn h.lt_prime

theorem ne_two_of_two_le (h : IsZsigmondyPrime a n p) (hn : 2 ≤ n) : p ≠ 2 :=
  (h.two_lt_of_two_le hn).ne'

theorem two_le_of_two {m : ℕ} (h : IsZsigmondyPrime 2 m p) : 2 ≤ m := by
  by_contra! hm; have hpos := h.pos; obtain rfl : m = 1 := by omega
  exact h.prime.not_dvd_one h.dvd

theorem ne_two_of_two {m : ℕ} (h : IsZsigmondyPrime 2 m p) : p ≠ 2 :=
  h.ne_two_of_two_le h.two_le_of_two

end IsZsigmondyPrime

theorem one_lt_cyclotomicEval {a n : ℕ} (ha : 1 < a) (hn : 1 < n) :
    1 < cyclotomicEval n a := by
  have hlt : a - 1 < cyclotomicEval n a := by
    rw [cyclotomicEval_def]; exact Polynomial.sub_one_lt_natAbs_cyclotomic_eval hn (by omega)
  omega

theorem isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval {a n p : ℕ} (ha : 1 < a) (hn : n ≠ 0)
    (hp : p.Prime) (hdvd : p ∣ cyclotomicEval n a) : IsZsigmondyPrime a (ordCompl[p] n) p := by
  rw [isZsigmondyPrime_iff_isPrimitiveRoot_of_pos (by omega) (Nat.ordCompl_pos p hn) hp]
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero ((ordCompl[p] n : ℕ) : ZMod p) :=
    ⟨mt (ZMod.natCast_eq_zero_iff _ p).mp (Nat.not_dvd_ordCompl hp hn)⟩
  have hroot : (Polynomial.cyclotomic n (ZMod p)).IsRoot (a : ZMod p) := by
    have heval := Polynomial.cyclotomic.eval_apply (a : ℤ) n (Int.castRingHom (ZMod p))
    simp only [Int.coe_castRingHom, Int.cast_natCast] at heval
    rw [Polynomial.IsRoot.def, heval, ← intCast_cyclotomicEval ha.le, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
    exact hdvd
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hroot
  exact (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R := ZMod p)).mp hroot

theorem dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime {a n p : ℕ} (ha : 1 < a)
    (hn : n ≠ 0) (hp : p.Prime) (hdvd : p ∣ cyclotomicEval n a)
    (hnot : ¬ IsZsigmondyPrime a n p) : p ∣ n := by
  by_contra hpn
  have heq : ordCompl[p] n = n := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hp).mpr (Or.inr hpn)
  exact hnot (heq ▸ isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval ha hn hp hdvd)

private lemma prime_le_of_dvd_of_ordCompl_lt {n p q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n)
    (hlt : ordCompl[p] n < p) : q ≤ p := by
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hqn
  rcases hq.dvd_mul.mp hqn with hq_proj | hq_compl
  · exact Nat.le_of_dvd (Nat.zero_lt_of_lt hlt) (hq.dvd_of_dvd_pow hq_proj)
  · exact (Nat.le_of_dvd (Nat.ordCompl_pos p hn) hq_compl).trans hlt.le

theorem eq_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime {a n p₁ p₂ : ℕ} (ha : 1 < a)
    (hn : n ≠ 0) (hp₁ : p₁.Prime) (hdvd₁ : p₁ ∣ cyclotomicEval n a)
    (hnot₁ : ¬ IsZsigmondyPrime a n p₁) (hp₂ : p₂.Prime) (hdvd₂ : p₂ ∣ cyclotomicEval n a)
    (hnot₂ : ¬ IsZsigmondyPrime a n p₂) : p₁ = p₂ := by
  have h₁ := isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval ha hn hp₁ hdvd₁
  have h₂ := isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval ha hn hp₂ hdvd₂
  have hp₁n := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha hn hp₁ hdvd₁ hnot₁
  have hp₂n := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha hn hp₂ hdvd₂ hnot₂
  exact le_antisymm
    (prime_le_of_dvd_of_ordCompl_lt hn hp₁ hp₁n h₂.lt_prime)
    (prime_le_of_dvd_of_ordCompl_lt hn hp₂ hp₂n h₁.lt_prime)

theorem not_sq_dvd_cyclotomicEval {a n p : ℕ} (ha : 1 < a) (hn0 : n ≠ 0) (hn2 : n ≠ 2)
    (hp : p.Prime) (hdvd : p ∣ cyclotomicEval n a) (hnot : ¬ IsZsigmondyPrime a n p) :
    ¬ p ^ 2 ∣ cyclotomicEval n a := by
  have hpn : p ∣ n := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha hn0 hp hdvd hnot
  have hp2 := hp.two_le
  have hn_le : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
  have hval := multiplicity_cyclotomicEval_le_one_of_dvd (by omega) ha hp hpn
  have : Fact p.Prime := ⟨hp⟩
  intro hsq
  have h2le := (multiplicity_dvd_iff_le (cyclotomicEval_ne_zero ha)).mp hsq
  omega

private lemma eq_prime_of_forall_prime_dvd_eq {C p : ℕ} (hC : 1 < C)
    (hunq : ∀ q : ℕ, q.Prime → q ∣ C → q = p) (hnsq : ¬ p ^ 2 ∣ C) : C = p := by
  have hp_eq : C.minFac = p := hunq C.minFac (Nat.minFac_prime hC.ne') (Nat.minFac_dvd C)
  obtain ⟨d, hd⟩ : p ∣ C := hp_eq ▸ Nat.minFac_dvd C
  by_cases hd1 : d = 1
  · rw [hd, hd1, mul_one]
  · have hq_eq : d.minFac = p :=
      hunq d.minFac (Nat.minFac_prime hd1) (hd ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd d) p)
    obtain ⟨k, hk⟩ : p ∣ d := hq_eq ▸ Nat.minFac_dvd d
    exact (hnsq ⟨k, by rw [hd, hk]; ring⟩).elim

private lemma lt_two_pow_sub_one {p : ℕ} (hp : 2 ≤ p) : p < 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p _ ih => rw [pow_succ]; omega

private lemma three_mul_lt_two_pow_sub_one {p : ℕ} (hp : 5 ≤ p) : 3 * p < 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p _ ih => rw [pow_succ]; omega

private lemma lt_cyclotomicEval_two_of_dvd {m' p : ℕ} (hm' : 1 < m') (hp : p.Prime)
    (hdvd : p ∣ m') : p < cyclotomicEval (m' * p) 2 := by
  have hexp := congr_arg (Polynomial.eval (2 : ℤ))
    (Polynomial.cyclotomic_expand_eq_cyclotomic hp hdvd ℤ)
  rw [Polynomial.expand_eval] at hexp
  have hpow : 2 ^ p ≠ 1 := (Nat.one_lt_pow hp.ne_zero one_lt_two).ne'
  have hlt := Polynomial.sub_one_lt_natAbs_cyclotomic_eval hm' hpow
  rw [Nat.cast_pow, Nat.cast_ofNat, hexp, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    ← cyclotomicEval_def] at hlt
  exact (lt_two_pow_sub_one hp.two_le).trans hlt

private lemma lt_cyclotomicEval_two_of_not_dvd {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hndvd : ¬ p ∣ m) : p < cyclotomicEval (m * p) 2 := by
  have hexp := congr_arg (Polynomial.eval (2 : ℝ))
    (Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hndvd ℝ)
  rw [Polynomial.expand_eval, Polynomial.eval_mul] at hexp
  have h1 := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hm
    (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hp.ne_zero)
  have h2 := Polynomial.cyclotomic_eval_le_add_one_pow_totient (by norm_num : (1 : ℝ) < 2) m
  have hpos := Polynomial.cyclotomic_pos' m (by norm_num : (1 : ℝ) < 2)
  have htot : 1 ≤ m.totient := Nat.totient_pos.mpr (by omega)
  have h3p : (3 : ℝ) * p < (2 : ℝ) ^ p - 1 := by
    have hnat := three_mul_lt_two_pow_sub_one hp5
    have hpow1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hreal : ((3 * p + 1 : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at hreal; linarith
  have hpow_le : (p : ℝ) * (3 : ℝ) ^ m.totient ≤ ((2 : ℝ) ^ p - 1) ^ m.totient :=
    calc (p : ℝ) * (3 : ℝ) ^ m.totient ≤ (p : ℝ) ^ m.totient * (3 : ℝ) ^ m.totient := by
          gcongr; exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
      _ = ((3 : ℝ) * p) ^ m.totient := by rw [← mul_pow, mul_comm]
      _ ≤ ((2 : ℝ) ^ p - 1) ^ m.totient := by gcongr
  have hlt_real : (p : ℝ) * (Polynomial.cyclotomic m ℝ).eval 2 <
      (Polynomial.cyclotomic (m * p) ℝ).eval 2 * (Polynomial.cyclotomic m ℝ).eval 2 :=
    calc (p : ℝ) * (Polynomial.cyclotomic m ℝ).eval 2 ≤ (p : ℝ) * (3 : ℝ) ^ m.totient := by
          gcongr; exact h2.trans (by norm_num)
      _ ≤ ((2 : ℝ) ^ p - 1) ^ m.totient := hpow_le
      _ < (Polynomial.cyclotomic m ℝ).eval ((2 : ℝ) ^ p) := h1
      _ = (Polynomial.cyclotomic (m * p) ℝ).eval 2 * (Polynomial.cyclotomic m ℝ).eval 2 := hexp
  have hlt_eval := lt_of_mul_lt_mul_right hlt_real hpos.le
  have heval_eq := realCast_cyclotomicEval (n := m * p) (a := 2) (by decide)
  simp only [Nat.cast_ofNat] at heval_eq; rw [← heval_eq] at hlt_eval
  exact_mod_cast hlt_eval

/-- **Bang's theorem**: for every `m ≥ 2` with `m ≠ 6`, `2 ^ m - 1` admits a Zsigmondy prime. -/
theorem exists_isZsigmondyPrime_two {m : ℕ} (hm : 2 ≤ m) (hne : m ≠ 6) :
    ∃ p, IsZsigmondyPrime 2 m p := by
  by_contra! hnot
  have hm0 : m ≠ 0 := by omega
  have h1lt : 1 < cyclotomicEval m 2 := one_lt_cyclotomicEval one_lt_two (by omega)
  set p := (cyclotomicEval m 2).minFac
  have hp_prime : p.Prime := Nat.minFac_prime h1lt.ne'
  have hp_dvd_init : p ∣ cyclotomicEval m 2 := Nat.minFac_dvd _
  have hunq : ∀ q : ℕ, q.Prime → q ∣ cyclotomicEval m 2 → q = p := fun q hq hq_dvd =>
    eq_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime one_lt_two hm0
      hq hq_dvd (hnot q) hp_prime hp_dvd_init (hnot p)
  have hm_ne2 : m ≠ 2 := by rintro rfl; exact hnot 3 isZsigmondyPrime_two_two_three
  have hnsq := not_sq_dvd_cyclotomicEval one_lt_two hm0 hm_ne2 hp_prime hp_dvd_init (hnot p)
  have hC_eq : cyclotomicEval m 2 = p := eq_prime_of_forall_prime_dvd_eq h1lt hunq hnsq
  have hp_dvd_C : p ∣ cyclotomicEval m 2 := hC_eq ▸ dvd_rfl
  have hpm := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime one_lt_two hm0 hp_prime
    hp_dvd_C (hnot p)
  have hprim_ord := isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval one_lt_two hm0 hp_prime
    hp_dvd_C
  have hm'_mul : m / p * p = m := Nat.div_mul_cancel hpm
  have hord_dvd_m' : ordCompl[p] m ∣ m / p :=
    Nat.ordCompl_div_of_dvd hp_prime hpm ▸ Nat.ordCompl_dvd (m / p) p
  have hpos_m' : 0 < m / p := Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hm'_mul, h0, zero_mul])
  have hm'2 : 2 ≤ m / p := hprim_ord.two_le_of_two.trans (Nat.le_of_dvd hpos_m' hord_dvd_m')
  by_cases hp_dvd_m' : p ∣ m / p
  · have hlt := lt_cyclotomicEval_two_of_dvd (by omega) hp_prime hp_dvd_m'
    rw [hm'_mul, hC_eq] at hlt; exact Nat.lt_irrefl p hlt
  · by_cases hp5 : 5 ≤ p
    · have hlt := lt_cyclotomicEval_two_of_not_dvd hm'2 hp_prime hp5 hp_dvd_m'
      rw [hm'_mul, hC_eq] at hlt; exact Nat.lt_irrefl p hlt
    · have hp_ne2 : p ≠ 2 := hprim_ord.ne_two_of_two
      have hp_ge2 := hp_prime.two_le
      have hp_ne4 : p ≠ 4 := fun h4 => by rw [h4] at hp_prime; exact absurd hp_prime (by decide)
      have hp3 : p = 3 := by omega
      have hord_eq_m' : ordCompl[p] m = m / p := by
        rw [← Nat.ordCompl_div_of_dvd hp_prime hpm]
        exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (m / p) hp_prime).mpr (Or.inr hp_dvd_m')
      have hm'_lt3 : m / 3 < 3 := by
        have hlt_p : m / p < p := hord_eq_m' ▸ hprim_ord.lt_prime
        rwa [hp3] at hlt_p
      rw [hp3] at hm'_mul hm'2
      exact hne (by rw [← hm'_mul, show m / 3 = 2 by omega])

private lemma lt_two_pow_pred {p : ℕ} (hp : 3 ≤ p) : p < 2 ^ (p - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  induction k with
  | zero => decide
  | succ k ih => rw [show k + 1 + 3 - 1 = (k + 3 - 1) + 1 by omega, pow_succ]; omega

private lemma prime_lt_cyclotomicEval_of_dvd {a n p : ℕ} (ha : 3 ≤ a) (hn : 3 ≤ n)
    (hp : p.Prime) (hpn : p ∣ n) : p < cyclotomicEval n a := by
  have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hp_le : p ≤ 2 ^ n.totient := by
    by_cases hp2 : p = 2
    · subst hp2; obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < n)
      exact (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hle : p - 1 ≤ n.totient := by
        rw [← Nat.totient_prime hp]; exact Nat.le_of_dvd htot_pos (Nat.totient_dvd_of_dvd hpn)
      exact (lt_two_pow_pred hp3).le.trans (Nat.pow_le_pow_right (by decide) hle)
  exact (hp_le.trans (Nat.pow_le_pow_left (by omega) n.totient)).trans_lt
    (sub_one_pow_totient_lt_cyclotomicEval (by omega) (by omega))

/-- For all `a ≥ 3` and `n ≥ 3`, `(a, n)` admits a Zsigmondy prime. -/
theorem exists_isZsigmondyPrime_of_three_le {a n : ℕ} (ha : 3 ≤ a) (hn : 3 ≤ n) :
    ∃ p, IsZsigmondyPrime a n p := by
  by_contra! hnot
  have ha1 : 1 < a := by omega
  have hn0 : n ≠ 0 := by omega
  have h1lt : 1 < cyclotomicEval n a := one_lt_cyclotomicEval ha1 (by omega)
  set C := cyclotomicEval n a
  set p := C.minFac
  have hp_prime : p.Prime := Nat.minFac_prime h1lt.ne'
  have hp_dvd_C : p ∣ C := Nat.minFac_dvd C
  have hunq : ∀ q : ℕ, q.Prime → q ∣ C → q = p := fun q hq hq_dvd =>
    eq_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha1 hn0
      hq hq_dvd (hnot q) hp_prime hp_dvd_C (hnot p)
  have hnsq := not_sq_dvd_cyclotomicEval ha1 hn0 (by omega) hp_prime hp_dvd_C (hnot p)
  have hC_eq : C = p := eq_prime_of_forall_prime_dvd_eq h1lt hunq hnsq
  have hpn := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha1 hn0 hp_prime hp_dvd_C
    (hnot p)
  have hlt : p < C := prime_lt_cyclotomicEval_of_dvd ha hn hp_prime hpn
  exact Nat.lt_irrefl p (hC_eq ▸ hlt)

/-- **Zsigmondy's Theorem for `d ≥ 3`**: for every `a ≥ 2` and `d ≥ 3` with `(a, d) ≠ (2, 6)`,
`a ^ d - 1` admits a primitive prime divisor `r`. -/
theorem exists_zsigmondy_prime_of_ge_three {a d : ℕ} (ha : 2 ≤ a) (hd : 3 ≤ d)
    (hne : ¬ (a = 2 ∧ d = 6)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a ^ d - 1 ∧ ∀ k : ℕ, 0 < k → k < d → ¬ r ∣ a ^ k - 1 := by
  by_cases ha2 : a = 2
  · subst ha2
    have hd6 : d ≠ 6 := fun h6 => hne ⟨rfl, h6⟩
    obtain ⟨r, hr⟩ := exists_isZsigmondyPrime_two (by omega) hd6
    exact ⟨r, hr.prime, hr.dvd, fun k hk0 hkd => hr.not_dvd_of_lt hk0 hkd⟩
  · obtain ⟨r, hr⟩ := exists_isZsigmondyPrime_of_three_le (a := a) (n := d) (by omega) hd
    exact ⟨r, hr.prime, hr.dvd, fun k hk0 hkd => hr.not_dvd_of_lt hk0 hkd⟩

end ZsigmondyPrimes

end MPY2612Sec1.Zsigmondy
