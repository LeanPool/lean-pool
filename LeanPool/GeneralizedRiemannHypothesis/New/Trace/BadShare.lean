/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Data.Finset.CastCard
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Groups.CentralConvolution

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Bad types have small share in the regular representation. For a product of groups GL_r(F_q),
types that are not good have share at most a multiple of 1/q per factor plus a term decaying
exponentially in the number of factors. This is a standard computation of Plancherel shares from
Green's degree formula and counts of squarefree and primitive polynomials over F_q, followed by a
union bound over the factors. Related work: Green, The characters of the finite general linear
groups, 1955; Dudko, Plancherel measures for GL(n,q), arXiv 0806.1345, 2008; Lidl–Niederreiter,
Finite Fields, ch. 3, 1983.

Good types and cubic twists of cuspidal characters. For r = 3, 9, 27, … and q ≡ 1 mod 9, a cuspidal
character of GL_r(F_q) from a faithful character of F_{q^r}^× has a cubic twist of the same kind
that avoids two given ones and agrees with it off irreducible characteristic polynomials. The twist
claim holds because cuspidal characters vanish off powers of irreducible polynomials by Green's
character table and the determinant is a cube for proper powers, and the rest is finite-field
counting. Related work: Green, The characters of the finite general linear groups, 1955;
Lidl–Niederreiter, Finite Fields, ch. 2–3, 1983.

This file: The bound `bad_share_le` for the share of bad types. Primitive labels: stable under
scaling of roots; norm of a generator generates. A
primitive cuspidal character has a cubic twist agreeing off irreducible characteristic
polynomials. -/

@[expose] public section

namespace GRH

open Polynomial Finset Nat Fint Fintype Real minpoly ComplexOrder AlgebraicClosure
variable {k} [Field k] [Finite k] {c : k[X]} (a : kˣ) {r}

/-- c is a primitive label of degree r: an irreducible label of degree r (`IsLabel`) with a
root of multiplicative order q^r − 1 in the algebraic closure, q = |k|. -/
def IsPrimitiveLabel r (c : k[X]) := IsLabel r c ∧ Irreducible c ∧
  ∃ ξ : AlgebraicClosure k, c.aeval ξ = 0 ∧ IsPrimitiveRoot ξ (.card k ^ r - 1)

/-- Let a ∈ k^× with a^M = 1, M ≥ 1 and M² dividing |k| − 1. If c is primitive for r
(irreducible, with a root of order |k|^r − 1), so is the polynomial whose roots are a times
those of c. -/
lemma IsPrimitiveLabel.scaleRoots {M} (ha : a.val ^ M = 1) (hM : M ^ 2 ∣ .card k - 1) :
  IsPrimitiveLabel r c → IsPrimitiveLabel r (c.scaleRoots a) := fun ⟨L@⟨_, _, rfl, z⟩, I, ξ, w, h⟩ ↦
  ⟨L.scaleRoots a, I.map
  (scaleRootsEquiv a), _, scaleRoots_aeval_eq_zero w, h.eq_orderOf ▸ .iff_orderOf.2 ((Commute.all
  ..).orderOf_mul_eq_right_of_forall_prime_mul_dvd (h.isOfFinOrder (sub_ne_zero_of_lt
  (root_pow_card_pow_pred_eq_one I z w).2)) fun _ _ d ↦ by grw [d, ← sq, orderOf_dvd_of_pow_eq_one
  (by rw [← map_pow, ha, map_one]), hM, ← h.eq_orderOf, sub_one_dvd_pow_sub_one])⟩

/-- The norm of a generator is a generator: for a primitive label c of degree r, the product of
its roots has order |k| − 1, and for one exponent e it equals ξ^e for every root ξ. -/
lemma IsPrimitiveLabel.isPrimitiveRoot_prod_roots (hc : IsPrimitiveLabel r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (.card k - 1) ∧ ∃ e, ∀ ξ ∈ c.aroots
  (AlgebraicClosure k), ξ ^ e = (c.aroots _).prod := have ⟨⟨_, _, rfl, z⟩, I, _, w, h⟩ := hc
  have e {ξ} (o : c.aeval ξ = 0) : ξ ^ _ = (c.aroots _).prod := by
    simp [aroots_eq_frobenius_orbit I o, prod_pow_eq_pow_sum, ← range_val]
  ⟨e w ▸ h.pow (by grind [root_pow_card_pow_pred_eq_one I z w])
    (geom_sum_mul_of_one_le Fin.pos' _).symm, by aesop⟩

/-- The set of tuples (c_w) of polynomials over the finite fields k_w, each an allowed label of
degree r (no root x with x^M = 1), with at least one c_w irreducible with a primitive root. -/
noncomputable def goodTuples {ι} [Fintype ι] {k : ι → _} [∀ w, Field (k w)] [∀ w, Finite (k w)]
    M r := {c ∈ Fintype.piFinset fun w ↦ monicsOfDegree (k w) r |
  (∀ w, IsLabel r (c w) ∧ ∀ x, x ^ M = 1 → ¬(c w).IsRoot x) ∧ ∃ w, IsPrimitiveLabel r (c w)}

/-- Let |k| ≡ 1 mod 9, r = |n| = 3^{a+1}, and S, T have at most one element each. Some P has
e_P(g) = e_c(g) for all g with reducible characteristic polynomial and, if c is a primitive label of
degree r, is one outside S ∪ T.

Good types and cubic twists of cuspidal characters. -/
lemma exists_labelIdem_eq_off_irreducible {k n a} [Field k] [Finite k] [Fintype n] (hr :
  Fintype.card n = 3 ^ (a + 1)) (hq : 9 ∣ .card k - 1) c {S T : Set k[X]} (hS : S.Subsingleton)
  (hT : T.Subsingleton) : ∃ P, (IsPrimitiveLabel (Fintype.card n) c →
  IsPrimitiveLabel (Fintype.card n) P ∧ P ∉ S ∪ T) ∧ ∀ g, ¬Irreducible g.val.charpoly →
  (labelIdem n c).coeff g = (labelIdem n P).coeff g := by_cases (fun ⟨hc, hi, ξ, hξ,
  h⟩ ↦ have ⟨χ, m, hx⟩ := (reindex_equiv (charName (faithfulChar k))).2.1.1 (by_contra fun _ ↦
    (@Nat.card_le_card_of_injective (rootsOfUnity 3 k) _ _ (c.scaleRoots ·.val ∈ S) fun x y _ ↦ by
    choose l hl e using exists_pow_card_pow_eq_of_root (hi.map (scaleRootsEquiv _))
      (scaleRoots_aeval_eq_zero hξ) ((by grind
      [Set.Subsingleton] : c.scaleRoots x.val = c.scaleRoots y.val) ▸ scaleRoots_aeval_eq_zero hξ)
    cases frobenius_conj_pow_injOn 1 hq (hr ▸ h) prime_three (by simpa [scaleRootsEquiv, hc.2,
      hr] using hl) Fin.pos'
      (by simpa [mul_pow, ← map_pow, (mem_rootsOfUnity' ..).1] using (e ▸ pow_right_comm _ 3 _ :))
    aesop (add simp [IsLabel, aeval_def])).not_gt (by
    erw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, gcd_eq_right (by lia)]; simp) :
    ∃ x ∈ rootsOfUnity 3 k, c.scaleRoots x ∉ _)
  ⟨_, (⟨·.scaleRoots _ congr($m) hq, hx⟩), fun g _ ↦ .symm (by_contra fun z ↦ by
  simp_all only [card_eq_fintype_card, mem_rootsOfUnity, ← map_pow, EmbeddingLike.map_eq_one_iff,
    Set.mem_union, not_or, labelIdem, IsLabel.scaleRoots, ↓reduceIte, ← labelChar_mul_det hc,
    hc.1, labelChar_eq_greenTau, Units.val_one, one_classical, Matrix.det_one, map_one,
    mul_one, map_mul, coeff_groupAlgElem, Finsupp.equivFunOnFinite_symm_apply_apply,
    mul_eq_mul_left_iff, mul_right_eq_self₀, map_eq_zero, div_eq_zero_iff, cast_eq_zero,
    Fintype.card_ne_zero, or_false]
  choose P j i p using isCuspidal_greenTau.exists_charpoly_eq_pow z.1.2
  obtain ⟨⟨_ | _⟩⟩ := (dvd_prime_pow prime_three).1 ⟨_, by simpa [hr] using congr(natDegree $p)⟩,
    g.det_ne_zero <;> simp_all [Matrix.det_eq_sign_charpoly_coeff, pow_add, pow_mul',
    coeff_zero_eq_eval_zero, ← χ.pow_apply', MulChar.one_apply])⟩) (⟨c, ·.elim, by simp⟩)

private lemma totient_le_mul_card_primitiveLabel (k : Type*) [Field k] [Finite k] {r : ℕ}
    (hr : r ≠ 0) :
    φ (Nat.card k ^ r - 1) ≤ r * #{c ∈ monicsOfDegree k r | IsPrimitiveLabel r c} := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hqr : 1 < Nat.card k ^ r := one_lt_pow₀ hq hr
  have : NeZero ((Nat.card k ^ r - 1 : ℕ) : k) := ⟨by simp [Ne.pos, hr]⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : AlgebraicClosure k, IsPrimitiveRoot ζ (Nat.card k ^ r - 1) :=
    (hasEnoughRootsOfUnity k _).prim
  rw [← hζ.card_primitiveRoots]
  refine card_le_mul_card_image_of_maps_to (f := minpoly k) (fun ξ hξ ↦ ?_) r fun c hc ↦ ?_
  · rw [mem_primitiveRoots (by lia)] at hξ
    obtain ⟨nonzero, fixed⟩ := (pow_pred_eq_one_iff hqr).mp hξ.pow_eq_one
    have integral : IsIntegral k ξ := Algebra.IsIntegral.isIntegral ξ
    have coefficient := coeff_zero_ne_zero integral nonzero
    let d := (minpoly k ξ).natDegree
    have power : ξ ^ (Nat.card k ^ d - 1) = 1 :=
      (root_pow_card_pow_pred_eq_one (irreducible integral) coefficient (aeval k ξ)).1
    have divides : d ∣ r :=
      (root_pow_card_pow_eq_self_iff (irreducible integral) (aeval k ξ)).mp fixed
    have equality : Nat.card k ^ r - 1 = Nat.card k ^ d - 1 :=
      (hξ.dvd_of_pow_eq_one _ power).antisymm (pow_sub_one_dvd_pow_sub_one _ divides)
    have degree : d = r := Nat.pow_right_injective hq (by lia)
    exact mem_filter.mpr ⟨by simp [monicsOfDegree, monic integral, d, ← degree],
      ⟨monic integral, (irreducible integral).squarefree, degree, coefficient⟩,
      irreducible integral, ξ, aeval k ξ, hξ⟩
  · obtain ⟨⟨monic, -, rfl, -⟩, -⟩ : IsPrimitiveLabel r c := (mem_filter.mp hc).2
    grw [← natDegree_map_le (f := algebraMap k (AlgebraicClosure k))]
    refine card_le_degree_of_subset_roots fun ξ hξ ↦ ?_
    obtain rfl : minpoly k ξ = c := (mem_filter.mp hξ).2
    simp [monic.ne_zero]

private lemma nonprimitiveLabel_share {k : Type*} [Field k] [Finite k] {q r f : ℕ} {L : ℝ}
    (hq : Nat.card k = q) (hn : 1 < r) (h2 : r < q)
    (hL : L ≤ f / (2 * r * (2 * (r * Real.log q) + 1))) :
    #{c ∈ monicsOfDegree k r | ¬IsPrimitiveLabel r c} • ((1 - (r : ℝ) / q) / q ^ r) ≤
      1 - L / f := by
  let m : ℝ := (1 - r / q) / q ^ r
  change _ • m ≤ _
  have h1 := hn.trans h2
  have powerLarge : 1 < q ^ r := one_lt_pow₀ h1 hn.ne_zero
  have nonnegative : 0 ≤ m := by
    dsimp [m]
    bound [(by exact_mod_cast h2.le : (r : ℝ) ≤ q)]
  grw [hL, div_right_comm, div_self_le_one, (by simp [field] : m ≤ 1 / ↑(q ^ r)), nsmul_eq_mul,
    filter_not, cast_card_sdiff (by simp), sub_mul]
  focus
    gcongr
    focus simp_all [monicsOfDegree, ofEquiv_card, field]
    field_simp
  have boundCount := totient_le_mul_card_primitiveLabel k hn.ne_zero
  rw [hq] at boundCount
  grw [(by lia : q ^ r ≤ (q ^ r - 1) * 2), cast_mul, le_totient_mul_log, boundCount, sub_le] <;>
    simp [field, ← cast_mul, *]

private lemma admissible_polynomial_share {k : Type*} [Field k] [Finite k]
    {q r M : ℕ} (hq : Nat.card k = q) (hn : 1 < r) (h2 : r < q)
    {ε : ℝ} (hs : (1 + M + 2 * r) / q ≤ ε) :
    1 - ε ≤ #(monicsOfDegree k r \ ((insert 0 (nthRoots M (1 : k)).toFinset).image₂
      ((X - C ·) · * ·) (monicsOfDegree k (r - 1)) ∪ (range r).biUnion fun d ↦
      (monicsOfDegree k ((r - d) / 2)).image₂ (· ^ 2 * ·) (monicsOfDegree k d))) •
      ((1 - (r : ℝ) / q) / q ^ r) := by
  have h1 := hn.trans h2
  have cardMonics d : #(monicsOfDegree k d) = q ^ d := by
    simp [monicsOfDegree, ofEquiv_card, ← hq]
  have squareBounds d (hd : d ∈ range r) :
      #((monicsOfDegree k ((r - d) / 2)).image₂ (· ^ 2 * ·) (monicsOfDegree k d)) ≤
        q ^ (r - 1) := by
    have degree := mem_range.1 hd
    grw [card_image₂_le, cardMonics, cardMonics, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have squareTotal :
      (∑ d ∈ range r,
        #((monicsOfDegree k ((r - d) / 2)).image₂ (· ^ 2 * ·) (monicsOfDegree k d))) ≤
        r * q ^ (r - 1) := by
    simpa only [Finset.card_range, smul_eq_mul, Nat.cast_id] using
      sum_le_card_nsmul (range r) _ _ squareBounds
  have power : (q : ℝ) ^ r = (q : ℝ) ^ (r - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have positive : 0 ≤ (M + 1 + r : ℝ) * (q : ℝ) ^ (r - 1) * r := by positivity
  grw [← hs, nsmul_eq_mul, ← sdiff_inter_self_left, cast_card_sdiff, inter_subset_right,
    card_union_le, card_image₂_le, card_insert_le, Multiset.toFinset_card_le, card_nthRoots,
    card_biUnion_le, squareTotal] <;>
    simp [cardMonics, field] <;> nlinarith [power, positive]

private lemma tupleIdem_share {n ι : Type*} [Fintype n] [Fintype ι] {k : ι → Type*}
    [∀ w, Field (k w)] [∀ w, Finite (k w)] {q r : ℕ} (hq : ∀ w, Nat.card (k w) = q)
    (hr : card n = r) (h2 : r < q) {c : ∀ w, (k w)[X]} (hc : ∀ w, IsLabel r (c w)) :
    ∏ _ : ι, ((1 - r / q) / q ^ r : ℝ) ≤ ((tupleIdem n c).coeff 1).re := by
  subst r
  have weight : (0 : ℝ) ≤ (1 - card n / q) / q ^ card n := by
    bound [(by exact_mod_cast h2.le : (card n : ℝ) ≤ q)]
  have factors : ∏ _ : ι, (((1 - card n / q) / q ^ card n : ℝ) : ℂ) ≤
      ∏ w, (labelIdem n (c w)).coeff 1 :=
    prod_le_prod₀ (fun _ _ ↦ Complex.zero_le_real.mpr weight) fun w _ ↦ by
      simpa [labelIdem, ← hq w, hc w] using (labelChar_degree_bounds _ (hc w)).2
  exact_mod_cast (Complex.le_def.mp factors).1

/-- Bad share: take f fields of order q, 1 < r = |n| < q, M ≥ 1, (1+M+2r)/q ≤ ε ≤ 1, 2r(2r log
q + 1)L ≤ f. For e the sum of `tupleIdem` over `goodTuples` M r, Re (1 − e)(1) ≤ fε + exp(−L).

Bad types have small share in the regular representation. -/
lemma bad_share_le {n ι} [Fintype n] [Fintype ι] {k : ι → _}
    [∀ w, Field (k w)] [∀ w, Finite (k w)] {q M r f : ℕ} [NeZero M] (ε L : ℝ) (hq : ∀ w, .card (k w)
    = q) (hr : card n = r) (hf : card ι = f) (hn : 1 < r) (h2 : r < q) (hε : ε ≤ 1)
    (hs : (1 + M + 2 * r) / q ≤ ε) (hL : 2 * r * (2 * (r * .log q) + 1) * L ≤ f) :
    ((1 - ∑ c ∈ goodTuples M r, tupleIdem (k := k) n c).coeff 1).re ≤ f * ε + exp (-L) := by
  rw [← le_div_iff₀' (by positivity)] at hL
  let m : ℝ := (1 - r / q) / q ^ r
  let allowed (w : ι) := monicsOfDegree (k w) r \ ((insert 0
    (nthRoots M (1 : k w)).toFinset).image₂ ((X - C ·) · * ·) (monicsOfDegree (k w) (r - 1)) ∪
    (range r).biUnion fun d ↦
      (monicsOfDegree (k w) ((r - d) / 2)).image₂ (· ^ 2 * ·) (monicsOfDegree (k w) d))
  let nonprimitive (w : ι) := {c ∈ monicsOfDegree (k w) r | ¬IsPrimitiveLabel r c}
  let good := goodTuples (k := k) M r
  have nonnegative : 0 ≤ m := by
    dsimp [m]
    bound [(by exact_mod_cast h2.le : (r : ℝ) ≤ q)]
  have individual (w : ι) : 1 - ε ≤ #(allowed w) * m :=
    by simpa only [nsmul_eq_mul] using admissible_polynomial_share (M := M) (hq w) hn h2 hs
  have bad (w : ι) : #(nonprimitive w) • m ≤ 1 - L / f :=
    nonprimitiveLabel_share (hq w) hn h2 hL
  have coefficient c (hc : c ∈ good) : (∏ _ : ι, m) ≤ ((tupleIdem n c).coeff 1).re :=
    tupleIdem_share hq hr h2 fun w ↦ (mem_filter.1 hc).2.1 w |>.1
  have cover : piFinset allowed \ piFinset nonprimitive ⊆ good := by
    intro c hc
    simp only [mem_sdiff, mem_piFinset, allowed, nonprimitive, mem_filter] at hc
    obtain ⟨each, some⟩ := hc
    push Not at some
    obtain ⟨w, hw⟩ := some
    have monic v : (c v).Monic ∧ (c v).natDegree = r := by
      simpa [monicsOfDegree] using (each v).1
    refine mem_filter.2 ⟨mem_piFinset.2 (fun v ↦ (each v).1), ?_, w, ?_⟩
    · intro v
      have outside := (each v).2
      have noRoot (x : k v) (hx : x ∈ insert 0 (nthRoots M (1 : k v)).toFinset) :
          ¬(c v).IsRoot x := by
        intro root
        obtain ⟨B, hB⟩ := dvd_iff_isRoot.2 root
        have monicB : B.Monic := (monic_X_sub_C x).of_mul_monic_left (hB ▸ (monic v).1)
        have degB : B.natDegree = r - 1 := by
          have deg := (monic v).2
          rw [hB, (monic_X_sub_C x).natDegree_mul monicB, natDegree_X_sub_C] at deg
          omega
        exact outside (mem_union_left _ (hB ▸ mem_image₂_of_mem hx
          (by simp [monicsOfDegree, monicB, degB])))
      refine ⟨⟨(monic v).1, ?_, (monic v).2, ?_⟩, fun x hx ↦
        noRoot x (by simp [NeZero.pos, hx])⟩
      · intro Q hQ
        by_contra notUnit
        obtain ⟨P, hP, irred, divides⟩ := Q.exists_monic_irreducible_factor notUnit
        obtain ⟨B, hB⟩ : P ^ 2 ∣ c v := by
          simpa [sq] using (mul_dvd_mul divides divides).trans hQ
        have monicB : B.Monic := (hP.pow 2).of_mul_monic_left (hB ▸ (monic v).1)
        have degrees : r = 2 * P.natDegree + B.natDegree := by
          rw [← (monic v).2, hB, (hP.pow 2).natDegree_mul monicB, natDegree_pow]
        have hp := irred.natDegree_pos
        exact outside (mem_union_right _ (mem_biUnion.2 ⟨B.natDegree,
          mem_range.2 (by omega), hB ▸ mem_image₂_of_mem
            (by simp [monicsOfDegree, hP, show P.natDegree = (r - B.natDegree) / 2 by omega])
            (by simp [monicsOfDegree, monicB])⟩))
      · exact zero_isRoot_iff_coeff_zero_eq_zero.not.1 (noRoot 0 (by simp))
    · exact hw (each w).1
  have aggregate : (1 - ε) ^ f ≤ ∑ c ∈ good, ((tupleIdem n c).coeff 1).re + exp (-L) := calc
    _ = ∏ _ : ι, (1 - ε) := by simp [hf]
    _ ≤ ∏ w, #(allowed w) * m := prod_le_prod₀ (fun _ _ ↦ sub_nonneg.2 hε) fun w _ ↦ individual w
    _ = #(piFinset allowed) * ∏ _ : ι, m := by simp [prod_mul_distrib]
    _ ≤ (#good + #(piFinset nonprimitive)) * ∏ _ : ι, m := by
      grw [card_le_card_sdiff_add_card, card_le_card cover, cast_add]
    _ = #good • ∏ _ : ι, m + ∏ w, #(nonprimitive w) • m := by
      simp [nsmul_eq_mul, add_mul, prod_mul_distrib]
    _ ≤ _ := by
      grw [card_nsmul_le_sum good _ _ coefficient, bad]
      simpa [hf] using @one_sub_div_pow_le_exp_neg f L (hL.trans (by bound))
  have lower : 1 - f * ε ≤ (1 - ε) ^ f := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -ε by linarith) f
  simpa [good, Complex.sub_re, Complex.re_sum] using
    (show 1 - ∑ c ∈ good, ((tupleIdem n c).coeff 1).re ≤ f * ε + exp (-L) by linarith)

end GRH
