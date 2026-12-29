/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Rat.Cast.OfScientific
public import LeanPool.GeneralizedRiemannHypothesis.New.TwistedHecke.ClassMeans

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! A term least in all frames obeys Frobenius inequalities. When a Levi group acts on polynomials
in a circle of variable sets by Frobenius twists and inverse transposes in turn, a term least for
valuation plus a suitable weight among all translates has exponents obeying linear inequalities
(Stepanov's count of zeros against degree), which are used to bound the Hecke operator's divisors.
Twisted Dickson forms on Frobenius twists of symmetric powers, weight inequalities via the Lang map
and counts of zeros against degree are known. Related work: Ghate–Jana, Modular representations of
GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of G-zips,
2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.

General lemmas of commutative and general algebra (textbook or folklore).

This file: Root lemma: a term least in all frames obeys Frobenius inequalities; Gauss
filtrations. -/

@[expose] public section

namespace GRH

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal


variable {σ R A N k W} [CommRing R] [CommRing A] [Algebra R A] (F : ℝ → AddSubgroup R) (c : σ → ℝ)
  (w : R) (t : ℝ) (χ : MvPolynomial σ R →ₐ[R] A) [NeZero N] [CommRing W] [IsLocalRing W]
  (T : TwistingData N W R)

open Polynomial IsLocalRing Function in
/-- Stepanov's count. Let W be local with q residue classes and ι: W → R a ring map. If a
non-zero polynomial Φ over R is divisible by (X − ι(x))^E for every x in W, then Eq ≤ deg Φ. -/
lemma stepanov_count (ι : W →+* R) {Φ} E (h0 : Φ ≠ 0) (h : ∀ x, X ^ E ∣ taylor (ι x) Φ) :
    E * .card (ResidueField W) ≤ Φ.natDegree := by
  cases fintypeOrInfinite (ResidueField W) <;> simp [Nat.card]
  simpa [Nontrivial.of_polynomial_ne h0, Monic.natDegree_pow, monic_prod_X_sub_C, Finset.prod_pow,
    Monic.pow] using (Monic.not_dvd_of_natDegree_lt · h0 · (Fintype.prod_dvd_of_coprime
    (fun x y h ↦ .pow (isCoprime_X_sub_C_of_isUnit_sub (map_sub ι .. ▸ .map ι (by simpa
    [← residue_ne_zero_iff_isUnit, surjInv_eq]))))
    (X_sub_C_pow_dvd_iff.2 <| h <| surjInv residue_surjective ·)))

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration extends SetLike.GradedMonoid F where antitone : Antitone F

open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup

/-- For a ring element w and real t, the additive subgroup of elements divisible by w to the
power max(⌈t⌉,0). -/
@[simp] def adicFiltration := mk ⟨⟨{x | w ^ ⌈t⌉₊ ∣ x}, .add⟩, by simp⟩ .neg_right

instance : IsRealFiltration (adicFiltration w) where
  one_mem := by simp
  mul_mem _ _ _ _ a b := by
    simp_all only [adicFiltration, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    grw [ceil_add_le, pow_add, a, b]
  antitone _ _ _ _ := .trans (by gcongr)

/-- The Gauss filtration: for subgroups F_t of R and variable weights c, the additive group of
polynomials whose coefficient at each x^α lies in F_{t − c·α}. -/
def gaussFiltration := mk ⟨⟨{f : MvPolynomial σ R | ∀ α, f.coeff α ∈ F (t - weight c α)},
  by aesop⟩, by simp⟩ (by simp)

variable {c t F w} {a a' : Fin k}

lemma mem_adicFiltration_of_nonpos {x} (h : x ≠ 0 → t ≤ 0) : x ∈ adicFiltration w t := by
  by_cases x = 0 <;> simp_all [ceil_eq_zero.2]

lemma monomial_mem_gaussFiltration {α x} : x ∈ F (t - weight c α) →
  monomial α x ∈ gaussFiltration F c t := fun _ _ ↦ by aesop

instance [IsRealFiltration F] : IsRealFiltration (gaussFiltration F c) where
  one_mem := monomial_mem_gaussFiltration (by simp [one_mem_graded])
  mul_mem _ _ f _ h h' _ := f.coeff_mul .. ▸ sum_mem fun (a, b) ↦ by
    simp; grind [mul_mem_graded (h a) (h' b)]
  antitone _ _ _ _ := (antitone (by grind) <| · ·)

lemma aeval_sub_mem_of_gaussFiltration G [IsRealFiltration G] {f} (h :
  f ∈ gaussFiltration F c t) (u : ∀ i, χ (X i) ∈ G (c i)) (ψ := χ) (v :
  ∀ i, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹) := by simp) (y : ∀ {t x}, x ∈ F t → algebraMap R A x ∈ G
  t := by intros; (repeat apply monomial_mem_gaussFiltration); simpa) : ψ f ∈ G t ∧
  ψ f - χ f ∈ G (t + 20⁻¹) := by
  induction f using induction_on'' generalizing t with
  | C a => simpa using y (h 0)
  | monomial_add α x f e nonzero hf hm =>
      simp_all [add_sub_add_comm, add_mem_cancel_left,
        monomial_mem_gaussFiltration (by simpa [f.notMem_support_iff.1 e] using h α)]
  | mul_X p i hp =>
      have ⟨a, b⟩ := @hp (t - c i) (by grind [weight_single, coeff_mul_X, h <| · + single i 1])
      grind [mul_mem_graded a (add_mem (u i) (antitone (by simp) (v i))),
        add_mem (mul_mem_graded b (u i)) (antitone (by grind) (mul_mem_graded a (v i)))]

omit [NeZero N] in
private lemma frobeniusError_mem_gaussFiltration
    (weights : Fin k × ZMod N → ℝ) (slope : ℝ) (positive : 0 < slope)
    (z : Fin k × ZMod N) (i : ZMod N) (r : W) (m : ℕ) :
    monomial (single z 1) (C (T.ι (i + m) r) + X () ^ T.P ^ m -
      (X () + C (T.ι i r)) ^ T.P ^ m) ∈
      gaussFiltration (gaussFiltration (adicFiltration T.w) fun () ↦ slope) weights
        (weights z + 2) :=
  monomial_mem_gaussFiltration fun β ↦
    (pow_dvd_pow _ (by simp [↓weight_single, weight_eq_sum, positive])).trans
      ((C_dvd_iff_dvd_coeff (_ ^ 2) _).1 (by
        simpa [T.w_sq, T.prime, ← pow_mul, add_pow_prime_pow_eq', ← sub_sub, dvd_sub_left] using
          map_dvd C (T.frobenius_pow_congr m i r)) β)

/-- Root lemma. Let a ≠ a', τ(a) = τ(a'), and c(u_s) − c(ū_s) ∈ [2/5, 8/5] for all s, with u_s, ū_s
as in `TwistingData.excessWeight`. If all terms of all τ-Levi translates of f have w-order plus
c-weight ≥ l + c·α and w^{l+1} ∤ f_α, then α has excess ≤ 0 at letter i.

A term least in all frames obeys Frobenius inequalities. -/
lemma TwistingData.root_lemma i (ha : a ≠ a') τ c {f α} (l : ℕ) (h : ∀ g ∈ levi W τ,
  T.polyAction g⁻¹ f ∈ gaussFiltration (adicFiltration T.w)
  c (l + weight c α)) (h0 : ¬T.w ^ (l + 1) ∣ f.coeff α) (hτ : τ a = τ a') (hc : ∀ s, c (T.rootVar a
  a' s) - c (T.rootVar a' a s) ∈ Set.Icc 0.4 1.6) : weight (T.excessWeight i a a') α ≤ 0 := by
  set y := T.rootVar a _; set x := T.rootVar _ a; let π z := ite (z = y i) (x i) z
  have hm β : mapDomain π β + single (y i) (β (y i) : ℕ) = β + single (x i) (β (y i)) := by
    induction β using induction_linear <;> simp [mapDomain_add] <;> grind
  let g r := .swap W a a' * transvectionGL ha (ite (T.isEven i) (-r) r)
  let σ z := Equiv.swap (x z.2) (y z.2) z
  have qPos := one_pos.trans T.one_lt_q
  have f1 : f ∈ gaussFiltration (adicFiltration T.w) c (l + weight c α) := by
    simpa using h 1 (one_mem _)
  have hs := T.five_mul_P_pow_le_q
  obtain ⟨ω, ray⟩ := mul_left_surjective₀ qPos.ne' (c (y i) - c (x i))
  have hω : (T.q : ℝ) * ω = c (y i) - c (x i) := ray
  have mulPos : 0 < (T.q : ℝ) * ω := by
    rw [hω]
    have bound := (hc i).1
    exact lt_of_lt_of_le (by norm_num) bound
  have : 0 < ω := pos_of_mul_pos_right mulPos qPos.le
  have qCast : (T.q : ℝ) = ((T.p : ℝ) ^ T.o₀) ^ N := by
    simp only [TwistingData.q, TwistingData.P, Nat.cast_pow]
  have slopeEquation : ((T.p : ℝ) ^ T.o₀) ^ N * ω = c (y i) - c (x i) := qCast ▸ hω
  have powerPos : 0 < ((T.p : ℝ) ^ T.o₀) ^ N := qCast ▸ qPos
  have _ s t : y s ≠ x t ∧ x s ≠ y t := by grind [rootVar]
  let ε z := ite (z = y z.2) (ite (T.isEven z.2 = T.isEven i) (-1) 1) 0
  have cs z : ∃ s, (s = i ∨ s ≠ i ∧ y s ≠ y i ∧ 5 ≤ T.P ^ (s - i).val) ∧ (z = y s ∨ z = x s ∨
    ∀ t, z ≠ y t ∧ z ≠ x t) := by grind [TwistingData, le_pow, ZMod.val_pos, rootVar]
  rify at cs hs
  have smallSlope (s : ZMod N) : ((T.p : ℝ) ^ T.o₀) ^ (s - i).val * ω ≤ 0.32 := by
    have scaled := mul_le_mul_of_nonneg_right (hs (s - i)) (le_of_lt ‹0 < ω›)
    nlinarith only [scaled, slopeEquation, (hc i).2]
  have largeSlope (s : ZMod N) (distance : (5 : ℝ) ≤ ((T.p : ℝ) ^ T.o₀) ^ (s - i).val) :
      2 ≤ ((T.p : ℝ) ^ T.o₀) ^ (s - i).val * ((T.p : ℝ) ^ T.o₀) ^ N * ω := by
    have scaled := mul_le_mul_of_nonneg_right distance
      (mul_nonneg powerPos.le (le_of_lt ‹0 < ω›))
    nlinarith only [scaled, slopeEquation, (hc i).1]
  let m z := ite (z = x z.2) (T.P ^ (z.2 - i).val) 0 * T.q
  let e z := ite (z = y z.2) (T.P ^ (1 + (z.2 - 1 - i).val)) 0
  let χ z := monomial (single (π z) 1) (monomial (single () (m z)) (1 : R))
  let η z := monomial (single (σ z) 1)
    (monomial (single () (e (σ z))) (ite (z.2 = i) 0 (ε z + ε (σ z)) : R))
  let d u (v : _ → ℕ) z := c z - v z * u
  let G u v := gaussFiltration (gaussFiltration (adicFiltration T.w) fun () ↦ u) (d u v)
  have ag r z : T.polyAction (g r) (X z) = X (σ z) + C (ε z * T.ι z.2 r) * X z := by
    simp +zetaDelta [polyAction_X, letterMatrix_apply, transvectionGL, swap,
      GeneralLinearGroup.swap, Equiv.swap_apply_eq_iff]
    split <;> simp [transvection, Matrix.single, add_mul, ite_and,
      apply_ite (DFunLike.coe _)] <;> grind [rootVar]
  have ⟨A, D⟩ :=
    aeval_sub_mem_of_gaussFiltration (aeval χ) (G (-ω) m) f1 ?_ (aeval (χ - η)) ?_ <;> intros
  focus
    have l2 z r m := frobeniusError_mem_gaussFiltration T (d ω e) ω ‹0 < ω› z i r m
    let u := uniqueAlgEquiv R Unit
    have S {r} := aeval_sub_mem_of_gaussFiltration ((mapAlgHom ((u.arrowCongr u).symm
      (Polynomial.taylorAlgHom (T.ι i r)))).comp (.comp (aeval (χ - η)) (T.polyAction (g r)))) _
      (h (g r) (by apply mul_mem <;> simp [levi, swap, transvection] <;> grind)) fun z ↦
      Eq.subst ?_ (sub_mem (?_ : (χ - η) (σ z) ∈ _) (sub_mem (antitone ?_ (l2 (σ z) (|ε z| * r)
      (N + (z.2 - i).val))) (zsmul_mem (antitone ?_ (l2 z r (z.2 - i).val)) (ε z))))
  any_goals simp only [ge_iff_le, Pi.sub_apply, cast_add, CharP.cast_eq_zero, ZMod.natCast_val,
      dvd_refl, ZMod.cast_sub, ZMod.cast_id', id_eq, zero_add, add_sub_cancel, map_mul,
      map_intCast, map_sub, map_add, zsmul_eq_mul, AlgEquiv.arrowCongr_symm,
      AlgEquiv.arrowCongr_apply, AlgEquiv.symm_symm, AlgHom.coe_comp, Function.comp_apply,
      aeval_X, algHom_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
      mapAlgHom_apply, map_C, RingHom.coe_coe, sub_sub_cancel_left, neg_mem_iff, *]
  any_goals apply_rules only [sub_mem, monomial_mem_gaussFiltration, mem_adicFiltration_of_nonpos]
  any_goals
    obtain ⟨s, equal | ⟨different, distinct, distance⟩, rfl | rfl | untouched⟩ := cs ‹_›
    all_goals simp +zetaDelta only [ite_mul, zero_mul, monomial_eq, C_1, pow_zero,
        prod_single_index, pow_ite, mul_ite, one_mul, mul_one, pow_one, Equiv.swap_apply_def,
        rootVar_snd, ↓reduceIte, sub_self, ZMod.val_zero, one_add_val_sub_one_sub,
        Int.reduceNeg, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, sub_zero,
        abs_neg, abs_one, add_zero, C_add, neg_mul, neg_sub, map_mul, map_pow, map_C,
        RingHom.coe_coe, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        uniqueAlgEquiv_apply, eval₂_X, Polynomial.taylorAlgHom_apply, Polynomial.taylor_X,
        uniqueAlgEquiv_symm_apply, PUnit.default_eq_unit, Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_C, map_X, map_zero, *, abs_zero, zero_add, ite_self,
        map_intCast, algHom_C, MvPolynomial.algebraMap_eq, ne_eq, ↓weight_single,
        CharP.cast_eq_zero, one_smul, nsmul_eq_mul, Std.le_refl, implies_true,
        cast_mul, cast_pow, tsub_le_iff_right, not_true_eq_false, sub_sub_cancel,
        le_add_iff_nonneg_right, ofNat_nonneg, mul_neg, smul_neg, neg_zero,
        sub_neg_eq_add, smul_add, sub_add_cancel_left, add_sub_cancel_left, inv_nonpos,
        IsEmpty.forall_iff, sub_sub_sub_cancel_right]
    all_goals (try split <;> first
      | simp; done
      | simp only [C_neg, C_1, neg_mul, one_mul, sub_neg_eq_add,
          Int.reduceNeg, abs_neg, abs_one, Int.cast_one]) <;> intros <;>
      first
      | ring1
      | linarith only [(hc s).1, (hc s).2, smallSlope s]
      | linarith only [(hc i).1, (hc i).2]
      | linarith only [(hc s).2, largeSlope s distance]
  have V {t v s g} (j : ℕ) (h : g ∈ G t v s)
    (K : ∀ z, d t v (π z) = d t v z := by
      simp +zetaDelta [↓apply_ite (d _ _), *] <;> linarith only [slopeEquation])
    (hj : l < s - (weight c α - weight v α * t) - j * t := by rify at *; nlinarith) :=
    ((u _).coeff_map _ j).trans ((eq_zero_iff_dvd ..).2 (trans
    ((pow_dvd_pow _ (by simpa [lt_ceil, weight_apply, ↓sum_mapDomain_index, add_smul, ↓K, d,
    mul_sub, sum_mul, mul_assoc] using hj : l < _)).trans (h (mapDomain π α) _))
    (coeff_uniqueAlgEquiv ..).symm))
  have : _ ≤ weight m α := (stepanov_count (.comp ..) (weight e α) (fun H ↦ h0 ?_) fun r ↦
    Polynomial.X_pow_dvd_iff.2 fun _ _ ↦ by
      simpa [← AlgHom.mul_apply, ← map_mul, coeff_map] using V _ S.1).trans
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ _ ↦ V _ A)
  · simp +zetaDelta only [one_add_val_sub_one_sub, pow_ite, weight_eq_sum, smul_eq_mul, mul_ite,
      mul_zero, T.card_residueField, ← mul_assoc, ← Finset.sum_mul, ← @cast_le ℝ, cast_mul,
      cast_sum, cast_ite, cast_pow, CharP.cast_eq_zero, fieldLe, excessWeight, div_eq_mul_inv,
      nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, tsub_le_iff_right,
      zero_add, ge_iff_le] at this ⊢
    exact this
  · convert by simpa [H, eq_zero_iff_dvd] using V (weight m α) D
    exact f.induction_on' (fun β r ↦ by
      simp only [coeff_monomial, ↓coeff_uniqueAlgEquiv, aeval_monomial,
        MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Finsupp.prod, monomial_pow,
        Finsupp.smul_single, smul_eq_mul, mul_one, one_pow, ← monomial_sum_prod, ←
        single_finsetSum, Finset.prod_const_one, coeff_C_mul, mul_ite, mul_zero, apply_ite
        AddMonoidAlgebra.coeff, AddMonoidAlgebra.coeff_zero, PUnit.default_eq_unit,
        DFunLike.ite_apply, unique_single_eq_iff, FunLike.coe_zero, Pi.zero_apply, ← ite_and, χ,
        u]
      congr!
      refine ⟨by rintro rfl; exact ⟨rfl, weight_apply ..⟩, fun ⟨(p : mapDomain π α = mapDomain π β),
        (q : weight m α = β.sum fun b n ↦ n • m b)⟩ ↦ ?_⟩
      rw [← weight_apply] at q
      have low : m (y i) = 0 := by grind [rootVar]
      have high : 0 < m (x i) := by
        have fixed : x i = x (x i).2 := by simp [x]
        simp only [m, ite_eq_left fixed]
        have hP : 1 < T.P := by exact_mod_cast T.one_lt_P
        have hq : 0 < T.q := by exact_mod_cast qPos
        exact Nat.mul_pos (Nat.pow_pos (Nat.zero_lt_one.trans hP)) hq
      have left := congr(weight m $(hm α))
      have right := congr(weight m $(hm β))
      simp only [map_add, p, q, weight_single, smul_eq_mul, low, mul_zero, add_zero] at left right
      have same : α (y i) = β (y i) :=
        Nat.eq_of_mul_eq_mul_right high (Nat.add_left_cancel (left.symm.trans right))
      have sum := hm α
      rw [p, same, hm β] at sum
      exact (add_right_cancel sum).symm) (by simp_all)

end GRH
