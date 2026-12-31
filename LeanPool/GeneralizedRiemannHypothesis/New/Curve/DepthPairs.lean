/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import LeanPool.GeneralizedRiemannHypothesis.New.Data.Weights
public import LeanPool.GeneralizedRiemannHypothesis.New.Curve.LiveSum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Some jet is no more divisible than predicted (see New.Rows.GluedFormTheta).

This file: Choice of admissible pairs and numerical bound against the predicted valuation F(p).
Pairs construction: Frobenius couplings force a large coefficient on six copies. -/

@[expose] public section

namespace GRH

open Nat Finset Parameters Real
variable {P} (D : Data P) {p : ℕ}

/-- Admissible pairing data, with σ* = −p^{i_σ}σ: y_σ ≠ 0 forces i_σ odd and (p/d) = −1; if y_σ,
y_t ≠ 0, j ≤ i_σ odd, −p^j t = σ*, then (t,j) = (σ,i_σ); p^{i_t}y_t + ∑_{σ* = t} y_σ ≤ n_t. -/
def IsFrobPacking {s} (p : ℕ) (n i y : P.Φ s → ℕ) := let pr j σ := P.placeOfInt s (-p ^ j) * σ
  (∀ σ, y σ ≠ 0 → Odd (i σ) ∧ chiK P.d p = -1) ∧ (∀ σ t, ∀ j < i σ, y σ ≠ 0 → y t ≠ 0 → Odd j
           → pr j t ≠ pr (i σ) σ) ∧ ∀ t, p ^ i t * y t + ∑ σ with pr (i σ) σ = t, y σ ≤ n t

lemma Data.ne_d_of_placeClass_eq {e σ} (h : P.placeClass ⟨_, rfl⟩ (D.placeOfInt (-p ^ e) * σ) =
  P.placeClass ⟨_, rfl⟩ σ) : p ≠ P.d :=
  (pow_d_ne_neg_one e <| by simpa [·, Units.ext_iff, placeClass_placeOfInt, neg_eq_iff_eq_neg,
  (P.coprime_N₁_d 0).coprime_mul_right.symm.cast.pow_left.neg_left] using h)

lemma Data.summable_localAsk [Fact p.Prime] (h : chiK P.d p ≠ 1) y σ : Summable fun e ↦
  ite (0 < e ∧ (Odd e ∨ p = P.d)) (y / p ^ e - D.nominalWeight (D.placeOfInt (-p ^ e) * σ))⁺ 0 :=
  (hasSum_live_inv_pow h y).summable.norm.of_norm_bounded (by grind [posPart_def,
  nominalWeight_nonneg, norm_eq_abs])

/-- The square of ∏_{i=1}^{c} (l + i), where c = ⌈60b/k⌉ and l = max(n_s − c, 0). -/
noncomputable def Data.depthLossInt n := let c := ⌈60 * D.b / D.k⌉₊; (n - c + 1).ascFactorial c ^ 2

/-- Let w(σ) ≤ n_σ ≤ w(σ) + x^42, p prime, (p/d) ≠ 1, L = F(p) + ∑v_p(`Data.depthLossInt`). Some i,
y, admissible (`IsFrobPacking`, partners −p^jσ, y = 0 unless p is inert), have (p/d) = −1, i = 1,
∑(v_p(n_σ!) − y_σ) ≤ L, or else ∑((1/(p−1) − ρ_p)n_σ + 4b₂ − y_σ) ≤ L. -/
lemma Data.exists_isFrobPacking {n : _ → ℕ} (hn : ∀ σ, D.nominalWeight σ ≤ n σ ∧ n σ ≤
  D.nominalWeight σ + D.x ^ 42) (hp : p.Prime) (h : chiK P.d p ≠ 1) : ∃ i y,
  IsFrobPacking p n i y ∧ let L := D.forcedPart p + ∑ s, (padicValNat p (D.depthLossInt (n s)) : ℝ)
  chiK P.d p = -1 ∧ i = 1 ∧ ∑ s, (padicValNat p (n s)! - y s : ℝ) ≤ L ∨
               ∑ s, ((1 / (p - 1) - nonsplitWeight P.d p) * n s + D.b₂ * 4 - y s) ≤ L := by
  rcases P.thirteen_le_of_chiK_ne_one hp h, Fact.mk hp,
    (D.le_of_hasLogBound : D.x ^ 42 + 1 ≤ D.a / D.x₁)
  obtain ⟨hl, v⟩ := chiK_cases P.d p, @factorization_le_factorization_of_dvd_right p, D.k_pos
  simp only [h, false_or] at hl
  simp only [IsFrobPacking, ne_eq, Int.reduceNeg, sum_sub_distrib, forcedPart, localAsk,
    depthLossInt, ← sum_add_distrib, tsub_le_iff_right, one_div]
  set c := ⌈(_ : ℝ)⌉₊
  have valuation_mono {b c : ℕ} (h : b ∣ c) (hb : b ≠ 0) (hc : c ≠ 0) :
      padicValNat p b ≤ padicValNat p c := by
    simpa only [factorization_def, ← padicValNat_def, hp, ↓reduceIte] using v h hb hc
  have valuation_mul {b c : ℕ} (hb : b ≠ 0) (hc : c ≠ 0) :
      padicValNat p (b * c) = padicValNat p b + padicValNat p c := by
    simpa only [padicValNat_def] using Nat.multiplicity_mul (p := p) hb hc
  have valuation_pow (b j : ℕ) : padicValNat p (b ^ j) = j * padicValNat p b := by
    simpa only [padicValNat_def] using Nat.multiplicity_pow (p := p) b j
  have w (m : ℕ) : padicValNat p m.factorial = padicValNat p (m / p).factorial + m / p := by
    simpa only [padicValNat_def] using
      ((multiplicity_mul_div_factorial (p := p) m).symm.trans (multiplicity_factorial_mul _))
  by_cases! hk : D.k < p
  · have ⟨_, g⟩ := hl.resolve_left (hk.not_ge <| ·.1 ▸ D.nat_le_of_hasLogBound)
    have h0 s : (n s - c) / p ≤ c := by
      grw [← @cast_le ℝ, cast_div_le, sub_le, ← le_ceil, (hn _).2, nominalWeight_add_le, hk]; bound
    use 1, fun s ↦ n (D.placeOfInt (-p) * s) ⊓ (n s - c) / p, ?_,
      .inl ⟨g, rfl, sum_le_sum fun s _ ↦ ?_⟩
    · simp_all only [Int.reduceNeg, ne_eq, reduceCtorEq, not_false_eq_true, factorization_def,
        k_pos, neg_eq_zero, one_ne_zero, and_self, or_true, min_eq_zero,
        Nat.div_eq_zero_iff, not_or, not_lt, Pi.one_apply, odd_one, implies_true, Order.lt_one_iff,
        false_or, not_odd_zero,
        pow_zero, pow_one, ← eq_inv_mul_iff_mul_eq, IsEmpty.forall_iff, filter_eq', mem_univ,
        ↓reduceIte, sum_singleton, mul_inv_cancel_left, true_and]
      grw [min_le_right, mul_div_le]; grind
    rw [valuation_pow]
    grw [valuation_mono (factorial_dvd_factorial le_tsub_add), ← factorial_mul_ascFactorial,
      valuation_mul, w,
      valuation_mono (by grw [h0, (n s - c).succ.factorial_dvd_ascFactorial]), g,
      ← (D.summable_localAsk h ..).le_tsum 1 (by bound)]
    any_goals positivity
    grind [posPart_def, cast_div_le.trans (by grw [show ↑(n s - c) ≤ D.nominalWeight s by
      grind [cast_sub, cast_eq_zero, nominalWeight_nonneg, (D.le_of_hasLogBound : D.x ^ 42 ≤ c)]])]
  have hu e h := Odd.neg_pow h (p : ℤ) ▸ (@placeOfInt_pow P D.s _ e).symm
  have N s := PLift.up fun i j a b c d e f ↦ mt
    (@two_pow_le_of_pow_eq_one (-p) (by lia) i D.s a ∘ by simp [Units.ext_iff, placeClass_placeOfInt
    (isCoprime_N₀_of_not_dvd (h ∘ @chiK_eq_one_of_dvd P p 0 hp)).neg_left]) (by
    simp only [Int.natAbs_neg, Int.natAbs_natCast, not_le]
    grw [b, c, hk]; use D.nat_le_of_hasLogBound) (D.three_term i j a b c s d
    (D.placeOfInt (-p) ^ i * s) e (D.placeOfInt (-p) ^ j * s) f (by simp [pow_right_comm]))
  let Q s e := e < D.s ∧ Odd e ∧ p ≠ P.d ∧ s ∈ D.thick ∧ D.placeOfInt (-p) ^ e * s ∈ D.thick
  choose i y hyn hq H using fun s ↦ @by_cases (Exists (Q s)) (∃ i y, p ^ i * y ≤ n s ∧
    (y ≠ 0 → Q s i) ∧ ∀ e, Q s e → e = i ∧ y = n s / p ^ e) (.imp fun e h ↦
      ⟨_, mul_div_le .., (N s).rec (by grind)⟩) (by simp_all)
  refine have hy s s' β hl _ _ _ e := ?_; ⟨i, y, ⟨by grind, hy, fun t ↦ (forall_or_exists_not
    _).elim (sum_eq_zero (M := ℕ) · ▸ hyn t) fun ⟨s, h⟩ ↦ ?_⟩, .inr (sum_le_sum fun s _ ↦ ?_)⟩
  · rw [hu, hu, ← pow_mul_pow_sub _ hl.le, mul_assoc, mul_right_inj] at e <;> cases N s <;> grind
  · have ⟨hs, ys⟩ := not_imp.mp h
    have hsQ := hq s ys
    have positive : 0 < i s := Odd.pos hsQ.2.1
    have hsTarget : P.placeOfInt D.s (-p ^ i s) * s = t := mem_filter.mp hs |>.2
    have htThick : t ∈ D.thick := by simpa only [← hsTarget, hu _ hsQ.2.1] using hsQ.2.2.2.2
    have yt : y t = 0 := by
      have no := (N s).down (i s) (i t + i s)
      grind [pow_add, mul_assoc]
    rw [sum_eq_single s, yt, mul_zero, zero_add]
    · have power : 2 ≤ p ^ i s := hp.two_le.trans (le_pow positive)
      have twice := (Nat.mul_le_mul_right (y s) power).trans (hyn s)
      have scales : D.nominalWeight s = D.nominalWeight t := by
        simp only [nominalWeight, ite_eq_left hsQ.2.2.2.1, ite_eq_left htThick]
      have buffer : D.x ^ 42 ≤ D.nominalWeight t :=
        (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
          (‹D.x ^ 42 + 1 ≤ D.a / D.x₁›.trans (D.nominalWeight_mem_Icc t).1)
      have compare : n s ≤ 2 * n t := by
        exact_mod_cast ((hn s).2.trans (by rw [scales]; linarith [(hn t).1]) :
          (n s : ℝ) ≤ 2 * (n t : ℝ))
      omega
    · intro b hb different
      by_contra yb
      have hbTarget : P.placeOfInt D.s (-p ^ i b) * b = t := mem_filter.mp hb |>.2
      rcases lt_trichotomy (i s) (i b) with lt | eq | gt
      · exact hy b s (i s) lt yb ys hsQ.2.1 (hsTarget.trans hbTarget.symm)
      · exact different (by simpa only [eq, mul_right_inj] using hbTarget.trans hsTarget.symm)
      · exact hy s b (i b) gt ys yb (hq b yb).2.1 (hbTarget.trans hsTarget.symm)
    · exact fun h' ↦ (h' hs).elim
  have hθ e (h : e ≤ D.s) : (D.b₂ + D.a / D.x₁) * 2 ≤ c / p / 2 / 2 ^ e := by
    grw [hk, h]
    · simpa using D.le_of_hasLogBound
    · simp
  have := hasSum_le (fun e ↦ ?_) (hasSum_live_inv_pow h (n s))
    (((D.summable_localAsk h (D.nominalWeight s)
    s).hasSum.add (hasSum_ite_eq (i s) ↑(y s))).add (hasSum_geometric_two' (c / p)))
  · rw [valuation_pow]
    have hval : c / p ≤ padicValNat p ((n s - c + 1).ascFactorial c) := by
      exact (Nat.le_add_left _ _).trans ((w c).ge.trans
        (valuation_mono (factorial_dvd_ascFactorial _ _) (by positivity) (by positivity)))
    have floorBound : (c : ℝ) / p - 1 ≤ padicValNat p ((n s - c + 1).ascFactorial c) := by
      exact (sub_one_lt_floor _).le.trans (by
        rw [floor_div_eq_div]
        exact_mod_cast hval)
    push_cast
    grw [← floorBound]
    have reserve := hθ 0 (Nat.zero_le D.s)
    simp only [pow_zero, div_one] at reserve
    have offset : 1 ≤ (D.a : ℝ) / D.x₁ := by
      linarith only [‹D.x ^ 42 + 1 ≤ D.a / D.x₁›, pow_nonneg (show 0 ≤ D.x by positivity) 42]
    simp only [one_div] at this
    rcases hl with ⟨_, ramified⟩ | ⟨_, inert⟩
    · simp only [ramified, Int.cast_zero, sub_zero] at this ⊢
      norm_num at this ⊢
      linarith only [this, reserve, offset, (Nat.cast_nonneg (y s) : (0 : ℝ) ≤ y s)]
    · simp only [inert, Int.cast_neg, Int.cast_one] at this ⊢
      norm_num at this ⊢
      linarith only [this, reserve, offset]
  clear hy hq hyn; specialize H s e; split <;> try simp only [zero_add]; bound
  have h1 := (@div_le_self ℝ _ _ _ · (p ^ e) _ · (by bound))
  by_cases! hL : D.s ≤ e
  · nth_grw 1 [← le_add_of_nonneg_left (by bound), (hn _).2, nominalWeight_add_le,
      ← (by lia : 2 * 2 ≤ p), hk, cast_mul]; simp only [cast_ofNat, mul_pow, fieldLe, ge_iff_le]
    grw [← hL]
    · simpa using D.le_of_hasLogBound
    · simp
  grind -ring [=_ @floor_div_eq_div ℝ, posPart_def, sub_one_lt_floor, nominalWeight,
    ne_d_of_placeClass_eq, h1 _ (sub_nonneg.2 (hn s).1), → placeClass_of_thick]

open MvPowerSeries IsLocalRing IsUltrametricDist Finsupp HasAntidiagonal

/-- Let (p/d) ≠ 1, Θ in `Parameters.thetaProducts` (δ = r = 1, one copy), Θ(0) = 1, Θ carried by one
copy and Θ⁻¹ by five (`IsCarriedBy`), (i, y) admissible for n (`IsFrobPacking`). Then some b, τ ≤ n
with
|b| = ∑y_σ(p^{i_σ} + 1), |τ| = ∑y_σ satisfy `HasLargeSplit` N 6 b (p^{(1 − 1/(p−1))|τ| +
ρ_p|b|}/|τ!|_p). -/
lemma exists_hasLargeSplit_of_pairs {P s p} [hp : Fact p.Prime] [PadicPlace p] (l :
  chiK (Parameters.d P) p ≠ 1)
  {N Θ i y} {n : _ →₀ ℕ} (A : IsFrobPacking p (fun σ ↦ n (σ, ())) i y) (h0 : IsCarriedBy N 1 Θ)
  (h1 : constantCoeff Θ = 1) (r : IsCarriedBy N 5 Θ⁻¹) (H : Θ ∈ P.thetaProducts s 1 1 _) : ∃ b ≤ n,
  ∃ τ ≤ n, b.degree = ∑ σ, y σ * (p ^ i σ + 1) ∧ τ.degree = ∑ σ, y σ ∧ HasLargeSplit N 6 b (p ^ ((1
  - 1 / (p - 1)) * τ.degree + nonsplitWeight P.d p * b.degree + ∑ x, ↑(padicValNat p (τ x)!))) := by
  obtain ⟨_, ϖ, _, hϖ, -, J⟩ := hp.out.pos, P.thetaProducts_normal_form s l
  let t σ := (P.placeOfInt s (-p ^ i σ) * σ, ())
  let F := Θ.rescale fun _ ↦ ϖ
  let τ (s : Finset (Σ σ, Fin (y σ))) := ∑ x ∈ s, Finsupp.single (t x.1) 1
  have ⟨Q, _, u, q, g⟩ := @cons_induction _ (fun s ↦ ∃ Q, ∃ u ≠ 0, IsLowestTerm (if y ·.1 = 0 then
    p ^ iSup i else 1) (.map (residue (valRingCp p)) Q) (∑ x ∈ s, .single (x.1, ()) (p ^ i x.1)) u ∧
    ∀ P, (p ^ (1 - 1 / (p - 1) : ℝ)) ^ (τ s).degree * ‖jet _ P (seriesToCp Q * F)‖ =
    ‖jet _ (P * .monomial (τ s) 1) F‖) ⟨1, 1, by simp [IsLowestTerm, τ]⟩ ?_ ⊤
  · have q : _ ≤ ‖(seriesToCp Q).coeff _‖ := (isUnit_integer_iff_norm_eq_one.1
      ((residue_ne_zero_iff_isUnit _).1 ((q _ le_rfl).trans_ne (by simpa)))).ge
    grw [← mul_one (seriesToCp Q),
      ← map_mul_eq_one (rescale fun _ ↦ ϖ) (Θ.inv_mul_cancel (by simp [*])),
      mul_left_comm, coeff_mul, (nonempty_antidiagonal _).norm_sum_le_sup'_norm] at q
    obtain ⟨γ, β, h, le⟩ := by simpa using q
    refine ⟨_, ?A, _, .trans (le_add_left le_add_self) ?A, ?_, ?_,
      ((r γ).mul (h0 (β + τ ⊤))).mono ?_⟩
    · have packing (a : P.Φ s) (b : Unit) :
          y a * p ^ i a +
            (∑ x, if a = x * P.placeOfInt s (-p ^ i x) then y x else 0) ≤ n (a, b) := by
        cases b
        simpa [sum_filter, mul_comm, eq_comm] using A.2.2 a
      simpa +zetaDelta [Fintype.sum_sigma, -single_mul, le_def, h, single_apply,
        ← add_assoc, mul_comm] using packing
    · simp +zetaDelta [Fintype.sum_sigma, mul_add, -single_mul, h, ← add_assoc, mul_comm]
    · simp +zetaDelta [Fintype.sum_sigma]
    have e := (g (.monomial β 1)).le
    simp only [one_div, top_eq_univ, jet_monomial, factorial_zero, cast_one, implies_true,
      prod_fintype, one_mul, norm_mul, norm_prod, ne_eq, factorial_ne_zero, not_false_eq_true,
      norm_natCast_eq_inv_pow_padicValNat, inv_pow, prod_inv_distrib, prod_pow_eq_pow_sum,
      MvPolynomial.monomial_mul_monomial, mul_one, FunLike.coe_add, Pi.add_apply,
      ← add_choose_mul_factorial_mul_factorial, cast_mul, prod_mul_distrib, coeff_rescale, pow_zero,
      sum_add_distrib, ← degree_eq_sum, norm_pow, cast_nonneg, rpow_neg, fieldLe, F, hϖ] at e
    simp only [cast_nonneg, rpow_neg, inv_pow, prod_inv_distrib, prod_pow_eq_pow_sum,
      ← degree_eq_sum, fieldLe, hϖ] at le
    simp only [one_div, top_eq_univ, map_add, cast_add, mul_add, ← cast_sum, cast_pos, rpow_add,
      cast_nonneg, rpow_mul, rpow_natCast, fieldLe, ge_iff_le, *]
    grw [norm_natCast_le_one, prod_const_one, one_mul] at e; grw [le, ← e]; linear_combination
  · rintro ⟨σ, _, e⟩ z m ⟨Q, _, u, q, g⟩
    obtain ⟨o, κ, Ψ, V, w, Ψ0, H, D⟩ := (A.1 σ e.ne_bot).imp_right ((J 1 le_rfl Θ H).2 · rfl)
    have k :=
      w.trans_gt (by apply one_lt_rpow <;> grw [← P.thirteen_le_of_chiK_ne_one hp.out l] <;>
          norm_num)
    have ⟨G, v⟩ := (V.isUnit_iff_constantCoeff.2 (by
      simpa [h1, Ψ0] using congr(‖coeff 0 $H‖).symm)).dvd (a := V.pderiv (t σ))
    let R := Ψ.pderiv (t σ) * Q + C ⟨_, norm_inv κ ▸ inv_le_one_of_one_le₀ k.le⟩ *
      (Q.pderiv (t σ) + Q * G)
    refine ⟨R, _, mul_ne_zero ((D ..).2 (by use i σ, (σ, ()))) u, ?_, by
      simp [τ, ← mul_assoc, m, w,
      MvPolynomial.monomial_single_add, ← g, jet_mul_X, one_add, pow_succ,
      show (seriesToCp Q * F).pderiv (t σ) = κ • (seriesToCp R * F) by
        simp [R, F, *, PowerSeries.subst, add_mul, mul_add, ← map_pderiv, ← smul_eq_C_mul,
          ← PowerSeries.derivative.eq_def, PowerSeries.derivative_exp, ← norm_pos_iff,
          rpow_pos_of_pos]
        ring_nf]⟩
    simp only [map_add, map_mul, map_pderiv, map_C, mem_maximalIdeal, mem_nonunits_iff,
      isUnit_integer_iff_norm_eq_one, norm_inv, inv_eq_one, k.ne', not_false_eq_true,
      (residue_eq_zero_iff _).2, map_zero, zero_mul, add_zero, cons_eq_insert, m, sum_insert, R]
    refine .mul ?_ q
    simp +contextual only [IsLowestTerm, weight_single, smul_eq_mul, mul_ite, ← pow_add, mul_one,
      coeff_monomial, eq_ite_iff, (D ..).not_right, Prod.mk.injEq, and_true, exists_and_left,
      Prod.exists, not_exists, not_and, or_iff_not_imp_left, not_true_eq_false, imp_false,
      not_false_eq_true, true_and, @forall_comm (_ ≤ _), not_le, t]
    clear * - A e
    grind [IsFrobPacking, Finite.le_ciSup i σ, pow_le_pow_iff_right₀ hp.out.one_lt, mul_right_inj]

end GRH
