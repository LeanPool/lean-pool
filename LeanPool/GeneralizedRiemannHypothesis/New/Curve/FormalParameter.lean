/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.DepthBounds
public import LeanPool.GeneralizedRiemannHypothesis.Lib.CM.FormalGroup.FormalHeight

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Normal form of theta series at non-split primes. For p inert or ramified in K, a rescaled
product of CM theta functions is integral wherever the couplings of Frobenius powers of a variable
with its partners vanish modulo the prime, and for inert p it is an integral series times one
exponential with unit couplings; this gives both bounds for jet valuations. Denominators of theta
for one CM curve at inert p, led by degree p+1, are known. Related work: Bannai–Kobayashi, Algebraic
theta functions and Eisenstein–Kronecker numbers (arXiv v1, Thm 4.1), 2006; Bannai–Kobayashi–Yasuda,
Radius of convergence of the p-adic sigma function, 2017; Katz, Divisibilities, congruences, and
Cartier duality, 1981.

This file: Jets of products of torsion translates of theta are integral after scaling. Valuations of
coefficients of log theta: only two degrees keep a denominator. Property: series integral on
substitutions killing the Frobenius couplings. Good formal parameter and three-term normal form of
log theta at non-split primes. -/

@[expose] public section

namespace GRH

section

open PowerSeries Algebra ComplexConjugate Finset IsUltrametricDist Nat

attribute [local simp] Subring.smul_def add_mem mul_mem derivative_exp

/-- Let 0 ≠ δ ∈ 𝓞_K, δy_i ∈ Λ, and c_{i,x}/(δBard) integral under ι. Then the jet of ∏_i
(U_{y_i}θ)(∑_x c_{i,x}z_x) along any polynomial with coefficients in ι⁻¹𝔬, read in ℂ_p, lies
in 𝔬. -/
lemma CMLattice.jet_theta_prod_integral {d} [PrimeSevenModEight d] (C : CMLattice d) {p} [Fact
  p.Prime] [PadicPlace p] {I σ} [Fintype I] [Fintype σ] {c : I → σ → _} {δ} (k : ∀ i x, ‖(ιₚ (conj
  δ))⁻¹ * c i x / d‖ ≤ 1) (u : δ ∈ quadInt d) (h0 : δ ≠ 0) {y : I → ℂ} (w : ∀ i, δ * y i ∈ C.Λ) Q :
  jet _ (.map ιₚ (.map ((valRingCp p).comap ιₚ).subtype Q)) (∏ i, (taylorVia ιₚ (C.twistedTranslate
  1 (y i) C.θ)).subst (linearSeries (c i))) ∈ valRingCp p := have ⟨L, _, l⟩ := C.exists_log_theta
  have s i : HasSubst ((ιₚ (conj δ))⁻¹ • linearSeries (c i)) := by simp
  let S := adjoin (valRingCp p)
    {f.substAlgHom (s i) | (i) (f ∈ C.phiSeriesRing.carrier ∪ {d⁄dX L, expSubst (-L)})}
  have m {i f} hf : _ ∈ S := subset_adjoin ⟨i, f, hf, rfl⟩
  have h {F} : F ∈ S → F.constantCoeff ∈ valRingCp p ∧ ∀ x, F.pderiv x ∈ S := by
    apply adjoin_induction
    · rintro _ ⟨i, f, hf, ⟨⟩⟩
      have coefficient :
          MvPowerSeries.constantCoeff (f.substAlgHom (s i)) = PowerSeries.constantCoeff f := by
        simp [coe_substAlgHom]
      rw [coefficient]
      refine .imp_right (fun (h : (d • d⁄dX f).substAlgHom (s i) ∈ S) x ↦ ?_) ?_
      · simpa [subst, linearSeries, MvPowerSeries.pderiv_X, coe_substAlgHom,
          ← Nat.cast_smul_eq_nsmul ℂ_[p], ← smul_assoc] using! S.smul_mem h ⟨_, k ..⟩
      · have scaledDerivative : d • d⁄dX (d⁄dX L) ∈ C.phiSeriesRing := by
            simpa [*, ↓← mul_assoc, ↓← sq, ↓map_sqrt_neg_sq, smul_eq_C_mul, add_mem_cancel_right,
              taylorVia_translatedWp_mem_phiSeriesRing] using
              C.isSeriesGenerator_translatedWpDeriv.smul_mem ((valRingCp p).mul_mem
              (C.norm_le_one_of_isogeny (C.mul_mem_of_quadInt (sqrt_neg_mem_quadInt _)))
              l.2.2.2.2.1) (one_mem _)
        rcases hf with g | hf
        · use (C.isSeriesGenerator_translatedWpDeriv.norm_coeff_le_one g).1
          simp [*, C.deriv_mem_phiSeriesRing g]
        · rcases Set.mem_insert_iff.1 hf with rfl | hExp
          · use by simp [*, ← coeff_zero_eq_constantCoeff, coeff_derivative], m (.inl ?_)
            exact scaledDerivative
          · rcases Set.mem_singleton_iff.1 hExp with rfl
            have substNegLog : HasSubst (-L) := HasSubst.of_constantCoeff_zero' (by simp [l.1])
            have derivative : d • d⁄dX (expSubst (-L)) =
                expSubst (-L) * -(d • d⁄dX L) := by
              rw [derivative_subst substNegLog, derivative_exp]
              simp [mul_left_comm]
            constructor
            · have negConstant : PowerSeries.constantCoeff (-L) = 0 := by simp [l.1]
              change MvPowerSeries.constantCoeff (PowerSeries.subst (-L)
                (PowerSeries.exp ℂ_[p])) ∈ _
              rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero negConstant,
                PowerSeries.constantCoeff_exp, map_one]
              exact one_mem _
            · rw [derivative, map_mul, map_neg]
              apply mul_mem (m (.inr (by simp)))
              apply neg_mem
              rw [← Nat.cast_smul_eq_nsmul ℂ_[p], map_smul]
              exact S.smul_mem (m (.inr (by simp))) ⟨d, by simp⟩
    repeat simp_all [algebraMap_eq_smul_one, S]
  (by apply Q.induction_on <;> simp_all [jet_mul_X, ← MvPolynomial.monomial_zero'] : ∀ F ∈ S, jet _
  _ F ∈ _) _ (prod_mem fun i _ ↦ by
    obtain ⟨f, hf, he⟩ := C.rescale_translate_eq_theta_pow_mul
      (exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt (conj_mem_quadInt u))).choose_spec
      h0 (w i)
    have nonzero : ιₚ (conj δ) ≠ 0 := by simp [h0]
    have ht : substAlgHom (s i) (taylorVia ιₚ C.θ) ∈ S := l.2.2.1 ▸ m (.inr (by simp))
    have hf' : substAlgHom (s i) f ∈ S := m (.inl hf)
    have hscaled : substAlgHom (s i)
        ((taylorVia ιₚ (C.twistedTranslate 1 (y i) C.θ)).rescale (ιₚ (conj δ))) ∈ S := by
      rw [he, map_mul, map_pow]
      exact S.mul_mem (S.pow_mem ht _) hf'
    rw [coe_substAlgHom, subst_rescale_eq_subst_smul _ (s i), smul_smul,
      mul_inv_cancel₀ nonzero, one_smul] at hscaled
    exact hscaled)

variable {p e Q} [h : Fact (Prime p)]

lemma exists_norm_eq_inv_pow_bounds x t ε J k (hQ : p ^ e = Q + 1) (H : e ≠ 0 ∧ ε ≤ 1 ∧ x + 1 + Q *
  J = p * t + ε + Q * k := by omega) : ∃ a, ‖(x + 1 : ℂ_[p])‖ = (↑p)⁻¹ ^ a ∧ (1 < a → p < x + 1) ∧
  (a = 0 ∨ k ≡ ε + J [MOD p]) ∧ ∀ n ≤ p, n * (a - e) ≤ k + t := by
  obtain ⟨h1, h2, v, _⟩ := h.out.one_lt, le_of_dvd x.succ_pos (pow_multiplicity_dvd p (x + 1)),
    dvd_pow_self p H.1
  exact ⟨multiplicity p (x + 1), by
      simpa only [padicValNat_def, Nat.cast_add, Nat.cast_one] using
        norm_natCast_eq_inv_pow_padicValNat (p := p) (n := x + 1) (Nat.succ_ne_zero x),
    h2.trans_lt' ∘ lt_self_pow₀ h1,
    (em' _).imp multiplicity_eq_zero_of_not_dvd fun ⟨u, _⟩ ↦ modEq_of_dvd ⟨u - t + v * (J - k), by
    zify at *; grind⟩, fun n hn ↦ (le_total _ e).elim (tsub_eq_zero_of_le · ▸ bot_le) (by
    grw [hn, mul_le_pow h1.ne']; nlinarith [le_self_pow H.1 p, p.pow_sub_mul_pow ·])⟩

/-- Let p ≥ 13, q = p^e = Q + 1, e ∈ {1, 2}, |ϖ^Q|² = p^{−e}, m′ = nZ′ with n′, Z′ integral,
n(0) = 0, m = O(X³), Z (beyond its constant) in degrees ≡ 1 mod Q, Z_q = −ϖ^{−Q}. Then μ =
pϖ^{−p−1}·mTilde(ϖX), mTilde the part of m in degrees ≡ p + 1 mod Q, is b₁X^{p+1} + b₂X^{p+q} modulo
ϖ^Q, b₁, b₂ integral. -/
lemma norm_coeff_le_of_deriv (hp : 13 ≤ p) (he : e = 1 ∨ e = 2) (hQ : p ^ e = Q + 1)
    {ϖ : ℂ_[p]} (hπ : ‖ϖ ^ Q‖ ^ 2 = (↑p)⁻¹ ^ e) (ϖ0 : ϖ ≠ 0) {m n Z μ} (hn : d⁄dX n ∈
    seriesToCp.range) (hw : d⁄dX Z ∈ seriesToCp.range) (hn0 : coeff 0 n = 0) (R : ∀ j, ¬Q ∣ j →
  coeff (j + 1) Z = 0) (nc : coeff (Q + 1) Z = -(ϖ ^ Q)⁻¹) (m0 : ∀ k ≤ 2, coeff k m = 0) (hm : d⁄dX
  m = n * d⁄dX Z) (hμ : μ = (ϖ ^ (p + 1) / p)⁻¹ • rescale ϖ (congruencePart Q (p + 1) m)) :
  ‖coeff (p + 1) μ‖ ≤ 1 ∧ ‖coeff (p + p ^ e) μ‖ ≤ 1 ∧ (ϖ ^ Q)⁻¹ • (μ - coeff (p + 1) μ •
  X ^ (p + 1) - coeff (p + p ^ e) μ • X ^ (p + p ^ e)) ∈ seriesToCp.range := by
  set P := ϖ ^ Q
  simp only [mem_range_seriesToCp] at hn hw ⊢
  have : p ≤ Q + 1 := hQ ▸ le_self_pow (by omega) p
  have coeffBound {k} : ‖μ.coeff k‖ ≤ ite (k ∈ [p + 1, p + p ^ e]) 1 ‖P‖ := by
    by_cases g : k ≡ p + 1 [MOD Q]
    swap
    · simp only [hμ, inv_div, congruencePart, map_smul, coeff_rescale, coeff_mk, g, ↓reduceIte,
        mul_zero, smul_eq_mul, _root_.norm_zero, List.mem_cons, List.not_mem_nil, or_false]
      positivity
    by_cases! hk : 2 < k
    swap
    · simp only [hμ, inv_div, congruencePart, map_smul, coeff_rescale, coeff_mk, m0 k hk, ite_self,
        mul_zero, smul_eq_mul, _root_.norm_zero, List.mem_cons, List.not_mem_nil, or_false]
      positivity
    obtain ⟨I, rfl⟩ := (modEq_iff_exists_eq_add (g.symm.le_of_lt_add (by omega))).1 g.symm
    obtain ⟨a, na, A⟩ := exists_norm_eq_inv_pow_bounds (p + Q * I) 1 1 0 I hQ
    grw [← mul_le_mul_iff_left₀ (na.trans_gt _), ← norm_mul, show _ * _ = p * P ^ I *
      (d⁄dX m).coeff _ by
        simp [hμ, congruencePart, pow_add, pow_mul, add_right_comm, ModEq.rfl,
          coeff_derivative, field],
      hm, coeff_mul, mul_sum, norm_sum_le_of_forall_le_of_nonneg _]
    on_goal 1 =>
      simp only [coeff_derivative, mem_antidiagonal, norm_mul, norm_pow, List.mem_cons,
      Nat.add_eq_left, _root_.mul_eq_zero, List.not_mem_nil, or_false, cast_add, cast_mul,
      ite_mul, one_mul, Prod.forall] at *
    on_goal 1 => rintro (_ | i) j x
    swap
    on_goal 1 => obtain ⟨J, rfl⟩ | _ := em (Q ∣ j)
    on_goal 1 =>
      obtain ⟨_ : J ≤ I + 1, c, nc', B⟩ := by
        nlinarith, exists_norm_eq_inv_pow_bounds i 1 0 J I hQ
    on_goal 1 => grw [(le_div_iff₀ _).2 (hn i), nc', ← sq_le_sq₀]
    all_goals simp only [inv_pow, div_inv_eq_mul, one_mul, cast_mul, inv_pos,
      not_false_eq_true, _root_.norm_zero, zero_mul, mul_zero, List.mem_cons, Nat.add_eq_left,
      _root_.mul_eq_zero, List.not_mem_nil, or_false, cast_add, ite_mul, *]
    any_goals positivity
    by_cases different : J ≠ 1
    · have boundDerivative := hw (Q * J)
      simp only [Nat.cast_mul] at boundDerivative
      grw [boundDerivative]
      simp only [norm_p_eq_inv, inv_pow, mul_one, ite_pow, ← pow_mul, apply_ite, fieldLe,
        pow_right_comm _ I, ← pow_add, one_lt_cast, Fact.out, pow_le_pow_iff_right₀, hπ, ← hQ]
      clear! Z ϖ n m
      cases he <;> grind [ModEq.eq_of_abs_lt]
    · have equality : J = 1 := not_ne_iff.mp different
      subst J
      have derivativeAtQ : ‖coeff (Q + 1) Z‖ * ‖(Q : ℂ_[p]) + 1‖ =
          ‖P‖⁻¹ * (p : ℝ)⁻¹ ^ e := by
        rw [nc, norm_neg, _root_.norm_inv]
        congr 1
        rw [← Nat.cast_add_one, ← hQ, Nat.cast_pow, norm_pow, norm_p_eq_inv]
      simp only [Nat.cast_one, mul_one]
      rw [derivativeAtQ]
      simp only [norm_p_eq_inv, inv_pow, div_inv_eq_mul,
        ite_pow, ← pow_mul, apply_ite, fieldLe, pow_right_comm _ I, ← pow_add,
        one_lt_cast, Fact.out, pow_le_pow_iff_right₀, add_le_add_iff_right, hπ, ← hQ]
      clear! Z ϖ n m
      cases he <;> grind [ModEq.eq_of_abs_lt]
  refine ⟨by simpa using coeffBound (k := p + 1), by simpa using coeffBound (k := p + p ^ e), ?_⟩
  intro k
  have exponentNonzero : e ≠ 0 := by omega
  by_cases first : k = p + 1
  · subst k
    have different : 1 ≠ p ^ e := _root_.ne_of_lt (_root_.one_lt_pow₀ h.out.one_lt exponentNonzero)
    simp [PowerSeries.coeff_X_pow, different]
  by_cases second : k = p + p ^ e
  · subst k
    simp [PowerSeries.coeff_X_pow, h.out.ne_one, exponentNonzero]
  have leP : ‖μ.coeff k‖ ≤ ‖P‖ := by simpa [first, second] using coeffBound (k := k)
  simp only [PowerSeries.coeff_X_pow, first, second, ite_false, map_smul, smul_eq_mul, map_sub,
    mul_zero, sub_zero, norm_mul, _root_.norm_inv]
  exact inv_mul_le_one_of_le₀ leP (norm_nonneg P)

end

/-- Θ(ϖZ) is integral in degrees ≤ B whenever Z are series over 𝔬 without constant term whose
couplings ∑ Z_{σ,c}^{p^j} Z_{pr_j σ,c}, j ∈ S, vanish modulo p and θ. -/
def IsIntegralOnNullCone {p} [Fact p.Prime] {Φ c} [Fintype Φ] [Fintype c] (pr : ℕ → Φ → Φ) (S :
  Finset ℕ) (ϖ : ℂ_[p]) θ B (Θ : MvPowerSeries _ ℂ_[p]) := ∀ {τ} (Z : Φ × c → _), (∀ x,
  (Z x).constantCoeff = 0) → (∀ {Q : Type} [CommRing Q] [CharP Q p] (φ : _ →+* Q), φ (.C θ) = 0 →
  ∀ j ∈ S, φ (∑ x, Z x ^ p ^ j * Z (pr j x.1, x.2)) = 0) →
  ∀ ⦃m⦄, m.degree ≤ B → ‖(Θ.subst fun x ↦ ϖ • @seriesToCp p _ τ (Z x)).coeff m‖ ≤ 1

open PowerSeries Complex IsUltrametricDist ComplexConjugate Nat Finset

attribute [-simp] map_smul

attribute [local simp] coeff_X subst_smul subst_sub subst_pow subst_X coeff_derivative
  congruencePart ite_apply ModEq.rfl NeZero.one_le NeZero.ne norm_p_eq_inv pow_eq_one_iff_of_nonneg
  MulChar.map_zero pow_le_one_iff_of_nonneg

attribute [local simp ←] subst_comp_subst_apply Real.rpow_mul_natCast Real.rpow_add_one

/-- First-order Taylor formula for a substitution tangent to the identity: if Z ≡ X modulo
X^{m+1}, then g(Z) ≡ g + g′(0)(Z − X) modulo X^{m+2}. -/
lemma coeff_subst_tangent {p} [Fact p.Prime] {Z : ℂ_[p]⟦X⟧} {m} (h : X ^ (m + 1) ∣ Z - X) k
    (hk : k ≤ m + 1) g : coeff k (subst Z g) = coeff k g + coeff 1 g * coeff k (Z - X) := by
  obtain ⟨W, ⟨⟩⟩ := h.imp fun _ ↦ eq_add_of_sub_eq
  induction k generalizing g <;> rw [g.eq_X_mul_shift_add_const, subst_add, subst_mul] <;> simp_all
    [add_mul, tsub_eq_zero_of_le, mul_assoc, coeff_X_pow_mul', le_of_succ_le, ← C.eq_def]; grind

private lemma rescale_expSubst {p : ℕ} [Fact p.Prime] {f : ℂ_[p]⟦X⟧}
    (h : f.constantCoeff = 0) (a : ℂ_[p]) :
    rescale a (expSubst f) = expSubst (rescale a f) :=
  rescale_subst h

private lemma rescale_cancel_exponent {p : ℕ} [Fact p.Prime] {a ϖ : ℂ_[p]}
    (ha : a ≠ 0) (f L : ℂ_[p]⟦X⟧) (hL : L.constantCoeff = 0) :
    rescale ϖ f = rescale a⁻¹
      (expSubst (-(a ^ 2 • rescale ϖ L)) *
        rescale ϖ (expSubst (a ^ 2 • L) * rescale a f)) := by
  have rescaleMul (x y : ℂ_[p]⟦X⟧) :
      rescale ϖ (x * y) = rescale ϖ x * rescale ϖ y := map_mul (rescale ϖ) x y
  rw [rescaleMul, rescale_expSubst (by simp [hL])]
  rw [rescale_smul, ← mul_assoc]
  have coefficient : (a ^ 2 • rescale ϖ L).constantCoeff = 0 := by simp [hL]
  have cancel : expSubst (-(a ^ 2 • rescale ϖ L)) * expSubst (a ^ 2 • rescale ϖ L) = 1 := by
    rw [← expSubst_add (a := -(a ^ 2 • rescale ϖ L)) (by simp [coefficient]) coefficient,
      neg_add_cancel]
    rw [show (expSubst (0 : ℂ_[p]⟦X⟧)) = 1 from by
      change PowerSeries.subst 0 (PowerSeries.exp ℂ_[p]) = 1
      rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one]
      exact map_one (MvPowerSeries.map (algebraMap ℂ_[p] ℂ_[p]))]
  rw [cancel]
  rw [one_mul, rescale_rescale, rescale_rescale, mul_left_comm a, mul_inv_cancel₀ ha, mul_one]

private lemma expSubst_pow_eq_nsmul {p : ℕ} [Fact p.Prime] {L : ℂ_[p]⟦X⟧}
    (coefficient : L.constantCoeff = 0) (d : ℕ) :
    expSubst L ^ d = expSubst (d • L) := by
  rw [← Finset.card_range d, ← Finset.prod_const, ← expSubst_sum (fun _ ↦ coefficient),
    Finset.sum_const]

private lemma theta_average_factor {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m]
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ m) (L θ : ℂ_[p]⟦X⟧)
    (hL : L.constantCoeff = 0) (r : ℕ) :
    (∏ i ∈ range m, rescale (ζ ^ (i : ℤ))
      (expSubst ((ζ ^ (-(i : ℤ))) ^ r • L) * rescale (ζ ^ (-(i : ℤ))) θ)) =
      expSubst ((m : ℂ_[p]) • congruencePart m r L) * θ ^ m := by
  have nonzero : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
  let term (i : ℕ) := (ζ ^ (-(i : ℤ))) ^ r • rescale (ζ ^ (i : ℤ)) L
  have sumTerms : ∑ i ∈ range m, term i = (m : ℂ_[p]) • congruencePart m r L := by
    rw [congruencePart_eq_sum hζ, smul_inv_smul₀ (by exact_mod_cast NeZero.ne m)]
    simp [term, zpow_neg, zpow_natCast]
  calc
    _ = ∏ i ∈ range m, expSubst (term i) * θ := by
      apply prod_congr rfl
      intro i _
      have rescaleMul (x y : ℂ_[p]⟦X⟧) :
          rescale (ζ ^ (i : ℤ)) (x * y) =
            rescale (ζ ^ (i : ℤ)) x * rescale (ζ ^ (i : ℤ)) y :=
        map_mul (rescale (ζ ^ (i : ℤ))) x y
      rw [rescaleMul, rescale_expSubst (by simp [hL])]
      simp [term, rescale_rescale, zpow_neg, nonzero]
    _ = _ := by
      rw [prod_mul_distrib, ← expSubst_sum (by simp [term, hL]), sumTerms, prod_const, card_range]

private lemma rescale_translate_product {p m : ℕ} [Fact p.Prime] [NeZero m]
    {ζ ϖ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ m) {n : ℕ} (hn : n ≠ 0)
    {f θ L u : ℂ_[p]⟦X⟧} (hL : L.constantCoeff = 0)
    (twist : rescale (↑(n * m : ℕ)) f = θ ^ (n * m * (n * m)) * u) :
    rescale ϖ f = rescale (↑(n * m : ℕ) : ℂ_[p])⁻¹
      (expSubst (-((↑(n * m : ℕ) : ℂ_[p]) ^ 2 • rescale ϖ (congruencePart m (p + 1) L))) *
        rescale ϖ ((∏ i ∈ range m, rescale (ζ ^ (i : ℤ))
          (expSubst ((ζ ^ (-(i : ℤ))) ^ (p + 1) • L) *
            rescale (ζ ^ (-(i : ℤ))) θ)) ^ (n * m * n) * u)) := by
  let part := congruencePart m (p + 1) L
  have partZero : part.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [part, coeff_zero_eq_constantCoeff_apply, hL]
  have average := theta_average_factor hζ L θ hL (p + 1)
  have combinedPower : expSubst ((m : ℂ_[p]) • part) ^ (n * m * n) =
      expSubst ((↑(n * m : ℕ) : ℂ_[p]) ^ 2 • part) := by
    rw [expSubst_pow_eq_nsmul (by simp [partZero])]
    apply congrArg expSubst
    rw [← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul]
    congr 1
    push_cast
    ring
  rw [average, mul_pow, combinedPower, ← pow_mul, mul_assoc]
  have degree : m * (n * m * n) = n * m * (n * m) := by ring
  rw [degree, ← twist]
  exact rescale_cancel_exponent (by exact_mod_cast Nat.mul_ne_zero hn (NeZero.ne m)) f part partZero

private lemma formalParameter_numerics (d p : ℕ) [PrimeSevenModEight d] [Fact p.Prime]
    [PadicPlace p] (a : ℂ) (definition : a = if p = d then I * √d else p) :
    ∃ e s : ℕ, a ∈ quadInt d ∧ primeNorm d p =
    p ^ e ∧ ‖ιₚ a‖ ^ 2 = (↑p)⁻¹ ^ s ∧ nonsplitWeight d p = s / 2 / (primeNorm d p - 1) ∧
    chiK d p = 1 + s - 2 * e ∧ 1 < p ∧ (e = 1 ∧ a = p ∧ s = 2 ∨ a * conj a = primeNorm d p ∧
    Odd p ∧ 2 < p ∧ e = s ∧ (e = 1 ∧ p = d ∨ e = 2)) ∧ e ≠ 0 ∧ ‖ιₚ a‖ < 1 := by
  subst a
  obtain ⟨rfl, _⟩ | ⟨_, _ | _⟩ := chiK_cases d p <;> [use 1, 1; use 1, 2; use 2, 2] <;>
    simp [nonsplitWeight, ← sq, map_sqrt_neg_sq, mul_pow, ← norm_pow, -map_mul, map_mul conj,
    sqrt_neg_mem_quadInt, *, ← ofReal_pow, inv_lt_one_iff₀,
    ← sq_lt_one_iff₀] <;> grind [QuadField.chiK_two, Fact, prime_def, Prime.odd_iff]

private lemma formalParameter_scale_norm {p e : ℕ} [Fact p.Prime] {χ : ℤ} {ρ : ℝ}
    {ϖ : ℂ_[p]} (he : e = 1 ∨ e = 2) (hχ : χ = 1 + (e : ℤ) - 2 * e)
    (hρ : ρ = (e : ℝ) / 2 / ((p : ℝ) ^ e - 1)) (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ)) :
    ‖ϖ ^ (p + 1) / (p : ℂ_[p])‖ = (p : ℝ) ^ ((1 - (χ : ℝ)) / 2 - 1 / (p - 1)) := by
  have pLarge : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pPos : 0 < (p : ℝ) := zero_lt_one.trans pLarge
  rw [norm_div, norm_pow, hϖ, norm_p_eq_inv, div_inv_eq_mul,
    ← Real.rpow_mul_natCast pPos.le, ← Real.rpow_add_one pPos.ne', hχ, hρ]
  congr 1
  push_cast
  have subNonzero : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr pLarge).ne'
  have sqNonzero : (p : ℝ) ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ pLarge (by decide))).ne'
  rcases he with rfl | rfl <;> norm_num <;> field_simp [subNonzero, sqNonzero] <;> ring

/-- Let p ≥ 13 if (p/d) ≠ 1. Some T ∈ 𝔬[[φ]], |ϖ| = p^{−ρ_p}, q = p^e > 1, 1/p ≤ |π| < 1 have
T(ϖX) = ϖS, S integral, S(0) = 0, S − S^q ≡ X mod π. If (p/d) ≠ 1, some integral
ψ ≡ u₀X² + u₁S^{p+1} + u₂S^{p+q} mod π (u₀ = 0, u₁ a unit unless p = d = q) gives, for n prime to p,
a unit N and κ, |κ| = p^{(1−(p/d))/2−1/(p−1)}, with (U_yθ)(ϖX) ∈ (exp(κψ)𝔬[[X]])(NX) whenever
ny ∈ Λ.

Normal form of theta series at non-split primes. -/
lemma CMLattice.exists_formal_parameter {d} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact
  p.Prime] [PadicPlace p] : ∃ e ϖ, ∃ (π : valRingCp p) (S E : (valRingCp p)⟦X⟧), (e ≠ 0 ∧ ‖ϖ‖ =
  p ^ (-nonsplitWeight d p) ∧ (↑p)⁻¹ ≤ ‖π.val‖ ∧ ‖π.val‖ < 1 ∧ (seriesToCp S).constantCoeff = 0 ∧
  S - S ^ p ^ e = X + π • E ∧ ∃ T ∈ C.phiSeriesRing, rescale ϖ T = ϖ • seriesToCp S) ∧
  (chiK d p ≠ 1 → 13 ≤ p → ∃ u₀ u₁ u₂ : valRingCp p, ∃ R ψ, ‖π.val‖ = p ^ ((chiK d p - 1) / 2 : ℝ) ∧
  (e = 1 ∧ p = d ∨ e = 2 ∧ u₀ = 0 ∧ ‖u₁.val‖ = 1) ∧ ψ = seriesToCp (u₀ • X ^ 2 + u₁ • S ^ (p + 1) +
  u₂ • S ^ (p + p ^ e) + π • R) ∧ ψ.constantCoeff = 0 ∧ ∀ n, p.Coprime n → ∃ N κ : ℂ_[p],
  (‖N‖ = 1 ∧ ‖κ‖ = p ^ ((1 - chiK d p) / 2 - 1 / (p - 1) : ℝ)) ∧ ∀ y : ℂ, n * y ∈ C.Λ → ∃ V, rescale
  ϖ (taylorVia ιₚ (C.twistedTranslate 1 y C.θ)) = rescale N (expSubst (κ • ψ) * seriesToCp V)) := by
  let a : ℂ := if p = d then I * √d else p
  obtain ⟨e, s, ha, hq, hs, hρ, h', t, K, he, hπ⟩ := formalParameter_numerics d p a rfl
  obtain ⟨m, hm⟩ := exists_eq_add_one.2 (pow_pos t.le e)
  have M : NeZero m := ⟨by aesop⟩
  obtain ⟨⟨L, L₂, L0, L1, hθ, dL, nL, hL⟩, pm, ζ, hζ⟩ := C.exists_log_theta, ((coprime_pow_left_iff
    he.bot_lt p m).1 (by simp [*])).norm_natCast_eq_one ℂ_[p],
    @HasEnoughRootsOfUnity.prim ℂ_[p] _ m _
  obtain ⟨nζ, G, g : @IsSeriesGenerator p _ seriesToCp.range X, tX : @seriesToCp p _ _ X = X, l⟩ :=
    (hζ.isOfFinOrder M.out).norm_eq_one, C.isSeriesGenerator_translatedWpDeriv, by
    simp [IsSeriesGenerator, eq_comm], map_X _, hm ▸ le_self_pow he p
  have hi (i : ℤ) := hL (ζ ^ i, _) (mem_normPairClosure_of_pow_eq _ (by simp [*])
    (by simp [*, pow_succ, ← zpow_natCast, zpow_comm ζ i, hζ.zpow_eq_one]))
  have hT@⟨_, _⟩ := G.of_mem (congr($(congruencePart_eq_sum hζ 1 _) ∈ _).ge (G.smul_mem
    (by simp [*]) (sum_mem fun i _ ↦ G.smul_mem (by simp [*]) (hi i).1))) (by simp) (by simp)
  set T := @congruencePart p _ m 1 _
  obtain ⟨Z, Z0, TZ, ZT, hZ⟩ := hT.exists_subst_inverse
  obtain ⟨sZ : HasSubst Z, Z1⟩ := by simpa, by simpa [*] using congr(coeff 1 $TZ)
  have equivariant (i : ℕ) : ζ ^ i • T = rescale (ζ ^ i) T := by
    ext
    simp +contextual [T, pow_right_comm ζ i, pow_eq_pow_of_modEq (b := 1) _ hζ.pow_eq_one]
  have inverseRescale (a : ℂ_[p]) : subst (subst Z (rescale a T)) Z = a • Z := by
    have ht : HasSubst T := HasSubst.of_constantCoeff_zero' hT.1
    have hRescaled : HasSubst (rescale a T) := HasSubst.of_constantCoeff_zero' (by simp [hT.1])
    rw [← subst_comp_subst_apply hRescaled sZ, rescale_eq_subst,
      ← subst_comp_subst_apply ht (HasSubst.smul_X' _), ZT, subst_X (HasSubst.smul_X' _),
      subst_smul sZ, subst_X sZ]
  have z (i : ℕ) : rescale (ζ ^ i) Z = ζ ^ i • Z := by
    have h := congrArg (fun f : ℂ_[p]⟦X⟧ ↦ subst (subst Z f) Z) (equivariant i)
    rw [subst_smul sZ, TZ, ← rescale_eq_subst, inverseRescale] at h
    exact h
  have R (j : ℕ) (hj : ¬m ∣ j) : coeff (j + 1) Z = 0 := by
    have h := congrArg (coeff (j + 1)) (z 1)
    have scale : ζ ^ j * coeff (j + 1) Z = coeff (j + 1) Z := by
      apply mul_left_cancel₀ (hζ.ne_zero (NeZero.ne m))
      simpa only [pow_one, coeff_rescale, map_smul, smul_eq_mul, _root_.pow_succ', pow_zero,
        mul_one, mul_assoc] using h
    have product : (ζ ^ j - 1) * coeff (j + 1) Z = 0 := by
      rw [sub_mul, scale, one_mul, sub_self]
    exact (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr fun h ↦ hj
      ((hζ.pow_eq_one_iff_dvd j).mp h))
  have hX : ∀ k < m + 1, coeff k (Z - X) = 0 := by
    rintro (_ | _ | k) hk
    · simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, Z0, constantCoeff_X, sub_zero]
    · simp [Z1]
    · simp [R (k + 1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
  obtain ⟨hd, hg, ⟨ϖ, τt⟩, wi⟩ := coeff_subst_tangent (X_pow_dvd_iff.2 hX), hZ.1 (G.rescale_mem
    (hL _ (subset_closure ⟨_, ha, rfl⟩)).1 hT.generator_mem), IsAIC.exists_pow_eq m (-coeff (m + 1)
    Z)⁻¹, (g.exists_mul_eq_one (hZ.1 (C.deriv_mem_phiSeriesRing hT.generator_mem))
    (by simp [← coeff_zero_eq_constantCoeff,
    *])).elim fun _ k ↦ inv_unique k.2 ((derivative_subst sZ).symm.trans (by simp [*])) ▸ k.1
  have cZ k hk := by simpa [hX k hk] using hd k (le_of_lt hk)
  have U k := C.one_le_norm_coeff_translatedWp_nonsplit fun f ↦ (fun i ↦
    norm_lt_one_of_eq_mul_add_mul (i p) (v := -coeff p (Z - X) * p) (i 1)
    (by simp [*]; ring) norm_p_lt_one k) ∘ mem_range_seriesToCp.1 ∘ hZ.1
  replace τt : coeff (m + 1) Z = -(ϖ ^ m)⁻¹ := by simp [τt]
  have cg k := (mem_range_seriesToCp.1 hg (m + 1)).eq_of_not_lt (K.elim k fun K k ↦
    C.exists_unit_coeff_degree_le Z0 Z1 hZ.1 ⟨C.mul_mem_of_quadInt ha, by simp [*]⟩ K.2.1.pow hg (by
        simp [*])
    (inverseRescale _) fun n h ↦ (hm ▸ h).eq_or_lt.elim (· ▸ k.ne) (by simp +contextual [← cZ _ · T,
    hπ.ne, apply_ite, *]))
  have normalizedBound :
      (e = 1 → a = p → s = 2 → 1 ≤ ‖ιₚ a‖ * (‖ϖ‖ ^ m)⁻¹) →
        ‖ιₚ a‖ * (‖ϖ‖ ^ m)⁻¹ = 1 := by
    simpa [eq_sub_of_add_eq (hd _ .refl T).symm, ← sub_eq_add_neg, ← sub_one_mul,
      mul_assoc, hπ.ne, *, norm_sub_eq_max_of_norm_sub_ne_norm_sub _ (ιₚ 0), pow_succ, hπ.le]
      using cg
  have nπ := eq_of_div_eq_one (normalizedBound fun h _ _ ↦ by
    simp [h] at hm; simpa [*, field] using mt U (·.2 (by omega)))
  rw [nπ, ← norm_pow] at hs hπ
  have ϖ0 : ϖ ≠ 0 := (by simp [·, eq_comm] at hs)
  have tailBound (j : ℕ) :
      (‖ϖ‖ ^ m)⁻¹ * ((‖ϖ‖ ^ m) ^ (j + 2) * ‖coeff (m * (j + 2) + 1) Z‖) ≤ 1 := by
    obtain ⟨b, nb, c⟩ := exists_norm_eq_inv_pow_bounds (m * (j + 2)) 0 1 0 (j + 2) hm
    grw [← mem_range_seriesToCp.1 wi, coeff_derivative, norm_mul, nb, ← mul_assoc, mul_comm]
    gcongr
    suffices inequality : s + b * 2 ≤ s * (j + 2) by
      rw [← sq_le_sq₀, mul_pow, pow_right_comm, ← norm_pow] <;>
        simp [*, -norm_pow, field, ← pow_mul, ← pow_add, pow_le_pow_iff_right₀]
    clear * - K t c
    grind [ModEq.eq_of_abs_lt, PrimeSevenModEight]
  have E : (ϖ ^ m)⁻¹ • (X - X ^ (m + 1) - ϖ⁻¹ • rescale ϖ Z) ∈ seriesToCp.range := by
    rw [mem_range_seriesToCp]
    rintro (_ | k) <;> (try obtain ⟨_ | _ | j, ⟨⟩⟩ | _ := em (m ∣ k)) <;>
      simp [pow_mul, pow_succ' ϖ, mul_assoc, ne_of_apply_ne (m ∣ ·), *]
  obtain ⟨S, S0, u, -, i⟩ :=
    (g.of_mem (by simpa [*] using (sub_mem (sub_mem g.generator_mem (pow_mem g.generator_mem
    m.succ)) (g.smul_mem hπ.le E))) (by simp [*]) (by simp [*])).exists_subst_inverse
  choose c hc using fun {g} ↦ (@i g).1
  have sS : HasSubst S := HasSubst.of_constantCoeff_zero' S0
  have scaled : subst S (rescale ϖ Z) = ϖ • X := by
    have equality := congrArg (fun f : ℂ_[p]⟦X⟧ ↦ ϖ • f) u
    simpa only [subst_smul sS, smul_smul, mul_inv_cancel₀ ϖ0, one_smul] using equality
  have ZS (f : ℂ_[p]⟦X⟧) : subst S (rescale ϖ (subst Z f)) = rescale ϖ f := by
    have hRescaled : HasSubst (rescale ϖ Z) := HasSubst.of_constantCoeff_zero' (by simp [Z0])
    rw [rescale_subst Z0, subst_comp_subst_apply hRescaled sS, scaled, ← rescale_eq_subst]
  have nϖ : ‖ϖ‖ = (p : ℝ) ^ (-nonsplitWeight d p) := by
    rw [← pow_left_inj₀ (n := m * 2), pow_mul, ← norm_pow, hs] <;>
      first | solve | simp [*, ← mul_assoc] | bound
  refine ⟨e, ϖ, ⟨_, hπ.le⟩, c g.generator_mem, c E, ⟨he, nϖ, by rw [← sq_le_sq₀, hs] <;> bound, hπ,
    by simp [*], PowerSeries.map_injective _ (valRingCp p).subtype_injective (by
      rw [hm]
      change seriesToCp (c g.generator_mem - c g.generator_mem ^ (m + 1)) =
        seriesToCp (X + (⟨ϖ ^ m, hπ.le⟩ : valRingCp p) • c E)
      simp only [map_sub, map_pow, map_add, seriesToCp_smul, hc, tX, subst_smul sS, subst_sub sS,
        subst_pow sS, subst_X sS, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ϖ0), one_smul]
      rw [scaled, smul_smul, inv_mul_cancel₀ ϖ0, one_smul]
      abel), T,
      hT.generator_mem, by
        rw [← ZS, TZ, rescale_X, smul_eq_C_mul, subst_mul sS, subst_C, hc, subst_X sS]
        rfl⟩, fun _ p13 ↦ ?_⟩
  obtain ⟨⟨⟩, -, o, -, ⟨⟩, he⟩ := by simpa [translatedWp] using congr(coeff 0 $dL),
    K.resolve_left (by omega)
  let L₁ := L - coeff 2 L • X ^ 2
  have dL : d⁄dX (d⁄dX L₁) = taylorVia ιₚ C.translatedWp := by
    simp [L₁, *, sq, smul_eq_C_mul]
  obtain ⟨b, v, r⟩ := norm_coeff_le_of_deriv p13 (by omega) hm hs ϖ0 (derivative_subst sZ ▸ mul_mem
    (hZ.1 (dL ▸ taylorVia_translatedWp_mem_phiSeriesRing _)) wi) wi
    (by simp [↓cZ, ↓coeff_derivative, L₁, *]) R τt (fun k _ ↦ (cZ k
    (by omega) L₁).trans (by interval_cases k <;> simp [L₁, *])) (derivative_subst sZ) rfl
  set κ := ϖ ^ _ / _
  set ψ := κ⁻¹ • rescale ϖ (congruencePart m (p + 1) L)
  have scaleNorm : ‖κ‖ = (p : ℝ) ^ ((1 - chiK d p) / 2 - 1 / (p - 1) : ℝ) := by
    exact formalParameter_scale_norm (by omega : e = 1 ∨ e = 2) h'
      (by rw [hρ, hq, Nat.cast_pow]) nϖ
  have pPos : 0 < (p : ℝ) := by positivity
  have piNorm : ‖ϖ ^ m‖ = (p : ℝ) ^ ((chiK d p - 1) / 2 : ℝ) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg pPos.le _), hs]
    calc
      (p : ℝ)⁻¹ ^ e = (p : ℝ) ^ (-(e : ℝ)) := by
        rw [inv_pow, Real.rpow_neg pPos.le, Real.rpow_natCast]
      _ = _ := by
        rw [← Real.rpow_mul_natCast pPos.le, h']
        congr 1
        push_cast
        ring
  refine Exists.elim ?_ fun w : ‖_‖ ≤ 1 ↦ (⟨⟨coeff 2 ψ, w⟩, ⟨_, b⟩, ⟨_, v⟩, c r, ψ, piNorm, ·, by
    symm; simp only [map_add, seriesToCp_smul, *, ↓congruencePart_eq_sum hζ _ (.subst Z
      _), ↓rescale_subst Z0, ← subst_rescale_eq_subst_smul _ sZ, ← coe_substAlgHom sZ, ← map_sum,
      ← congruencePart_eq_sum hζ, ← map_smul]
    ext; simp [*, coe_substAlgHom, ψ, L₁, -ite_smul]; split <;> simp [*], by
    simp [ψ, *], fun n k ↦ have : n ≠ 0 := (by simp [·, t.ne'] at k)
    ⟨(n * m)⁻¹, -(n * m) ^ 2 * κ, cast (by simp [k.norm_natCast_eq_one, *]) scaleNorm, fun y hy ↦
      (C.rescale_translate_eq_theta_pow_mul
      (δ := ↑(n * m)) ⟨C.mul_mem_of_quadInt (by simp [mul_mem]), by
      simp_rw [map_natCast]; norm_cast⟩ (by simp [*])
      (by simpa [mul_assoc, mul_comm n] using nsmul_mem hy m)).elim fun _ e ↦ ⟨c (g.rescale_mem
      (by simpa [↓mem_range_seriesToCp, apply_ite] using hπ.le) (hZ.1 (mul_mem (pow_mem
      (prod_mem (t := .range m) fun i _ ↦ G.rescale_mem (hi i).1 (hi (-i)).2.1) (n * m * n)) e.1))),
      by
        rw [hc, ZS]
        let part := congruencePart m (p + 1) L
        have scalar : (↑(n * m : ℕ) : ℂ_[p]) = (n : ℂ_[p]) * m := Nat.cast_mul n m
        have normalizeExponent : (-(n * m : ℂ_[p]) ^ 2 * κ) • ψ =
            -((↑(n * m : ℕ) : ℂ_[p]) ^ 2 • rescale ϖ part) := by
          have coefficientNonzero : κ ≠ 0 := by simp [κ, ϖ0, (Fact.out : p.Prime).ne_zero]
          change (-(n * m : ℂ_[p]) ^ 2 * κ) • (κ⁻¹ • rescale ϖ part) = _
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ coefficientNonzero, mul_one, neg_smul, scalar]
        rw [normalizeExponent, ← scalar]
        have twist := e.2
        simp only [map_natCast] at twist
        exact rescale_translate_product hζ ‹n ≠ 0› L0 twist⟩⟩⟩);
    obtain ⟨h, ⟨rfl, rfl⟩ | rfl⟩ := eq_tsub_of_add_eq hm.symm, he <;>
    simp only [ψ, congruencePart, coeff_mk, map_smul, coeff_rescale, Subtype.ext_iff] at b ⊢
  · simp [a] at nπ hs
    split
    · simpa [κ, ← hs, nπ, pow_sub₀, ϖ0, pow_succ, h, field, (mod_cast
        o.coprime_two_right.norm_natCast_eq_one _ : ‖(1 + 1 : ℂ_[p])‖ = 1)] using nL
    · simp
  · have primeLess : p < m := by nlinarith only [hm, t]
    rw [ite_eq_right (absurd ·.symm.le_of_lt_add (by omega)), b.antisymm ((U (by
      simp [hX, primeLess.le])).1.trans _)] <;>
      simp [← dL, κ, cZ, primeLess, field, ← cast_succ, -cast_add, @Coprime.norm_natCast_eq_one p]

end GRH
