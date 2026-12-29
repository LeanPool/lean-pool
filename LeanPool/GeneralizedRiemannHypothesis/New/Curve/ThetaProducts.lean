/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Curve.FormalParameter
public import LeanPool.GeneralizedRiemannHypothesis.New.Curve.PeriodDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Normal form of theta series at non-split primes (see New.Curve.FormalParameter).

This file: Theta products along tight frames: integral up to one exponential coupling partner
places. -/

@[expose] public section

namespace GRH

open MvPowerSeries Finset ComplexConjugate LinearTopology NumberField IsLocalRing CharP


attribute [local simp] subst_comp_subst_apply subst_mul subst_smul constantCoeff_subst_eq_zero
  sum_pow_char_pow smul_sum pderiv_X sum_pow_char smul_pow Real.rpow_neg norm_p_eq_inv
variable {p Q J} [fp : Fact p.Prime] [CommRing Q] [CharP Q p] [Fintype J] (P : Parameters) (s)

/-- In characteristic p, let e = 2, or e = 1 and ρ hold; let t_i − t_i^{p^e} = L_i and t_i^{p^n}
= 0 for n ≥ B. If ∑L_i^{p^j+1} = 0 for odd j (all j if ρ), then ∑t_i^{p+1} = 0 and
∑t_i^{p+p^e} = 0. -/
lemma sum_pow_eq_zero_of_null {B e ρ} {t L : J → Q} (he : e = 1 ∧ ρ ∨ e = 2) (ht : ∀ i,
  t i - t i ^ p ^ e = L i) (t0 : ∀ i, ∀ n ≥ B, t i ^ p ^ n = 0) (hq : ∀ j, Odd j ∨ ρ → ∑ i, L i ^
  p ^ j * L i = 0) : ∑ i, t i ^ (p + 1) = 0 ∧ ∑ i, t i ^ (p + p ^ e) = 0 := by simp (disch := grind)
  [(eq_sum_pow_of_sub_pow_eq (ht _) B).trans ∘ add_eq_left.2, sum_mul_sum, ← pow_mul,
  @sum_comm _ _ J, ← pow_add p, ← pow_succ, ↓pow_add (t _), fun a b (h : Odd (a + b) ∨ ρ) ↦ (by
  induction a, b using Nat.recDiagAux <;> simp (disch := grind [fp.out.pos]) [*, pow_succ, pow_mul,
    ← mul_pow, ← sum_pow_char, mul_comm (L _)] : ∑ i, L i ^ p ^ a * L i ^ p ^ b = 0)]

/-- Over a commutative ring of prime characteristic p, let power series t_i have t_i(0) = 0, t_i
− t_i^{p²} = ∑_v r_{v,i}X_{v,c}. Then ∑_i r_{x,i}t_i^p has nonzero coefficients exactly at
the X_{y,c}^{p^j} with j odd and ∑_i r_{y,i}^{p^j}r_{x,i} ≠ 0. -/
lemma coeff_sum_frob_ne_zero_iff {Φ I} [Fintype Φ] {r : Φ → J → Q} {t : J → MvPowerSeries (Φ × I) Q}
    (t0 : ∀ i, constantCoeff (t i) = 0) x {c} (ht : ∀ i, t i - t i ^ p ^ 2 = ∑ v, C (r v i) * X
    (v, c)) d : coeff d (∑ i, t i ^ p * C (r x i)) ≠ 0 ↔ ∃ n y,
    ∑ i, r y i ^ p ^ (2 * n + 1) * r x i ≠ 0 ∧ d = .single (y, c) (p ^ (2 * n + 1)) := by
  rcases fp.out.one_lt, charP_of_injective_ringHom (@C_injective (Φ × I) Q _)
  suffices sumSupport :
      (∑ ny ∈ range d.degree ×ˢ univ,
        if d = Finsupp.single (ny.2, c) (p ^ (2 * ny.1 + 1)) then
          ∑ i, r ny.2 i ^ p ^ (2 * ny.1 + 1) * r x i
        else 0) ≠ 0 ↔
      ∃ n y, (∑ i, r y i ^ p ^ (2 * n + 1) * r x i) ≠ 0 ∧
        d = Finsupp.single (y, c) (p ^ (2 * n + 1)) by
    simpa (disch := grind [Nat.lt_pow_self]) [congrArg (· ^ p) (eq_sum_pow_of_sub_pow_eq (ht _)
      d.degree), add_pow_char, ← pow_mul, ← pow_succ, ← smul_eq_C_mul, sum_mul, @sum_comm _ _ J,
      coeff_X_pow, coeff_eq_zero_of_constantCoeff_nilpotent (m := 1), ← sum_product']
      using sumSupport
  use (by grind [exists_ne_zero_of_sum_ne_zero ·]), fun ⟨n, y, _⟩ ↦ by rw [sum_eq_single (n, y)] <;>
    grind [Nat.lt_pow_self, Nat.pow_right_inj, Finsupp.degree_single, Finsupp.single_eq_single_iff]

namespace Parameters

private lemma theta_derivative_support {I L : Type} [Fintype I] [Fintype L]
    (π α u₁ u₂ : valRingCp p) (S E R : PowerSeries (valRingCp p))
    (z : P.Φ s → L → valRingCp p)
    (c : L × I → PowerSeries (valRingCp p) →ₐ[valRingCp p] MvPowerSeries (P.Φ s × I) (valRingCp p))
    (cX : ∀ i, c i PowerSeries.X = ∑ v, z v i.1 • X (v, i.2))
    (cS : ∀ i, constantCoeff (c i S) = 0)
    (relation : S - S ^ p ^ 2 = PowerSeries.X + π • E)
    (zero : ∀ a : valRingCp p, ‖a.val‖ ≤ ‖π.val‖ → residue _ a = 0)
    (alphaUnit : ‖α.val‖ = 1) (unitWeight : ‖u₁.val‖ = 1)
    (M : ℕ) (coprime : ¬p ∣ M)
    (moments : ∀ j, Odd j → ∀ v v' : P.Φ s,
      ∑ i, residue _ (z v i) ^ p ^ j * residue _ (z v' i) =
        if P.placeOfInt s (-p ^ j) * v = v' then residue _ α ^ p ^ j * residue _ α * M else 0)
    (x : P.Φ s × I) (d : P.Φ s × I →₀ ℕ) :
    (pderiv x (map (residue _) (∑ i, c i
      (u₁ • S ^ (p + 1) + u₂ • S ^ (p + p ^ 2) + π • R)))).coeff d ≠ 0 ↔
      ∃ j y, Odd j ∧ (P.placeOfInt s (-p ^ j) * y.1, y.2) = x ∧ d = .single y (p ^ j) := by
  have E i := congr((fun f ↦ (f, pderiv x f)) (map (residue _) (c i $relation)))
  simp only [map_sub, map_pow, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    ← map_natCast C, Nat.cast_pow, cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, map_zero, zero_mul, sub_zero, map_add, cX, @smul_eq_C_mul (_ × I), map_smul,
    map_sum, map_mul, map_C, map_X, Std.le_refl, zero, add_zero, Derivation.leibniz,
    pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, pderiv_C, Prod.mk.injEq, Prod.forall]
    at E
  have alphaNonzero : residue _ α ≠ 0 := by
    simpa [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      using (isUnit_integer_iff_norm_eq_one.mpr alphaUnit)
  have nonzeroMoment (n : ℕ) (v v' : P.Φ s) :
      (∑ i, residue _ (z v i) ^ p ^ (2 * n + 1) * residue _ (z v' i)) ≠ 0 ↔
        P.placeOfInt s (-p ^ (2 * n + 1)) * v = v' := by
    rw [moments (2 * n + 1) (⟨n, by omega⟩ : Odd (2 * n + 1))]
    by_cases equal : P.placeOfInt s (-p ^ (2 * n + 1)) * v = v' <;>
      simp [equal, alphaNonzero, coprime, cast_eq_zero_iff]
  simpa [cast_eq_zero, *, ← mul_sum, @smul_eq_C_mul (_ × I), ← map_natCast C, Odd, ite_and,
    Fintype.sum_prod_type, Prod.ext_iff, cast_eq_zero_iff] using
    coeff_sum_frob_ne_zero_iff (by simp [cS]) x.1 (E · x.2 |>.1) d

private lemma theta_null_coeff_bound {I L τ : Type} [Fintype I] [Fintype L]
    (π α u₀ u₁ u₂ : valRingCp p) (S E R : PowerSeries (valRingCp p)) (e M B : ℕ)
    (z : P.Φ s → L → valRingCp p)
    (c : L × I → PowerSeries (valRingCp p) →ₐ[valRingCp p] MvPowerSeries (P.Φ s × I) (valRingCp p))
    (cX : ∀ i, c i PowerSeries.X = ∑ v, z v i.1 • X (v, i.2))
    (cS : ∀ i, constantCoeff (c i S) = 0)
    (ε : S - S ^ p ^ e = PowerSeries.X + π • E)
    (hπ : (p : ℝ)⁻¹ ≤ ‖π.val‖)
    (he : e = 1 ∧ p = P.d ∨ e = 2 ∧ u₀ = 0)
    (hF : ∀ Q : Type, ∀ [CommRing Q] [CharP Q p] (g : valRingCp p →+* Q),
      (∀ a : valRingCp p, ‖a.val‖ ≤ ‖π.val‖ → g a = 0) →
      ∀ j, Odd j ∨ p = P.d → ∀ v v' : P.Φ s,
        ∑ i, g (z v i) ^ p ^ j * g (z v' i) =
          if P.placeOfInt s (-p ^ j) * v = v' then g α ^ p ^ j * g α * M else 0)
    (Z : P.Φ s × I → MvPowerSeries τ (valRingCp p)) (Z0 : ∀ x, constantCoeff (Z x) = 0)
    (hq : ∀ {Q : Type} [CommRing Q] [CharP Q p]
      (φ : MvPowerSeries τ (valRingCp p) →+* Q), φ (.C π) = 0 →
      ∀ j ∈ {j ∈ Finset.Iic (p.log B) | Odd j ∨ p = P.d},
        φ (∑ x, Z x ^ p ^ j * Z (P.placeOfInt s (-p ^ j) * x.1, x.2)) = 0)
    (m : τ →₀ ℕ) (hm : m.degree ≤ B) :
    let σ := substAlgHom (R := valRingCp p) (hasSubst_of_constantCoeff_zero Z0)
    let ψ := u₀ • PowerSeries.X ^ 2 + u₁ • S ^ (p + 1) + u₂ • S ^ (p + p ^ e) + π • R
    ∀ d ≤ m, ‖(coeff d (σ (∑ i, c i ψ))).val‖ ≤ ‖π.val‖ := by
  intro σ ψ
  let Ψ := ∑ i, c i ψ
  have hP := fp.out
  have ⟨Q, φ, K⟩ : ∃ Q : CommRingCat, ∃ φ : _ →+* Q, RingHom.ker φ = (basis τ (valRingCp p)
    ((Valuation.leIdeal _ ‖π.val‖₊).toTwoSided, m)).asIdeal := ⟨.of _, _, Ideal.mk_ker⟩
  simp only [basis, Ideal.mem_toTwoSided, Valuation.mem_leIdeal_iff, NormedField.valuation_apply,
    ← NNReal.coe_le_coe, coe_nnNorm, Ideal.ext_iff, RingHom.mem_ker, TwoSidedIdeal.mem_asIdeal,
    TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at K
  refine (K (σ Ψ)).1 ?_
  nontriviality
  have K0 x := by simpa [coeff_C, apply_ite, ite_apply, @forall_comm (_ ≤ m)] using (K (C x)).2
  have := of_eq_zero hP (by simpa [hπ] using K0 p)
  have t0 f e n hn := (K (f ^ p ^ n)).2 fun d h ↦ by
    rw [coeff_eq_zero_of_constantCoeff_nilpotent e (Nat.one_add_le_iff.2 (((d.degree_mono
      h).trans hm).trans_lt (p.lt_pow_of_log_lt hP.one_lt hn)))]; simp
  obtain ⟨E, hq⟩ := (congr(φ <| σ <| c · $ε)), hq φ
  simp only [map_sub, map_pow, map_add, cX, map_smul, map_sum, @smul_eq_C_mul τ, map_mul,
    Std.le_refl, K0, zero_mul, add_zero, pow_one, mem_filter, mem_Iic,
    Fintype.sum_prod_type_right, and_imp, forall_const] at E t0 hq
  obtain ⟨hq⟩ := (iff_self_and.2 (sum_pow_eq_zero_of_null (he.imp_right (·.1)) E fun _ ↦ t0 _ (by
    simp [σ, cS, Z0]))).1 fun j h ↦ by
    simp only [↓substAlgHom_X, sum_pow_char_pow, mul_pow, sum_mul_sum,
      mul_mul_mul_comm _ (φ _ ^ _), Fintype.sum_prod_type, @sum_comm _ _ L, ← sum_mul,
      by simpa using hF _ (φ.comp C) K0 j h, ite_mul, zero_mul, sum_ite_eq, mem_univ,
      ↓reduceIte, ← mul_sum, σ]
    by_cases! j ≤ p.log B <;> simp [*]
  simp [ψ, Ψ, *, ← mul_sum, @smul_eq_C_mul τ, sq]
  cases he <;> simp [by simpa using hq 0, *]

variable [PadicPlace p]

/-- The set of series ∏ι(U_{y_{j,k}}θ)(ι(b w_j†)z_k) over ℂ_p, over j and k ∈ c, with (w_j) a
tight frame of length M, |ιb| = r, nδy_{j,k} ∈ Λ, p prime to Mn;
U_y = `CMLattice.twistedTranslate` 1 y, and θ, Λ are those of `Parameters.cmCurve`. -/
def thetaProducts (δ : 𝓞 P.K) r c [Fintype c] := {Θ | ∃ J, ∃ (_ : Fintype J) (w : J → P.E s), ∃ M n
  b, ∃ y : J × c → ℂ, IsTightFrame w 1 M ∧ Θ = ∏ i, (taylorVia ιₚ (P.cmCurve.twistedTranslate 1 (y
  i) P.cmCurve.θ)).subst (linearSeries fun (τ, k) ↦ ite (k = i.2) (ιₚ (b * conj (Φ τ (w i.1)))) 0) ∧
  (p.Coprime M ∧ p.Coprime n) ∧ ‖ιₚ b‖ = r ∧ ∀ i, n * δ * y i ∈ P.cmCurve.Λ}

/-- Let (p/d) ≠ 1, (w_i) a tight frame of length M, β ∈ 𝔬. Then z_{v,i} = βι(wBar_{i,v}) ∈ 𝔬, and in
characteristic p, modulo elements of valuation ≥ (1 − (p/d))/2,
∑_i z_{v,i}^{p^j} z_{v′,i} is β^{p^j+1}M if
v′ = −p^j v, else 0 (j odd or p = d). -/
lemma exists_frame_rows_frob (hp : chiK P.d p ≠ 1) {w : J → _} {M} (hw : IsTightFrame w 1 M) β :
  ∃ z : _ → _ → valRingCp p, (∀ v i, z v i = β.val * ιₚ (conj (Φ v (w i)))) ∧ ∀ (Q : Type)
  [CommRing Q] [CharP Q p] (g : _ →+* Q), (∀ x, ‖x.val‖ ≤ p ^ ((chiK P.d p - 1) / 2 : ℝ) → g x =
      0) →
  ∀ j, Odd j ∨ p = P.d → ∀ v v', ∑ i, g (z v i) ^ p ^ j * g (z v' i) =
  ite (P.placeOfInt s (-p ^ j) * v = v') (g β ^ p ^ j * g β * M) 0 := by
  let N := P.N₁ s
  let x i := IsIntegralClosure.mk' (𝓞 (P.E s)) (N * w i) (algebraMap_mem_Ô.1 (by
    simpa [N, mul_assoc, finiteImage, WeilData.α] using mul_mem N₁_mul_α_mem (hw.1 i)))
  have hd := hp ∘ @chiK_eq_one_of_dvd P p s fp.out; obtain ⟨α, ⟨⟩⟩ : ↑N ∣ β := IsUnit.dvd (by
    simpa [← residue_ne_zero_iff_isUnit, cast_eq_zero_iff])
  let f v := ((ιₚ.comp (Φ v)).comp (algebraMap _ (P.E s))).codRestrict (valRingCp p)
    (id (norm_ringOfIntegers_le (ιₚ.comp _)))
  use fun v i ↦ f v (star (x i)) * α, by simp [f, x, field], fun Q _ _ g h j _ v v' ↦ ?_
  simpa [by simpa using (frob_ext hd (g.comp (f v)) j (.inr ⟨rfl, rfl⟩)).2 ⟨rfl, by
    obtain ⟨⟨⟨⟩, _⟩ | _⟩ := chiK_cases P.d p, h (f v (P.sqrtNegDInE s)), congr(√‖(f v (algebraMap _
      _ $(QuadField.sqrtNegDInt_sq P.d))).val‖) <;> simp_all [sqrtNegDInE, Real.sqrt_eq_rpow P.d,
      neg_div]⟩, apply_ite, sum_mul, ← iterateFrobenius_def, mul_mul_mul_comm _ (iterateFrobenius Q
    p j _), mul_right_comm _ (M : Q)] using congrArg (g · * (g α ^ p ^ j * g α)) (show
    ∑ i, f v (galOfPlaceInt (P.placeOfInt s (-p ^ j)) (x i)) * f v' (star (x i)) = ite (_ = v') (N *
    N * M) 0 by ext; simpa [f, x, ← phi_mul, mul_comm v, mul_mul_mul_comm _, mul_sum, apply_ite]
    using congr(N * N * ιₚ $(hw.2 ..)))

omit [PadicPlace p] in
private lemma rescale_substituted_theta_product {ι σ : Type} [Fintype ι] [Fintype σ]
    (series : ι → PowerSeries ℂ_[p]) (linear : ι → σ → ℂ_[p]) (ϖ N κ : ℂ_[p])
    (ψ : PowerSeries (valRingCp p)) (psiZero : constantCoeff ψ = 0)
    (factor : ι → PowerSeries (valRingCp p))
    (c : ι → PowerSeries (valRingCp p) →ₐ[valRingCp p] MvPowerSeries σ (valRingCp p))
    (scale : ∀ i f, seriesToCp (c i f) =
      PowerSeries.subst (N • linearSeries (linear i)) (seriesToCp f))
    (decompose : ∀ i, (series i).rescale ϖ = PowerSeries.rescale N
      (expSubst (κ • seriesToCp ψ) * seriesToCp (factor i))) :
    rescale (fun _ : σ ↦ ϖ) (∏ i, (series i).subst (linearSeries (linear i))) =
      expSubst (κ • seriesToCp (∑ i, c i ψ)) * seriesToCp (∏ i, c i (factor i)) := by
  have hlinear (i : ι) : PowerSeries.HasSubst (N • linearSeries (linear i)) :=
    .of_constantCoeff_zero (by simp)
  have coefficient : PowerSeries.constantCoeff (seriesToCp ψ) = 0 := by
    change constantCoeff (seriesToCp ψ) = 0
    simp [psiZero]
  have hcoeff (i : ι) : constantCoeff (κ • seriesToCp (c i ψ)) = 0 := by
    simp [scale, coefficient, constantCoeff_subst_mv]
  have productFactor (i : ι) :
      rescale (fun _ : σ ↦ ϖ) ((series i).subst (linearSeries (linear i))) =
        expSubst (κ • seriesToCp (c i ψ)) * seriesToCp (c i (factor i)) := by
    rw [rescale_subst_linearSeries, decompose i, subst_rescale_eq_subst_smul _ (by simp),
      PowerSeries.subst_mul (hlinear i)]
    simp only [scale]
    rw [← PowerSeries.subst_smul (hlinear i)]
    exact congrArg (· * _) (PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (by simp [psiZero])) (hlinear i) _)
  rw [map_prod, map_prod, map_sum, Finset.smul_sum, expSubst_sum hcoeff, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ productFactor i

omit [PadicPlace p] in
private lemma norm_coeff_expSubst_mul_le_one {τ : Type} (m : τ →₀ ℕ)
    (g : MvPowerSeries τ ℂ_[p]) (V : MvPowerSeries τ (valRingCp p))
    (zero : constantCoeff g = 0)
    (bound : ∀ d ≤ m, ‖coeff d g‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) :
    ‖(expSubst g * seriesToCp V).coeff m‖ ≤ 1 := by
  classical
  change (expSubst g * seriesToCp V).coeff m ∈ valRingCp p
  rw [coeff_mul]
  refine sum_mem fun d h ↦ mul_mem ((PowerSeries.coeff_subst (by simp [zero]) ..).symm.subst
    (finsum_induction _ (by simp) @(valRingCp p).add_mem fun k ↦ ?_)) (by simp)
  simp only [PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast, coeff_pow, smul_eq_mul,
    mul_sum]
  refine sum_mem fun l e ↦ (?_ : ‖_‖ ≤ 1)
  simp only [mem_antidiagonal, mem_finsuppAntidiag, norm_mul, norm_inv, norm_prod] at h e ⊢
  grw [← rpow_le_norm_factorial, bound]
  · simp only [prod_const, card_range]
    have positive : 0 < (p : ℝ) := by exact_mod_cast fp.out.pos
    rw [← Real.rpow_mul_natCast positive.le]
    ring_nf
    exact (mul_inv_cancel₀ (Real.rpow_pos_of_pos positive _).ne').le
  · grw [← h, ← e.1, ← single_le_sum _ ‹_›] <;> simp
  · exact Real.rpow_pos_of_pos (by exact_mod_cast fp.out.pos) _

/-- For (p/d) ≠ 1, some ϖ, π with |ϖ| = p^{−ρ_p} (ρ_p = `nonsplitWeight`),
|π| = p^{((p/d)−1)/2} serve all r ≤ 1 and Θ in
`Parameters.thetaProducts` (δ = 1): `IsIntegralOnNullCone` holds for each B, with couplings
j ≤ log_p B, j odd or p = d. If (p/d) = −1 and r = 1, Θ(ϖz) = exp(κΨ)V with |κ| = p^{1−1/(p−1)}, Ψ,
V integral, Ψ(0) = 0, and ∂_xΨ has unit coefficients exactly at the z_y^{p^j}, j odd, −p^j y = x.

Normal form of theta series at non-split primes. -/
lemma thetaProducts_normal_form (hp : chiK P.d p ≠ 1) : ∃ ϖ π, ‖ϖ‖ = p ^ (-nonsplitWeight P.d
  p) ∧ ‖π.val‖ = p ^ ((chiK P.d p - 1) / 2 : ℝ) ∧ ∀ {I} [Fintype I], ∀ r ≤ 1, ∀ Θ ∈ P.thetaProducts
  s 1 r I, (∀ B, IsIntegralOnNullCone (fun j v ↦ P.placeOfInt s (-p ^ j) * v) {j ≤ p.log B | Odd j ∨
  p = P.d} ϖ π B Θ) ∧ (chiK P.d p = -1 → r = 1 → ∃ (κ : ℂ_[p]) (Ψ V : MvPowerSeries _
  (valRingCp p)), ‖κ‖ = p ^ (1 - 1 / (p - 1) : ℝ) ∧ constantCoeff Ψ = 0 ∧ Θ.rescale (fun _ ↦ ϖ) =
  expSubst (κ • seriesToCp Ψ) * seriesToCp V ∧ ∀ x d, (pderiv x (Ψ.map (residue _))).coeff d ≠ 0 ↔
  ∃ j y, Odd j ∧ (P.placeOfInt s (-p ^ j) * y.1, y.2) = x ∧ d = .single y (p ^ j)) := by
  obtain ⟨⟨e, ϖ, π, S, E, ⟨-, hϖ, hπ, π1, S0, ε, _⟩, H⟩, hP⟩ := P.cmCurve.exists_formal_parameter,
    fp.out
  obtain ⟨u₀, u₁, u₂, R, _, hπ', he, ⟨⟩, ψ0, hV⟩ := H hp (P.thirteen_le_of_chiK_ne_one hP hp)
  set ψ := u₀ • PowerSeries.X ^ 2 + u₁ • S ^ (p + 1) + u₂ • S ^ (p + p ^ e) + π • R
  use ϖ, π, hϖ, hπ'
  rintro I _ _ ha Θ ⟨J, _, w, M, n, b, y, hw, _, hM, ⟨⟩, hy⟩
  choose N κ hκ v ev using hV n hM.2
  obtain ⟨z, hz, hF⟩ := hπ' ▸ P.exists_frame_rows_frob s hp hw ⟨_, mul_mem hκ.1.le ha⟩
  simp only [hP.coprime_iff_not_dvd, constantCoeff_map, Subring.subtype_apply,
    ZeroMemClass.coe_eq_zero, map_one, OneMemClass.coe_one, mul_one, Prod.forall] at hM S0 ψ0 hy
  let c (i : J × I) := @PowerSeries.substAlgHom (valRingCp p) _ _ (valRingCp p) _ _
    (∑ v, z v i.1 • X (v, i.2)) (by simp); let Ψ := ∑ i, c i ψ
  have cX i : c i .X = _ := substAlgHom_X ..
  refine Exists.elim ?_ fun V (⟨Ψ0, eV, cS⟩ : _ ∧ _ ∧ ∀ i, constantCoeff (c i S) = 0) ↦
    ⟨fun B τ Z Z0 hq m hm ↦ ?_, fun h hNorm ↦ ⟨κ, Ψ, V, by simp [*], Ψ0, eV, fun x d ↦ ?_⟩⟩
  · let linear (i : J × I) (x : InfinitePlace (P.E s) × I) : ℂ_[p] :=
      if x.2 = i.2 then ιₚ (b * star ((Φ x.1) (w i.1))) else 0
    have scale i f :
        seriesToCp (c i f) = PowerSeries.subst (N • linearSeries (linear i)) (seriesToCp f) := by
      simp [c, linear, linearSeries, hz, PowerSeries.subst, Fintype.sum_prod_type, mul_smul,
        map_subst, PowerSeries.substAlgHom]
    have coefficient i (f : PowerSeries (valRingCp p)) (zero : constantCoeff f = 0) :
        constantCoeff (c i f) = 0 := by
      rw [show c i f = PowerSeries.subst (∑ v, z v i.1 • X (v, i.2)) f from
        congrFun (PowerSeries.coe_substAlgHom _) f]
      exact PowerSeries.constantCoeff_subst_eq_zero (by simp) f zero
    have thetaProduct : Θ = ∏ i,
        (taylorVia ιₚ (P.cmCurve.twistedTranslate 1 (y i) P.cmCurve.θ)).subst
          (linearSeries (linear i)) := by
      exact ‹Θ = _›
    refine ⟨∏ i, c i (v (y i) (hy _ _)), ?_, ?_, fun i ↦ coefficient i S S0⟩
    · change constantCoeff (∑ i, c i ψ) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ coefficient i ψ ψ0
    · rw [thetaProduct]
      exact rescale_substituted_theta_product _ linear ϖ N κ ψ ψ0 _ c scale
        (fun i ↦ ev (y i) (hy _ _))
  · let σ := substAlgHom (R := valRingCp p) (hasSubst_of_constantCoeff_zero Z0)
    have hT : ∀ d ≤ m, ‖(coeff d (σ Ψ)).val‖ ≤ ‖π.val‖ :=
      theta_null_coeff_bound P s π ⟨N * ιₚ b, mul_mem hκ.1.le ha⟩ u₀ u₁ u₂ S E R e M B
        z c cX cS ε hπ (he.imp_right fun h ↦ ⟨h.1, h.2.1⟩) hF Z Z0 hq m hm
    apply_fun subst (seriesToCp <| Z ·) at eV
    simp only [rescale_eq_subst, Pi.smul_apply', constantCoeff_smul, constantCoeff_X, smul_eq_mul,
      mul_zero, implies_true, hasSubst_of_constantCoeff_zero, constantCoeff_map, Z0,
      Subring.subtype_apply, ZeroMemClass.coe_zero, subst_comp_subst_apply, subst_smul, subst_X,
      PowerSeries.subst, subst_mul, Ψ0, ← map_subst, substAlgHom_apply, σ] at eV hT
    refine eV ▸ norm_coeff_expSubst_mul_le_one m _ _ (by simp [*]) fun d hd ↦ ?_
    have coefficientBound := hT d hd
    simp only [map_smul, smul_eq_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left coefficientBound (norm_nonneg _) |>.trans_eq ?_
    rw [hκ.2, hπ', ← Real.rpow_add (by exact_mod_cast hP.pos)]
    congr 1
    ring
  · obtain ⟨rfl, unramified, unitWeight⟩ := he.resolve_left (by simp [·, chiK] at h)
    have K (x : valRingCp p) hx := (residue_eq_zero_iff x).2 (π1.not_ge <|
      isUnit_integer_iff_norm_eq_one.1 · ▸ hx)
    simpa [Ψ, ψ, unramified] using
      theta_derivative_support P s π ⟨N * ιₚ b, mul_mem hκ.1.le ha⟩ _ _ S E R z c cX cS ε K
        (by change ‖N * ιₚ b‖ = 1; rw [norm_mul, hκ.1, hNorm, one_mul])
        unitWeight M hM.1 (fun j hj ↦ hF _ _ K j (Or.inl hj)) x d

end Parameters

end GRH
