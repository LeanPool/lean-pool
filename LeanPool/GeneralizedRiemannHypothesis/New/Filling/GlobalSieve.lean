/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.FinitePlaceDensity
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.NearTerms
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.RealConvolution

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Positive kernels and a sieve losing almost nothing. Systems of positive kernels, of one kind at
real and finite places and with each kernel the integral of the next over a common last entry,
multiply over places, and one-sided Poisson summation, entry by entry, bounds the sum over rational
points losing only a factor near 1, as the second moment's main term requires. Inductive Fourier
transforms of Kloosterman integrals and spectral large sieves losing a constant or X^ε are known.
Related work: Jacquet, Smooth transfer of Kloosterman integrals, 2003; Jacquet, Kloosterman
identities over a quadratic extension, 2004; Blomer–Buttcane, GL(3) Kloosterman sums and the
spectral large sieve, 2015; Deshouillers–Iwaniec, Kloosterman sums and Fourier coefficients of cusp
forms, 1982.

This file: Adelic sieve: one-sided Poisson summation per pivot, frequency sum bound, final sieve
inequality. -/

@[expose] public section

namespace GRH

namespace Filling

open NumberField ENNReal Finset Fintype MeasureTheory Measure Real AddSubgroup Matrix ComplexOrder
  SemilocalField Complex
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (T : Finset (FinPlace E))

/-- The character x ↦ ψ_f(−x/ϖ) of the finite adeles, restricted to ∏_{w∈T} E_w by extending
elements by zero off T. -/
noncomputable def charOnPlaces : AddChar (LocProd T) ℂ :=
  S.selfDualChar.compAddMonoidHom (adeleOfLocal T)

lemma charOnPlaces_evalPlaces {x} (h : x ∈ integralOff T) : S.charOnPlaces T (evalPlaces T x) =
  S.selfDualChar x := .symm (eq_of_div_eq_one (S.selfDualChar.map_sub_eq_div .. ▸
  S.selfDualChar_eq_one_of_mem _ ((sub_adeleOfLocal_mem_iff T).2 h)))

/-- The bound [ξ]^((k − n⁷)/2) (den ξ)⁻⁶ b^(n⁹f) at a frequency ξ at the places of T, with n = ϱ
+ 1, [ξ] = [R : ξR] the generalised index. -/
noncomputable def frequencyGain (ξ : LocProd T) := √(genIndex ξ) ^ (𝔰.k - 𝔰.n ^ 7) / denomIndex O
  ξ ^ 6 * S.b ^ (𝔰.n ^ 9 * numInfPlaces E)

/-- The element t of E read as the point ((l_v v(t))_v, t) of ℂ^f × ∏_{w ∈ T} E_w, for scales
l_v at the infinite places. -/
noncomputable def ratPoint (l : _ → ℂ) t := (fun v ↦ l v * Φ v t, ratToPlaces T t)

attribute [local simp] frameScaleSq ratPoint unitOrOne intVectors funext_iff wave IsUnit.map
  prod_eq_zero_iff entrywise pi_pos Prod.isUnit_iff Pi.isUnit_iff toAdele Units.val_inj padTuple
  selfDualChar stdAddChar mul_mem mul_sum

/-- Assume B ≥ 1, |c_v|⁻¹ ≤ |x_v| ≤ B. Over any finite set of nonzero T-integers y, the sum of
[y]_T^(k/2) (den y)⁻⁶ ∏_v ℓ_k(1/|c_v y|_v), ℓ_k(r) = r^k min(1,r)⁶, is at most (b rd_E)^(3f) ∏_v
|x_v|^k (bB²)³. -/
lemma sum_frequencies_le [WeilData E]
    B k X (c : _ → ℂ) (x : _ → ℝ) (hB : 1 ≤ B) (hx : ∀ v, ‖c v‖⁻¹ ≤ |x v| ∧
  |x v| ≤ B) (h : ∀ y ∈ X, y ≠ 0 ∧ y ∈ ratIntegralOff T) : ∑ y ∈ X, (∏ v, dampedPower k ‖c v * Φ v
  y‖⁻¹) * (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 6) ≤
  (∏ v, |x v| ^ k * (S.b * B ^ 2) ^ 3) * (S.b * rootDiscr E) ^ (numInfPlaces E * 3) := by
  obtain ⟨Z, _, b⟩ := by simpa using tsum_sublatticeDisc_inv_le (1 : Gf E (Fin 2)) 1,
    rootDiscr_pos E, S.thousand_le_b
  simp_rw [dampedPower, norm_mul, mul_inv]; grw [← b, ← show 200 * (numInfPlaces E * 2) ≤ S.b by
    bound [S.f_le_b], ← ofReal_le_ofReal_iff, ENNReal.ofReal_mul, ← Z, ← sum_le_tsum
    (X.image (colSpan !![1; ·])), sum_image fun y _ u _ e ↦ (e.le ⟨1, rfl⟩).elim (by
    simp +contextual), mul_sum, ofReal_sum_of_nonneg, sum_le_sum fun y hy ↦ ?_]
  · have rankOne : 1 = (!![1; y] : Matrix (Fin 2) (Fin 1) E).rank := by
      apply le_antisymm
      · rw [← finrank_span_range_col]
        apply Module.finrank_pos_iff_exists_ne_zero.mpr
        refine ⟨⟨_, Submodule.subset_span ⟨0, rfl⟩⟩, fun h ↦ ?_⟩
        have entry := congrArg (fun x => x.val 0) h
        simp at entry
      · exact rank_le_width _
    obtain ⟨⟨a, e, p, -⟩, u, w⟩ := exists_preimageLattice_eq_colLattice (m := finAdeleMat !![1; y])
      ⟨!![1, 0], by simp [vecMul]⟩, (denomIndex_ne_zero T _).pos, h y hy
    have : 0 < genIndex a.val.det := genIndex_pos a.det
    obtain ⟨D, _, -⟩ := sublatticeDisc_mul_index_sq_le (one_mul 1)
      (colSpan (!![1; y] : Matrix (Fin 2) (Fin 1) E)) !![,,]
      (rankOne.trans (finrank_range_mulVecLin _).symm) le_rfl a
      (K := ⊤) (D :=
      ((∏ v, (1 + ‖Φ v y‖ ^ 2)) * genIndex a.val.det) ^ 2)
      (by erw [det_unique, genIndex_algebraMap]; simp [abs_norm_eq_prod_norm_sq,
      conj_mul', mul_pow, ← prod_pow]; norm_cast; simp) (by positivity) (.mul .one p) (by simp)
    have finrankOne : Module.finrank E (colSpan (!![1; y] : Matrix (Fin 2) (Fin 1) E)) = 1 :=
      (finrank_range_mulVecLin _).trans rankOne.symm
    have estimate : (sublatticeDisc (one_mul (1 : Matrix (Fin 2) (Fin 2) (𝔸f E)))
        (colSpan (!![1; y] : Matrix (Fin 2) (Fin 1) E))) ^ 2 ≤
          ((∏ v, (1 + ‖Φ v y‖ ^ 2)) * genIndex a.val.det) ^ 2 := by
      simpa [submoduleIndex, -det_unique] using D
    grw [ite_eq_left (by tauto), le_of_sq_le_sq estimate,
      ← ENNReal.ofReal_mul, sqrt_genIndex_le_prod_norm T w,
      ← pow_le_pow_right₀ (mod_cast u) (by simp : 3 ≤ 6), ← (?_ : genIndex a.val.det ≤ denomIndex
      ..), fun v ↦ (?_ : min 1 (‖c v‖⁻¹ * _) ^ 6 ≤ (1000 * B ^ 2 / (1 + ‖Φ v y‖ ^ 2)) ^ 3),
      (hx _).1]
    any_goals positivity
    · gcongr 1; simp [field, prod_pow, div_pow, mul_pow, *]
    · grw [pow_mul _ 2 3, (hx v).1, (hx v).2, min_def]; gcongr
      clear * - w hB; split <;> simp [*, field] at * <;> nlinarith [norm_nonneg (Φ v y)]
    grw [← submoduleIndex_colLattice_div, div_nat_le_self_of_nonneg (by simp), ← e, Nat.cast_le]
    exact Nat.le_of_dvd u ((relIndex_dvd_of_le_left _ fun z ↦ by
      simp_all [preimageLattice, mem_Ô_iff T, -e]).trans
      (dvd_of_eq ((inf_relIndex_right ..).trans ((relIndex_comap _ (.mk' (evalPlaces
      T <| · 0) (by simp)) _).trans
      (congrArg _ (by ext; simp [locProd_O_eq_map_evalPlaces, Fin.exists_fin_succ_pi]))))))
  all_goals intros; positivity

variable [S.IsAdmissible] {A : Finset Eˣ} (hA : ∀ t ∈ A, ↑t ∈ ratIntegralOff T ∧
  ↑t⁻¹ ∈ ratIntegralOff T) (hg : (↑S.g)⁻¹ ∈ ratIntegralOff T)
include hA hg

omit [S.IsAdmissible] hA hg in
private lemma poisson_frequency_difference (a : ℕ) (t v : Eˣ) :
    let ι : ((InfinitePlace E → ℂˣ) × (LocProd T)ˣ) →
        (InfinitePlace E → ℂ) × LocProd T :=
      Prod.map ((·⁻¹.val) ∘ ·) (ratToPlaces T S.g⁻¹ * ·⁻¹.val)
    let point (t : Eˣ) := Prod.map (unitOrOne ∘ ·) unitOrOne
      (ratPoint T (S.frameScaleSq · a) t.val)
    ι (point t) - ι (point v) =
      ratPoint T (S.g / S.frameScaleSq · a) ((S.g : E)⁻¹ * (t⁻¹.val - v⁻¹.val)) := by
  simp only [Units.val_inv_eq_inv_val, Nat.cast_mul, Fin.isValue, _root_.mul_inv_rev,
    RingHom.coe_comp, Function.comp_apply, ↓map_mul, ratPoint, frameScaleSq, ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast, Prod.map_apply, unitOrOne,
    isUnit_map_iff, isUnit_iff_ne_zero, ne_eq, Units.ne_zero, not_false_eq_true, IsUnit.map,
    ↓reduceDIte, IsUnit.unit_spec, Prod.mk_sub_mk, map_inv₀, map_natCast, ↓map_sub,
    Prod.mk.injEq, funext_iff, Pi.sub_apply, mul_eq_zero, _root_.div_eq_zero_iff,
    pow_eq_zero_iff', Complex.ofReal_eq_zero, kappa_ne_zero, OfNat.ofNat_ne_zero, false_or,
    false_and, Nat.cast_eq_zero, N_prime, Nat.Prime.ne_zero, or_self, map_eq_zero, inv_div,
    fieldEq, Pi.mul_apply, evalPlaces_apply,
    IsDedekindDomain.FiniteAdeleRing.algebraMap_apply, WithVal.toVal_inv,
    WithVal.toVal_natCast, Pi.inv_apply]
  have primeNonzero (i) : (S.levelPrime i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (S.levelPrime_prime i).1.ne_zero
  refine ⟨fun w ↦ by rw [mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero
    (primeNonzero 0) (primeNonzero 1))], fun w ↦ ?_⟩
  let completion := (IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv E w.val).symm
  have inverse (x) : (completion x)⁻¹ = completion x⁻¹ := (map_inv₀ completion x).symm
  simp only [show ∀ x, (IsDedekindDomain.HeightOneSpectrum.adicCompletion.ofCompletion
    x : LocField w.val)⁻¹ =
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.ofCompletion x⁻¹ from inverse,
    UniformSpace.Completion.coe_inv]

private lemma poisson_off_diagonal {n J En Λ β} (K :
    SieveSystem (.map (unitOrOne ∘ ·) unitOrOne)
      (.map ((·⁻¹.val) ∘ ·) (ratToPlaces T S.g⁻¹ * ·⁻¹.val)) n J
      (fun x ↦ (∏ v, wave (x.1 v)) * S.charOnPlaces T x.2) En Λ β)
    {ε : ℝ} (hP : ∀ a (c : _ → ℂ), (∀ v, ‖c v‖⁻¹ ≤ |S.kappa v| / S.g) →
      ∀ X, (∀ y ∈ X, y ≠ 0 ∧ y ∈ ratIntegralOff T) →
        ∑ y ∈ X, β (ratPoint T (fun v ↦ c v / S.frameScaleSq v a) y) ≤ ε)
    (hΛ : ∀ i p, 0 ≤ Λ i p) {i : ℕ} (hi : i < n) {t v : A} (htv : t ≠ v)
    (p q : Fin i → A) :
    let hd (head : Fin i → A) (last : Eˣ) a := Prod.map (unitOrOne ∘ ·) unitOrOne
      (ratPoint T (S.frameScaleSq · a) (padTuple (head · |>.val) last a).val)
    (J (i + 1) (hd p t) (hd q v)).re ≤
      ε * (Λ (i + 1) (hd p t) * Λ (i + 1) (hd q v)) := by
  intro hd
  let y := (S.g : E)⁻¹ * (t.val⁻¹ - v.val⁻¹)
  let ξ := ratPoint T (S.g / S.frameScaleSq · i) y
  have different : (t : Eˣ) ≠ (v : Eˣ) := fun h ↦ htv (Subtype.ext h)
  have frequencyNonzero : y ≠ 0 := by simp [y, different, sub_eq_zero, Units.val_inj]
  have frequencyIntegral : y ∈ ratIntegralOff T :=
    mul_mem hg (sub_mem (hA t.val t.property).2 (hA v.val v.property).2)
  have frequencyUnit : IsUnit ξ := by
    simp [ξ, ratPoint, frequencyNonzero, isUnit_map_iff, Prod.isUnit_iff, Pi.isUnit_iff]
  have decayBound : β ξ ≤ ε := by
    simpa [ξ] using hP i (fun _ ↦ S.g) (by
      intro w
      grw [← one_le_abs_kappa]
      simp) {y} (by simpa using And.intro frequencyNonzero frequencyIntegral)
  have offDiagonal := K.off_diagonal i (hd p t) (hd q v) hi
  extract_lets difference at offDiagonal
  have frequencyEquality : difference = ξ := by
    simpa only [difference, ξ, hd, padTuple, lt_self_iff_false, ↓reduceDIte, ite_true, y]
      using S.poisson_frequency_difference T i t.val v.val
  rw [frequencyEquality] at offDiagonal
  exact (re_le_norm _).trans ((offDiagonal frequencyUnit).trans
    (mul_le_mul_of_nonneg_right decayBound (mul_nonneg (hΛ _ _) (hΛ _ _))))

/-- Iterated Poisson summation for a system on ℂ^f × ∏_T E_w, entries in finite sets V ⊂ A of
T-units, c_a = vol(Ô)∏_v l(v,a)⁻², l = `Filling.frameScaleSq`: if ε bounds sums of β over
nonzero T-integral frequencies and (∑_p Λ_i(p))² ≤ Γ∏_{a<i}c_a, then
Re ∑_{t∈V,p,q} J_{i+1} ≤ ∏_{a≤i}c_a·(En + (2i+1)Γε).

Positive kernels and a sieve losing almost nothing. -/
lemma one_sided_poisson {n J En Λ β} (K :
  SieveSystem (.map (unitOrOne ∘ ·) unitOrOne) (.map ((·⁻¹.val) ∘ ·) (ratToPlaces T
  S.g⁻¹ * ·⁻¹.val)) n J (fun x ↦ (∏ v, wave (x.1 v)) * S.charOnPlaces T x.2) En Λ β) {Γ ε} (hP : ∀ a
  (c : _ → ℂ), (∀ v, ‖c v‖⁻¹ ≤ |S.kappa v| / S.g) → ∀ X, (∀ y ∈ X, y ≠ 0 ∧ y ∈ ratIntegralOff T) →
  ∑ y ∈ X, β (ratPoint T (fun v ↦ c v / S.frameScaleSq v a) y) ≤ ε) (hε : 0 ≤ ε) (hΛ : ∀ i p, 0 ≤
  Λ i p) : let hd i (p : Fin i → A) t a := .map (unitOrOne ∘ ·) unitOrOne (ratPoint T
    (S.frameScaleSq · a) (padTuple (p · |>.val) t a).val)
  let c a := volÔ E / ∏ v, S.frameScaleSq v a ^ 2
  (∀ i ≤ n, (∑ p, Λ i (hd i p 1)) ^ 2 ≤ Γ * ∏ a ∈ range i, c a) → ∀ i ≤ n, ∀ V ⊆ A,
  (∑ t ∈ V, ∑ p, ∑ q, J (i + 1) (hd i p t) (hd i q t)).re ≤
    (∏ a ∈ range (i + 1), c a) * (En + (2 * i + 1) * Γ * ε) := by
  intro hd c hΓ
  refine Nat.strongRec fun i ih hi V hV ↦ ?_
  have := K.step_sum hi (hd i · 1)
  extract_lets F at *
  obtain ⟨⟨N, L⟩, o, ⟨hF, e, hM⟩, c0, d⟩ := show 0 ≤ F ∧ _ from K.nonneg_and_lowerSemicontinuous hi
    _ fun _ _ ↦ dite_eq_left rfl, (isOpen_univ.prod (isOpen_integralOff T) : @IsOpen (𝔸 E) _
        _), this,
    (by positivity : 0 ≤ c i), LinearMap.det_pi (S.frameScaleSq · i • (1 : ℂ →ₗ[ℝ] ℂ))
  set U := _ ×ˢ _; let m (z : 𝔸 E) := (fun v ↦ S.frameScaleSq v i * z.1 v, evalPlaces T z.2)
  have P : MeasurePreserving m (volume.restrict U) (ENNReal.ofReal (c i) •
    volume) := by simpa [d, U, volume_eq_prod, ← prod_restrict, prod_smul_left, prod_smul_right,
    abs_prod, div_eq_mul_inv, c, mul_smul, -frameScaleSq] using!
    MeasurePreserving.prod ⟨(LinearMap.continuous_of_finiteDimensional _).measurable,
    map_linearMap_addHaar_eq_smul_addHaar _
    (d.trans_ne (by simp))⟩ ⟨by fun_prop, map_evalPlaces_restrict_volume T⟩
  have I := U.indicator_nonneg fun x _ ↦ (N (m x)).1
  refine (le_of_eq_of_le ?_ (IsDualFamily.sum_le_of_fourier ((integrable_indicator_iff
    o.measurableSet).2 (P.integrable_comp_of_integrable hF.re.smul_measure_nnreal)) I
    (V.map ⟨(⟨_, ·.val, rfl⟩),
        fun _ ↦ by simp⟩) (forall_mem_map.2 fun t h ↦ .of_frequently fun y k ↦
    (ite_eq_left ⟨trivial, (hA t (hV h)).1⟩).trans_le ((ofReal_le_ofReal_iff
    (k.exists.elim (I · |>.trans))).1 (((L _ fun _ ↦ continuousAt_const.update _
    (.prodMap (.piMap fun v ↦ continuousAt_unitOrOne (.mk0 _ (by simp [m])))
    (continuousAt_unitOrOne (t.map (ratToPlaces T).toMonoidHom)))).comp (g := m) (by
    fun_prop)).frequently _
    (k.mp (.mono (o.eventually_mem ⟨trivial, (hA t (hV h)).1⟩) (by simp +contextual [F,
    ofReal_le_ofReal])))))) ((reindex_equiv (Equiv.divRight₀ _ S.varpi_ne_zero).finsetCongr).1.2
    fun Y ↦ ?_))).trans (?_ : c i * (‖∫ x, F x‖ + ε * (∑ p, Λ i (hd i p 1)) ^ 2) ≤ _)
  · simp +contextual only [re_sum, toAdele, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      RingHom.prod_apply, _root_.map_sum, RCLike.re_to_complex, frameScaleSq, ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, sum_map, Function.Embedding.coeFn_mk,
      Set.mem_prod, Set.mem_univ, SetLike.mem_coe, ← Subring.mem_comap, hA _ (hV _), and_self,
      Set.indicator_of_mem, Function.comp_apply, RingHom.pi_apply, Prod.map_apply, unitOrOne,
      isUnit_map_iff, isUnit_iff_ne_zero, ne_eq, Units.ne_zero, not_false_eq_true, IsUnit.map,
      ↓reduceDIte, U, F, m]
    congr! <;> simp +contextual only [↓Function.eq_update_iff, ratPoint, frameScaleSq, ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, padTuple, RingHom.coe_comp, Function.comp_apply,
      Prod.map_apply, unitOrOne, isUnit_map_iff, isUnit_iff_ne_zero, ne_eq, Units.ne_zero,
      not_false_eq_true, IsUnit.map, ↓reduceDIte, lt_self_iff_false, ↓reduceIte, implies_true,
      and_self, hd]
  · erw [sum_map]
    grw [Y.insert_erase_subset 0, sum_insert (by simp),
      ← sum_filter_of_ne (p := (· ∈ ratIntegralOff T)), ← hP i (2 * π * .I / Φ · S.ϖ)
      (by simp [abs_kappa_eq, field, abs_of_pos]), mul_add, sum_mul, mul_sum]
    · gcongr with y h
      on_goal 2 =>
        simp only [Subring.mem_comap, mem_filter, mem_erase, ne_eq] at h
        grw [← hM _ (by simp [h])]
      all_goals
        grw [← norm_smul_of_nonneg c0, ← toReal_ofReal c0, ← integral_smul_measure,
          ← P.hasLaw.integral_comp (by
            cases hF
            simp only [wave, ratPoint, frameScaleSq, ofReal_div, Complex.ofReal_pow,
              Complex.ofReal_natCast, RingHom.coe_comp, Function.comp_apply,
              Prod.fst_mul, Pi.mul_apply, map_mul, map_div₀, conj_ofReal, conj_I,
              mul_neg, map_pow, map_natCast, charOnPlaces, selfDualChar, map_neg,
              Prod.snd_mul, AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_ofClass,
              AddChar.mulShift_apply, neg_mul, MonoidHom.coe_compAddChar, c]
            fun_prop), ← integral_indicator o.measurableSet]
        first
        | simp only [stdAddChar, toAdele, Function.Embedding.coeFn_mk, Equiv.divRight₀_apply,
            div_eq_mul_inv, zero_mul, RingHom.prod_apply, map_zero, mul_neg,
            AddChar.coe_mk, Prod.fst_neg, Prod.fst_mul, Pi.neg_apply,
            neg_zero, mul_zero,  AddChar.map_zero_eq_one,
            Prod.snd_neg, Prod.snd_mul, Circle.coe_one, Set.indicator,
            Set.mem_prod, Set.mem_univ, SetLike.mem_coe, true_and,
            RCLike.re_to_complex, Function.comp_apply, apply_ite,
            ← eq_re_of_ofReal_le (N _), Complex.ofReal_zero, one_mul, Std.le_refl, U,
            m]
          done
        | simp only [stdAddChar, toAdele, Function.Embedding.coeFn_mk, Equiv.divRight₀_apply,
            div_eq_mul_inv, RingHom.prod_apply, map_mul, mul_neg, AddChar.coe_mk,
            Prod.fst_neg, Prod.fst_mul, Pi.neg_apply, Pi.mul_apply, RingHom.pi_apply,
            map_inv₀, neg_re, mul_re, inv_re, inv_im, neg_mul, sub_neg_eq_add, mul_im,
            sum_neg_distrib, neg_neg, Prod.snd_neg, Prod.snd_mul, Circle.coe_mul,
            fourierChar_apply, mul_sum, ofReal_sum, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_add, ofReal_inv,
            ofReal_neg, sum_mul, Set.indicator, Set.mem_prod, Set.mem_univ,
            SetLike.mem_coe, true_and, RCLike.re_to_complex, Function.comp_apply,
            apply_ite, ← eq_re_of_ofReal_le (N _), Complex.ofReal_zero, mul_zero,
            wave, ↓sub_conj, ratPoint, RingHom.coe_comp, re_ofNat, ofReal_re,
            im_ofNat, ofReal_im, sub_zero, I_re, zero_mul, add_zero, I_im, mul_one,
            sub_self, zero_add, normSq_ofReal, _root_.mul_inv_rev, neg_zero,
            ← Complex.exp_sum, U, m]
      congr! 8
      · field
      · erw [S.charOnPlaces_evalPlaces T (mul_mem h.2 ‹_›)]
        simp
        ac_rfl
    · simp +contextual
    refine fun y _ n ↦ (sub_adeleOfLocal_mem_iff T).1 ((S.forall_selfDualChar_mul_eq_one_iff _).1
      fun ⟨r, hr⟩ ↦ (mul_eq_right₀ (norm_ne_zero_iff.1 n)).1
      (.trans ?_ (integral_add_left_eq_self _ (0, r - adeleOfLocal T (evalPlaces T r)))))
    rw [← integral_const_mul]
    congr with
    simp only [selfDualChar, map_neg, AddChar.mulShift_apply, neg_mul,
      MonoidHom.coe_compAddChar, Function.comp_apply, stdAddChar, toAdele,
      Function.Embedding.coeFn_mk, Equiv.divRight₀_apply, div_eq_mul_inv,
      RingHom.prod_apply, map_mul, mul_neg, AddChar.coe_mk, Prod.fst_neg,
      Prod.fst_mul, Pi.neg_apply, Pi.mul_apply, RingHom.pi_apply, map_inv₀, neg_re,
      mul_re, inv_re, inv_im, sub_neg_eq_add, mul_im, neg_sub, Prod.snd_neg,
      Prod.snd_mul, Circle.coe_mul, Set.indicator, Set.mem_prod, Set.mem_univ,
      SetLike.mem_coe, true_and, RCLike.re_to_complex, neg_add_rev, Prod.neg_mk,
      neg_zero, mul_add, Prod.mk_mul_mk, mul_zero, AddChar.map_add_eq_mul,
      Pi.zero_apply, zero_re, sum_const_zero, AddChar.map_zero_eq_one, one_mul,
      Prod.fst_add, zero_add, Prod.snd_add, (mem_Ô_iff T).1 hr,
      adeleOfLocal_mem_integralOff, sub_mem, add_mem_cancel_left, Pi.add_apply,
      map_add, map_sub, evalPlaces_adeleOfLocal, sub_self, U, m]
    simp_rw [adeleOfLocal_evalPlaces]; ring_nf!
  grw [← re_eq_norm.2 (integral_nonneg N), e, hΓ, prod_range_succ_comm, mul_assoc]
  · gcongr
    cases i with
    | zero =>
      simp only [univ_unique, sum_singleton, range_zero, Finset.prod_empty, mul_one,
        CharP.cast_eq_zero, mul_zero, zero_add, one_mul]
      grw [re_le_norm, K.norm_bot_le, mul_comm]
    | succ index =>
      simp only [re_sum, Nat.cast_add, Nat.cast_one]
      linear_combination (norm := ring_nf) ih _ .refl (by omega) A le_rfl + ε * hΓ _ hi
      have snocHead : ∀ i p t, hd _ (Fin.snoc p t) 1 = hd i p t := by
        grind [padTuple, Fin.snoc, Fin.castLT]
      simp only [reindex_equiv (Fin.snocEquiv _), Fin.snocEquiv, Equiv.coe_fn_mk, snocHead,
        sum_prod_type, univ_eq_attach, sq, ↓sum_mul, mul_sum, ← A.sum_attach, re_sum,
        tsub_le_iff_right, zero_add, ← sum_add_distrib]
      gcongr with t
      grw [sum_eq_add_sum_sdiff_singleton_of_mem ‹_›, ← A.attach.sdiff_subset]
      · gcongr with v
        have different : t ≠ v := fun h ↦
          (Finset.mem_sdiff.mp ‹v ∈ _›).2 (Finset.mem_singleton.mpr h.symm)
        simpa only [hd, Nat.add_comm 1 index, mul_assoc, mul_comm ε] using
          S.poisson_off_diagonal T hA hg K hP hΛ (i := index) (by omega) different _ _
      · intro _ _ _
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hε (mul_nonneg (hΛ _ _) (hΛ _ _))
  exact hi

omit [S.IsAdmissible] hA hg in
private lemma power_le_scaled_inverse_power {b : ℝ} (hb : 1 ≤ b)
    {a d c i m : ℕ} (hi : i ≤ m) :
    b ^ a ≤ b ^ (a + d * m + c * m) * ((b ^ d)⁻¹ / b ^ c) ^ i := by
  have positive : 0 < b := zero_lt_one.trans_le hb
  rw [div_eq_mul_inv, mul_comm (b ^ d)⁻¹, ← _root_.mul_inv_rev, ← pow_add,
    inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (pow_pos positive _), ← pow_add]
  apply pow_le_pow_right₀ hb
  rw [Nat.add_mul]
  have leftBound := Nat.mul_le_mul_left d hi
  have rightBound := Nat.mul_le_mul_left c hi
  omega

/-- The sieve, under `Filling.IsAdmissible`: for the forms J_v of the Bessel systems, a system J' at
T (bounds e, `finHeadWeight`, `Filling.frequencyGain`), finite sets U ⊂ A of T-units, g⁻¹ a
T-integer: Re ∑_{t∈U, p,q∈A^ϱ} J'∏J_v ≤ vol(Ô)^(ϱ+1)∏l(v,i)⁻²·(e∏_v((1+b⁻¹⁰)/deg_v) +
b^(−6kf−10)/deg).

Positive kernels and a sieve losing almost nothing. -/
lemma sieve [WeilData E]
    {J' e U} (h' : SieveSystem unitOrOne (ratToPlaces T S.g⁻¹ * ·⁻¹.val) 𝔰.ϱ J'
  (S.charOnPlaces T) e (finHeadWeight (𝔰.n ^ 6)) (S.frequencyGain T)) (hU : U ⊆ A) :
  let x v (p : Fin 𝔰.ϱ → A) t i := unitOrOne (S.frameScaleSq v i *
      Φ v (padTuple (p · |>.val) t i).val)
  let y p t := Units.map (ratToPlaces T) ∘ padTuple (p · |>.val) t
  (∑ t ∈ U, ∑ p, ∑ q, (∏ v, (S.besselSys v).bandLimit 𝔰.n (x v p t) (x v q t)) * J' 𝔰.n (y p t) (y q
  t)).re ≤ (∏ i ∈ range 𝔰.n, volÔ E / ∏ v, S.frameScaleSq v i ^ 2) * ((∏ v, (1 + S.b⁻¹ ^ 10) /
    (S.besselSys v).deg) * e + S.besselDegree⁻¹ / S.b ^ (6 * 𝔰.k * numInfPlaces E + 10)) := by
  obtain ⟨b, r, _, N, K, Z, h, θ⟩ := S.one_le_b, rootDiscr_pos E, (by simp : S.g ≠ 0).pos,
    S.N_prime.pos, S.one_le_abs_kappa, S.sum_frequencies_le T, (S.besselSys · |>.band_limits.1),
    (by simp [Shape.bandConst] : 0 < 𝔰.bandConst)
  let degree := Fintype.card (InfinitePlace E)
  let latticeExponent := ((60 * 𝔰.n * 𝔰.ϱ * 𝔰.n ^ 6 + (3 + 60 * 𝔰.n * 𝔰.ϱ * 2 * 3)) *
    degree + (numInfPlaces E * 3 + numInfPlaces E * 3)) * 𝔰.ϱ * 2
  let normalizationExponent := 23 * (2 * 𝔰.ϱ) * 2 * degree
  let boundExponent := latticeExponent + numInfPlaces E * 𝔰.ϱ + normalizationExponent * 𝔰.ϱ
  unfold headWeight finHeadWeight dampedPower at *
  refine ((S.one_sided_poisson T hA hg (h'.pi h) (fun a c hc X hy ↦ by
    simp_rw [frequencyGain, ratPoint, prod_mul_distrib, mul_assoc, ← mul_sum, ← mul_assoc,
      ← sum_mul] at *
    grw [Z _ _ _ _ (S.kappa · ^ (2 * 𝔰.ϱ + 1) / (S.g * S.N)) _ (fun v ↦ ⟨by
      simp only [frameScaleSq, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_pow, ofReal_inv,
        Complex.ofReal_natCast, _root_.mul_inv_rev, inv_inv, Complex.norm_mul, RCLike.norm_natCast,
        norm_inv, norm_pow, norm_real, norm_eq_abs, Nat.cast_mul, Fin.isValue, abs_mul, abs_pow,
        abs_inv, Nat.abs_cast]
      grw [hc, Nat.sub_le] <;> simp [pow_succ, field, K], by
      grw [abs_div, abs_pow, abs_kappa_le, div_le_self] <;> norm_cast <;> bound⟩) hy]; bound)
    (by positivity) (by intros; positivity) (Γ := S.b ^ boundExponent) (fun i hi ↦ by
    let m (p : Fin i → A) j := ∏ a ∈ range j, (padTuple (p · |>.val) 1 a).val
    have L v a := (by grw [frameScaleSq, ← pow_abs_two_mul, Nat.sub_le, abs_kappa_le,
      div_le_self] <;> bound : S.frameScaleSq v a ≤ _)
    beta_reduce
    grw [(.trans ?_ ((prod_univ_sum ..).ge.trans (prod_le_prod₀ (by intros; positivity) fun (j :
      Fin i) _ ↦ Z (S.N ^ i) (𝔰.n ^ 6) (image (m · j.succ) univ) (∏ a ∈ range j.succ, S.frameScaleSq
      · a) (fun _ ↦ S.N ^ i) (by bound) (by
        simp only [Fin.val_succ, frameScaleSq, ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_natCast, Finset.prod_div_distrib, prod_const, Finset.card_range,
          Complex.norm_div, norm_prod, norm_pow, norm_real, norm_eq_abs, RCLike.norm_natCast,
          inv_div, abs_pow, Nat.abs_cast, Std.le_refl, and_true]
        grw [← K]
        simp only [one_pow, prod_const_one, div_one, forall_const]
        bound) (by simp [m, hA,
      prod_mem, apply_dite, dite_eq_iff, -Subring.mem_comap]))) : ∑ p, _ ≤ _),
      volÔ_eq, abs_of_pos (by bound), N_le, N_le, L, half_le_self, S.rd_le_b]
    · simp only [← pow_mul, mul_pow, ← pow_add, prod_const, card_univ, Fintype.card_fin,
        Finset.card_range, field]
      grw [hi]
      simpa only [boundExponent, latticeExponent, normalizationExponent, degree] using
        (power_le_scaled_inverse_power (a := latticeExponent) (d := numInfPlaces E)
          (c := normalizationExponent) (i := i) (m := 𝔰.ϱ) S.one_le_b hi)
    any_goals
      first
      | exact r.le
      | exact (S.frameScaleSq_pos _ _).le
      | exact Finset.prod_pos fun _ _ ↦ pow_pos (S.frameScaleSq_pos _ _) _
    grw [← image_subset_iff.2 fun p h ↦ mem_piFinset.2 fun _ ↦
      mem_image_of_mem _ h, sum_image fun p _ q _ e ↦ funext fun j ↦ ?_]
    · simp_rw [@prod_range _ _ i, @prod_comm (Fin i), ← prod_mul_distrib]
      gcongr 3 <;> simp [m]
      split <;> simp +contextual [denomIndex, relIndex_eq_one.2, le_iff_mem_imp_mem, div_nonneg, *]
    simpa [m, prod_range_succ] using congr($e j / $(@Fin.cases i (fun k ↦ m p k = m q k) (by bound)
      (congrFun e) j.castSucc))) 𝔰.ϱ le_rfl U hU).trans_eq' (by congr! <;> ext <;> simp)).trans ?_
  dsimp [boundExponent, latticeExponent, normalizationExponent, degree]
  gcongr
  grw [← IsAdmissible.prod_band_le_inv_deg, show _ + 1 ≤ S.b by grw [← k_le_b, ← S.ϱ_le_k]; grind,
    S.rd_le_b]
  simp only [mul_assoc, ← pow_succ', prod_const, card_univ, ← pow_mul, Nat.cast_mul,
    Fin.isValue, abs_div, abs_pow, abs_mul, Nat.abs_cast, mul_pow, ← pow_add,
    prod_mul_distrib, mul_comm _ (∏ _, _), fieldLe]
  gcongr; grind [Fintype.card_pos, mul_le_mul_right S.pow_le_k (numInfPlaces E)]

end Filling

end GRH
