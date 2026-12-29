/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Ring.Divisibility.Lemmas
public import Mathlib.Data.Finset.CastCard
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.Hilbert90.TameDescent

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: base change, discreteness and compact quotient, and the modulus for the adeles of
a number field. Base change is proved for finite adeles only, and the full adeles are those of
totally complex fields with chosen embeddings. The measure is normalised so that the field has
covolume one. Source: J. W. S. Cassels, Global Fields, in Cassels-Fröhlich, Algebraic Number Theory,
1967, ch. II §§14-16; A. Weil, Basic Number Theory, ch. IV.

This file: A minor of a generic matrix is a non-zero polynomial. Gauss q-binomial theorem as a sum
over subspaces of a finite vector space. Functoriality of places and finite adeles under field maps
and complex conjugation. Base change of finite adeles as topological modules; Galois invariants of
finite adeles. Hilbert 90 for finite ideles under a cyclic Galois action. -/

@[expose] public section

namespace GRH

open Algebra Ideal Finset Fint IsTopologicalAddGroup Module NumberField Submodule mixedEmbedding
  fundamentalCone

variable {K L M} [Field K] [NumberField K] [Field L] [Field M] [NumberField M] (g :
  L →+* M) (f : K →+* L) {Φ l n n'} [Fintype l] (τ : Φ) (i : l → n') (j : l → n) {u v : FinPlace M}

/-- The minor det(x_{τ,i(a),j(b)})_{a,b∈l} of the variable matrix at τ, in rows i and columns j. -/
noncomputable def letterMinor := (Matrix.of fun a b ↦ @MvPolynomial.X ℂ _ _ (τ, i a, j b)).det

@[simp↓] lemma letterMinor_ne_zero (hi : i.Injective) (hc : j.Injective) : letterMinor τ i j ≠
  0 := by simpa [Matrix.det_apply, letterMinor] using (MvPolynomial.rename_injective (τ, ·.map i j)
  (by aesop_cat)).ne (Matrix.det_mvPolynomialX_ne_zero l ℂ)

/-- For natural numbers q, m and a complex number X, the product of 1 − q^l·X over 0 ≤ l < m. -/
@[simp] noncomputable abbrev trivialHecke (q m : ℕ) (X : ℂ) := ∏ l ∈ range m, (1 - q ^ l * X)

/-- The number (−X)^d q^{d(d−1)/2} attached to a subspace U of k^n of dimension d, with q the
number of elements of the field k (0 if k is infinite). -/
noncomputable abbrev heckePolyCoeff {n k} [Field k] (X : ℂ) (U : Submodule k (n → k)) :=
  (-X) ^ finrank k U * Nat.card k ^ (finrank k U).choose 2

/-- The q-binomial theorem for subspaces: for a subspace W of a finite vector space over a field
with q elements, ∑_{U ⊆ W} (−X)^{dim U} q^{binom(dim U, 2)} = ∏_{l < dim W} (1 − q^l X) for
X ∈ ℂ. -/
lemma q_binomial_submodule n k [Finite n] [Field k] [Finite k] (W : Submodule k (n → k)) X :
    ∑ U with U ≤ W, heckePolyCoeff X U = trivialHecke (.card k) (finrank k W) X :=
  ((@le_iff_reflTransGen_covBy _ _
  Fintype.toLocallyFiniteOrder ⊥ W).1 bot_le).rec (by simp [filter_eq', heckePolyCoeff]) @fun H W _
  ⟨⟨l, notReversed⟩, h⟩ ih ↦
  have m U {v} (a : U ≤ W) (c : v ∈ U ∧ v ∉ U ⊓ H) : U ⊓ H ⊔ k ∙ v = U := by rw [
    inf_sup_assoc_of_le, eq_of_le_of_not_lt _ (h (left_lt_sup.2 _))] <;> aesop
  have rankStep : finrank k W = finrank k H + 1 := by
    obtain ⟨v, hv, hv'⟩ := Set.not_subset.1 notReversed
    change v ∉ H at hv'
    have eq : H ⊔ k ∙ v = W := by
      have outside : v ∉ W ⊓ H := by rwa [inf_of_le_right l]
      simpa only [inf_of_le_right l] using m W le_rfl ⟨hv, outside⟩
    rw [← eq, finrank_sup_span_singleton hv']
  have subset : (↑H : Set (n → k)).toFinset ⊆ (↑W : Set (n → k)).toFinset :=
    Set.toFinset_subset_toFinset.2 l
  have difference : (#((↑W : Set (n → k)).toFinset \ (↑H : Set (n → k)).toFinset) : ℂ) =
      (Fintype.card k : ℂ) ^ finrank k H * (Fintype.card k - 1) := by
    have cardW : (↑W : Set (n → k)).toFinset.card = Fintype.card k ^ finrank k W := by
      rw [Set.toFinset_card]
      exact Module.card_eq_pow_finrank (K := k) (V := ↥(↑W : Set (n → k)))
    have cardH : (↑H : Set (n → k)).toFinset.card = Fintype.card k ^ finrank k H := by
      rw [Set.toFinset_card]
      exact Module.card_eq_pow_finrank (K := k) (V := ↥(↑H : Set (n → k)))
    rw [Finset.cast_card_sdiff subset, cardW, cardH, rankStep]
    simp only [Nat.cast_pow, pow_succ, Nat.cast_mul]
    ring
  by
    rw [← sum_sdiff, ih, sum_congr rfl, (fun t ↦ @sum_comm' _ _ _ _ _ t (t W) ({U | U ≤ W ∧ · ∈
      U})) (fun U ↦ Set.toFinset (U \ ↑(U ⊓ H))) (by simp; tauto),
      sum_congr rfl fun v _ ↦ (sum_nbij'
      (· ⊓ H) (· ⊔ k ∙ v) _ _ _ _ (by tauto)).trans
        (ih ▸ mul_sum _ _ (-X / (Nat.card k - 1))).symm]
      <;> intros <;> simp_all [(disjoint_span_singleton_of_notMem _).symm.eq_bot,
      l.trans', -Submodule.coe_inf,
      prod_range_succ, heckePolyCoeff, Nat.choose, fun U a b ↦ have ⟨_, c⟩ := Set.not_subset.1 b
      m U a c ▸ finrank_sup_span_singleton c.2, congr(finrank k $(inf_of_le_right l)),
      sup_inf_assoc_of_le, ↓@card_eq_pow_finrank k (Set.Elem _), cast_card_sdiff,
      Submodule.mem_sup_right, subset_iff] <;> field [Fintype.one_lt_card.ne']

/-- Every ideal of the ring of integers of a number field has a positive power that is
principal. -/
lemma exists_ideal_pow_eq_span_singleton {F} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ∃ n ≠ 0,
  ∃ y, I ^ n = .span {y} := ⟨_, by simp, by_cases (fun h ↦ ((ClassGroup.mk0_eq_one_iff _).1
  ((map_pow _ ⟨I, h⟩ _).trans pow_card_eq_one)).principal) fun _ ↦ ⟨0, by simp_all⟩⟩

/-- If w is an ideal of norm > 1 in the ring of integers of a number field K and r > 0, some
power of w is generated by a non-unit a with 1/|σ(a)| < r for every complex embedding σ. -/
lemma exists_pow_eq_span_inv_lt {w r} (h : 1 < absNorm w) (r0 : 0 < r) : ∃ a :
    𝓞 K, (∃ k, w ^ k = Ideal.span {a}) ∧ ¬IsUnit a ∧ ∀ σ : K →+* ℂ, ‖σ a‖⁻¹ < r := by
  have ⟨R, R0, hR⟩ := (isBounded_normLeOne K).exists_pos_norm_lt
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, norm_eq_sup'_normAtPlace, sup'_lt_iff, mem_univ,
    forall_const, and_imp] at hR
  have ⟨_, c, a, ha⟩ := exists_ideal_pow_eq_span_singleton (w ^ ⌈|R / r| ^ finrank ℚ K⌉₊)
  have hM := (Nat.lt_pow_self (one_lt_pow₀ h c)).trans_eq (by
    rw [pow_right_comm, ← map_pow, ← map_pow, ha])
  have ⟨u, hu⟩ := exists_unit_smul_mem (x := mixedEmbedding K a⁻¹) (by aesop)
  exact ⟨_, ⟨_, by rwa [span_singleton_mul_left_unit u⁻¹.isUnit, pow_mul]⟩, hM.not_ge ∘ by
    simp_all [span_singleton_eq_top.2, ne_of_gt], by simpa [normAtPlace_smul, *, field, abs_of_pos]
    using (hR _ (smul_mem_of_mem hu (div_pos R0 r0).ne') (by simpa [mixedEmbedding.norm_smul, ←
   (coe_norm_int a), Algebra.norm_inv] using mul_inv_le_one_of_le₀ (Nat.ceil_le.1 hM.le)) <| .mk ·)⟩

omit [NumberField K] in
@[simp] lemma FinPlace.mem_comap {w x} : x ∈ (comap f w).asIdeal ↔ .mapRingHom f x ∈ w.asIdeal :=
    .rfl

@[simp] lemma adeleMap_adeleMap [NumberField L] :
    ∀ x, adeleMap g (adeleMap f x) = adeleMap (g.comp f) x :=
  denseRange_algebraMap_finAdele.eq

@[simp] lemma adeleMap_id : ∀ x, adeleMap (.id K) x = x := denseRange_algebraMap_finAdele.eq

omit [NumberField K] in
lemma FinPlace.comap_surjective : (comap f).Surjective := fun ⟨p, _, _⟩ ↦ let := f.toAlgebra
        p.nonempty_primesOver (S := 𝓞 L).elim fun ⟨P, i, ⟨_⟩⟩ ↦ ⟨⟨P, i, by bound⟩, by aesop⟩

lemma FinPlace.exists_gal_comap_eq [Algebra K M] [IsGalois K M] (h : u.below K = v.below K) : ∃ g :
    Gal(M/K), u.comap g = v := (IsGaloisGroup.isInvariant.exists_smul_of_under_eq (𝓞 K) _ Gal(M/K) _
    u.asIdeal congr($(h).asIdeal).symm).imp fun g e ↦ by ext; apply e ▸ smul_mem_pointwise_smul_iff

@[simp] lemma adeleMap_mem_Ohat [NumberField L] {x} : adeleMap f x ∈ Ô L ↔ x ∈ Ô K := by
  simp [mem_Ô, adeleMap_apply, (FinPlace.comap_surjective f).forall]

variable [NumberField L]

variable [Algebra K L] {ι} [Fintype ι] (b : Basis ι K L) (f : M →+* L) {σ : Gal(L/K)}

lemma star_eq_adeleMap [IsCMField K] x : star x = adeleMap (starRingEnd K) x := rfl

lemma below_star [IsCMField K] [IsCMField L] (u : FinPlace L) : (star u).below K =
  star (u.below K) := by
  ext
  simp only [FinPlace.mem_comap, mem_star_place]
  congr!
  ext
  simp [map_star_CM]

lemma adeleMap_star [IsCMField M] [IsCMField L] : ∀ x, adeleMap f (star x) = star (adeleMap f x) :=
  denseRange_algebraMap_finAdele.eq (by simp [map_star_CM])

lemma adeleMap_injective : (⇑(adeleMap f)).Injective := .of_ker _
    (by simp [DFunLike.ext_iff, adeleMap_apply, (FinPlace.comap_surjective f).forall])

noncomputable instance (priority := low) adeleAlgebra : Algebra (𝔸f K) (𝔸f L) :=
  (finAdeleIncl ..).toAlgebra

@[local simp] lemma algebraMap_eq_finAdeleIncl : algebraMap .. = finAdeleIncl K L := rfl

/-- For a finite basis b of L over K, the linear map sending a family (a_i) of finite adeles of
K to the finite adele ∑ a_i b_i of L. -/
noncomputable abbrev adeleCombination := Fintype.linearCombination (𝔸f K) ((↑) ∘ b : _ → 𝔸f L)

lemma adeleCombination_repr x : adeleCombination b (Pi.map (fun _ ↦ (↑)) (b.repr x)) = x := .trans
    (by simp [Algebra.smul_def, Fintype.linearCombination]) congr($(b.sum_repr x))

attribute [local instance] IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  rightUniformSpace isUniformAddGroup_of_addCommGroup

/-- Base change of finite adeles: for a K-basis b of L, (a_i) ↦ ∑ a_i b_i is a homeomorphism onto 𝔸f
L. -/
lemma isHomeomorph_adeleCombination : IsHomeomorph (adeleCombination b) :=
  have hc : Continuous (adeleCombination b) := continuous_finsetSum _ fun _ _ ↦
    .mul_const (by fun_prop) _
  have h := isInducing_iff_nhds_zero.2 ((hc.tendsto' _ _ (by simp)).le_comap.antisymm
    (nhds_pi.substr (Filter.le_pi.2 fun i ↦ (closed_nhds_basis _).tendsto_right_iff.2 fun U k ↦
    (mem_nhds_zero_finAdele_iff.1 k.1).rec fun N h ↦ ⟨_, (isOpen_Ô.preimage (continuous_mul_const
    _)).mem_nhds (by simp), isClosed_property (.piMap fun _ ↦ denseRange_algebraMap_finAdele)
    (isClosed_imp (isOpen_Ô.preimage (hc.mul_const ↑(b.traceDual i / N)))
    (k.2.preimage (by fun_prop))) (b.equivFun.forall_congr_right.1 fun x e ↦ by
    simp_all [adeleCombination_repr, ← map_mul, ← nsmul_eq_mul]
    simpa [↓← map_nsmul, mul_div, ← traceForm_apply, ← Basis.traceDual_repr_apply, *] using
      h.2 _ (algebraMap_mem_Ô.2 (isIntegral_trace e)))⟩)))
  isHomeomorph_iff_isEmbedding_surjective.2 ⟨h.isEmbedding,
    isClosed_property denseRange_algebraMap_finAdele (AddMonoidHom.isUniformInducing_of_isInducing
    h).isComplete_range.isClosed (⟨_, adeleCombination_repr b ·⟩)⟩

/-- A finite basis of L over K, viewed as a basis of the finite adeles of L over the finite
adeles of K. -/
noncomputable def adeleBasis :=
  Basis.ofEquivFun (.symm (.ofBijective _ (isHomeomorph_adeleCombination b).bijective))

/-- Galois descent for finite adeles: if L/K is Galois, a finite adele y of L comes from a
finite adele of K exactly when every σ in Gal(L/K) fixes y. -/
lemma mem_range_finAdeleIncl_iff [IsGalois K L] {y} : y ∈ (finAdeleIncl K L).range ↔ ∀ σ : Gal(L/K),
  adeleMap σ y = y := by
  have (σ : Gal(L/K)) := by simpa using σ.toAlgHom.comp_algebraMap
  obtain ⟨c, hc⟩ := trace_surjective K L 1
  use by aesop,
      fun h ↦ ((isHomeomorph_adeleCombination (finBasis ..)).bijective.2 (c • y)).imp' (∑ i, trace
    K L _ • · i) fun a ha ↦ by simpa [← map_sum _, sum_comm, ← mul_sum, Algebra.smul_def, commutes,
    ← trace_eq_sum_automorphisms, Fintype.linearCombination, *] using
    congr(∑ σ : Gal(L/K), adeleMap σ.toRingHom $ha)

omit [NumberField K]

lemma adeleMap_gal_pow i : adeleMap (σ : L →+* L) ^ i = adeleMap ↑(σ ^ i) := by
  induction i with aesop (add simp [pow_add, AlgEquiv.aut_one])

/-- Hilbert's Theorem 90 for finite ideles: if σ ∈ Gal(L/K) has finite order n and a finite
adele u of L has ∏_{i<n} σ^i(u) = 1, then u·σ(c) = c for some invertible finite adele c. -/
lemma hilbert90_finite_idele {u : 𝔸f L} [NumberField K] (hu : ∏ i ∈ .range (orderOf σ),
  adeleMap (σ ^ i) u = (1 : 𝔸f L)) : ∃ c, IsUnit c ∧ u * adeleMap σ c = c := by
  let endomorphism : 𝔸f L →ₛₗ[(σ : L →+* L)] 𝔸f L := by
    refine ⟨⟨fun x ↦ u * adeleMap σ x, fun x y ↦ by rw [map_add, mul_add]⟩, ?_⟩
    intro a x
    change u * adeleMap σ.toRingHom (algebraMap L (𝔸f L) a * x) =
      algebraMap L (𝔸f L) (σ.toRingHom a) * (u * adeleMap σ.toRingHom x)
    rw [map_mul, adeleMap_algebraMap, mul_left_comm]
  have periodic : ∀ x, endomorphism^[orderOf σ] x = x := by
    intro x
    change (fun y : 𝔸f L ↦ u * adeleMap σ y)^[orderOf σ] x = x
    rw [iterate_mul_apply]
    simp only [adeleMap_gal_pow, hu, pow_orderOf_eq_one, AlgEquiv.aut_one, one_mul]
    exact adeleMap_id x
  obtain ⟨r, hr, k⟩ := (isTameAtLevel_gal σ).exists_smul_mem_span_fixedPoints
    endomorphism periodic (⊥ : Ideal L) one_ne_zero
  have r_ne_zero : r ≠ 0 := by
    intro zero
    exact hr (zero.symm ▸ Ideal.zero_mem _)
  have covered : (1 : 𝔸f L) ∈ Submodule.span L (Function.fixedPoints endomorphism) := by
    simpa only [smul_smul, mul_inv_cancel₀ r_ne_zero, one_smul] using k (r⁻¹ • (1 : 𝔸f L))
  let candidates : Submodule L (𝔸f L) :=
    { carrier := {x | ∃ c, c ∣ x ∧ endomorphism c = c}
      zero_mem' := ⟨0, dvd_rfl, map_zero endomorphism⟩
      smul_mem' := fun s _ ⟨c, divides, fixed⟩ ↦ ⟨c, dvd_smul_of_dvd s divides, fixed⟩
      add_mem' := by
        rintro a b ⟨c, hc, C⟩ ⟨d, hd, D⟩
        let combined := d + idem {w | Valued.v (d w) ≤ Valued.v (c w)} * (c - d)
        refine ⟨combined, dvd_add (.trans ?_ hc) (.trans ?_ hd), DFunLike.ext _ _ ?_⟩
        any_goals apply (exists_eq_mul_iff_v_le.2 _).imp (by tauto)
        all_goals
          change (u * adeleMap σ c = c) at C
          change (u * adeleMap σ d = d) at D
          intro w
          simp [combined, endomorphism, idem_apply, apply_ite, adeleMap_apply, ← congr($C w),
            ← congr($D w), v_locMap_eq_of_surjective (σ : L →+* L) _ σ.surjective]
        all_goals grind [mul_le_mul_iff_right₀, Valuation.pos_iff] }
  have containsFixed : Function.fixedPoints endomorphism ⊆ candidates :=
    fun c fixed ↦ ⟨c, dvd_rfl, fixed⟩
  obtain ⟨c, dividesOne, fixed⟩ := Submodule.span_le.2 containsFixed covered
  exact ⟨c, isUnit_of_dvd_one dividesOne, fixed⟩


end GRH
