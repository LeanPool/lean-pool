/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.NumberTheory.UpsilonValues
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Reduction.FirstMinimum
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.Global.NormTheorems

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
(known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).

This file: Class field theory of a CM extension: real ideles modulo norms, signs, splitting
character. -/

@[expose] public section

namespace GRH

open NumberField InfinitePlace  Complex ComplexOrder Finset QZChar IsCMField IsTotallyReal
  SplittingChar Units Algebra FinPlace Function
section

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

@[local simp] lemma finAdeleIncl_adeleNorm_eq_mul_star : ∀ y, finAdeleIncl (maximalRealSubfield L) L
  (adeleNorm _ _ y) = y * star y := denseRange_algebraMap_finAdele.eq
  (by simp [norm_maximalRealSubfield_eq_mul_star, Subfield.algebraMap_ofSubfield])

end

attribute [local simp] finAdeleIncl_adeleNorm_eq_mul_star

variable {L : Type} [Field L] [CMType L]

lemma bijective_cmType_restrict : (Φ · |>.comp (maximalRealSubfield L).subtype).Bijective :=
  .of_comp_left (by simpa only [comp_def, ← comap_mk, mk_Φ] using! (equivInfinitePlace L).bijective)
  (LeftInverse.injective (embedding_mk_eq_of_isReal <| complexEmbedding_isReal ·))

private lemma realIdele_eq_principalIdele_mul_adeleNorm
    (b : (𝔸f (maximalRealSubfield L))ˣ) {s : InfinitePlace L → ℤˣ} (hs : univ.prod s = 1) :
    ∃ (x : (maximalRealSubfield L)ˣ) (y : (𝔸f L)ˣ),
      (b = 1 → ∀ φ : L →+* ℂ, 0 < s (mk φ) * φ x.val) ∧
      b = principalIdele x * y.map (adeleNorm (maximalRealSubfield L) L) := by
  let K := maximalRealSubfield L
  algebraize [Ω.fieldEmb L]
  obtain ⟨χ, _⟩ := exists_char_of_isCyclic (K := K) (isQuadraticExtension L).isCyclic
  let f := (abelianLift χ).comp (artinMap _)
  have S b : f (principalIdele b) = 1 ↔ 0 < ∏ w, Φ w b.val.val :=
    ((RingHom.equivRatAlgHom ..).bijective.comp bijective_cmType_restrict).prod_comp
    (· b.val) ▸ by simp [char_artinMap_principalIdele_eq_one_iff fun c h e ↦
    h.false_of_isTotallyComplex (c := (⟨c, e⟩ : ker χ)), f, lt_def, ← norm_eq_prod_embeddings]
  let r := ite (f b = 1) s (Pi.mulSingle Classical.ofNonempty (-1))
  have ⟨y, hy⟩ := denseRange_Φ.exists_mem_open (isOpen_set_pi Set.finite_univ fun w _ ↦
    isOpen_lt continuous_zero (continuous_re.const_mul (r w))) ⟨(r ·), by simp⟩
  have ha φ : 0 < r (mk φ) * φ (trace K L y) := by cases Φ_eq_or φ <;> simpa [K,
    trace_maximalReal_eq_add_star, ← (RingHom.congr_fun ‹_› y), lt_def, field] using hy _
  lift trace K L y to Kˣ using .mk0 _ (by simp [·] at ha) with a
  have ⟨x, z, c⟩ :=
    (char_artinMap_eq_one_iff χ (b / principalIdele a)).1 ((f.ker.mul_mem_iff_of_index_two
    ((isQuadraticExtension L).finrank_eq_two' ▸ index_ker_char_artinMap ..)).2 ∘ by
    unfold r; split <;> simp <;>
    norm_cast <;> simp_all [asymm] <| univ.prod_pos fun w _ ↦ ha (Φ w))
  refine ⟨a * x, z, fun m φ ↦ ?_, ?_⟩
  · simpa [r, m, field] using mul_pos (ha φ)
      (zero_lt_real.2 (c.1 (complexEmbedding_isReal (φ.domRestrict K)).embedding))
  · rw [map_mul, mul_assoc, ← c.2, mul_comm (principalIdele a)]
    simp

/-- L CM. A conjugation-invariant finite idele t is x z zBar, x ∈ L^×, with any signs of product 1
if t = 1. For real a ∈ L^×, a z zBar = 1 forces ∏Φ_w(a) > 0. A splitting character is −1 on
the uniformiser at every w = wBar. -/
lemma exists_eq_principalIdele_mul_norm : (∀ {t}, star t.val = ↑t → ∀ s : InfinitePlace L → ℤˣ, ∏ w,
  s w = 1 → ∃ x z, (t = 1 → ∀ φ, 0 < s (mk φ) * φ x.val) ∧ t = principalIdele x * (z * star z)) ∧
  (∀ a z, star a.val = ↑a → principalIdele (a : Lˣ) * (z * star z) = 1 → 0 < ∏ w, Φ w a.val) ∧
  ∀ [SplittingChar L] (w : FinPlace L), star w = w → υ.atUnif w = -1 := by
  let K := maximalRealSubfield L
  algebraize [Ω.fieldEmb L]
  obtain ⟨χ, _⟩ := exists_char_of_isCyclic (K := K) (isQuadraticExtension L).isCyclic
  have v {P} := by simpa [pair_complexConj_eq_univ] using (forall_mem_insert 1 {complexConj L} P).2
  let f := (abelianLift χ).comp (artinMap _)
  let J := Units.map (finAdeleIncl K L).toMonoidHom
  have N {x z} : J (principalIdele x * z.map (adeleNorm ..)) = principalIdele (x.map K.subtype) *
      (z * star z) := by aesop
  have S b : f (principalIdele b) = 1 ↔ 0 < ∏ w, Φ w b.val.val :=
    ((RingHom.equivRatAlgHom ..).bijective.comp bijective_cmType_restrict).prod_comp
    (· b.val) ▸ by simp [char_artinMap_principalIdele_eq_one_iff fun c h e ↦
    h.false_of_isTotallyComplex (c := (⟨c, e⟩ : ker χ)), f, lt_def, ← norm_eq_prod_embeddings]
  let A := realIdele_eq_principalIdele_mul_adeleNorm (L := L)
  have I := (J.ker_eq_bot (map_injective (adeleMap_injective _))).le
  refine ⟨@fun t c s p ↦ (mem_range_finAdeleIncl_iff.2 (v (adeleMap_id _) c)).elim fun b e ↦
    (ext e : J ((e ▸ t.isUnit :).of_map (algebraMap ..)).unit = t) ▸ (A _ p).elim fun x ⟨y, p⟩ ↦
    ⟨_, _, p.1 ∘ @I _, p.2 ▸ N⟩, fun a z c e ↦
    (S (mk0 ⟨_, mem_maximalRealSubfield_iff_star_eq.2 c⟩ (by simp [Subtype.ext_iff]))).1 (by
    simpa [f] using congrArg f (I (N.trans (by exact ext congr(↑$e))))), fun w c ↦
    by_contra fun k ↦ ((FinPlace.isPlaceOver_placeOver _).split_completely
    (((FinPlace.isPlaceOver_placeOver _).artinAt_trivial_iff_decompGroup_le χ).1 fun x ↦
    (A (locIdele _ x) prod_const_one).elim fun a ⟨y, d⟩ ↦ ?_) w rfl).2 _ (complexConj_ne_one L) c⟩
  rcases upsilon_atUnif_mul_star w,
    (upsilon_eq_atUnif_zpow w (x := (a.map K.subtype).map toAdele.toMonoidHom *
        (finIdeleIncl y * star
    (finIdeleIncl y))) fun u e ↦ by erw [← congr($(N).val u), ← d.2, adeleMap_apply _ rfl,
    locIdele_of_ne (exists_gal_comap_eq ·.symm |>.elim (v e.symm (by bound)))]; simp).symm
  simp_all only [map_mul, MonoidHom.coe_comp, comp_apply, fieldLt, le_bot_iff, fieldEq, val_one,
    Int.cast_one, one_mul, _root_.mul_right_inj, exists_and_left, exists_apply_eq_apply', and_true,
    sq_eq_one_iff, or_false, RingHom.toMonoidHom_eq_coe, val_mul, Units.coe_map,
    MonoidHom.coe_ofClass, Subfield.subtype_apply, MonoidHom.inr_apply, coe_star, Prod.fst_mul,
    Prod.fst_star, star_one, mul_one, Pi.mul_apply, toAdele_apply_fst, Pi.one_apply,
    prod_div_distrib, Prod.snd_mul, toAdele_apply_snd, Prod.snd_star, finAdele_mul_apply,
    IsDedekindDomain.FiniteAdeleRing.algebraMap_apply, finAdele_star_apply,
    IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply,
    Valued.valuedCompletion_apply, WithVal.valued_toVal, v_conjLoc, zpow_neg, one_zpow, inv_one,
    upsilon_toAdele, υ_star, mul_inv_cancel, Circle.coe_one, ← artinMap_locIdele, implies_true, f]
  have normSymbol : f (y.map (adeleNorm K L)) = 1 :=
    (char_artinMap_eq_one_iff χ _).2 ⟨1, y, by intro place; simp, by simp⟩
  change f (principalIdele a) * f (y.map (adeleNorm K L)) = 1
  rw [normSymbol, mul_one]
  apply (S a).2
  have normsPositive : (0 : ℂ) < ∏ w, (‖Φ w a.val.val‖ : ℂ) :=
    Finset.prod_pos fun w _ ↦ by simp
  have value : (∏ w, Φ w a.val.val) / (∏ w, (‖Φ w a.val.val‖ : ℂ)) = 1 := by assumption
  rw [(div_eq_iff normsPositive.ne').1 value, one_mul]
  exact normsPositive

end GRH
