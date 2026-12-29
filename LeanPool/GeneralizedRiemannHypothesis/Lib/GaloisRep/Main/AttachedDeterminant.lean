/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.SumTwoSquares
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.Characters.LocalCharacters
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.Grunwald.Grunwald
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.BaseChange.BaseChangeEigenchar
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.PairSumNegation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `isStep_stepField` adapts `pow_sub_one_dvd_differentIdeal_aux`,
-- `dvd_differentIdeal_of_not_isSeparable` from `Mathlib/RingTheory/DedekindDomain/Different.lean`.

/-! Known result: Grunwald–Wang theorem in prime exponent. It is proved here for prime exponent over
a totally complex field, and the character also agrees with the given one on units at all primes of
degree above one. A CM extension of prime degree with prescribed tame completion at a split place
follows. Source: Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an
effective version, arXiv 1401.0389 (2014).

Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Field cut out by χχ^c is CM of prime degree, with norm-detecting character. CM extension
of prime degree with prescribed tame completion at a split place. Auxiliary quadratic CM extension
containing imaginary quadratic field, split at given places. Local properties descend from the
base-changed form's representation to the original one. Determinant of an attached Galois
representation is the avatar of the twisted central character. -/

@[expose] public section

namespace GRH

section

open NumberField Ideal Algebra ComplexEmbedding Subgroup QZChar QZ FractionalIdeal RingOfIntegers
section
variable {E} [Field E] [EmbeddedNumberField E] [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- The extension of the CM field E inside Ω cut out by the character g ↦ χ(g) + χ(g^c), that
is, the fixed field of its kernel. -/
noncomputable abbrev QZChar.stepField := fixedFieldOf (ker (symmetrise χ))

instance : IsCMField (stepField χ) := by
  refine isCMField_of_forall_exists_conj E fun y ↦ ⟨⟨cmConj y, fun g ↦ ?_⟩, fun φ ↦ ?_⟩
  · have stable : conjGal g.val ∈ ker (symmetrise χ) := by
      have hg : χ.val g.val + χ.val (conjGal g.val) = 0 := g.property
      change χ.val (conjGal g.val) + χ.val (conjGal (conjGal g.val)) = 0
      rwa [conjGal_conjGal, add_comm]
    have fixed : conjGal g.val • (y : Ω) = y := y.property ⟨_, stable⟩
    change g.val • cmConj (y : Ω) = cmConj (y : Ω)
    exact (cmConj_cmConj _).symm.trans (congrArg cmConj fixed)
  · rw [← lift_comp_algebraMap Ω φ]
    let J : Ω →+* ℂ := lift Ω φ
    have restrict : (J.comp cmConj).comp (algebraMap E Ω) = (star J).comp (algebraMap E Ω) := by
      ext x
      change J (cmConj (algebraMap E Ω x)) = star (J (algebraMap E Ω x))
      rw [cmConj_algebraMap]
      exact map_star_complex (J.comp (algebraMap E Ω)) x
    obtain ⟨g, relation⟩ : ∃ g : Gal(Ω/E), ∀ x : Ω, J (cmConj (g x)) = star (J x) :=
      exists_smul_emb_eq _ (J.comp cmConj) (star J) restrict
    have inv : conjGal g * g = 1 := by
      ext x
      apply J.injective
      change J (cmConj (g (cmConj (g x)))) = J x
      rw [relation, relation, star_star]
    have stable : g ∈ ker (symmetrise χ) := map_mul_eq_one (toHom χ) (mul_eq_one_symm inv)
    have fixed : g (y : Ω) = y := y.property ⟨_, stable⟩
    exact (congrArg (J ∘ cmConj) fixed).symm.trans (relation y)

end

open InfinitePlace in noncomputable instance {E} [Field E] [EmbeddedNumberField E] [CMType E]
    (χ : QZChar Gal(Ω/E)) : CMOver E (stepField χ) where
  Φ u := let e := u.embedding
    ite (e.comp (algebraMap ..) = Φ (u.comap (algebraMap E _))) e (star e)
  mk_Φ := by aesop
  mem_type_iff := by grind [embedding_mk_eq, Φ_eq_or, comap_mk, conjugate_comp, star_star]

variable {E} [Field E] [EmbeddedNumberField E] [IsCMField E] (χ : QZChar Gal(Ω/E))

instance [h : StablyUnram E] : StablyUnram (stepField χ) :=
  ⟨_, h.exists_primitive_root.choose_spec.map_of_injective (algebraMap ..).injective⟩

/-- Let E' be the field cut out by g ↦ χ(g) + χ(g^c) and u a prime of E'. If this character
kills the inertia groups above the prime of E below u, then u does not divide the different
of E' over E. -/
lemma QZChar.not_dvd_differentIdeal_stepField {u : FinPlace (stepField χ)} (h :
  ∀ {A : ClosurePlace}, IsPlaceOver A (u.below E) → inertiaGroup _ A ≤ ker (symmetrise χ)) :
  ¬u.asIdeal ∣ differentIdeal (𝓞 E) _ := not_dvd_differentIdeal_iff.2 <|
  ramificationIdx_eq_one_iff.1 ((u.isPlaceOver_placeOver.isPlaceOver_below.ramification_in_tower _
  u.isPlaceOver_placeOver).2.1 (h u.isPlaceOver_placeOver.isPlaceOver_below))

/-- Let E be stably unramified CM, p prime, pχ = 0, and ξ(g) = χ(g) + χ(g^c) non-zero and
unramified above p. Then the field of ξ has degree p over E and forms a step (`IsStep`)
with the character exp(2πi χ∘Art). -/
lemma isStep_stepField [StablyUnram E] {p} (hp : Nat.Prime p) (h : p • χ = 0) {g₀} (h₀ :
  (symmetrise χ).val g₀ ≠ 0) (ht : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u →
  ↑p ∈ u.asIdeal →
  inertiaGroup _ A ≤ ker (symmetrise χ)) :
  IsStep (stepField χ) (ideleChar χ) ∧ Module.finrank E (stepField χ) = p := have := Fact.mk hp
  (iff_and_self.2 fun | rfl => ⟨isOpen_mono (expUnit.ker.ker_le_comap _)
    (continuous_iff_isOpen_ker.1 continuous_artinMap χ), by simp [artinMap_principalIdele,
    isTotallyPositive_of_isTotallyComplex], by simp [isTotallyPositive_of_isTotallyComplex,
    ← abelianLift_symmetrise, char_artinMap_eq_one_iff (symmetrise χ), expUnit_eq_one_iff],
    ((eq_top_iff_one _).1 ((IsDedekindDomain.HeightOneSpectrum.ideal_ne_top_iff_exists
    (not_isField E) (intTrace ..).range).not_right.2 fun ⟨u, hI⟩ ↦ by
    obtain ⟨n, P, ⟨⟩⟩ := coeIdeal_ne_zero (K := E).2 u.ne_bot,
      FinPlace.comap_surjective (algebraMap E (stepField χ)) u
    refine not_dvd_differentIdeal_stepField χ (ht · (hI ⟨1, ext ?_⟩)) <| dvd_iff_le.2 <|
      (differentialIdeal_le_iff (L := stepField χ)
      ?_).2 fun _ ⟨x, hx⟩ ↦ coeToSubmodule_one.le <|
        (div_self n).le <| (mem_div_iff_of_ne_zero n).2 fun
      | _, ⟨a, ha, rfl⟩ => ((mem_inv_iff ?_).1 hx.1 _ ⟨_, ha, rfl⟩).rec fun z _ ↦ ⟨_, hI ⟨z, rfl⟩,
      ?_⟩ <;> simp_all [algebraMap_intTrace (L := stepField χ), algebraMap_eq_smul_one, trace_apply,
      map_one, P.ne_bot])).imp (by simp [← algebraMap_intTrace (A := 𝓞 E)])⟩).1 (by
    rw [finrank_fixedFieldOf, eq_comm, ← hp.dvd_iff_eq (h₀ <| index_eq_one.1 · |>.ge ⟨⟩), index_ker]
    have le : (toHom (symmetrise χ)).range ≤ (ofZMod p).toMultiplicative.range := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨a, ha⟩ := exists_ofZMod (n := p) (a := χ.val g + χ.val (conjGal g))
        (χ.property.2 .. ▸ congr($(h).val _))
      exact ⟨a, ha⟩
    exact (card_dvd_of_le le).trans ((card_range_dvd (ofZMod p).toMultiplicative).trans
      ((Nat.card_congr Multiplicative.toAdd).trans p.card_zmod).dvd))

/-- Grunwald: for E with Weil data, w split and χ ≠ 1 a tame character of E_w^× killed by the
prime p, some ν trivial at w gives a degree-p step E' with Weil data and one place above w,
split, where ννᶜ corresponds to χ at w.

Known result: Grunwald–Wang theorem in prime exponent. -/
lemma exists_step_of_local_char {E} [Field E] [EmbeddedNumberField E] [CMType E] {w :
  FinPlace E} {A : ClosurePlace} [WeilData E] {p} (hw : w.IsSplit) (hA : IsPlaceOver A w) (hp :
  p.Prime) (χ : _ →* _) {x₀} (h₁ : χ x₀ ≠ 1) (hχ : ∀ x, χ x ^ p = 1) (ht : ∀ x, Valued.v x.val = 1 →
  χ (x ^ (w.q - 1)) = 1) : ∃ ν : QZChar Gal(Ω/E), let E' := QZChar.stepField ν; ∃ (u : FinPlace E')
    (_ : WeilData E'), IsStep E' (QZChar.ideleChar ν) ∧ Module.finrank E E' = p ∧ u.IsSplit ∧ (∀ u',
    u'.below E = w ↔ u' = u) ∧ IsPlaceOver A u ∧ (∀ x, QZChar.abelianLift ν (artinAt _ w x) = 1) ∧
    ∀ x, QZChar.abelianLift (QZChar.symmetrise ν) (artinAt _ w x) = χ x := by
  obtain ⟨_, ν, hν, h⟩ := Fact.mk hp, grunwald hp (((@finite_natCast_mem _ _ _ _ ⟨hp.ne_zero⟩
    ).insert w).insert (star w)) (.mk' (χ ∘ ideleAt w ∘ star) (by simp)) (isOpen_of_forall_pow_mem
    hp.ne_zero (T := χ.ker) (by simpa)).preimage_of_continuous (by tauto)
  replace ht (h : ↑p ∈ w.asIdeal) x e := by
    have divides : p ∣ w.q := (w.natCast_mem_iff_dvd h).1 w.asIdeal.absNorm_mem
    have coprime : Nat.Coprime p (w.q - 1) :=
      ((Nat.coprime_self_sub_right w.q_bounds.2.2.1).2
        (Nat.coprime_one_right _)).of_dvd_left divides
    exact (pow_eq_one_iff_of_coprime coprime).1 ⟨hχ _, map_pow χ .. ▸ ht x e⟩
  have h₆ := by simpa [star_locIdele, hw.symm] using h w
  have h₅ x := by simpa [*, star_locIdele (v := w) x ▸ h ..] using
    QZChar.abelianLift_symmetrise ν (locIdele w x)
  replace h {A u} (hA : IsPlaceOver A u) (a : star u = u ∨ ↑p ∈ u.asIdeal) :=
    (hA.artinAt_units_trivial_iff_unramified (QZChar.symmetrise ν)).1 fun x b ↦ by_cases (by aesop)
    fun _ : w ≠ u ↦ by by_cases w = star u <;> subst_eqs <;> cases a <;> simp_all [star_locIdele,
    mt isSplit_of_q_prime, ← artinMap_locIdele, QZChar.abelianLift_symmetrise]
  obtain ⟨⟨_, hg₀, e₀⟩, u, _, ⟨⟩⟩ := (hA.range_abelianLift_artinAt _).le ⟨_, h₅ x₀⟩,
    hA.exists_above (L := QZChar.stepField ν)
  obtain ⟨_, ⟨⟩⟩ := isStep_stepField ν hp hν (e₀ ▸ h₁) (h · ∘ .inr)
  simp [← hA.ncard_above_mul_relIndex (QZChar.ker (QZChar.symmetrise ν)), Nat.prime_mul_iff,
    Set.ext_iff, LE.le] at hp hg₀
  use ν, u, (nonempty_weilData_of_unramified fun v e ↦
    QZChar.not_dvd_differentIdeal_stepField _ (h · ?_)).some <;> grind [below_star]

open IsDedekindDomain HeightOneSpectrum Nat ZMod GRH.decompGroup QuadField algebraMap

attribute [local simp] QZChar.comap mul_mem_right mul_mem_left two_smul neg_eq_self NeZero.ne

private lemma half_add_half : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 := by
  rw [← two_nsmul, ← QZ.addOrderOf_mk_inv two_pos]
  exact addOrderOf_nsmul_eq_zero _

private lemma half_ne_zero : QZ.mk 2⁻¹ ≠ 0 := by
  intro h
  have order := QZ.addOrderOf_mk_inv two_pos
  simp [h] at order

private noncomputable def quadraticRootCharacter {E : Type} [Field E] [EmbeddedNumberField E]
    (b : Ω) (sign : ∀ g : Gal(Ω/E), g b = b ∨ g b = -b) : QZChar Gal(Ω/E) :=
  ⟨_, ((isLocallyConstant_smul b).comp (if · = b then 0 else .mk 2⁻¹)).continuous,
    fun g h ↦ by
      rcases sign g with hg | hg <;> rcases sign h with hh | hh <;> by_cases zero : b = 0 <;>
        simp [hg, hh, zero, half_add_half]⟩

private lemma symmetrise_quadraticRootCharacter {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] (b : Ω) (sign : ∀ g : Gal(Ω/E), g b = b ∨ g b = -b)
    (otherSign : ∀ g : Gal(Ω/E), g (cmConj b) = cmConj b ∨ g (cmConj b) = -cmConj b)
    (hb : b ≠ 0) {a : E} (ha : a ≠ 0) (g : Gal(Ω/E)) :
    (symmetrise (quadraticRootCharacter b sign)).val g = 0 ↔
      g ((a : Ω) * b * cmConj b) = (a : Ω) * b * cmConj b := by
  have ha' : (a : Ω) ≠ 0 := (_root_.map_ne_zero (algebraMap E Ω)).2 ha
  have conjugated : (conjGal g) b = cmConj (g (cmConj b)) := rfl
  change ((if g b = b then 0 else QZ.mk 2⁻¹) +
    (if (conjGal g) b = b then 0 else QZ.mk 2⁻¹) = 0) ↔ _
  rw [conjugated]
  rcases sign g with hg | hg <;> rcases otherSign g with hc | hc <;>
    simp [hg, hc, hb, ha', half_add_half, half_ne_zero]

private lemma quadraticRootCharacter_value {E : Type} [Field E] [EmbeddedNumberField E]
    (b : Ω) (sign : ∀ g : Gal(Ω/E), g b = b ∨ g b = -b) (g : Gal(Ω/E)) :
    (quadraticRootCharacter b sign).val g = 0 ∨
      (quadraticRootCharacter b sign).val g = QZ.mk 2⁻¹ := by
  by_cases h : g b = b
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)

private lemma quadraticCharacter_kernel_product {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] (χ : QZChar Gal(Ω/E))
    (value : ∀ g, χ.val g = 0 ∨ χ.val g = QZ.mk 2⁻¹) (g σ : Gal(Ω/E))
    (nontrivial : (symmetrise χ).val σ ≠ 0) :
    ∃ i j : Fin 2, g * (σ ^ (i : ℕ) * conjGal σ ^ (j : ℕ)) ∈ ker (symmetrise χ) ⊓ ker χ := by
  have add (x y : Gal(Ω/E)) : χ.val (x * y) = χ.val x + χ.val y :=
    congrArg Multiplicative.toAdd ((toHom χ).map_mul x y)
  let Q (x : Gal(Ω/E)) := χ.val x = 0 ∧ χ.val (conjGal x) = 0
  have mem {x : Gal(Ω/E)} (h : Q x) : x ∈ ker (symmetrise χ) ⊓ ker χ := by
    change (χ.val x + χ.val (conjGal x) = 0) ∧ χ.val x = 0
    exact ⟨by rw [h.1, h.2, add_zero], h.1⟩
  change χ.val σ + χ.val (conjGal σ) ≠ 0 at nontrivial
  rcases value σ with hσ | hσ <;> rcases value (conjGal σ) with hσc | hσc
  · exact (nontrivial (by rw [hσ, hσc, add_zero])).elim
  · rcases value g with hg | hg <;> rcases value (conjGal g) with hgc | hgc
    · exact ⟨0, 0, mem (by simpa using And.intro hg hgc)⟩
    · exact ⟨1, 0, mem (by simp [Q, add, hg, hgc, hσ, hσc, half_add_half])⟩
    · exact ⟨0, 1, mem (by simp [Q, add, hg, hgc, hσ, hσc, half_add_half])⟩
    · exact ⟨1, 1, mem (by simp [Q, add, hg, hgc, hσ, hσc, half_add_half])⟩
  · rcases value g with hg | hg <;> rcases value (conjGal g) with hgc | hgc
    · exact ⟨0, 0, mem (by simpa using And.intro hg hgc)⟩
    · exact ⟨0, 1, mem (by simp [Q, add, hg, hgc, hσ, hσc, half_add_half])⟩
    · exact ⟨1, 0, mem (by simp [Q, add, hg, hgc, hσ, hσc, half_add_half])⟩
    · exact ⟨1, 1, mem (by simp [Q, add, hg, hgc, hσ, hσc, half_add_half])⟩
  · exact (nontrivial (by rw [hσ, hσc, half_add_half])).elim

private lemma quadraticCharacter_kernel_generated_at {E : Type} [Field E]
    [EmbeddedNumberField E] [IsCMField E] (χ : QZChar Gal(Ω/E))
    (value : ∀ g, χ.val g = 0 ∨ χ.val g = QZ.mk 2⁻¹) {A : ClosurePlace}
    {P : FinPlace E} (a : IsPlaceOver A P) {n : ℕ} (hP : (n : 𝓞 E) ∉ P.asIdeal)
    (σ : Gal(Ω/E)) (inertial : σ ∈ inertiaGroup Gal(Ω/E) A)
    (nontrivial : (symmetrise χ).val σ ≠ 0) :
    ∀ H : Subgroup Gal(Ω/E), inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ P.q} ⊆ H →
      ∀ g, ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ := by
  intro H hH g
  have first : σ ∈ H := hH ⟨P, ⟨hP, le_rfl⟩, A, a, inertial⟩
  have second : conjGal σ ∈ H := hH ⟨star P, ⟨by simpa using hP, by rw [q_star]⟩,
    conjPlace A, a.conjPlace_star, inertial.conjPlace_conjGal⟩
  obtain ⟨i, j, fixed⟩ := quadraticCharacter_kernel_product χ value g σ nontrivial
  exact ⟨σ ^ (i : ℕ) * conjGal σ ^ (j : ℕ), mul_mem (pow_mem first _) (pow_mem second _), fixed⟩

private lemma quadratic_step_local_congruence {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] [LinearOrder (FinPlace E)] {n k D : ℕ} {s α i ω : 𝓞 E}
    (hω : ω + star ω = 1 ∧ ω * star ω = 2)
    (hs : ∀ w : {v : FinPlace E | ↑n ∈ v.asIdeal},
      s - (if star w.val < w.val then α else 1) ∈ w.val.asIdeal ^ k)
    (N : ∀ {w : FinPlace E}, 2 * n.cast ∈ w.asIdeal → ↑(D + 1) ∈ w.asIdeal ^ k)
    (hk : k ≠ 0) (hi : i * i = -1) (hα : α * star α = D) {w : FinPlace E}
    (h : ↑n ∈ asIdeal w) : let t := ite (s = 0) 1 (s * star s)
    1 - α * t * ite (w < star w) i (star α) ^ 2 ∈ w.asIdeal ^ k ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal := by
  intro t
  let π := Ideal.Quotient.mk (w.asIdeal ^ k)
  have idealLe : w.asIdeal ^ k ≤ w.asIdeal := Ideal.pow_le_self hk
  have normCong := N (w := w) (w.asIdeal.mul_mem_left 2 h)
  have oneNonzero : (1 : 𝓞 E ⧸ w.asIdeal ^ k) ≠ 0 := fun e ↦
    one_notMem w.asIdeal (idealLe (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using e)))
  have normEq : π α * π (star α) = -1 := by
    rw [← map_mul, hα, ← add_eq_zero_iff_eq_neg, ← map_one π, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (by exact_mod_cast normCong)
  have leftCong : π s = π (if star w < w then α else 1) := by
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hs ⟨w, h⟩)
  have rightCong : π (star s) = π (if w < star w then star α else 1) := by
    have H := le_comap_pow _ k (hs ⟨star w, by simpa⟩)
    rw [← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.2
    change star (s - _) ∈ w.asIdeal ^ k at H
    simpa [star_sub, apply_ite] using H
  have αNonzero : π α ≠ 0 := fun e ↦ by
    rw [e, zero_mul] at normEq
    exact (neg_ne_zero.mpr oneNonzero) normEq.symm
  have sNonzero : s ≠ 0 := fun e ↦ by
    rw [e, map_zero] at leftCong
    split_ifs at leftCong with h'
    · exact αNonzero leftCong.symm
    · exact oneNonzero (by simpa using leftCong.symm)
  have tCong : π t = π s * π (star s) := by
    simp [t, sNonzero]
  rcases lt_trichotomy w (star w) with forward | same | backward
  · apply Or.inl
    apply Ideal.Quotient.eq_zero_iff_mem.1
    rw [map_sub, map_one, sub_eq_zero, ite_eq_left forward, map_mul, map_mul, tCong,
      leftCong, rightCong, ite_eq_right forward.asymm, ite_eq_left forward, map_one, one_mul]
    have iSquare : π i ^ 2 = -1 := by rw [← map_pow, pow_two, hi, map_neg, map_one]
    change 1 = (π α * π (star α)) * (π i) ^ 2
    rw [normEq, iSquare]
    ring
  · have twoUnit : (2 : 𝓞 E) ∉ w.asIdeal := fun two ↦ by
      have prod : ω * star ω ∈ w.asIdeal := hω.2 ▸ two
      have stable {x : 𝓞 E} (hx : x ∈ w.asIdeal) : star x ∈ w.asIdeal :=
        mem_star_place.1 (by rwa [← same])
      rcases w.isPrime.mem_or_mem' prod with left | right
      · exact one_notMem w.asIdeal (hω.1 ▸ w.asIdeal.add_mem left (stable left))
      · exact one_notMem w.asIdeal (hω.1 ▸ w.asIdeal.add_mem (by simpa using stable right) right)
    have αUnit : α ∉ w.asIdeal := fun e ↦ by
      have Dmem : (D : 𝓞 E) ∈ w.asIdeal := hα ▸ w.asIdeal.mul_mem_right (star α) e
      exact one_notMem w.asIdeal (by simpa using w.asIdeal.sub_mem (idealLe normCong) Dmem)
    have tUnit : t ∉ w.asIdeal := fun e ↦ by
      have tOne : π t = 1 := by
        rw [tCong, leftCong, rightCong]
        simp only [← same, lt_irrefl, ite_false, map_one, mul_one]
      have H : t - 1 ∈ w.asIdeal ^ k := Ideal.Quotient.eq_zero_iff_mem.1 (by
        change π (t - 1) = 0
        rw [map_sub, tOne, map_one, sub_self])
      exact one_notMem w.asIdeal (by simpa using w.asIdeal.sub_mem e (idealLe H))
    exact Or.inr ⟨same.symm, fun h ↦ (w.isPrime.mem_or_mem' h).elim αUnit tUnit, twoUnit⟩
  · apply Or.inl
    apply Ideal.Quotient.eq_zero_iff_mem.1
    rw [map_sub, map_one, sub_eq_zero, ite_eq_right backward.asymm, map_mul, map_mul, tCong,
      leftCong, rightCong, ite_eq_left backward, ite_eq_right backward.asymm,
      map_one, mul_one, map_pow]
    calc
      1 = (π α * π (star α)) ^ 2 := by rw [normEq]; ring
      _ = _ := by ring

private lemma fixes_squareRoot_of_congruence {E : Type} [Field E] [EmbeddedNumberField E]
    {A : ClosurePlace} {w : FinPlace E} {g : Gal(Ω/E)} {c : Ω}
    (a : IsPlaceOver A w) (hg : g ∈ decompGroup Gal(Ω/E) A) {x u : 𝓞 E}
    (h : c ^ 2 = ((x : E) : Ω))
    (H : 1 - x * u ^ 2 ∈ w.asIdeal ^ Ideal.absNorm (span {(4 : 𝓞 E)})) : g c = c := by
  have sign := eq_or_eq_neg_of_sq_eq_sq (g c) c (by simp [← map_pow, h])
  refine sign.resolve_right fun e ↦ ?_
  have o (z : Ω) :=
    A.valuation.map_add_le le_rfl (val_smul (σ := g) hg (1 + z * (u : E))).le
  let I := w.asIdeal ^ Ideal.absNorm (span {(4 : 𝓞 E)})
  have fourNotMem : (4 : 𝓞 E) ∉ I := by
    intro member
    have bound := Int.natAbs_le_of_dvd_ne_zero (absNorm_dvd_norm_of_mem member) (by simp)
    have strict : (Algebra.norm ℤ (4 : 𝓞 E)).natAbs < I.absNorm := by
      simp [I, Nat.lt_pow_self]
    exact (not_le_of_gt strict) (by simpa using bound)
  apply fourNotMem
  rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := E)] at *
  grw [← H, ← a.isEquiv.le_iff_le]
  convert mul_le_mul' (o c) (o (-c)) <;> simp [← map_mul, map_ofNat] <;> grind

/-- For E stably unramified, n ≠ 0, some χ gives a step E' ⊃ ℚ(√−D), split above n. With N =
G_{E'} ∩ ker χ: G_E = NH if H contains inertia at all x ∤ n of small norm; at w ∣ n, G_w
fixes E', and χ kills I_w, and G_w if w is split. -/
lemma exists_quadratic_step E [Field E] [EmbeddedNumberField E] [IsCMField E] [StablyUnram E]
  (n : ℕ) (hn : n ≠ 0) : ∃ χ : QZChar Gal(Ω/E), let E' := stepField χ; let U := ker (symmetrise χ)
    let N := U ⊓ ker χ; ∃ D, ∃ (_ : HasQuadSubfield D E'), IsStep E' (ideleChar χ) ∧ (∃ m, ∀ H :
      Subgroup Gal(Ω/E), inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H → ∀ g,
      ∃ h ∈ H,
      g * h ∈ N) ∧ (∀ u : FinPlace E', ↑n ∈ u.asIdeal → IsSplitPrimeToDisc (u.below (QuadField D)))
      ∧
      ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w → ↑n ∈ w.asIdeal →
    decompGroup _ A ≤ U ∧ inertiaGroup _ A ≤ N ∧ (w.IsSplit → decompGroup _ A ≤ N) := by
  let k := Ideal.absNorm (span {(4 : 𝓞 E)})
  let R := 4 * n * (2 * n) ^ k
  have ⟨j, b, O⟩ := @exists_eq_two_pow_mul_odd R (by aesop)
  let C := 1 + b * (2 + 8 * b)
  have ⟨q, g, p, f⟩ := @forall_exists_prime_gt_and_eq_mod R ⟨by aesop⟩ _ (-unitOfCoprime C (by
    cases j <;> simp [*, C, coprime_mul_iff_right, parity_simps]))⁻¹.isUnit
    (C * n * Ideal.absNorm (differentIdeal ℤ (𝓞 E)))
  let D := C * q
  obtain ⟨⟨M, hD⟩, Z, _⟩ := (natCast_eq_zero_iff (D + 1) R).1 (by simp [D, f,
    neg_add_eq_zero]), (eq_zero_of_dvd_of_lt · g), Fact.mk p
  obtain ⟨d, ⟨P, r⟩, ⟨i, ω, hi, _, hω⟩, ⟨⟩, s, t, l⟩ := Fact.mk (by lia : D % 4 = 3),
    FinPlace.exists_natCast_mem E q, ‹StablyUnram E›.exists_i_c₀, exists_wellFoundedLT (FinPlace E),
    @Prime.sq_add_sq q _ (by grind [C.mul_mod q 4])
  simp only [p.dvd_mul, ← P.natCast_mem_iff_dvd r, _root_.mul_eq_zero, NeZero.ne, or_self,
    imp_false, not_or, hn] at Z
  have ⟨α, hα⟩ : ∃ α : 𝓞 E, α * star α = D :=
    ⟨(1 + 2 * b * ω) * (s + t * i), by simp [D, ← l]; grind⟩
  obtain ⟨B, s, hs⟩ := P.isPlaceOver_placeOver,
    @exists_forall_sub_mem_ideal _ _ _ (@finite_natCast_mem _ _ _ _ ⟨hn⟩)
    (·.val.asIdeal ^ k) (fun _ _ ↦ by grind [isCoprime_pow_of_ne]) fun w ↦ ite (star w.val < w) α 1
  have N {w : FinPlace E} (h : 2 * n.cast ∈ w.asIdeal) :
    ↑(D + 1) ∈ w.asIdeal ^ k := by simp [hD, R, pow_mem_pow h]
  let t := ite (s = 0) 1 (s * star s)
  have T {w : FinPlace E} (h : ↑n ∈ asIdeal w) :=
    quadratic_step_local_congruence hω hs N (by simp [k]) hi hα h
  obtain ⟨⟨b, hb⟩, ⟨G, -, U⟩, _⟩ := IsAIC.exists_pow_eq 2 (↑(↑(α * t) : E) : Ω), B.decompGroup_spec
    Gal(Ω/E), by simpa [addOrderOf_eq_prime_iff] using QZ.addOrderOf_mk_inv two_pos
  have S (g : Gal(Ω/E)) {c : Ω} {x : E} (h : c ^ 2 = x) :=
    eq_or_eq_neg_of_sq_eq_sq (g c) c (by simp [← map_pow, h])
  have L {A : ClosurePlace} {w : FinPlace E} {g : Gal(Ω/E)} {c : Ω}
      (a : IsPlaceOver A w) (hg : g ∈ decompGroup Gal(Ω/E) A) {x u : 𝓞 E}
      (h : c ^ 2 = ((x : E) : Ω)) (H : 1 - x * u ^ 2 ∈ w.asIdeal ^ k) : g c = c :=
    fixes_squareRoot_of_congruence a hg h H
  let y := (i / t : E) * b * cmConj b
  have tStar : star t = t := by
    by_cases hs : s = 0 <;> simp [t, hs, star_mul]
  have tStarE : star (t : E) = (t : E) := by exact_mod_cast tStar
  have tNonzero : t ≠ 0 := by
    by_cases hs : s = 0 <;> simp [t, hs]
  have coeffSquare : ((i / t : E) ^ 2) * (α * t : 𝓞 E) * star (α * t : 𝓞 E) =
      ((-D : 𝓞 E) : E) := by
    have iSquare : (i : E) ^ 2 = -1 := by exact_mod_cast (pow_two _).trans hi
    have αNorm : (α : E) * star (α : E) = D := by exact_mod_cast hα
    push_cast
    rw [div_pow, iSquare, star_mul, tStarE]
    have tUnit : (t : E) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast tNonzero)
    calc
      _ = -((α : E) * star (α : E)) * ((t : E) ^ 2 / (t : E) ^ 2) := by ring
      _ = _ := by rw [αNorm, div_self tUnit, mul_one]
  have hy : y ^ 2 = ((-D : 𝓞 E) : E) := by
    simp only [y, mul_pow, ← map_pow, hb, cmConj_algebraMap, ← map_mul]
    exact congrArg (algebraMap E Ω) coeffSquare
  have DNonzero : D ≠ 0 := Nat.mul_ne_zero (by positivity) p.ne_zero
  have yNonzero : y ≠ 0 := fun zero ↦ DNonzero (by simpa [zero] using hy.symm)
  have bNonzero : b ≠ 0 := fun zero ↦ yNonzero (by simp [y, zero])
  let χ := quadraticRootCharacter b (fun g ↦ S g hb)
  have H {g} : (symmetrise χ).val g = 0 ↔ g y = y :=
    symmetrise_quadraticRootCharacter b _ (fun _ ↦ S _ (by
      rw [← map_pow cmConj, hb, cmConj_algebraMap])) bNonzero
      (div_ne_zero (by intro hi0; exact yNonzero (by simp [y, hi0])) (by exact_mod_cast tNonzero)) g
  have Y {A w} a h g m := H.2 (@L A w g _ a m _ 1 hy (by simpa [add_comm] using N h))
  have ⟨σ, I, J⟩ := G.exists_inertia_smul_eq_of_pow_eq (@U (.mk0 _ (by simp)) (B.isUniformiser_iff.2
    (by erw [valuation_of_algebraMap]; simp [D, *, p.ne_zero, -NeZero.ne,
    intValuation_eq_exp_neg_multiplicity, mt dvd_differentIdeal_of_mem_sq (Z.2 <| le_of_dvd
    · (absNorm_mem _)), multiplicity_eq_of_dvd_of_not_dvd (k := 1)]))) two_pos hy (neg_sq y)
  have J := mt H.1 (J.trans_ne (neg_ne_self.2 yNonzero))
  let := (@embOfSqrt D (stepField χ) _ _ ⟨y, (H.1 ·.property)⟩ _ (by ext; simp [*])).toAlgebra
  have values (g : Gal(Ω/E)) : χ.val g = 0 ∨ χ.val g = QZ.mk 2⁻¹ :=
    quadraticRootCharacter_value b (fun g ↦ S g hb) g
  have killed : (2 : ℕ) • χ = 0 := by
    rw [two_nsmul]
    ext g
    change χ.val g + χ.val g = 0
    rcases values g with v | v
    · exact (congrArg₂ (· + ·) v v).trans (add_zero _)
    · exact (congrArg₂ (· + ·) v v).trans half_add_half
  have stepAtTwo {A : ClosurePlace} {w : FinPlace E} (a : IsPlaceOver A w)
      (h : (↑(2 : ℕ) : 𝓞 E) ∈ w.asIdeal) : inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ) := by
    intro g hg
    have hn : (2 : 𝓞 E) * n ∈ w.asIdeal := w.asIdeal.mul_mem_right (n : 𝓞 E) h
    exact Y a hn g hg.1
  let step := isStep_stepField χ prime_two killed J stepAtTwo
  refine ⟨χ, D, {}, step.1, ?_, ?_, ?_⟩
  · have inertial : (σ : Gal(Ω/E)) ∈ inertiaGroup Gal(Ω/E) (placeOver P) := I
    exact ⟨P.q, quadraticCharacter_kernel_generated_at χ values B Z.1.2 σ inertial J⟩
  · intro u h
    refine ((u.below _).isPrime.mem_or_mem' ((c₀_mul_one_sub D).substr ?_)).elim
      (fun _ ↦ ⟨0, ?_, 1, 1, by simp⟩)
      (⟨1, by simpa using neg_mem ·, -1, -1, ?_⟩) <;>
      simp [*, -O, R, mul_assoc]
  · intro A w a l
    have fixed := Y a (w.asIdeal.mul_mem_left 2 l)
    refine ⟨fixed, ?_, ?_⟩
    · intro g i
      refine ⟨fixed _ i.1, ?_⟩
      change (if g b = b then 0 else QZ.mk 2⁻¹) = 0
      apply ite_eq_left
      exact (T l).elim (L a i.1 hb) fun unramifiedCase ↦ inertia_fixes_root_of_unit i
        (a.valuation_natCast_eq_one_iff.2 unramifiedCase.2.2) hb
        (a.valuationVia_eq_one_iff.2 (w.valuation_eq_one_iff_notMem.2 unramifiedCase.2.1))
        (g.commutes ((α * t : 𝓞 E) : E))
    · intro split g hg
      refine ⟨fixed _ hg, ?_⟩
      change (if g b = b then 0 else QZ.mk 2⁻¹) = 0
      exact ite_eq_left (L a hg hb ((T l).resolve_right (by simp [split])))

end

/-- Let f' be a weak base change of the eigenform f to E', cut out by χχᶜ, with attached r'.
Some continuous semisimple ρ on N = G_{E'} ∩ ker χ approximates the Hecke polynomials of f;
any r attached to f inherits finite type, jumps, and on N determinants and killing
polynomials. -/
lemma IsWeakBaseChange.exists_attached_descent {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E n M M'} [Field E]
  [CMType E] [EmbeddedNumberField E] [Fintype n] {χ : QZChar Gal(Ω/E)} {f : _ → M → ℂ} {f' :
  Gf (QZChar.stepField χ) n → M' → ℂ} {S P P'} {r' : GalRep ℓ _ n} (hs : IsWeakBaseChange
  (QZChar.ideleChar χ) S f f') (hr' : Attached P' r') (he' : IsEigenform f' P') (he : IsEigenform f
  P) : let L := QZChar.stepField χ; let N := QZChar.ker (QZChar.symmetrise χ) ⊓ QZChar.ker χ
    let i : N →* _ := L.fixingSubgroupEquiv.toMonoidHom.comp (Subgroup.inclusion (id fun s h ↦
      (·.property ⟨s, h.1⟩))); N.IsOpen ∧ (∀ {r : GalRep ℓ E n}, Attached P r → ∀ A,
          (IsFiniteTypeAt r' A →
    IsFiniteTypeAt r A) ∧ (∀ {κ} m, HasJumpsAt r' A (jumps κ.baseChange m) → HasJumpsAt r A
      (jumps κ m)) ∧ ∀ s, (r s.val).val.det = (r' (i s)).val.det ∧ ∀ Q, PolyKillsAt r' A (i s) Q →
      PolyKillsAt r A s Q) ∧ ∃ ρ : N →* _, Attached P ρ (·.val) ∧ ∀ s, ρ s = r' (i s) := by
  intro L N i
  obtain ⟨hφ, o⟩ := isOpenEmbedding_galois_restrict (Γ' := Gal(Ω/L))
    (AlgEquiv.restrictScalarsHom E) (by simp), (QZChar.isOpen_ker _).inter (QZChar.isOpen_ker χ)
  refine (fun c ↦ ⟨o, fun h A ↦ ?_, r'.comp i, c, by simp⟩) ⟨hr'.1.comp (hφ.continuous_iff.2
    continuous_subtypeVal), (hr'.2.1.comp L.fixingSubgroupEquiv.toMonoidHom).comp _,
    o.isOpenMap_subtypeVal, (hr'.2.2.2 · · |>.and (eventually_mostFrobenii he'.2 fun y ↦
    (· y.prime_q)) |> mostFrobenii_push hφ _ |>.mp (eventually_mostFrobenii
    (he.2.and ((finite_ramified o).and hs.1.cj.compl_mem_cofinite)) fun x ⟨y,
    I, z⟩ B s e ↦ x.isPlaceOver.exists_above.rec fun u ⟨a,
    i⟩ ↦ have D : _ ≤ N := x.isPlaceOver.decompGroup_le x.isFrob o (I _ x.isPlaceOver) (by bound)
    have G := x.isPlaceOver.split_completely fun _ h ↦ (D h).1
    (B ⟨_, _, _, (G u i).1 ▸ x.prime_q, a, (G u i).1 ▸ (e ▸ x.isFrob :)⟩ i (by tauto)).rec fun b d ↦
      (show _ → _ → P' u = P x.w by simp_all [HasHeckePolyAt, heckePoly, he'.1, smul_left_inj]) d.2
      ((hs.2 _ z u i).2 ⟨by simp [(x.isPlaceOver.artinAt_trivial_iff_decompGroup_le _).2 fun _ h ↦
      (D h).2], G⟩ _ _ (y x.prime_q).2).2 ▸ b _ rfl))⟩
  choose Z h using c.2.1.exists_conj_of_trace_eq _ (.id ..) (h.2.1.comp N.subtype).hasSemiprimeSpan
    (c.trace_eq h · rfl)
  refine (local_clauses_of_retract 1 (algebraMap ..) (by simp) (by
      simp) hφ ((hφ.continuous.isOpen_preimage _
    o).mem_nhds N.one_mem) (fun _ ↦ (h ⟨_, ·⟩)) Z.inv_val).imp_right (.imp (fun b _ _ ↦
    b Z.val_inv ∘ cast ?_) fun c s ↦ ⟨by simpa [field] using! congr($(h s).det).symm,
        @c _ s.property⟩)
  simp only [jumps.eq_unfold, Nat.cast_sum, eq_iff_iff]
  congr!
  apply CMOver.mem_type_iff

open Finset Matrix Fintype Filter Representation

attribute [local simp] smul_smul map_smul' _root_.zpow_mul scalarFin coe_divStar

private lemma exists_character_of_eigen_scalars {A V : Type*} [CommGroup A] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ A V) {f : V} (nonzero : f ≠ 0) :
    ∃ χ : A →* ℂˣ, ∀ (x : A) (c : ℂ), ρ x f = c • f → (χ x).val = c := by
  let eigen : Subgroup (A × ℂˣ) := {
    carrier := {p | ρ p.1 f = p.2 • f}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change ρ x.1 f = x.2 • f at hx
      change ρ y.1 f = y.2 • f at hy
      change ρ (x.1 * y.1) f = (x.2 * y.2) • f
      rw [map_mul]
      change ρ x.1 (ρ y.1 f) = _
      rw [hy]
      change ρ x.1 (y.2.val • f) = _
      rw [map_smul, hx]
      simp [Units.smul_def, smul_smul, mul_comm]
    inv_mem' := by
      intro x hx
      change ρ x.1⁻¹ f = x.2⁻¹ • f
      rw [ρ.inv_apply_eq_iff]
      change f = ρ x.1 ((x.2⁻¹ : ℂˣ).val • f)
      change ρ x.1 f = x.2 • f at hx
      rw [map_smul, hx]
      simp [Units.smul_def, smul_smul] }
  let first := (MonoidHom.fst A ℂˣ).domRestrict eigen
  let second := (MonoidHom.snd A ℂˣ).domRestrict eigen
  obtain ⟨χ, _, extend⟩ := exists_monoidHom_extend first second ⊥ fun a ha ↦ by
    apply Units.ext
    exact (smul_left_inj nonzero).1 (a.property.symm.trans (by simp_all [first]))
  refine ⟨χ, fun x c equation ↦ ?_⟩
  have cNonzero : c ≠ 0 := by
    intro zero
    exact nonzero ((ρ.apply_bijective x).1 (by simp [equation, zero]))
  exact congrArg Units.val (extend ⟨(x, Units.mk0 c cNonzero), equation⟩)

/-- For r attached to a rank n eigenform f, det r is the avatar of an algebraic Hecke character
θ of explicit type; at split w, θ_w gives eigenvalues of unit scalars on f, and (−1)^n Q(0)
at uniformisers, Q a Hecke polynomial of f. -/
lemma Attached.exists_det_eq_avatar {E n} [Field E] [Fintype n] [CMType E] {κ ℓ}
    [ThePrime ℓ] [PadicIso ℓ] [Algebra E Ω] {f P} {r : GalRep ℓ E n} (hr : Attached P r) (hf : f ∈
  (stdSpace E n).forms κ) (he : IsEigenform f P) : ∃ θ : AlgHeckeChar E, (∀ σ, θ.val.2.toAdd σ =
  (if σ = Φ (.mk σ) then 1 else -1) * (card n * κ.2 (.mk σ) + ∑ i ∈ .range (card n),
  i * κ.1 (.mk σ) i) - (card n).choose 2) ∧ (∀ w (hw : star w ≠ w) x,
  (Valued.v x.val = 1 → ∀ {c : ℂ},
  rightRegular ℂ _ _ (atSplit hw (.scalar n x)) f = c • f → θ.val.1 (locIdele w x) = c) ∧
  (Valued.v x.val = .exp (-1) → ∀ {Q}, HasHeckePolyAt f w hw Q → θ.val.1 (locIdele w x) =
  (-1) ^ card n * Q.coeff 0)) ∧ ∀ g, (r g).val.det = AlgHeckeChar.avatar θ g := by
  let z : (𝔸f E)ˣ →* Gf E n := (scalarFin (E := E) n).comp divStar.toMonoidHom
  let π := rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)
  obtain ⟨χ, hχ⟩ := exists_character_of_eigen_scalars (π.comp z) he.1
  have h x c (fixed : rightRegular ℂ _ _ (z x) f = c • f) : (χ x).val = c :=
    hχ x c fixed
  have e : (rightStab f).comap z ≤ χ.ker := by
    intro a ha
    apply Units.ext
    apply h a 1
    rw [one_smul]
    change (fun x ↦ f (x * z a)) = f
    exact funext ha
  refine ⟨IsHeckeOfType.toAlgebraic (k := -2 * (card n).choose 2) (by
    simp only [mk_Φ, ↓reduceIte, Nat.cast_sum, Nat.cast_mul, one_mul,
      NumberField.InfinitePlace.mk_conjugate_eq, conjugate_ne_self, Int.reduceNeg, neg_mul,
      neg_add_rev]
    lia)
    ⟨((rightStab f).comap z).isOpen_mono e (hf.1.preimage
    ((U.isClosedEmbedding_mat (by simp)).continuous_iff.2 (.matrix_diagonal (by
       simp only [Pi.constRingHom_eq_algebraMap, ContinuousMonoidHom.coe_toMonoidHom,
         MonoidHom.coe_ofClass, Unitary.val_toUnits_apply, coe_divStar, map_mul,
         algebraMap_star_comm]
       fun_prop)))),
    fun x ↦ ?_⟩, congrFun (toAdd_ofAdd _), (and_iff_left_of_imp fun H g ↦ ?_).2 fun w hw x ↦ ?_⟩
  · simp [← prod_mul_distrib, -neg_add_rev, ← two_mul, ← mul_zpow, div_pow, sq (Φ _ _),
      ← Complex.conj_mul', mul_div_mul_right, h (principalIdele x) _ (by simp [funext_iff, fun g ↦
              (Subtype.ext (by ext; simp [z, mul_comm, division_def]) : g * z (principalIdele x)
      = stdEmbFin (U.of (by simp) ((x.val / star x.val) • 1) (by simp)) * g),
      stdSpace_weightRep_apply,
              hf.2 _, weylRep, Units.smul_def, schur_smul, @starRingEnd_apply E,
              ← prod_mul_distrib, ← zpow_add₀, ← zpow_natCast, ← _root_.zpow_mul]; tauto)]
  · exact (det_eq_sign_charpoly_coeff _).trans (tendsto_nhds_unique
      ((hr.tendsto_charpoly_coeff ..).const_mul _)
     ((tendsto_mostFrobeniiAt (AlgHeckeChar.avatar _ · |>.val)).congr' (mem_inf_of_left
      ((AlgHeckeChar.eventually_avatar_frob _).mp (eventually_mostFrobenii he.2 fun y a e ↦ e.trans
      (by simpa [heckeCoeff] using congr(ιℓ $((H ..).2 (v_uniformizer _) (a y.prime_q).2))))))))
  have scalarEqual : z (locIdele w x) = atSplit hw (.scalar n x) :=
    Subtype.ext (Units.ext (by simp [z]; simp [atSplit, ← map_inv, locGL, locIdele, ←
      diagonal_one, star_eq_conjTranspose]))
  have localValue c (hc : rightRegular ℂ _ _ (atSplit hw (.scalar n x)) f = c • f) :
      (χ (locIdele w x)).val = c := h _ c (by rwa [scalarEqual])
  refine ⟨fun hx c hc ↦ ?_, fun hx _ ⟨m, _, _, ht⟩ ↦ ?_⟩
  · have unitNorm : ‖(x : LocField w)‖ = 1 := by
      rw [norm_locField_eq_q_zpow x.ne_zero, hx]
      simp
    have absOne : ideleAbs (finIdeleIncl (locIdele w x)) = 1 :=
      (finIdeleAbs_locIdele x).trans unitNorm
    simp [IsHeckeOfType.toAlgebraic, finIdeleAbs, absOne, localValue c hc]
  · simp [*, localValue _ (by erw [← ht, ← heckeSplit_dual hw 0 _ m hx (zero_add _).symm,
      heckeGL_zero (by rwa [← mem_sphericalAt_iff, sphericalAt, maxCompactAt,
        Gf.supportedOn_star])]), ← Complex.ofReal_pow, field, ← pow_mul']

end GRH
