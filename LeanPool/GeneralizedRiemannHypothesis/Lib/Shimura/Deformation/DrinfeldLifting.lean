/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.CongruenceRelation.KernelReduction

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Deformations of the PEL object have at most n-1 parameters (known result; see
Lib.Shimura.Deformation.TangentBound).

This file: Linear functions on w-torsion with zero differential span at most n-1 dimensions.
Absolute Frobenius of a scheme; pull-back of line bundles is a power. Drinfeld's lifting lemma for
first-order deformations of the abelian object. -/

@[expose] public section

namespace GRH

open Algebra Polynomial AlgebraicGeometry CategoryTheory Fintype IsAlgClosed LinearMap minpoly
  specOver Module Submodule RingHom TrivSqZeroExt Ideal Quotient FiniteField IsLocalRing
  CartesianMonoidalCategory CommRingCat LineBundle Spec
variable {E} [Field E] [CMBase E] {D : PEL E} {k} [Field k] [IsAlgClosed k] {Z σ} {Y :
  ThetaFamily D Z σ} {x : ThetaObject Y (Spec ⟨k⟩)}

open Fint in /-- If `x ↦ x ^ i` is `F`-linear on an algebraically closed extension of a field `F`
with `q` elements, then `i` is a power of `q`: the fixed points of
`x ^ (q i)` form an `F`-space. -/
lemma mem_powers_card_of_isLinearMap_pow F {i} [Field F] [Finite F] [Algebra F k]
    (h_lin : IsLinearMap F (· ^ i : k → k)) : i ∈ Submonoid.powers (.card F) := by
  -- Let `q = card F`. The fixed points of the `F`-linear map `x ↦ x ^ (q * i)` are the `q * i`
  -- roots of a separable polynomial, and a finite `F`-space has a power of `q` elements.
  let P : F[X] := X ^ (Fintype.card F * i) - X
  have h_sep : P.Separable := galois_poly_separable (ringChar F) _ (dvd_mul_of_dvd_left
    (ringChar.dvd (Nat.cast_card_eq_zero F)) i)
  -- `x ↦ x ^ i` sends `0` to `0`, so `i ≠ 0`, and `card F > 1`.
  have h_ne : Fintype.card F * i ≠ 0 ∧ Fintype.card F * i ≠ 1 := by
    simpa [one_lt_card.ne'] using h_lin.map_zero
  have h_two : 2 ≤ Fintype.card F * i := (Nat.two_le_iff _).mpr h_ne
  let Φ : k →ₗ[F] k := h_lin.mk' _ ∘ₗ frobeniusAlgHom F k
  -- the fixed points of `Φ` are the roots of `P`
  have h_roots : rootSet P k = (Φ.fixedSubmodule : Set k) := by
    simp [Φ, P, Set.ext_iff, mem_rootSet, h_sep.ne_zero, sub_eq_zero, ← pow_mul]
  let V : Submodule F k := Φ.fixedSubmodule.copy (rootSet P k) h_roots
  let V_fintype : Fintype V := rootSetFintype _ k
  have h_card : Fintype.card F * i = Fintype.card F ^ finrank F V := calc
    _ = P.natDegree := (natDegree_X_pow_sub_X (R := F) (by omega)).symm
    _ = Fintype.card V := (card_rootSet_eq_natDegree h_sep (splits _)).symm
    _ = _ := card_eq_pow_finrank
  -- The exponent is not `0`, so one factor `q` cancels.
  have h_pos : finrank F V ≠ 0 := fun h_zero ↦ by simp [h_card, h_zero] at h_two
  have h_pow : Fintype.card F * Fintype.card F ^ (finrank F V - 1) = Fintype.card F * i :=
    (mul_pow_sub_one h_pos _).trans h_card.symm
  exact ⟨finrank F V - 1, by simpa using h_pow⟩

omit [IsAlgClosed k] in
/-- In a local `k`-algebra `B` with a `k`-point `z`, every `t ≠ 0` has a linear form `γ` with
`γ (t * b) = z b` for all `b`. -/
private lemma exists_dual_mul_eq {B : Type*} [CommRing B] [Algebra k B] [IsLocalRing B]
    (z : B →ₐ[k] k) {t : B} (ht : t ≠ 0) :
    ∃ γ : Dual k B, ∀ b : B, γ (t * b) = z b := by
  -- `z` kills the annihilator of `t`, so it factors through multiplication by `t`.
  have hz_surj : Function.Surjective z.toRingHom := fun c ↦ ⟨algebraMap k B c, z.commutes' c⟩
  have h_ann (a : B) (ha : t * a = 0) : z a = 0 :=
    (ker_eq_maximalIdeal z.toRingHom hz_surj).ge fun ha_unit ↦ ht (ha_unit.mul_left_eq_zero.mp ha)
  -- so `z` lies in the range of the dual of multiplication by `t`
  have h_mem : z.toLinearMap ∈ LinearMap.range (mulLeft k t).dualMap :=
    (mulLeft k t).range_dualMap_eq_dualAnnihilator_ker.ge
      ((mem_dualAnnihilator z.toLinearMap).mpr h_ann)
  obtain ⟨γ, hγ⟩ : ∃ γ : Dual k B, (mulLeft k t).dualMap γ = z.toLinearMap := h_mem
  exact ⟨γ, fun b ↦ DFunLike.congr_fun hγ b⟩

attribute [local simp ←] torsionBySet_eq_torsionBySet_span

private lemma placeTorsion_atPrime {Γ : Type} [CommRing Γ] [Algebra k Γ]
    (v : placeTorsion x Γ)
    (U : ∀ C [CommRing C] [Algebra k C], (placeTorsionMap (C' := C) · v).Bijective)
    (o : Γ →ₐ[k] k) (ho : placeTorsionMap o v = 0) :
    let u := placeTorsionMap (algHom k Γ (Localization.AtPrime (Ideal.comap (o : Γ →+* k) ⊥))) v
    (∀ {C} [CommRing C] [Algebra k C], (placeTorsionMap (C' := C) · u).Injective) ∧
    (∀ {C} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k) y,
      placeTorsionMap π y = 0 → ∃ φ, placeTorsionMap φ u = y) := by
  let u := placeTorsionMap (algHom k Γ (Localization.AtPrime (Ideal.comap (o : Γ →+* k) ⊥))) v
  have inj {C} [CommRing C] [Algebra k C] : (placeTorsionMap (C' := C) · u).Injective :=
    fun _ _ _ ↦ Localization.algHom_ext _ ((U _).1 (by simpa))
  have fac {C} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k) : ∀ y,
      placeTorsionMap π y = 0 → ∃ φ, placeTorsionMap φ u = y := by
    rintro y hy
    obtain ⟨φ, rfl⟩ := (U C).2 y
    have mapEq : π.comp φ = o := (U k).1 (by
      change placeTorsionMap (π.comp φ) v = placeTorsionMap o v
      rw [placeTorsionMap_comp, hy]
      exact ho.symm)
    have onto : Function.Surjective π := fun y ↦ ⟨algebraMap k C y, by simp⟩
    have localMap : IsLocalHom π.toRingHom := IsLocalHom.of_surjective π.toRingHom onto
    have admissible (g : primeCompl (Ideal.comap (o : Γ →+* k) ⊥)) : IsUnit (φ g) := by
      apply localMap.map_nonunit
      have nonzero : o g ≠ 0 := g.property
      exact ((congrArg (fun f : Γ →ₐ[k] k ↦ f g) mapEq).trans_ne nonzero).isUnit
    let lifted : Localization.AtPrime (Ideal.comap (o : Γ →+* k) ⊥) →ₐ[k] C :=
      IsLocalization.liftAlgHom admissible
    refine ⟨lifted, ?_⟩
    change placeTorsionMap lifted (placeTorsionMap (algHom k Γ _) v) = placeTorsionMap φ v
    rw [← placeTorsionMap_comp]
    congr with x
    exact IsLocalization.lift_eq admissible x
  exact ⟨@inj, @fac⟩

omit [IsAlgClosed k] in
private lemma adjoin_eq_top_of_nilpotent_generator {B : Type*} [CommRing B] [Algebra k B]
    (z : B →ₐ[k] k) {τ : B} (hdiv : ∀ a, z a = 0 → τ ∣ a)
    {exponent : ℕ} (hN : τ ^ exponent = 0) :
    Algebra.adjoin k ({τ} : Set B) = ⊤ := by
  have step (m : ℕ) (h : ∀ s : B, τ ^ (m + 1) * s ∈ k[τ]) (b : B) : τ ^ m * b ∈ k[τ] := by
    obtain ⟨d, hd⟩ := hdiv (b - z b • 1) (by simp)
    have hb : b = τ * d + z b • 1 := eq_add_of_sub_eq hd
    rw [hb, mul_add]
    exact add_mem (by simpa only [pow_succ, mul_assoc] using h d)
      (by simpa only [Algebra.mul_smul_comm, mul_one] using (k[τ]).smul_mem (pow_mem
        (Algebra.subset_adjoin (Set.mem_singleton τ)) m) (z b))
  have nilpotent : ∀ b : B, τ ^ exponent * b ∈ k[τ] := by simp [hN]
  have anti : Antitone (fun m : ℕ ↦ ∀ b : B, τ ^ m * b ∈ k[τ]) :=
    antitone_nat_of_succ_le step
  have all := anti (Nat.zero_le _) nilpotent
  exact top_unique fun b _ ↦ by simpa using all b

/-- Let `τ ^ N = 0`. If for every factorisation `b = τ ^ i * g` with `τ ^ i ≠ 0` the cofactor `g` is
divisible by `τ`, then `b = 0`. -/
private lemma eq_zero_of_dvd_cofactor {B : Type*} [CommRing B] {τ b : B} {N : ℕ} (hN : τ ^ N = 0)
    (h_dvd : ∀ (i : ℕ) (g : B), b = τ ^ i * g → τ ^ i ≠ 0 → τ ∣ g) :
    b = 0 := by
  have h_pow (i : ℕ) : τ ^ i ∣ b := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨g, hg⟩ := ih
      by_cases hi : τ ^ i = 0
      · simp [hg, hi]
      · simpa only [hg, pow_succ] using mul_dvd_mul_left _ (h_dvd i g hg hi)
  simpa [hN] using h_pow N

private lemma placeTorsion_scaled_coefficient {B : Type} [CommRing B] [Algebra k B]
    [IsLocalRing B] {u y : placeTorsion x B} (s : B →ₐ[k] TrivSqZeroExt k k)
    (inj : ∀ {C} [CommRing C] [Algebra k C], (placeTorsionMap (C' := C) · u).Injective)
    (fac : ∀ {C} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k) y,
      placeTorsionMap π y = 0 → ∃ φ, placeTorsionMap φ u = y)
    {τ g : B} (hdiv : ∀ b, (s b).fst = 0 → τ ∣ b) (hτ₀ : (s τ).fst = 0)
    (hδ : (s τ).snd ≠ 0) {i : ℕ} {γ : Module.Dual k B}
    (hγ : ∀ b, γ (τ ^ i * b) = (s b).fst) (f : placeTorsion x B → B)
    (hf : ∀ φ : B →ₐ[k] B, f (placeTorsionMap φ u) = φ (f u))
    (hg : f u = τ ^ i * g) (nonzero : (s g).fst ≠ 0) (a : k)
    (reduced : placeTorsionMap ((fstHom k k k).comp s) y = 0)
    (scaled : placeTorsionMap s y =
      placeTorsionMap (TrivSqZeroExt.map (a • (LinearMap.id : k →ₗ[k] k)))
        (placeTorsionMap s u)) :
    a ^ i = γ (f y) / (s g).fst := by
  obtain ⟨φ, rfl⟩ := fac _ y reduced
  let scaling := TrivSqZeroExt.map (a • (LinearMap.id : k →ₗ[k] k))
  have compEq : s.comp φ = scaling.comp s := inj (by
    simpa only [placeTorsionMap_comp] using scaled)
  have evalEq (b : B) : s (φ b) = scaling (s b) := AlgHom.congr_fun compEq b
  obtain ⟨b, hb⟩ := hdiv (φ τ) (by simp [evalEq, scaling, hτ₀])
  have bCoeff : (s b).fst = a := by
    simpa [hb, scaling, hτ₀, hδ, mul_comm] using congrArg snd (evalEq τ)
  have transformed : f (placeTorsionMap φ u) = τ ^ i * (b ^ i * φ g) := by
    rw [hf, hg, map_mul, map_pow, hb, mul_pow, mul_assoc]
  rw [transformed, hγ, eq_div_iff nonzero]
  simp [evalEq, scaling, bCoeff]

private lemma placeTorsion_evaluation_eq_zero
    (h0 : RingHom.ker x.baseHom ≠ ⊥) {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B]
    {u : placeTorsion x B} (s : B →ₐ[k] TrivSqZeroExt k k)
    (inj : ∀ {C} [CommRing C] [Algebra k C], (placeTorsionMap (C' := C) · u).Injective)
    (fac : ∀ {C} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k) y,
      placeTorsionMap π y = 0 → ∃ φ, placeTorsionMap φ u = y)
    {τ : B} (hdiv : ∀ b, (s b).fst = 0 → τ ∣ b) (hτ₀ : (s τ).fst = 0)
    (hδ : (s τ).snd ≠ 0) {exponent : ℕ} (hN : τ ^ exponent = 0)
    (γ : ℕ → Module.Dual k B)
    (hγ : ∀ i, τ ^ i ≠ 0 → ∀ b, γ i (τ ^ i * b) = (s b).fst)
    (Z : k →+ (specOver k (TrivSqZeroExt k k) ⟶ x.groupScheme))
    (reduce : ∀ a, specOver.map (fstHom k k k) ≫ Z a = 0)
    (hs : ∀ a : k, (placeTorsionMap (TrivSqZeroExt.map (a • (LinearMap.id : k →ₗ[k] k)))
      (placeTorsionMap s u)).val = Z a)
    (action : ∀ c : NumberField.RingOfIntegers E, ∀ a, c • Z a = Z (x.baseHom c * a))
    (ρ : k → placeTorsion x B) (hρ : ∀ a, (placeTorsionMap s (ρ a)).val = Z a)
    (f : placeTorsion x B →ₛₗ[x.baseHom] B)
    (natural : ∀ φ : B →ₐ[k] B, f (placeTorsionMap φ u) = φ (f u))
    (tangent : (s (f u)).snd = 0)
    (hCoeff : ∀ j : ℕ, 0 < j →
       τ ^ Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j ≠ 0 →
       γ (Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j) (f u) = 0) :
    f u = 0 := by
  let F := NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom
  have maximal : (ker x.baseHom).IsMaximal := (ker_isPrime x.baseHom).isMaximal h0
  let fieldF : Field F := Quotient.field _
  algebraize [x.baseHom.kerLift]
  refine eq_zero_of_dvd_cofactor hN fun i g hg hi ↦ hdiv g ?_
  by_contra nonzero
  have key {y a} (hy : (placeTorsionMap s y).val = Z a) : a ^ i = γ i (f y) / (s g).fst := by
    refine placeTorsion_scaled_coefficient s @inj @fac hdiv hτ₀ hδ (hγ i hi)
      f natural hg nonzero a ?_ ?_
    · exact (placeTorsionMap_comp ..).trans (Subtype.ext (hy ▸ reduce a :))
    · exact Subtype.ext (hy.trans (hs a).symm)
  have linear : IsLinearMap F (fun a : k ↦ a ^ i) := by
    refine ⟨fun a b ↦ ?_, Quot.ind fun a b ↦ ?_⟩
    · rw [key (y := ρ a + ρ b) (a := a + b) (by simp [hρ])]
      simp [key (hρ _), add_div]
    · change (x.baseHom a * b) ^ i = x.baseHom a * b ^ i
      rw [key (y := a • ρ b) (a := x.baseHom a * b) (by simp [hρ, action]), key (hρ b)]
      simp [← mul_div, smul_eq_mul]
  obtain ⟨j, rfl⟩ := mem_powers_card_of_isLinearMap_pow F linear
  have indexPositive : 0 < j := j.pos_of_ne_zero fun hj ↦ by
    have linearTerm : (s (τ * g)).snd = 0 := by simpa [hg, hj] using tangent
    exact nonzero (by simpa [hτ₀, hδ, mul_comm] using linearTerm)
  exact nonzero (by rw [← hγ _ hi, ← hg, hCoeff j indexPositive hi])

private lemma exists_placeTorsion_universal (hw : D.IsGoodAt (ker x.baseHom)) :
    ∃ (Γ : CommAlgCat k) (_ : Module.Finite k Γ) (v : placeTorsion x Γ),
        ∀ C [CommRing C] [Algebra k C], (placeTorsionMap (C' := C) · v).Bijective := by
  obtain ⟨-, ⟨-, p, i, ⟨hp⟩⟩, _, _⟩ := isGoodAt_ker_spec hw
  obtain ⟨c, hc'⟩ := IsDedekindDomain.exists_eq_span_pair (mem_ker.2 i) hp
  obtain ⟨Γ, ι₀, _, _, _, k₀, hι₀⟩ :=
    exists_finite_kernel_ring (@IsFinite.of_comp _ _ _ (lift (p • 𝟙 x.groupScheme) (c • 𝟙 _)).left
        (fst
    _ x.groupScheme).left (by
    simp [↓← Over.comp_left, (x.finite_flat_surjective_smul hp).toIsFinite]) _)
  simp only [comp_lift, ModuleObj.comp_smul, Category.comp_id,
    CartesianMonoidalCategory.hom_ext_iff, lift_fst, AddMonObj.zero_comp, lift_snd, and_imp]
    at k₀ hι₀
  let v : placeTorsion .. := ⟨ι₀, by simp [placeTorsion, *]⟩
  refine ⟨Γ, inferInstance, v, fun C _ _ ↦ ?_⟩
  refine ⟨fun _ _ h ↦
      map_bijective.1 ((Over.mono_of_mono_left ι₀).right_cancellation _ _ congr($h)), ?_⟩
  simpa [placeTorsionMap, placeTorsion, *, map_bijective.2.exists, Function.Surjective]
    using @hι₀ (specOver k C)

/-- For x reducing a full y at a good place w, let f be natural semilinear maps A_x[w](C) → Hom_k(W,
C), C local k-algebras, vanishing on tangent vectors at 0. If no nonzero l ∈ W is killed for all
finite C, then dim W ≤ n − 1. -/
lemma finrank_le_of_placeTorsion (hw : D.IsGoodAt (ker x.baseHom)) {V : ValuationSubring ℂ} {φ :
  V →+* k} {y} (hy : x.IsPullbackAlong (specMap φ) y) (e : y.FullStructure) {W} [AddCommGroup W]
  [Module k W] (f : ∀ C [CommRing C] [Algebra k C] [IsLocalRing C], placeTorsion x C →ₛₗ[x.baseHom]
  W →ₗ[k] C) (hf : ∀ {C C'} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
  [IsLocalRing C'] φ y l, f C' (placeTorsionMap φ y) l = φ (f C y l)) (hf₂ : ∀ y, specOver.map
  (fstHom k k k) ≫ y.val = 0 → f _ y = 0) (H : ∀ l, (∀ C [CommRing C] [Algebra k C] [IsLocalRing C]
  [Module.Finite k C] y, f C y l = 0) → l = 0) : finrank k W ≤ card D.Index - 1 := by
  obtain ⟨⟨-, ⟨h0, _, _, _⟩, _, ⟨g⟩⟩, ν, -, hτ⟩ := isGoodAt_ker_spec hw,
    exists_param_pow_card_eq_zero hw e hy
  obtain ⟨Z, hZ, hX, h₁, ⟨h₃⟩⟩ := exists_lie_line x rfl g
  obtain ⟨Γ, _, v, U⟩ := exists_placeTorsion_universal hw
  obtain ⟨⟨o, ho⟩, _⟩ := (U k).2 0, Finite.of_surjective _ (U k).2, (ker_isPrime _).isMaximal h0
  let u := placeTorsionMap (algHom k Γ (Localization.AtPrime (Ideal.comap (o : Γ →+* k) ⊥))) v
  obtain ⟨inj, fac⟩ := placeTorsion_atPrime v U o ho
  have N : placeTorsionMap _ ⟨Z 1, by simp +contextual [h₁]⟩ = 0 := Subtype.ext (hX 1)
  obtain ⟨s, hΔ⟩ := fac _ _ N
  change placeTorsionMap s u = _ at hΔ
  have hs a := congr((placeTorsionMap _ $hΔ).val).trans (h₃ a)
  let B := Localization.AtPrime (Ideal.comap (o : Γ →+* k) ⊥)
  let z : B →ₐ[k] k := (fstHom ..).comp s
  have reduced : placeTorsionMap z u = 0 := by
    change placeTorsionMap ((fstHom k k k).comp s) u = 0
    rw [placeTorsionMap_comp, hΔ]
    exact N
  obtain ⟨τ, zero, nilpotent, kills⟩ := hτ _ u z
  have hτ₀ : (s τ).fst = 0 := zero
  have hN : τ ^ Nat.card {t // ν t = 0} = 0 := by simpa only [reduced] using nilpotent
  have K := kills reduced
  let γ (i : ℕ) : Module.Dual k B :=
    if hi : τ ^ i ≠ 0 then (exists_dual_mul_eq z hi).choose else 0
  have hγ (i : ℕ) (hi : τ ^ i ≠ 0) (b : B) : γ i (τ ^ i * b) = z b := by
    rw [show γ i = (exists_dual_mul_eq z hi).choose from dite_eq_left hi]
    exact (exists_dual_mul_eq z hi).choose_spec b
  let I : Ideal B := Ideal.span {τ}
  let q : B →ₐ[k] B ⧸ I := Ideal.Quotient.mkₐ k I
  let q₀ : B →ₐ[k] B ⧸ I := (Algebra.ofId k (B ⧸ I)).comp z
  have hquot : q = q₀ := inj (by
    change placeTorsionMap q u = placeTorsionMap q₀ u
    have hq : q τ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    have hq₀ : q₀ τ = 0 := by simp [q₀, z, hτ₀]
    exact (K _ q hq).trans (K _ q₀ hq₀).symm)
  have hdiv a (ha : (s a).fst = 0) : τ ∣ a := by
    have same := DFunLike.congr_fun hquot a
    simpa [q, q₀, I, z, ha, eq_zero_iff_dvd] using same
  obtain ⟨m, -, hm⟩ := (dvd_prime_pow prime_X _).1 (dvd k τ (by simpa))
  have generates : Algebra.adjoin k ({τ} : Set B) = ⊤ :=
    adjoin_eq_top_of_nilpotent_generator z hdiv hN
  let pb : PowerBasis k B :=
    PowerBasis.ofAdjoinEqTop (id ⟨_, monic_X_pow _, by simpa [hN]⟩) generates
  have hδ : (s τ).snd ≠ 0 := by simpa [*] using K _ s ∘ ext hτ₀
  let scaling (a : k) := (TrivSqZeroExt.map (a • (LinearMap.id : k →ₗ[k] k))).restrictScalars k
  have τpow : τ ^ m = 0 := by simpa [dvd_iff] using hm.dvd
  have scalingRoot (a : k) : aeval (a • τ) (minpoly k pb.gen) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero hm.dvd' (by simp [_root_.smul_pow, τpow])
  let ρ (a : k) := placeTorsionMap (pb.lift (a • τ) (scalingRoot a)) u
  have hρ (a : k) : (placeTorsionMap s (ρ a)).val = Z a := by
    have scale : s.comp (pb.lift (a • τ) (scalingRoot a)) = (scaling a).comp s := by
      apply pb.algHom_ext
      change s (pb.lift (a • τ) (scalingRoot a) τ) = scaling a (s τ)
      rw [show pb.lift (a • τ) (scalingRoot a) τ = a • τ from pb.lift_gen _ _]
      ext
      · simp [scaling, hτ₀]
      · simp [scaling]
    change (placeTorsionMap s (placeTorsionMap (pb.lift _ _) u)).val = Z a
    rw [← placeTorsionMap_comp, scale, placeTorsionMap_comp]
    exact hs a
  let F := _ ⧸ ker x.baseHom
  let := Quotient.field (ker x.baseHom)
  algebraize [x.baseHom.kerLift]
  have lt {i} (h : τ ^ Nat.card F ^ i ≠ 0) :
      i < card D.Index - finrank F (placeTorsion x k) := by
    have normEq : Ideal.absNorm (RingHom.ker x.baseHom) = Nat.card F :=
      Ideal.absNorm_eq_natCard _
    erw [lt_tsub_iff_right, ← pow_lt_pow_iff_right₀ (@Finite.one_lt_card F _ _), pow_add, ←
      natCard_eq_pow_finrank, ← normEq, ← card_torsionBySet_adelicTorsion h0,
      ← ν.ker.card_mul_index]
    rw [normEq]
    simpa [AddSubgroup.index_ker, ν.range_eq_top.2 (hτ k · (.id ..) |>.rec (by simp +contextual
      [placeTorsionMap, Nat.card_ne_zero]))] using h ∘ (pow_eq_zero_of_le · hN)
  have positive := @lt 0 (hδ ∘ by simp +contextual)
  let evaluations : W →ₗ[k] _ :=
    ((⟨_, Quot.ind (f k).map_smul'⟩ : _ →ₗ[F] _).flip.prod
      (.pi fun j : Set.Ioi (Fin.mk 0 positive) ↦ γ (Nat.card F ^ j.val.val) ∘ₗ f _ u))
  refine (evaluations.finrank_le_finrank_of_injective (.of_ker _ fun l h₀ ↦ H l
    fun C _ _ _ _ x ↦ ?_)).trans ?_
  on_goal 2 =>
    simp [finrank_linearMap, -card_fin]
    omega
  have h₁ : f _ u l = 0 := by
    have tangential₀ : f (TrivSqZeroExt k k) (placeTorsionMap s u) = 0 :=
      hf₂ _ (by rw [hΔ, hX])
    have tangential : (s (f _ u l)).snd = 0 := by
      rw [← hf s u l, tangential₀, LinearMap.zero_apply]
      rfl
    refine placeTorsion_evaluation_eq_zero h0 s @inj @fac hdiv hτ₀ hδ hN γ hγ Z hX hs h₁ ρ hρ
      ((LinearMap.applyₗ' k l).comp (f _)) ?_ tangential ?_
    · exact fun ψ ↦ hf ψ u l
    · intro j hj hi
      exact congr($(h₀).2 ⟨⟨_, lt hi⟩, hj⟩)
  let π := lift.comp (C := k) (mkₐ k (maximalIdeal C))
  obtain ⟨φ, e⟩ := fac π (x - placeTorsionMap (ofId ..) (placeTorsionMap π x))
    (by simp [↓← placeTorsionMap_comp, ↓map_sub])
  change placeTorsionMap φ u = x - placeTorsionMap (ofId ..) (placeTorsionMap π x) at e
  simpa [hf, h₁, hf π x l ▸ congr($(h₀).1 _)] using congr(f C $e l).symm

variable {k : _} {l} [Field k] [CharP k l] [Fact l.Prime] (f : ℕ) (X Y : Over (Spec ⟨k⟩))

/-- If Spec B is a scheme over a field k of prime characteristic l, then l = 0 in B. -/
lemma natCast_eq_zero_of_over_charP {l B} [CharP k l] (s : Spec B ⟶ Spec ⟨k⟩) :
  (l : B) = 0 := by simp [CharP.cast_eq_zero, ← map_natCast (preimage s).hom']

/-- For a scheme X over a field k of prime characteristic l, the absolute l^f-Frobenius X → X,
acting on B-valued points through x ↦ x^{l^f} on B. -/
noncomputable def absFrobenius := (exists_hom_of_cover LineBundle.one (fun _ _ t _ ↦ specMap
  (frobPow (natCast_eq_zero_of_over_charP (t ≫ X.hom)) f) ≫ t)
  (by simp_rw [← Spec.map_comp_assoc]; congr! 2; aesop)).choose

lemma comp_absFrobenius {B} t : t ≫ absFrobenius f X =
  specMap (frobPow (natCast_eq_zero_of_over_charP (B := B) (t ≫ X.hom)) f) ≫ t :=
  Classical.some_spec₂ (t ≫ · = _) (by tauto)

lemma absFrobenius_comm g : absFrobenius f X ≫ g = g ≫ absFrobenius f Y :=
  hom_ext_of_cover LineBundle.one (by simp [← Category.assoc, comp_absFrobenius])

lemma absFrobenius_apply x : absFrobenius f X x = x := by simpa [X.left.fromSpecResidueField_apply]
  using (congr($(comp_absFrobenius f X (X.left.fromSpecResidueField x)) default))

lemma picClass_pull_absFrobenius {ι L} (h : @IsLinearSystem _ ι L) : l ^ f • L.picClass =
  (L.pull (absFrobenius f X)).picClass := picClass_pow
  _ ▸ by apply picClass_eq_of_le (fun _ ↦ ·) <;> simp_all [LineBundle.pow, comp_absFrobenius,
  IsLinearSystem, PointFn.IsRegularOn, of_carrier, LandsIn, LE.le, absFrobenius_apply]

open Over Ideal.Quotient Scheme DualNumber NumberField ThetaObject Obj IsGroupBaseChange
variable {E k : _} [Field E] [CMBase E] {D : PEL E} [Field k] {Z σ : _} {Y :
  ThetaFamily D Z σ} {x₀ : ThetaObject Y _} {x : _} {x'} (hq :
  IsPullbackAlong (sqZeroReduction k k) x₀ x) (hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x')

/-- The T-points y, y' of the lifts x, x' of x₀ to k[ε] have equal images in the abelian scheme
of Y on affine T-schemes where ε = 0. -/
@[local simp] def AgreeModEps T y y' := ∀ B (b : Spec B ⟶ _) (t :
  (Over.mk b).map (sqZeroReduction ..) ⟶ T), x.isGroupBaseChange.pointEquiv (t ≫ y) =
  homMk (𝟙 (Spec B)) ≫ x'.isGroupBaseChange.pointEquiv (t ≫ y')

lemma exists_isSqZeroExt_mod_eps {C} (s : Spec C ⟶ _) : ∃ B ψ b, Spec.map ψ ≫ s =
  b ≫ sqZeroReduction k k ∧ @IsSqZeroExt C B ψ ∧ (∀ a, ψ a = 0 ↔ preimage s ε ∣ a) ∧ ∀ {B t b},
  t ≫ s = b ≫ sqZeroReduction k k → ∃ l : Spec B ⟶ _, l ≫ Spec.map ψ = t := ⟨_, ofHom _, Spec.map
  _ ≫ s ≫ specMap _, homEquiv.injective (by aesop), ⟨Ideal.Quotient.mk_surjective, by simp_all
  [eq_zero_iff_dvd, dvd_def, mul_mul_mul_comm _ _ (preimage s ε), ← map_mul]⟩, eq_zero_iff_dvd _,
  fun {_ t _} w ↦ map_preimage t ▸ le_ker_iff_factors.1 (by simpa using! congr(preimage $w ε))⟩

lemma AgreeModEps.ringChar_smul_and_smul_eq_zero {T y} (h : AgreeModEps hq hq T y 0) :
  ringChar k • y = 0 ∧ ∀ {ψ}, x.baseHom = .comp ψ x₀.baseHom →
  ∀ ⦃b : ℤ⦄ ⦃c⦄, x₀.baseHom (D.β - b) = 0 → x₀.baseHom c = 0 → ((star D.β - b) * c) • y = 0 := by
  constructor <;> intros <;> ext <;> apply hom_ext_of_cover .one fun _ _ t _ ↦ ?_
    <;> let s := t ≫ T.hom <;> choose _ ψ _ w _ _ using exists_isSqZeroExt_mod_eps s <;> let τ :=
    (Over.mk s).homMk t <;> have v : IsInfinitesimal ψ (τ ≫ y) :=
    (by simpa [IsInfinitesimal, eq_zero_iff_factors_zero_section] using h _ _ (homMk _ w ≫ τ))
    <;> exact congr($((by simp [v.nsmul_injective_and_eq_zero x.smoothOfRelativeDimension
    (mkIdTerminal.from _), mul_smul, v.smul, *, natCast_eq_zero_of_over_charP
    (s ≫ (specOver k _).hom), (x.exists_tangent_log _).choose_spec (ψ := ψ)] : τ ≫ _ = τ ≫ 0)).left)

/-- Drinfeld's lifting lemma. Let x, x' deform x₀ over k[ε], and let c in O_E kill all
infinitesimal points of A_x'. Then some homomorphism F: A_x → A_x' reduces to c, and F(y) =
c·y' whenever y and y' agree modulo ε. -/
lemma drinfeld_lift {c : 𝓞 E} (hc : ∀ T y, AgreeModEps hq' hq' T y 0 → c • y = 0) : ∃ F,
  IsAdditive F ∧
  hq.schemeMap ≫ F = c • hq'.schemeMap ∧ ∀ T y' y, AgreeModEps hq' hq T y' y → y ≫ F = c • y' := by
  choose V z ha hV using (exists_isEtaleChart · Y.relative_dim)
  choose C j _ _ hj using
    (@exists_affine_mem_range_and_range_subset _ · (x.toFamily.left ⁻¹ᵁ _) (ha _))
  choose F h K using by simpa using (exists_hom_of_rel (c • 𝟙 _) (AgreeModEps hq' hq _) (fun a h ↦
    (h · · <| · ≫ a)) (by aesop) (by aesop) (.ofArrows _ j) (zariskiPrecoverage_le_fpqcPrecoverage _
    (by aesop)) fun _ _ ⟨a⟩ ↦ (exists_isSqZeroExt_mod_eps (j a ≫ _)).elim fun _ ⟨ψ, _, e, hψ, _,
    H⟩ ↦ (hV _ (Spec.map ψ ≫ j a ≫ x.toFamily.left) _ (fun _ _ ↦ hj a ⟨_, rfl⟩) (by
    simp [reassoc_of%
    e, *]) (hψ.surjective_and_mul_eq_zero.1.comp_left _).choose_spec).imp'
    x'.isGroupBaseChange.pointEquiv.invFun
    fun _ w _ _ t ↦ (H t.w).rec fun _ ↦ (by ext; simp [pointEquiv, ← ·, w.1]))
  use F, h, K _ _ _ fun _ _ _ ↦ by ext; simp [pointEquiv, IsPullbackAlong.comp_toFamily], K

end GRH
