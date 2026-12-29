/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.ThetaGroup.ComplexComparison

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise step
(known result; see Lib.Shimura.CongruenceRelation.CongruenceStep).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Cartier's theorem; finite flat kernel is closure of its generic points. Arithmetic
consequences of a good prime: characteristic, uniformiser, coprimality. Reduced isogeny kernels on
one-dimensional torsion are cut by powers of one parameter. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry TrivSqZeroExt DualNumber Algebra TensorProduct specOver Over
  Module

attribute [-simp] TensorProduct.algebraMap_apply

attribute [local simp] lift_apply_apply algebraMap_eq_inl' map_comp_assoc Commute.all

variable {V} [CommRing V] {A B : Over (Spec ⟨V⟩)} [AddObj A] [AddObj B]

/-- Cartier's theorem: let V embed in an algebraically closed field K of characteristic 0, and
Spec S, finite flat over V, be a subobject of a commutative group V-scheme stable under x −
y + z. Then V-algebra maps S → K detect non-zero elements. -/
lemma cartier K [Field.{0} K] [IsAlgClosed K] [CharZero K] [Algebra V K] [FaithfulSMul V K] {S}
  [CommRing S] [Algebra V S] [Module.Finite V S] [Flat V S] {ι : specOver V S ⟶ A} (_ : Mono ι)
  (h : ∀ {T} (x y z : T ⟶ _), ∃ w, w ≫ ι = x ≫ ι - y ≫ ι + z ≫ ι) {s} (n : s ≠ 0) :
  ∃ o : S →ₐ[V] K, o s ≠ 0 := (nullstellensatz_exists_le_ker
  ((Ideal.torsionOf_eq_top_iff (K ⊗[V] S) ((1 : K) ⊗ₜ[V] s)).not.2
  ((map_ne_zero_iff _ (Flat.tensorProduct_mk_injective ..)).2 n))).imp'
  (liftEquivRight ..).symm fun c j z ↦ (exists_mem_colon_of_tangent (k := K) (o := c) rfl bot_le
    fun v l _ f ↦ by
  let t := (liftEquivRight V K S (K ⊗[V] S)[ε]).symm.trans (.ofBijective _ map_bijective)
  let μ := lift ⟨((ofId K K[ε]).comp c, ε), by simp⟩; let g := f - c f • 1
  choose ρ hz using (reindex_equiv t).2.1.1 (h (t (inlAlgHom ..)) (t ((ofId ..).comp c))
    (t ((lift ⟨(ofId .., ε), by simp⟩).comp v)))
  obtain ⟨⟨n, y, e⟩, H, G⟩ := (IsArtinianRing.of_finite K _).exists_pow_succ_smul_dvd g 1,
    map (fstHom ..) ≫= hz.trans (sub_add ..), specOver.map (μ.restrictScalars V) ≫= hz
  simp only [Equiv.trans_apply, liftEquivRight_symm_apply, Equiv.ofBijective_apply,
    map_comp_assoc, AddGrpObj.comp_sub, cancel_mono, map_bijective.1.eq_iff, AlgHom.ext_iff,
    AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply, includeRight_apply,
    ofId_apply, algebraMap_eq_inl', fstHom_apply, fst_inl, lift_apply_apply, fst_add, fst_mul,
    fst_eps, mul_zero, add_zero, implies_true, sub_eq_zero_of_eq, sub_zero, inlAlgHom_apply,
    comp_add, algebraMap_self, RingHom.id_apply, snd_inl, map_zero, inl_zero, zero_mul,
    AlgHom.commutes, zero_add, snd_add, TrivSqZeroExt.snd_mul, snd_eps, smul_eq_mul, mul_one,
    MulOpposite.op_zero, smul_zero, Nat.succ_eq_add_one, t, l, μ] at H G e
  have tangent (x : S) : (v (1 ⊗ₜ x)).snd = c (ρ (1 ⊗ₜ x)).snd := by
    simpa using congrArg TrivSqZeroExt.snd (G x).symm
  have factor : v = μ.comp ρ := by ext x <;> simp [μ, l, H, tangent]
  have retraction : (fstHom K (K ⊗[V] S) (K ⊗[V] S)).comp ρ = 1 := by ext x; simp [H]
  simpa +zetaDelta [factor] using (n.rec (by simp)
    fun n h s e ↦ by simpa [-nsmul_eq_mul] using h (n.succ •
    s * s * (ρ g).snd) (by grind [by simpa [by simpa using AlgHom.congr_fun retraction] using
      congr((ρ $e).snd)]) : ∀ s, s * g ^ n = 0 → c (s * (ρ g).snd) = 0) (1 - g * y)
      (by grind)).choose_spec.elim (absurd <| j <| · ⟨_, z, rfl⟩)

/-- Let V be a valuation ring with fraction field ℂ, ψ: A → B a finite flat homomorphism over V,
B separated. If r: A → Y maps every torsion ℂ-point of ker ψ into a closed subscheme Z, it
maps every T-point of ker ψ into Z. -/
lemma ker_factors_of_points [ValuativeArc V] [IsSeparated B.hom] (ψ : A ⟶ B) [IsAdditive ψ]
  [IsFinite ψ.left] [Flat ψ.left] {Y Z j} [@IsClosedImmersion Z Y j] r (hr : ∀ s : specOver V ℂ ⟶ A,
  IsOfFinAddOrder s → s ≫ ψ = 0 → ∃ l, l ≫ j = s.left ≫ r) ⦃T⦄ (z : T ⟶ A) (o : z ≫ ψ = 0) : ∃ l,
  l ≫ j = z.left ≫ r := (exists_finite_kernel_ring ‹_›).elim fun _ ⟨ι, _, _, _, _, h⟩ ↦
  (h z o).elim fun z _ ↦ (exists_ideal_le_ker_iff_factors j (ι.left ≫ r)).elim fun _ ⟨_, H⟩ ↦
  ((H (.id _)).1 fun _ s ↦ by_contra (cartier ℂ (mono_of_mono_left ι) (by aesop) · |>.choose_spec
  ((H _).2 (hr (specOver.map _ ≫ ι) (finite_multiples.1 ((Set.finite_range _).subset fun _
  ⟨_, e⟩ ↦ map_bijective.2.exists.1 (h _ (by aesop)))) (by simp [*])) s))).imp' (z.left ≫ ·) (by
  aesop)

open Ideal CharP RingHom Pointwise CartesianMonoidalCategory NumberField Category Submodule
  CommRingCat Finset AddMonObj Fint Matrix

lemma isGoodAt_ker_spec {E} [Field E] [CMBase E] {D : PEL E} {k} [Field k] {ρ : _ →+* k} (h :
  D.IsGoodAt (ker ρ)) : Fact (ringChar k).Prime ∧ (ker ρ ≠ ⊥ ∧ ∃ c, ρ c = 0 ∧ c ≠ 0 ∧ ∃ t,
  t - 1 ∈ ker ρ ∧ t • ker ρ ≤ Ideal.span {c}) ∧ ∃ b : ℤ, ρ (D.β - b) = 0 ∧
  IsCoprime (D.β - b) (Star.star D.β - b) ∧ Ideal.span {D.𝔑} ⊔ ker ρ * Ideal.span {↑(ringChar k),
  Star.star D.β - b} = ⊤ := .imp_right (.imp_left fun h ↦ ⟨h, (IsDedekindDomain.exists_sup_span_eq
  (ker ρ).smul_le_right (mul_ne_zero h h)).imp fun _ e ↦ ⟨e.le (Ideal.mem_sup_right (by simp)),
  fun _ ↦ by simp_all [ker_ne_top], Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
  .of_finite le_rfl (by order)⟩⟩) (by grind [PEL.IsGoodAt, Fact, ringChar_of_prime_eq_zero,
  mem_ker, map_natCast, Ideal.mem_bot, Nat.cast_eq_zero, Nat.not_prime_zero])

variable {E} [Field E] [CMBase E] {D : PEL E} {V : ValuationSubring ℂ} {k} [Field k] {φ : V →+* k}
  {Z τ} {X : ThetaFamily D Z τ} {x : ThetaObject X _} (hw : D.IsGoodAt (ker x.baseHom)) {y :
  ThetaObject X _} (e : y.FullStructure) (ho : x.IsPullbackAlong (specMap φ) y) {C C'} [CommRing C]
  [Algebra k C] [CommRing C'] [Algebra k C'] (G : C →ₐ[k] C')

variable (x C) in
/-- For an object x over a field k and a k-algebra C, the O_E-module of C-points of its abelian
scheme killed by the kernel of O_E → k. -/
noncomputable abbrev placeTorsion :=
  torsionBySet (𝓞 E) (specOver k C ⟶ x.groupScheme) (ker x.baseHom)

/-- For a k-algebra map G: C → C', the induced O_E-linear map from C-points to C'-points of the
abelian scheme killed by the kernel of O_E → k. -/
noncomputable def placeTorsionMap : placeTorsion x C →ₗ[𝓞 E] placeTorsion x C' :=
  ⟨⟨fun ⟨y, _⟩ ↦ ⟨specOver.map G ≫ y, by simp_all [← ModuleObj.comp_smul]⟩, by simp⟩, by simp⟩

@[simp] lemma placeTorsionMap_comp {C''} [CommRing C''] [Algebra k C''] ψ (y : placeTorsion x C'') :
    placeTorsionMap (G.comp ψ) y = placeTorsionMap G (placeTorsionMap ψ y) :=
  Subtype.ext (map_comp_assoc ..).symm

/-- Let y be a full object over a valuation subring V of ℂ and ψ an isogeny from A_y to an
abelian scheme. If r: A_y → Y maps every torsion section of the full structure killed by ψ
into a closed subscheme Z, then it maps every point of ker ψ into Z. -/
lemma ker_factors_of_torsionPoint {B} [IsAbelianScheme B] (ψ : y.groupScheme ⟶ B) [IsIsogeny ψ]
  {Y Z j} (r : y.groupScheme ⟶ Y) [@IsClosedImmersion Z _ j] (hr : ∀ s, e.torsionPoint s ≫ ψ = 0 →
  ∃ l, l ≫ j = (e.torsionPoint s ≫ r).left) : ∀ ⦃T⦄ (z : T ⟶ y.groupScheme), z ≫ ψ = 0 → ∃ l,
  l ≫ j = (z ≫ r).left := have ⟨x, H⟩ := y.exists_isPullbackAlong ValuativeArc.genericPt
  let p := H.isGroupBaseChange.pointEquiv.symm
  ker_factors_of_points ψ r.left fun s f ↦
    (x.exists_apply_eq_of_torsion (f := H.isGroupBaseChange.pullSection ∘ₗ e.torsionPoint)
    (p.injective.comp (bijective_restrict_genericPt.1.comp e.injective)) (p s)
    (f.exists_nsmul_eq_zero.imp fun _ ↦ by erw [← map_nsmul]; aesop)).rec fun t ↦ (p.injective · ▸
    fun h ↦ (hr t (bijective_restrict_genericPt.1 h)).imp' (ValuativeArc.genericPt ≫ ·) (by aesop))

attribute [local simp ←] Spec.map_comp Spec.map_comp_assoc map_smul Algebra.smul_def

attribute [local simp] algebraMap_eq_inl' cancel_mono Spec.map_inj CommRingCat.hom_ext_iff
  RingHom.ext_iff TrivSqZeroExt.ext_iff entrywise fst_sum snd_sum sub_eq_zero_of_eq vecMulVec
  Function.Embedding.punit specMap

/-- Let x be an object over a local ring R, and ρ: O_E → R → k kill β − b. The tangent vectors
at 0 of A_x over k contain a line on which O_E acts through ρ, and βBar − b maps all tangent
vectors into it. -/
lemma exists_lie_line {R} [CommRing R] [IsLocalRing R] [Algebra R k] (x : ThetaObject X _) {ρ} (hρ :
    ρ = (algebraMap R k).comp x.baseHom) {b : ℤ} (hb :
  ρ (D.β - b) = 0) : let r := specOver.map (fstHom R k k)
  ∃ Z : k →+ (_ ⟶ x.groupScheme), Z 1 ≠ 0 ∧ (∀ m, r ≫ Z m = 0) ∧ (∀ a m, a • Z m = Z (ρ a * m)) ∧
    (∀ m, specOver.map ((TrivSqZeroExt.map (m • .id)).restrictScalars R) ≫ Z 1 = Z m) ∧ ∀ v,
    r ≫ v = 0 → ∃ m,
    (star D.β - b) • v = Z m := (X.signature b x).rec fun V ⟨z, m, ⟨J, M⟩, Y, ξ, l, u, E₁, E₂⟩ ↦ by
  intro r
  let p := x.isGroupBaseChange.pointEquiv (T := specOver R k[ε])
  have T {v} : IsInfinitesimal (ofHom (fstHom k k k).toRingHom) (p v) ↔ r ≫ v = 0 := .trans
    (x.isGroupBaseChange.pointEquiv.map_eq_zero_iff : _ ↔ IsInfinitesimal _ v)
    (eq_zero_iff_factors_zero_section.trans (.symm eq_zero_iff_factors_zero_section))
  let ⟨i, M⟩ := (M (φ := ofHom (algebraMap R k[ε])) rfl).imp_right (@· _ _ isSqZeroExt_fstHom)
  choose Z N e Q using by simpa [↓T, ExistsUnique, funext_iff, and_assoc] using fun a ↦
    p.bijective.existsUnique_iff.1 (J.existsUnique_tangentCoords_eq i isSqZeroExt_fstHom
    (Y · • inr a) (by simp))
  use .mk' Z fun a c ↦ by rw [← Q] <;> simp [*, ↓T],
    ne_of_apply_ne ((tangentCoords z · l) ∘ p) (by simp [e, u]), N, fun c a ↦ by
    apply Q <;> simp [*]
    simpa [*, -Q, ↓T, smul_smul, sum_smul, map_smul, mul_comm (Y _)] using! (congr($(E₁
      c) · • a)), fun a ↦ Q _ _ ((map_comp_assoc ..).trans (by convert N 1 <;> ext <;> simp))
    (by erw [J.tangentCoords_comp i (T.2 (N 1)) ((Over.map x).map (specOver.map _)) rfl]; simp [e]),
    fun v h ↦ ⟨∑ j, ξ j • snd (tangentCoords z (p v) j), by apply Q <;> simp [M, h, ↓T, map_smul,
    apply_ite, smul_sum, by simpa using J.map_tangentCoords_eq_zero i (T.2 h),
    eq_add_of_sub_eq E₂, by simpa [hρ, ThetaObject.baseHom] using hb]⟩

open Finset in
/-- Let `O` be a domain and `θ j` distinct sections of a finite type `O`-algebra `S` through a point
`o`, and let `T` have nonzero derivative along every nonzero tangent vector at `o`. Let `χ` send the
elements not vanishing at `o` to units, and let `g` divide each `χ (θ j T - T)`. If `a` vanishes
along the `θ j`, `j ∈ s`, then `g ^ #s` divides `χ a`. -/
private lemma pow_card_dvd_of_sections {O S B J : Type*} [CommRing O] [IsDomain O] [CommRing S]
    [Algebra O S] [Algebra.FiniteType O S] [Algebra O k] [CommRing B] {o : S →ₐ[O] k} {T : S}
    (hT : ∀ v : S →ₐ[O] k[ε], (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0)
    {θ : J → S →ₐ[O] O} (hθ : θ.Injective) (hθo : ∀ (j : J) (a : S), algebraMap O k (θ j a) = o a)
    {χ : S →+* B} (hχ : ∀ a : S, o a ≠ 0 → IsUnit (χ a)) {g : B}
    (hg : ∀ j : J, g ∣ χ (algebraMap O S (θ j T) - T)) (s : Finset J) (a : S)
    (ha : ∀ j ∈ s, θ j a = 0) :
    g ^ #s ∣ χ a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | insert j s hj ih =>
    -- By Nakayama, `ϖ` generates the kernel of `θ j` near `o`: some `ρ` with `o ρ ≠ 0`
    -- multiplies that kernel into `(ϖ)`.
    set ϖ : S := algebraMap O S (θ j T) - T with hϖ
    obtain ⟨ρ, hρ, hρo⟩ : ∃ ρ ∈ (Ideal.span {ϖ}).colon (RingHom.ker (θ j).toRingHom), o ρ ≠ 0 := by
      refine exists_mem_colon_of_tangent (AlgHom.ext (hθo j)) ?_ fun v hv h_ker ↦ hT v hv ?_
      · change Ideal.span {ϖ} ≤ RingHom.ker (θ j).toRingHom
        simp [hϖ]
      · have hv_zero : v ϖ = 0 := h_ker (Ideal.mem_span_singleton_self ϖ)
        simpa [hϖ, algebraMap_eq_inl'] using congrArg TrivSqZeroExt.snd hv_zero
    replace hρ : ∀ c : S, θ j c = 0 → ϖ ∣ ρ * c := by
      simpa [mem_colon, Ideal.mem_span_singleton] using hρ
    obtain ⟨b, hb⟩ : ϖ ∣ ρ * a := hρ a (ha j (mem_insert_self j s))
    -- Killing `ϖ` would make another section kill the kernel of `θ j` and equal `θ j`.
    have hρ_ne (i : J) : θ i ρ ≠ 0 := fun h_zero ↦ hρo (by rw [← hθo i, h_zero, map_zero])
    have hϖ_ne (i : J) (hi : i ∈ s) : θ i ϖ ≠ 0 := by
      intro hϖ_zero
      suffices h_eq : θ j = θ i from hj (by rwa [hθ h_eq])
      ext c
      have h_dvd : θ i ϖ ∣ θ i (ρ * (algebraMap O S (θ j c) - c)) :=
        map_dvd (θ i) (hρ _ (by simp))
      simpa [hϖ_zero, hρ_ne, sub_eq_zero] using h_dvd
    have hb_zero (i : J) (hi : i ∈ s) : θ i b = 0 := by
      simpa [ha i (mem_insert_of_mem hi), hϖ_ne i hi] using congrArg (θ i) hb
    -- `χ ρ` is a unit, and `χ (ρ a) = χ ϖ * χ b` with `g ∣ χ ϖ` and `g ^ #s ∣ χ b`.
    have h_ρa : χ ρ * χ a = χ ϖ * χ b := by rw [← map_mul, hb, map_mul]
    rw [card_insert_of_notMem hj, pow_succ', ← (hχ ρ hρo).dvd_mul_left, h_ρa]
    exact mul_dvd_mul (hg j) (ih b hb_zero)

include ho

attribute [local simp] OverMorphism.ext_iff sub_smul pow_succ' specOver.map in
/-- Let y be full over V, reducing along V → k above a prime w ∋ β − b with β − b coprime to βBar
− b, and z a (β − b)^M-torsion point over a local k-algebra B with k-point π. One τ in ker π
serves all isogenies ψ from A_y to abelian schemes, injective families c of w-torsion
sections and ring maps G: B → B', with e the number of c_i through π(z): if υu = z, υ times
each torsion section in ker ψ is a c_i, and ψ(u) vanishes along G, then G(τ)^e = 0; if all
c_i lie in ker ψ and G(τ)^e = 0, then ψ(z) vanishes along G. -/
lemma exists_ker_parameter {b : ℤ} (hb : x.baseHom (D.β - b) = 0) (co : IsCoprime (D.β - b) (star
  D.β - b)) M {B} [CommRing B] [IsLocalRing B] [Algebra k B] (z : _ ⟶ y.groupScheme) (hz : (D.β -
  b) ^ M • z = 0) (π : B →ₐ[k] k) : ∃ τ, π τ = 0 ∧ ∀ ⦃A⦄ [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A)
  [IsIsogeny ψ] ⦃C : Type⦄ (c : C ↪ torsionBySet (𝓞 E) _ (ker x.baseHom)) ⦃B'⦄ [CommRing B']
    (G : B →+* B') ⦃s :
  Spec ⟨B'⟩ ⟶ _⦄ (a : Over.mk s ⟶ (Over.map (specMap φ)).obj (specOver k B)),
    a.left = specMap G → let t := G τ ^ Nat.card {s // toUnit _ ≫
    e.torsionPoint (c s).val = (Over.map (specMap φ)).map (specOver.map π) ≫ z}; (∀ (υ : 𝓞 E) u,
    υ • u = z → (∀ s, e.torsionPoint s ≫ ψ = 0 → ∃ i, (c i).val = υ • s) → (a ≫ u) ≫ ψ = 0 → t =
    0) ∧
    ((∀ s, e.torsionPoint (c s).val ≫ ψ = 0) → t = 0 → a ≫ z ≫ ψ = 0) := by
  algebraize [φ]; obtain ⟨F, ⟨Z, -, -, _, hs, H⟩, r, c, hc⟩ := y.finite_flat_surjective_smul
    (pow_ne_zero M.succ (co.ne_zero_or_ne_zero.rec _root_.id (by aesop))),
    exists_lie_line y ho.baseHom_eq_comp hb, co.pow_left (m := M.succ)
  choose S ι _ _ _ h₀ hι using exists_finite_kernel_ring F.toIsFinite
  obtain ⟨⟨z', rfl⟩, _⟩ := hι z (by simp [mul_smul, *]), @free_of_flat_of_isLocalRing V S
  obtain ⟨γ, W, w⟩ := by simpa [Spec.map_surjective.exists] using homMk_surjective z'
  let o : S →ₐ[V] k :=
    { toRingHom := .comp π γ.hom, commutes' := by simp [W, algebraMap_toAlgebra] }
  let p := specOver.map ((inlAlgHom V k k).comp o) ≫ ι
  have f T (v : T ⟶ _) := by simpa [-OverMorphism.ext_iff] using v ≫= h₀
  choose v₀ hu using specOver.map_bijective.2.exists.1 (hι (Z 1 + p) (by simp [p, *]))
  choose T K using forall_imp_iff_exists_imp.1 (@_root_.id (∀ T, (v₀ T).snd = 0))
  let τ := algebraMap k _ (o T) - γ T
  use τ, by simp +zetaDelta, fun A _ ψ _ C κ _ _ G s a ha ↦ ?_
  choose x Y using fun s ↦ by simpa using specOver.map_bijective.2.exists.1 (hι
    (toUnit (specOver V V) ≫ e.torsionPoint (κ s)) ((κ s).rec (by simp_all)))
  have hi : x.Injective := fun s t h ↦ κ.inj' (Subtype.ext (e.injective (by simp [← Y, h])))
  let ϖ j a := algebraMap V S (x j a) - a
  have U a h := ((IsLocalHom.of_surjective π (⟨_, π.commutes' ·⟩)).map_nonunit (γ a) h).map G
  let χ := G.comp γ.hom
  obtain ⟨⟨_, -, hJ⟩, _⟩ := exists_ideal_le_ker_iff_factors ζ[A].left (ι ≫ ψ).left,
    Finite.of_injective x hi, @IsClosedImmersion.spec_of_quotient_mk ⟨S⟩
  use fun υ u hz C' h ↦ ?_, ?_
  on_goal 2 =>
    simp only [↓eq_zero_iff_factors_zero_section, tensorUnit_left, comp_left, ← Y, assoc,
      specMap, specOver.map, OverMorphism.ext_iff, map_obj_left, mk_left, toUnit_left,
      map_obj_hom, mk_hom, algebraMap_self, ofHom_id, Spec.map_id, Category.id_comp, ←
      Spec.map_comp_assoc, map_map_left, homMk_left, w, cancel_mono, Spec.map_inj,
      CommRingCat.hom_ext_iff, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom,
      RingHom.ext_iff, coe_comp, coe_coe, Function.comp_apply, Nat.card_eq_fintype_card, ha]
  on_goal 1 =>
    simp only [specMap, specOver.map, OverMorphism.ext_iff, map_obj_left, mk_left, comp_left,
      tensorUnit_left, toUnit_left, map_obj_hom, mk_hom, algebraMap_self, ofHom_id,
      Spec.map_id, Category.id_comp, ← Y, ← Spec.map_comp_assoc, map_map_left, homMk_left, w,
      cancel_mono, Spec.map_inj, CommRingCat.hom_ext_iff, CommRingCat.hom_comp,
      ConcreteCategory.hom_ofHom, RingHom.ext_iff, coe_comp, coe_coe, Function.comp_apply,
      Nat.card_eq_fintype_card]
  · choose c f using fun j ↦ show ∃ a, χ (ϖ j a) ∣ if ∀ a, φ (x j a) = o a then G τ else 1
      by split; exacts [⟨T, by simp +zetaDelta [*]⟩, (not_forall.1 ‹_›).imp fun _ _ ↦
      (U _ (by simpa [ϖ, W])).dvd]
    simpa [prod_ite, Fintype.card_subtype, ← map_prod, show χ (∏ j, ϖ j (c j)) = 0 from
      le_ker_iff_factors.2 ((ker_factors_of_torsionPoint e ψ (υ • 𝟙 _) (C' · · |>.rec fun i g ↦
      ((le_ker_iff_factors (γ := x i)).1 (by simp [prod_eq_zero (mem_univ i), ϖ])).imp (by simp_all
      [← assoc, map_smul])) _ h).imp fun _ h ↦ (cancel_mono ι.left).1 (by simpa [w, ha, hz, χ] using
      h)) (Submodule.mem_span_singleton_self _)] using! univ.prod_dvd_prod_of_dvd _ _ (fun _ ↦ f ·)
  intro hC h0
  have tangentZero (v : S →ₐ[V] k[ε]) (l : ∀ a : S, (v a).fst = o a)
      (n : (v T).snd = 0) (test : S) : (v test).snd = 0 := by
    obtain ⟨a, h⟩ := H (c • (specOver.map v ≫ ι - p)) (by simp [p, l])
    let scale : k[ε] →ₐ[V] k[ε] :=
      (TrivSqZeroExt.map (a • (LinearMap.id : k →ₗ[k] k))).restrictScalars V
    have torsion (q : specOver V k[ε] ⟶ specOver V S) :
        (D.β - b) ^ M.succ • (q ≫ ι) = 0 := by simpa only [pow_succ'] using f _ q
    have scaled :
        (1 - r * (D.β - b) ^ M.succ) • (specOver.map v ≫ ι - p) +
            specOver.map scale ≫ p = specOver.map scale ≫ specOver.map v₀ ≫ ι := by
      rw [← hs, smul_smul, mul_comm, eq_sub_of_add_eq' hc, ← add_left_inj, ← comp_add, ← hu] at h
      exact h
    have fixed : (1 - r * (D.β - b) ^ M.succ) • (specOver.map v ≫ ι - p) =
        specOver.map v ≫ ι - p := by
      simp only [sub_smul, one_smul, mul_smul, smul_sub, torsion, p, smul_zero, sub_zero]
    have base : specOver.map scale ≫ p = p := by
      simp [scale, p, ← map_comp_assoc]
    rw [fixed, base, sub_add_cancel] at scaled
    have maps : v = scale.comp v₀ := specOver.map_bijective.injective (by
      rw [specOver.map_comp_assoc] at scaled
      let : Mono ι := Over.mono_of_mono_left ι
      exact (cancel_mono ι).1 scaled)
    have component (x : S) : (v x).snd = a * (v₀ x).snd := by
      rw [maps]
      simp [scale, smul_eq_mul]
    rw [component, mul_eq_zero] at n ⊢
    exact n.imp_right (fun hn ↦ K hn test)
  refine (hJ χ).1 fun a ha ↦ zero_dvd_iff.1 (h0 ▸ ?_)
  exact pow_card_dvd_of_sections tangentZero (hi.comp Subtype.val_injective) Subtype.prop
    (fun b hb ↦ U b hb.isUnit) (g := G τ) (fun j ↦ by simp +zetaDelta [j.property, W])
    Finset.univ a (fun j _ ↦ (hJ _).2 (hC j) ha)

include hw

/-- Let x over k reduce a full y, w = ker(O_E → k) good, T = (E/O_E)ⁿ[w]. Some non-zero t in T
reduces to 0. For some additive ν: T → A_x[w](k), each z in A_x[w](B), B local, π: B → k,
has τ in ker π with τ^{#ν⁻¹(πz)} = 0 and, if πz = 0, z ≡ 0 mod τ. -/
lemma exists_param_pow_card_eq_zero : let T := torsionBySet (𝓞 E) _ (ker x.baseHom); ∃ ν :
    T →+ placeTorsion x k, (∃ t ∈ T, t ≠ 0 ∧ toUnit (Over.map (specMap φ) (specOver k k)) ≫
    e.torsionPoint t = 0) ∧ ∀ B [CommRing B] [IsLocalRing B] [Algebra k B] z (π : B →ₐ[k] k), ∃ τ,
    π τ = 0 ∧ τ ^ Nat.card {s // ν s = placeTorsionMap π z} = 0 ∧ (placeTorsionMap π z = 0 →
    ∀ C [CommRing C] [Algebra k C] (G : B →ₐ[k] C), G τ = 0 → placeTorsionMap G z = 0) := by
  intro T
  obtain ⟨⟨-, ⟨-, c, hc, h0, t, ht, H⟩, b, hb, ⟨co⟩⟩, hp⟩ :=
    isGoodAt_ker_spec hw, ho.isGroupBaseChange
  obtain ⟨⟨Z, o, u, ⟨⟩⟩⟩ := exists_lie_line x rfl hb, y.finite_flat_surjective_smul h0
  let ν : T →+ placeTorsion x k :=
    .mk' (fun ⟨s, hs⟩ ↦ ⟨hp.pointEquiv.symm (toUnit _ ≫ e.torsionPoint s), by
      refine (mem_torsionBySet_iff _ _).2 fun a ↦ ?_
      simp [← ModuleObj.comp_smul, (mem_torsionBySet_iff _ _).1 hs a, ← map_smul]⟩)
      (by simp)
  have reduction (s : T) (w : placeTorsion x k) : ν s = w ↔
      toUnit (Over.map (specMap φ) (specOver k k)) ≫ e.torsionPoint s = hp.pointEquiv w.val := by
    simp only [ν, AddMonoidHom.mk'_apply, Subtype.ext_iff, LinearEquiv.symm_apply_eq]
  refine ⟨ν, (and_iff_right_of_imp fun K ↦ ?_).mpr ?_⟩
  · let z : placeTorsion x k[ε] := ⟨Z 1, by simp_all [mem_torsionBySet_iff]⟩
    obtain ⟨τ, _, hτ, hzero⟩ := K _ z (fstHom k k k)
    have hz : placeTorsionMap (fstHom k k k) z = 0 := Subtype.ext (u 1)
    by_contra! none
    have hcard : Nat.card {s : T // ν s = 0} = 1 := by
      refine Nat.card_eq_one_iff_exists.2 ⟨⟨0, map_zero ν⟩, ?_⟩
      rintro ⟨s, hs⟩
      apply Subtype.ext
      apply Subtype.ext
      by_contra nz
      exact (none s.val s.property nz) (by simpa using (reduction s 0).mp hs)
    rw [hz, hcard, pow_one] at hτ
    exact o (by simpa [placeTorsionMap, z, Subtype.ext_iff] using hzero hz _ (.id ..) hτ)
  · rintro B _ _ _ ⟨z, hz⟩ π
    simp only [mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall, mem_ker] at hz
    obtain ⟨τ, hτ, K⟩ := exists_ker_parameter e ho hb co 1 (hp.pointEquiv z) (by simp [*]) π
    have naturality : hp.pointEquiv (specOver.map π ≫ z) =
        (Over.map (specMap φ)).map (specOver.map π) ≫ hp.pointEquiv z := by
      simp [IsGroupBaseChange.pointEquiv]
    refine ⟨τ, hτ, ?_, ?_⟩
    · have powerZero := (K (c • 𝟙 _) (.refl (α := T)) (.id _) (𝟙 _) (by simp)).1
        t (hp.pointEquiv z) (by simpa [sub_smul] using hz _ ht) (fun s hs ↦ by
          refine ⟨⟨t • s, (mem_torsionBySet_iff _ _).2 fun a ↦ ?_⟩, rfl⟩
          simpa [mul_smul] using ((Ideal.torsionOf _ _
            s).span_singleton_le_iff_mem.2 (e.injective (by simpa [map_smul] using hs)) <|
            H ⟨a.val, a.property, mul_comm ..⟩)) (by simp [*])
      simpa only [reduction, placeTorsionMap, naturality, RingHom.id_apply,
        Function.Embedding.refl_apply, LinearMap.coe_mk, AddHom.coe_mk] using powerZero
    · intro h C _ _ G hG
      apply Subtype.ext
      have hpoint : specOver.map π ≫ z = 0 := congrArg Subtype.val h
      have zeroAt : (Over.map (specMap φ)).map (specOver.map π) ≫ hp.pointEquiv z = 0 := by
        rw [← naturality, hpoint, map_zero]
      exact hp.pointEquiv.map_eq_zero_iff.1 ((K (𝟙 _) (.punit 0) G
        ((Over.map _).map (specOver.map G)) rfl).2 (by simp) (by simp [zeroAt, hG]))

end GRH
