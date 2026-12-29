/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.BaseChange.WeilDataExtension
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.BaseChange.ParahoricColumns
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.BaseChange.BaseChangeLevel

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: cyclic base change of prime degree for definite unitary groups (weak lift, local
matching). Only existence is proved, for a lift from U(n) over E to U(n) over E' (not GL_n), with
E'/E tame and E containing enough roots of unity. Hecke polynomials match where the place splits
completely and an auxiliary character is trivial, tame types are kept, and class sums are compared
directly, without stabilisation. Source: J.-P. Labesse, Changement de base CM et séries discrètes,
in On the stabilization of the trace formula, 2011, Cor. 5.3, and Cohomologie, stabilisation et
changement de base, Astérisque 257, 1999; J. Arthur and L. Clozel, Simple algebras, base change, and
the advanced theory of the trace formula, Ann. Math. Studies 120, 1989; local matching after P.
Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013, Prop. 2.1 (norms
inverted inside O[γ]) and J.-P. Labesse, Fonctions élémentaires et lemme fondamental pour le
changement de base stable, Duke Math. J. 61, 1990.

This file: Twisted trace over E' is proportional to trace over E for matching functions. Existence
of weak prime-degree base change for definite unitary groups with matched local data. Base change
keeps a pro-p Iwahori eigencharacter, composed with the norm. -/

@[expose] public section

namespace GRH

open Module Filter Matrix Polynomial Space U Matrix.Module

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E'] {μ : (𝔸f E)ˣ →* ℂˣ}
  [CMOver E E'] {E₁ E'' : Type} {n'} [Field E₁] [CMType E₁] [Field E''] [Algebra E₁ E'']
  [CMOver E₁ E''] [Fintype n']

private lemma fixed_of_coboundary {G H : Type*} [Group G] [Group H]
    (ω : G →* G) (θ : H →* H) (e : G →* H)
    (compatible : ∀ g, e (ω g) = θ (e g))
    {s g : G} {u : H} (hu : e s = u * (θ u)⁻¹) (hg : ω g = s⁻¹ * g) :
    θ (e g⁻¹ * u) = e g⁻¹ * u := by
  have h : e s * θ u = u := by rw [hu, mul_assoc, inv_mul_cancel, mul_one]
  rw [map_mul θ, ← compatible, map_inv ω, hg, _root_.mul_inv_rev, inv_inv, map_mul e, mul_assoc, h]

private lemma fixed_conjugate_of_twisted_norm {G : Type*} [Group G] (ω : G →* G)
    {δ ν a g : G} (commute : Commute a ν) (hn : δ * ω ν = ν * δ)
    (hg : ω g = (a * δ)⁻¹ * g) : ω (g⁻¹ * ν * g) = g⁻¹ * ν * g := by
  have step : ω ν = δ⁻¹ * ν * δ := by
    rw [mul_assoc, ← hn, inv_mul_cancel_left]
  calc
    _ = g⁻¹ * (a * ν) * a⁻¹ * g := by
      rw [map_mul ω, map_mul ω, map_inv ω, hg, step]
      group
    _ = _ := by rw [commute.eq]; group

attribute [local simp] mul_assoc in
private lemma matching_move_bijection [Fintype n] {σ : Gal(E'/E)}
    {j : U (stdSpace E n).J →* U (1 : Matrix n n E')}
    {e : U (1 : Matrix n n E') →* Gf E' n}
    {ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')}
    (τ : U (1 : Matrix n n E') ≃* U (1 : Matrix n n E')) (hτ₀ : ∀ z, τ z = ω z)
    (ij : Function.Injective j) (ie : Function.Injective e)
    (hτ : ∀ z, e (ω z) = galoisGf σ (e z))
    (hj : ∀ γ, e (j γ) = baseChangeGf ((stdSpace E n).embFin γ))
    (fj : ∀ γ, ω (j γ) = j γ)
    (fτ : ∀ z, ω z = z → ∃ γ, j γ = z)
    {K : Subgroup (Gf E' n)} {A : U (1 : Matrix n n E') → U (1 : Matrix n n E')}
    {B : U (1 : Matrix n n E') → Gf E' n} {Good : U (1 : Matrix n n E') → Prop}
    (conjugates : ∀ {ν ν'} g, Good ν → g * ν = ν' * g →
      Good ν' ∧ A ν' = g * A ν * g⁻¹ ∧ B ν' = e g * B ν * (e g)⁻¹)
    (nc : ∀ x δ, twistedNorm (galoisGf σ) (finrank E E') (x⁻¹ * e δ * galoisGf σ x) =
      x⁻¹ * e (twistedNorm ω (finrank E E') δ) * x)
    (M : ∀ m δ, e (twistedNorm ω m δ) = twistedNorm (galoisGf σ) m (e δ))
    (nA : ∀ {γ}, Good (j γ) → twistedNorm ω (finrank E E') (A (j γ))⁻¹ = j γ)
    {x : Gf E' n} {δ g : U (1 : Matrix n n E')} {k : Gf E' n} (hk : k ∈ K)
    {y : Gf E n} {γ : U (stdSpace E n).J}
    (ey : baseChangeGf y = e g⁻¹ * (B (twistedNorm ω (finrank E E') δ) * x * k))
    (eγ : j γ = g⁻¹ * twistedNorm ω (finrank E E') δ * g)
    (hg : ω g = (A (twistedNorm ω (finrank E E') δ) * δ)⁻¹ * g)
    (good : Good (twistedNorm ω (finrank E E') δ)) (p : Gf E n × U (stdSpace E n).J) :
    Set.BijOn (fun a ↦ (g * j a)⁻¹)
      {a | y⁻¹ * (stdSpace E n).embFin a * p.1 ∈ K.comap baseChangeGf ∧ a⁻¹ * γ * a = p.2}
      {a ∈ {a | ((B (j p.2))⁻¹ * baseChangeGf p.1)⁻¹ * e a * x ∈ K ∧
        a⁻¹ * (A (j p.2))⁻¹ * τ a = δ} | Good (j p.2)} := by
  let ν := twistedNorm ω (finrank E E') δ
  change baseChangeGf y = e g⁻¹ * (B ν * x * k) at ey
  change j γ = g⁻¹ * ν * g at eγ
  change ω g = (A ν * δ)⁻¹ * g at hg
  have forward (a) (c : a⁻¹ * γ * a = p.2) : (g * j a)⁻¹ * ν = j p.2 * (g * j a)⁻¹ := by
    rw [← c, map_mul, map_mul, map_inv, eγ]
    group
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨b, c⟩
    obtain ⟨h, hA, hB⟩ := conjugates _ good (forward a c)
    refine ⟨⟨?_, ?_⟩, h⟩
    · simpa [hB, ey, hj, mul_assoc] using inv_mem (mul_mem hk b)
    · simp only [hτ₀, hA, hg, fj, _root_.mul_inv_rev, inv_inv, mul_assoc, map_mul, map_inv,
        mul_inv_cancel_left]
      change (A ν)⁻¹ * (A ν * δ) = δ
      exact inv_mul_cancel_left _ _
  · intro a _ b _ h
    exact ij (mul_left_cancel (inv_injective h))
  · rintro a ⟨⟨b, c⟩, d⟩
    have eq : a⁻¹ * (A (j p.2))⁻¹ * ω a = δ := by simpa only [hτ₀] using c
    have conjugate : a⁻¹ * j p.2 = ν * a⁻¹ := ie (by
      simp [ν, ← eq, hτ, nc, M, nA d, -mul_assoc, -map_inv, e.map_inv a])
    obtain ⟨_, hA, hB⟩ := conjugates _ d conjugate
    have imageA : ω a = A (j p.2) * a * δ := by
      have factor := congrArg (fun h ↦ A (j p.2) * a * h) eq
      group at factor
      exact factor
    have relation : A (j p.2) * a = a * A ν := by
      rw [hA]
      group
    obtain ⟨a', ha⟩ := fτ (a * g)⁻¹ (by
      rw [map_inv, map_mul, hg, imageA]
      congr 1
      calc
        _ = (A (j p.2) * a) * (A ν)⁻¹ * g := by group
        _ = _ := by rw [relation]; group)
    refine ⟨a', ⟨?_, ij ?_⟩, by simp [ha]⟩
    · simpa [hB, ey, ← hj, ha, mul_assoc] using inv_mem (mul_mem b hk)
    · rw [map_mul, map_mul, map_inv, ha, eγ]
      have equation : a * ν * a⁻¹ = j p.2 := by
        calc
          _ = a * (ν * a⁻¹) := mul_assoc _ _ _
          _ = a * (a⁻¹ * j p.2) := congrArg (a * ·) conjugate.symm
          _ = _ := mul_inv_cancel_left _ _
      simpa using equation

private lemma exists_matching_point [Fintype n] {σ : Gal(E'/E)}
    {K : Subgroup (Gf E' n)}
    {j : U (stdSpace E n).J →* U (1 : Matrix n n E')}
    {e : U (1 : Matrix n n E') →* Gf E' n} {ω : U 1 →* U 1}
    (hτ : ∀ z, e (ω z) = galoisGf σ (e z))
    (fσ : ∀ z, galoisGf σ z = z → ∃ y : Gf E n, baseChangeGf y = z)
    (fτ : ∀ z, ω z = z → ∃ γ, j γ = z)
    (coh : ∀ s ∈ K, twistedNorm (galoisGf σ) (finrank E E') s = 1 →
      ∃ k ∈ K, galoisGf σ k = s⁻¹ * k)
    (nc : ∀ x δ, twistedNorm (galoisGf σ) (finrank E E') (x⁻¹ * e δ * galoisGf σ x) =
      x⁻¹ * e (twistedNorm ω (finrank E E') δ) * x)
    (hasse : ∀ u s, e s = u * (galoisGf σ u)⁻¹ → twistedNorm ω (finrank E E') s = 1 →
      ∃ g, ω g = s⁻¹ * g)
    {x B : Gf E' n} {δ ν A : U (1 : Matrix n n E')}
    (semiconjugate : δ * ω ν = ν * δ) (commutes : Commute A ν)
    (norm : twistedNorm ω (finrank E E') (A * δ) = 1)
    (member : (B * x)⁻¹ * e (A * δ) * galoisGf σ (B * x) ∈ K) :
    ∃ k ∈ K, ∃ (g : U (1 : Matrix n n E')) (y : Gf E n) (γ : U (stdSpace E n).J),
      ω g = (A * δ)⁻¹ * g ∧
      baseChangeGf y = e g⁻¹ * (B * x * k) ∧ j γ = g⁻¹ * ν * g := by
  obtain ⟨k, hk, relation⟩ := coh _ member (by
    rw [nc (B * x) (A * δ), norm, map_one, mul_one, inv_mul_cancel])
  have split : e (A * δ) = B * x * k * (galoisGf σ (B * x * k))⁻¹ := by
    rw [map_mul (galoisGf σ), relation]
    simp only [map_mul]
    group
  obtain ⟨g, hg⟩ := hasse (B * x * k) (A * δ) split norm
  obtain ⟨y, ey⟩ :=
    fσ (e g⁻¹ * (B * x * k)) (fixed_of_coboundary ω (galoisGf σ) e hτ split hg)
  obtain ⟨γ, eγ⟩ := fτ (g⁻¹ * ν * g)
    (fixed_conjugate_of_twisted_norm ω commutes semiconjugate hg)
  exact ⟨k, hk, g, y, γ, hg, ey, eγ⟩

attribute [local implicit_reducible] stdSpace in
attribute [local simp] Function.Injective _root_.GRH.Gf.atPlace RingHom.comp in
private lemma trace_baseChange_compatibility [Fintype n] {σ : Gal(E'/E)} :
    let j : U (stdSpace E n).J →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM _)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let e : U (1 : Matrix n n E') →* Gf E' n := U.map (algebraMap E' _)
    Function.Injective j ∧ (stdSpace E' n).embFin = e ∧ Function.Injective e ∧
      (∀ γ, e (ω γ) = galoisGf σ (e γ)) ∧
      (∀ γ, e (j γ) = baseChangeGf ((stdSpace E n).embFin γ)) ∧
      (∀ γ, ω (j γ) = j γ) ∧ ∀ g : Gf E n, galoisGf σ (baseChangeGf g) = baseChangeGf g := by
  intro j ω e
  simp +zetaDelta [baseChangeGf, U.map, DFunLike.ext_iff, Gf.val_ext_iff,
    Units.ext_iff, ← ext_iff]

open Function in
attribute [local implicit_reducible] stdSpace in
attribute [local simp] Function.Injective _root_.GRH.Gf.atPlace RingHom.comp mul_assoc in
omit [CMOver E E'] in
private lemma trace_galois_descent [Fintype n] {σ : Gal(E'/E)} [IsStep (E := E) E' μ]
    (hσ : σ ≠ 1) :
    let j : U (stdSpace E n).J →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM _)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    (∀ g : Gf E' n, galoisGf σ g = g → ∃ k : Gf E n, baseChangeGf k = g) ∧
      ∀ g, ω g = g → ∃ k, j k = g := by
  intro j ω
  have finite g (h : galoisGf σ g = g) : ∃ k : Gf E n, _ ∧ baseChangeGf k = g :=
    mem_range_map _ (adeleMap_injective _) (by simp) _
      (ext (adeleMap_galois_descent hσ congr($(h).val.val · ·) |>.choose_spec))
  have rational g (h : ω g = g) : ∃ k, j k = g :=
    (mem_range_map _ (by simp) (by simp) _
      (ext (galois_descent_prime hσ congr($(h).val.val · ·) |>.choose_spec))).imp (by tauto)
  exact ⟨fun g h ↦ (finite g h).imp (fun _ hx ↦ hx.2), rational⟩

attribute [local simp] _root_.GRH.Gf.atPlace RingHom.comp in
private noncomputable def adelic_galois_equivalence [Fintype n] (σ : Gal(E'/E)) :
    Gf E' n ≃* Gf E' n := by
  apply (galoisGf σ).toMulEquiv (galoisGf σ⁻¹) <;> ext <;>
    simp only [Gf.atPlace, U.map, MonoidHom.coe_comp, Function.comp_apply, Gf.codRestrict_apply,
      Gf.subtype_apply, GeneralLinearGroup.map_apply, adeleMap_adeleMap, RingHom.comp,
      RingHom.coe_coe, AlgEquiv.coe_inv, AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply,
      evalAt_apply, MonoidHom.id_apply] <;> erw [adeleMap_id]

private noncomputable def rational_galois_equivalence [Fintype n] (σ : Gal(E'/E)) :
    U (1 : Matrix n n E') ≃* U (1 : Matrix n n E') := by
  let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
  apply ω.toMulEquiv (mapEnd (map_star_CM ↑σ⁻¹)) <;> ext <;> simp [ω, U.map]

private lemma semiconjBy_twistedNorm_of_map {G H : Type*} [Group G] [Group H]
    {ω : G →* G} {θ : H →* H} {e : G →* H} (injective : Function.Injective e)
    (commutes : ∀ g, e (ω g) = θ (e g)) {p : ℕ} (δ : G)
    (conjNorm : twistedNorm θ p ((e δ)⁻¹ * e δ * θ (e δ)) =
      (e δ)⁻¹ * e (twistedNorm ω p δ) * e δ) :
    SemiconjBy δ (ω (twistedNorm ω p δ)) (twistedNorm ω p δ) := by
  apply injective
  simp only [map_mul, commutes]
  have cyclic := congrArg (e δ * ·) conjNorm
  simpa [map_twistedNorm e commutes, map_twistedNorm θ (congrFun rfl), mul_assoc] using cyclic


private lemma trace_mul_intertwiner_conjugate {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] (ω : G →* G) (ρ : G →* End ℂ V) (s : End ℂ V)
    (intertwines : ∀ g, s * ρ g = ρ (ω g) * s) (g a : G) :
    (ρ (g⁻¹ * a * ω g) * s).trace ℂ V = (ρ a * s).trace ℂ V := by
  calc
    _ = (ρ g⁻¹ * (ρ a * (ρ (ω g) * s))).trace ℂ V := by simp only [map_mul, mul_assoc]
    _ = ((ρ a * (s * ρ g)) * ρ g⁻¹).trace ℂ V := by
      rw [← intertwines, LinearMap.trace_mul_comm]
    _ = _ := by rw [mul_assoc, mul_assoc s, ← map_mul, mul_inv_cancel, map_one, mul_one]

open Function in
attribute [local implicit_reducible] stdSpace in
attribute [local simp] Function.Injective _root_.GRH.Gf.atPlace RingHom.comp mul_assoc in
/-- Twisted trace identity for a step E'/E: if norm-one elements of integral K are σ-coboundaries
and L ≤ K is open, σ-stable, there are c ≠ 0 and a σ-intertwiner t on base-changed forms with
tr(T't) = c tr T for operators of matching pairs (f, φ). -/
lemma twisted_trace_identity [Fintype n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) [IsStep (E := E) E' μ] κ {K L}
    (hK : K ≤ Kf _ n) (hL : L ≤ K) (oL : L.IsOpen) (σL : L.comap (galoisGf σ) = L) (coh : ∀ s ∈ K,
  twistedNorm (galoisGf σ) (finrank E E') s = 1 → ∃ t ∈ K, galoisGf σ t = s⁻¹ * t) : ∃ c ≠ 0, ∃ t :
  End ℂ _, (∀ g ψ, t (formTranslation _ _ g ψ) = formTranslation _ _ (galoisGf σ g) (t ψ)) ∧ ∃ h,
  ∀ f φ, IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (normKer _ μ) baseChangeGf K f φ →
  ∀ T T', IsOperatorOf ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf) T f → IsOperatorOf
  ((stdSpace ..).formTranslation κ.baseChange) L T' φ → (T' * t.restrict h).trace ℂ _ =
  c * T.trace ℂ _ := by
  have w := exists_twisted_weightRep_trace (n := n) hσ κ
  extract_lets j ω ρ at w
  let e : U 1 →* Gf E' n := U.map (algebraMap E' _)
  obtain ⟨finiteDescent, rationalDescent⟩ := trace_galois_descent (n := n) hσ
  have fσ : ∀ g, galoisGf σ g = g → ∃ k : Gf E n, baseChangeGf k = g := finiteDescent
  have fτ : ∀ g, ω g = g → ∃ k, j k = g := rationalDescent
  let τ := rational_galois_equivalence (n := n) σ
  let θ := adelic_galois_equivalence (n := n) σ
  obtain ⟨jInjective, X, eInjective, action, embedding, fixed, ι⟩ :=
    trace_baseChange_compatibility (n := n) (σ := σ)
  have ij : Injective j := jInjective
  have ie : Injective e := eInjective
  have hτ (γ : U (1 : Matrix n n E')) : e (ω γ) = galoisGf σ (e γ) := action γ
  have hj (γ : U (stdSpace E n).J) : e (j γ) = baseChangeGf ((stdSpace E n).embFin γ) :=
    embedding γ
  have fj (γ : U (stdSpace E n).J) : ω (j γ) = j γ := fixed γ
  obtain ⟨s, hs, w⟩ := w
  have M := map_twistedNorm e hτ
  have level : K.comap baseChangeGf ≤ Kf E n :=
    fun _ ↦ baseChangeGf_mem_Kf.1 ∘ @hK _
  obtain ⟨c, hc, _, _, H⟩ := isSampleTotal_twisted_trace (stdSpace E n)
    κ 1 continuous_id level (L.comap_mono hL)
    (continuous_baseChangeGf.isOpen_preimage _ oL) rfl 1 (by simp) 1 (by simp)
  have samples := isSampleTotal_twisted_trace (stdSpace E' n) κ.baseChange θ
    (continuous_map : Continuous (galoisGf σ⁻¹)) hK hL oL σL τ
  rw [X] at samples
  obtain ⟨d, hd, t, R, H'⟩ := samples hτ s hs
  refine ⟨d / c, div_ne_zero hd hc, _, ?_, R, fun f φ h _ _ a i ↦ ?_⟩
  · intro g ψ
    ext
    simp only [LinearMap.coe_restrict_apply, formTranslation_apply_apply_coe, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.compLeft_apply, LinearMap.funLeft_apply,
      rightRegular_apply_apply, map_mul]
    rw [show θ.symm (galoisGf σ g) = g from θ.left_inv g]
  rw [div_mul_eq_mul_div, eq_div_iff hc]
  have nc x δ := M _ δ ▸ @twistedNorm_conj _ _ _ (finrank E E') x (by exact Subtype.ext (
             adeleMap_pow_finrank_eq_one (σ := σ) ▸ (finrank ..).rec (by tauto) (by tauto) x : _ =
    x.val.map 1)) _
  let q (δ : U 1) := (δ.val : GL n E').val.charpoly
  have cq δ : (e δ).val.val.charpoly = (q δ).map _ := charpoly_map ..
  let C (P : E'[X]) : Prop :=
    P.map (algebraMap _ (𝔸f E')) ∈
      (fun g : Gf E' n ↦ g.val.val.charpoly) ''
        (baseChangeGf '' Function.support f ∪
          twistedNorm (galoisGf σ) (finrank E E') '' Function.support φ) ∧ σ • P = P
  have fixed {P : E'[X]} (hp : C P) :
      (P.map (algebraMap E' (𝔸f E'))).map (adeleMap σ.toRingHom) =
        P.map (algebraMap E' (𝔸f E')) := by
    calc
      _ = (σ • P).map (algebraMap E' (𝔸f E')) := by
        simp only [smul_eq_map, Polynomial.map_map]
        congr 1
        ext x
        simp
      _ = _ := congrArg (Polynomial.map (algebraMap E' (𝔸f E'))) hp.2
  choose! z hz m using fun {P} (c : C P) ↦ h.2 _ (by exact c.1) (fixed c)
  have fx {ν} δ (h : SemiconjBy δ (ω ν) ν) x a : C (q ν) := ⟨⟨x⁻¹ * e ν * x, a,
    by simpa [← cq] using! charpoly_units_conj x.val⁻¹ _⟩, by
    simpa [q, smul_eq_map, ← charpoly_map, ← mul_assoc] using! congr(q (δ⁻¹ * $h))⟩
  choose! _ _ W using fun P (⟨_, c, e⟩ : ∃ δ, C (q δ) ∧ δ.val.val.charpoly = P) ↦ e ▸
    exists_global_root (by simp [← IsGalois.card_aut_eq_finrank]) hσ c.2 (hz c) (cq _)
  choose W u _ V using fun {ν} h ↦ W (q ν) ⟨_, h, rfl⟩ _ ((mul_left_comm ..).trans (mul_comm ..))
    (e ν) (by erw [← map_aeval_matrix]; simp [q]) |> fun w ↦ And.intro w (by simpa using w.1)
  choose! A B hA hB uB using fun {ν} h ↦ exists_and_exists_comm.1 ⟨existsUnique_isRootQuotient
    (isUnit_of_mapMatrix _ ((aeval_algHom_apply (Algebra.ofId ..).mapMatrix ..).subst (@u ν h))),
    existsUnique_isRootQuotient (W h).1⟩
  have cj {ν ν'} g h (H : g * ν = ν' * g) := (by simp [q, ← mul_inv_eq_of_eq_mul H, -mul_assoc] :
    q ν = q ν') |> fun c ↦
    And.intro (c ▸ h) (And.intro ((hA (c ▸ h)).2 _ (c ▸ isRootQuotient_conj H.symm
    (hA h).1)).symm (uB (c ▸ h) _ (c ▸ isRootQuotient_conj (SemiconjBy.map H e).symm (hB h))).symm)
  have cm {ν} h := (cj ν h rfl).2.imp (Commute.inv_left ∘ mul_eq_of_eq_mul_inv) mul_eq_of_eq_mul_inv
  have Z {ν δ} h (hν : SemiconjBy δ (ω ν) ν) := have v := hτ ν ▸ (hν.map e).symm
    (existsUnique_isRootQuotient (V h)).elim (fun _ r _ ↦ eq_inv_mul_of_mul_eq (uB h (e _ * _ * _)
    (((isRootQuotient_map _ (hA h).1).mul (isRootQuotient_conj v
      (isRootQuotient_map _ ((W h).2 _ (hB h))))).mul r)) ▸ r) |> fun r ↦ And.intro (fun y ↦
      m h _ _ (by simp [cq, -mul_assoc]) (isRootQuotient_conj (mul_inv_cancel_right _
    y) ((one_smul ..).substr r))) ((M _ δ).trans ((IsRootQuotient.twistedNorm_eq_mul (by simpa using
      ((hz h).2 _ (cq ν)).2) v r (V h)).trans (congrArg _ (by simpa using nc _ (_ * δ)))))
  choose hz' nA using fun {γ} h ↦ (Z h ((fj γ).substr (cm h).1)).imp_right
    (@ie _ (j γ) <| ·.trans (by simp [twistedNorm]))
  refine (H a).mul_eq_of_double_count (B := U 1) (fun _ : _ × U 1 ↦
    φ (_ * galoisGf σ _) * (ρ _ * s).trace ℂ _) (H' i) (fun y ↦ ((@B (j y.2))⁻¹ * baseChangeGf y.1,
    (@A (j y.2))⁻¹)) ({x : Gf E n × U (stdSpace E n).J | C (q (j x.2))})
    (fun x h ↦ fx 1 (by simp [fj]) (baseChangeGf x.1) (.inl ⟨_,
    left_ne_zero_of_mul h, by simp [hj]⟩)) (fun x c y g ⟨hk, b⟩ ↦
    congrArg₂ _ (.trans (by
      simp only [← b, rational_galois_equivalence, MonoidHom.toMulEquiv_apply, mul_assoc,
        map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left,
        inv_mul_cancel_left, ι, τ]
      change φ (y.1⁻¹ * ((e g)⁻¹ * ((e (@A (j x.2)))⁻¹ *
        (e (ω g) * galoisGf σ y.1)))) =
        φ (y.1⁻¹ * ((e g)⁻¹ * ((e (@A (j x.2)))⁻¹ *
          (galoisGf σ (e g) * galoisGf σ y.1))))
      rw [hτ]) ((h.1 _ hk _).trans ((hz' c ((@B (j
    x.2))⁻¹ * baseChangeGf x.1)).1 _ (by simp [← hj, (cm c).2]) (.trans (by simp
    [ι]) (nA c ▸ nc ..))).symm)) (by
      change (ρ y.2 * s).trace ℂ _ = _
      rw [← b]
      change (ρ (g⁻¹ * (@A (j x.2))⁻¹ * ω g) * s).trace ℂ _ = _
      rw [trace_mul_intertwiner_conjugate ω ρ s hs, LinearMap.trace_mul_comm,
        w _ _ (nA c), mul_one])) fun (x, δ) ↦ (fun o ↦ ?_) ∘ left_ne_zero_of_mul
  let ν := twistedNorm ω (finrank E E') δ
  have v : SemiconjBy δ (ω ν) ν :=
    semiconjBy_twistedNorm_of_map ie hτ δ (nc (e δ) δ)
  have good : C (q ν) := fx _ v x (.inr ⟨_, o, nc x δ⟩)
  have normOne : twistedNorm ω (finrank E E') ((@A ν) * δ) = 1 := by
    apply ie
    rw [map_one]
    have equation : e ν = e ν * ((@B ν)⁻¹ * (e
        (twistedNorm ω (finrank E E') ((@A ν) * δ)) * @B ν)) := (Z good v).2
    simpa [mul_assoc, inv_mul_eq_one] using left_eq_mul.1 equation
  have commute : Commute ((@A ν)) ν := (cm good).1.inv_left
  let Aν : U (1 : Matrix n n E') := @A ν
  let Bν : Gf E' n := @B ν
  let r : Gf E' n := (e Aν * (e δ * galoisGf σ Bν * (e δ)⁻¹))⁻¹ * Bν
  have transported := ((Z good v).1 x).2 (x⁻¹ * e δ * galoisGf σ x) (nc x δ) o
  have member : (Bν * x)⁻¹ * e (Aν * δ) * galoisGf σ (Bν * x) ∈ K := by
    change (x⁻¹ * r * x)⁻¹ * (x⁻¹ * e δ * galoisGf σ x) ∈ K at transported
    have relation : (x⁻¹ * r * x)⁻¹ * (x⁻¹ * e δ * galoisGf σ x) =
        (Bν * x)⁻¹ * e (Aν * δ) * galoisGf σ (Bν * x) := by
      simp only [r, map_mul]
      group
    exact relation ▸ transported
  have hasse (u : Gf E' n) (s : U (1 : Matrix n n E')) (relation : e s = u * (galoisGf σ u)⁻¹)
      (norm : twistedNorm ω (finrank E E') s = 1) : ∃ g, ω g = s⁻¹ * g :=
    hasse_principle_coboundary hσ u relation norm
  obtain ⟨k, hk, g, y, γ, hg, ey, eγ⟩ := exists_matching_point
    (j := j) (e := e) (ω := ω) (x := x) (B := @B ν) (A := @A ν) (ν := ν) (δ := δ)
    hτ fσ fτ coh nc hasse v commute normOne member
  refine ⟨(y, γ), (g * j ·)⁻¹, fun p ↦ ?_⟩
  have finalBijection := matching_move_bijection
    (j := j) (ω := ω) (e := e) (Good := C ∘ q) (A := @A) (B := @B) (x := x) (δ := δ)
    τ (fun _ ↦ rfl) ij ie hτ hj fj fτ cj nc M nA hk ey eγ hg good p
  exact finalBijection


/-- Weak base change: Z is finite and, for u above w ∉ Z ∪ ZBar, sphericity passes from f to f' at
`IsStepUnramifiedAt` places, and Hecke polynomials at split `IsMatched` places. -/
def IsWeakBaseChange [Fintype n] μ {M M'} Z (f : Gf E n → M → ℂ) (f' : Gf E' n → M' → ℂ) :=
  Set.Finite Z ∧ ∀ w ∉ Z.conjClosure, ∀ u, .below E u = w → (IsStepUnramifiedAt E' μ w →
  f ∈ sphericalAt (rightRegular ℂ ..) w → f' ∈ sphericalAt (rightRegular ℂ ..)
  u) ∧ (IsMatched E' μ w → ∀ hw P, HasHeckePolyAt f w hw P → ∃ hu, HasHeckePolyAt f' u hu P)

/-- Matching local data above a finite set Z: retracts G, G' of the adelic groups, compatible
levels L, L', and bi-invariant functions F_j, F'_j that form pairs for j ∈ P at a level
where σ-cocycles split. -/
def IsLocalMatching μ Z {G G' J} [Group G] [Group G'] a a' L L' P (F : J → G → ℂ) (F' : J → G' →
  ℂ) := ∃ σ ≠ (1 : Gal(E''/E₁)), ∃ r r', ((∀ j, IsBiInvariant L (F j) ∧ IsBiInvariant L' (F' j)) ∧
  IsLocalRetraction a r Z ∧ IsLocalRetraction a' r' (placesAbove _ Z) ∧ Z.Finite ∧ ∀ k, r' (galoisGf
  σ k) ∈ L' ↔ r' k ∈ L') ∧ let M := L'.comap r'; M.comap baseChangeGf = L.comap r ∧ M.IsOpen ∧
    ∃ K ∈ Set.Icc M (localLevel n' (placesAbove _ Z)), CocyclesSplit (finrank E₁ E'') (idem
    (placesAbove _ Z)) K (galoisGf σ) ∧ P ⊆ {j | IsMatchingPairAbove σ μ Z K (F j ∘ r) (F' j ∘ r')}

variable [hμ : IsStep (E := E) E' μ] {u : FinPlace E'} {hw : (u.below E).IsSplit} (hu : u.IsSplit)

/-- For a step (E'/E, μ), the constant functions 1 on trivial local groups are matching local
data (`IsLocalMatching`) above the empty set of places. -/
lemma isLocalMatching_empty : IsLocalMatching (G := Unit) μ ∅ 1 (1 :
  Unit →* Gf E' n') ⊤ ⊤ {()} 1 1 := hμ.exists_gal_ne_one.imp fun _ ↦
  (⟨·, 1, 1, by simp [IsLocalRetraction, Gf.trivialOn, placesAbove, IsBiInvariant, Set.toFinite,
  localLevel, CocyclesSplit, IsMatchingPair, IsNormRoot, IsRootQuotient, twistedNorm_map_eq_prod,
  isOpen_iff_eventually, show idem ∅ = (0 : 𝔸f E') by aesop]; rfl⟩)

private lemma trace_restrict_nonzero_of_submodule_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : End ℂ V) {S T : Submodule ℂ V} (equal : S = T)
    (nonzero : ∀ h, (D.restrict h).trace ℂ ↥T ≠ 0) :
    ∀ h, (D.restrict h).trace ℂ ↥S ≠ 0 := by
  subst T
  exact nonzero

private lemma exists_coboundary_of_complementary_levels [Fintype n] {σ : Gal(E'/E)}
    {K N : Subgroup (Gf E' n)} (Z : Set (FinPlace E))
    (inside : Gf.trivialOn n (placesAbove E' Z)ᶜ ≤ N)
    (outside : Gf.trivialOn n (placesAbove E' Z) ≤ K)
    (coherence : CocyclesSplit (finrank E E') (idem (placesAbove E' Z)) K (galoisGf σ))
    (complement : CocyclesSplit (finrank E E') (idem (placesAbove E' Z)ᶜ) N (galoisGf σ))
    (s : Gf E' n) (hs : s ∈ K ⊓ N) (norm : twistedNorm (galoisGf σ) (finrank E E') s = 1) :
    ∃ t ∈ K ⊓ N, galoisGf σ t = s⁻¹ * t := by
  obtain ⟨t, member, trivial, equation⟩ := coherence s hs.1 norm
  obtain ⟨r, member', trivial', equation'⟩ := complement s hs.2 norm
  simp only [↓← idem_compl, ↓idem_smul_eq_iff_mem_trivialOn, mul_assoc, compl_compl]
    at trivial trivial' equation equation'
  use t * r, mul_mem ⟨member, inside (by simpa using trivial)⟩
    ⟨outside (by simpa using trivial'), member'⟩
  apply Gf.ext
  intro w
  have stable : w.comap σ ∈ placesAbove E' Z ↔ w ∈ placesAbove E' Z := by
    simp [placesAbove]
  simp only [map_mul, map_inv]
  by_cases memb : w ∈ placesAbove E' Z
  · have rOne := Gf.mem_trivialOn.1 trivial' w memb
    have twistedOne : (galoisGf σ r).atPlace w = 1 := by
      rw [atPlace_galoisGf σ _ rfl, Gf.mem_trivialOn.1 trivial' _ (stable.2 memb), map_one]
    have localEqual := Gf.mem_trivialOn.1 equation w memb
    simp only [map_mul, map_inv] at localEqual
    rw [inv_mul_eq_one] at localEqual
    simp only [rOne, twistedOne, mul_one]
    exact eq_inv_mul_of_mul_eq localEqual.symm
  · have tOne := Gf.mem_trivialOn.1 trivial w memb
    have twistedOne : (galoisGf σ t).atPlace w = 1 := by
      rw [atPlace_galoisGf σ _ rfl, Gf.mem_trivialOn.1 trivial _ (memb ∘ stable.1), map_one]
    have localEqual := Gf.mem_trivialOn.1 equation' w memb
    simp only [map_mul, map_inv] at localEqual
    rw [inv_mul_eq_one] at localEqual
    simp only [tOne, twistedOne, one_mul]
    exact eq_inv_mul_of_mul_eq localEqual.symm

private lemma heckeSplit_twist_of_spherical [Fintype n] {σ : Gal(E'/E)}
    {κ : Weight E} {u : FinPlace E'} (hu : u.IsSplit) (hσu : (u.comap σ).IsSplit)
    (t : End ℂ ((stdSpace E' n).forms κ.baseChange))
    (intertwines : ∀ g ψ, t ((stdSpace E' n).formTranslation κ.baseChange g ψ) =
      (stdSpace E' n).formTranslation κ.baseChange (galoisGf σ g) (t ψ))
    (ψ : (stdSpace E' n).forms κ.baseChange)
    (fixed : t ψ ∈ sphericalAt ((stdSpace E' n).formTranslation κ.baseChange) u) (i : ℕ) :
    t (heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hσu i ψ) =
      heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i (t ψ) := by
  let := σ.toAlgHom.toAlgebra
  exact (map_heckeSplit _ _ t fun _ _ ↦ intertwines ..).trans
    (heckeSplit_comp_baseChangeGf _ _ (fun y ↦
      ⟨adeleMap ↑σ⁻¹ (singleAdele u y) _, by
        erw [← adeleMap_apply, adeleMap_adeleMap, σ.toRingEquiv.comp_symm]
        simp⟩) fixed fun k h ↦ by
      simp [Gf.eq_of_supportedOn h (one_mem _) fun v ⟨a, b⟩ ↦ b.elim (v.ext
        (Ideal.comap_injective_of_surjective _ (MulAction.surjective σ) congr($(a).asIdeal)))])

private lemma isMatchingPair_of_three_regions [Fintype n] {σ : Gal(E'/E)}
    {Z X Y : Set (FinPlace E)} {K M N : Subgroup (Gf E' n)}
    {f g h : Gf E n → ℂ} {F G H : Gf E' n → ℂ}
    (disjoint : idem (placesAbove E' X) * idem (placesAbove E' Y) = 0)
    (cover : idem (placesAbove E' X) + idem (placesAbove E' Y) = 1 - idem (placesAbove E' Z))
    (localPair : IsMatchingPairAbove σ μ Z K f F)
    (sphericalPair : IsMatchingPairAbove σ μ X M g G)
    (remainingPair : IsMatchingPairAbove σ μ Y N h H) :
    IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (normKer E' μ)
      baseChangeGf (K ⊓ (M ⊓ N)) (f * (g * h)) (F * (G * H)) := by
  have starFixed (S : Set (FinPlace E)) :
      star (idem (placesAbove E' S)) = idem (placesAbove E' S) := by
    simp only [star_idem, Set.preimage, star_mem_placesAbove, Set.ofPred_mem_eq]
  have intermediate := sphericalPair.mul remainingPair disjoint (idem_mul_self _)
    (idem_mul_self _) (starFixed X) (starFixed Y)
  rw [cover, ← idem_compl] at intermediate
  have orthogonal :
      idem (placesAbove E' Z) * idem (placesAbove E' Z)ᶜ = 0 := by
    rw [idem_compl, mul_sub, mul_one, idem_mul_self, sub_self]
  have combined := localPair.mul intermediate orthogonal (idem_mul_self _) (idem_mul_self _)
    (starFixed Z) (by simp only [idem_compl, star_sub, star_one, starFixed])
  simpa only [idem_compl, add_sub_cancel] using combined

omit [CMOver E E'] in
private lemma baseChange_place_induction {μ} [IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {P : FinPlace E' → Prop}
    (step : ∀ u : FinPlace E', P u → P (u.comap σ)) {u v : FinPlace E'}
    (same : v.below E = u.below E) (initial : P v) : P u := by
  obtain ⟨τ, equal⟩ := FinPlace.exists_gal_comap_eq same
  obtain ⟨power, hp⟩ := (bijective_pow_gal hσ).2 τ
  have iterate (k : ℕ) : P (v.comap (σ ^ k : Gal(E'/E))) := by
    induction k with
    | zero => exact initial
    | succ k ih => exact step _ ih
  rw [← equal, ← hp]
  exact iterate power.val

private lemma restricted_heckeSplit_intertwines [Fintype n] {σ : Gal(E'/E)}
    {κ : Weight E} {u : FinPlace E'} (hu : u.IsSplit) (hσu : (u.comap σ).IsSplit)
    (t : End ℂ ((stdSpace E' n).forms κ.baseChange))
    (intertwines : ∀ g ψ, t ((stdSpace E' n).formTranslation κ.baseChange g ψ) =
      (stdSpace E' n).formTranslation κ.baseChange (galoisGf σ g) (t ψ))
    (L : Submodule ℂ ((stdSpace E' n).forms κ.baseChange))
    (fixed : L ≤ sphericalAt ((stdSpace E' n).formTranslation κ.baseChange) u)
    (tp : ∀ v ∈ L, t v ∈ L) (i : ℕ)
    (sourcePreserves : ∀ v ∈ L,
      heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i v ∈ L)
    (targetPreserves : ∀ v ∈ L,
      heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hσu i v ∈ L) :
    t.restrict tp *
      (heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hσu i).restrict targetPreserves =
      (heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i).restrict sourcePreserves *
        t.restrict tp := by
  ext ψ : 2
  exact heckeSplit_twist_of_spherical hu hσu t intertwines ψ.val (fixed (tp _ ψ.property)) i

/-- Base change along a step: given matching local data with commuting operators A_j, A'_j, P stable
under the A_{o(i)}, and A_{j₀} of nonzero trace on stable spaces through f of generalised
eigenvalues θ, some weak base change eigenform in the image of A'_{j₀} has eigenvalues θ.

Known result: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching). -/
lemma exists_isWeakBaseChange_of_matching [Fintype n] {μ} [hμ : IsStep (E := E) E' μ] [StablyUnram
  E'] {κ} f {Z G G'} [Group G] [Group G'] {a : G →* _} {a' : G' →* _} {L L'} {ι J : Type} {P F F'}
  (hM : IsLocalMatching μ Z a a' L L' P F F') (o : ι → J) (θ : ι → ℂ) j₀ (h₀ : j₀ ∈ P)
  : let ρ := ((stdSpace ..).formTranslation κ).comp a; let ρ' :=
      ((stdSpace E' n).formTranslation κ.baseChange).comp a'
    let A j := heckeFun ρ L (F j); let A' j := heckeFun ρ' L' (F' j); let V := levelSpace ρ L
        let V' := levelSpace ρ' L'; (∀ i j, (∀ x ∈ V, A i (A j x) = A j (A i x)) ∧ ∀ x ∈ V',
          A' i (A' j x) = A' j (A' i x)) → (∀ i, ∀ j ∈ P, ∃ k ∈ P, (∀ x ∈ V, A (o i) (A j x) =
          A k x) ∧ ∀ x ∈ V', A' (o i) (A' j x) = A' k x) → (∀ W : Subrepresentation ρ,
          f ∈ W → let U := (V ⊓ ⨅ i, (A (o i)).maxGenEigenspace (θ i)) ⊓ W.toSubmodule;
          Module.Finite ℂ U →
            ∀ h, ((A j₀).restrict h).trace ℂ U ≠ 0) → ∃ g H, IsEigenform g.val H ∧
          IsWeakBaseChange μ Z f.val g.val ∧ g ∈ V' ∧ g ∈ V'.map (A' j₀) ∧ ∀ i, A' (o i) g =
              θ i • g :=
  by
  obtain ⟨σ, hσ, r, r', ⟨hF, ha, ha', hZ, stableRetraction⟩, hL, O, K, ⟨MK, KZ⟩, coh, Q⟩ := hM
  intro ρ ρ' A A' V V' c M pos
  choose m mK l n₄ un using exists_baseChange_level hσ f.property.1
  let B w := w ∉ Z.conjClosure ∧ ∀ u ∈ placesAbove _ {w}, m u = Kw ..
  let X := {w | B w ∧ w.IsSplit ∧ IsMatched E' μ w}
  let N := localLevel n (placesAbove _ Z)ᶜ m
  let 𝓛 := L'.comap r' ⊓ N
  have kK : K ⊓ N ≤ _ := fun g h ↦ mem_Kf_iff.2 fun u ↦ by_cases (KZ h.1 u) (mK u <| h.2 u ·)
  obtain ⟨LK, oM⟩ := inf_le_inf_right N MK, ha'.2.2 ▸ L'.ker_le_comap r'
  let X' := {u // u.IsSplit ∧ u ∉ placesAbove _ Z ∧ maxCompactAt n u ≤ 𝓛}
  have kv {w S} (h : B w) (s : S ⊆ placesAbove E' {w} := by simp [placesAbove]) :
      Kf .. ⊓ Gf.supportedOn n S ≤ 𝓛 := by
    intro g hg
    have off (u : FinPlace E') (hu : u ∈ S) : u ∉ placesAbove E' Z := by
      change u.below E ∉ Z.conjClosure
      have belong : u.below E = w ∨ star (u.below E) = w := by
        simpa [placesAbove, below_star] using s hu
      rcases belong with same | conjugate
      · simpa only [same] using h.1
      · have same : u.below E = star w := by
          simpa only [star_star] using congrArg star conjugate
        rw [same]
        simpa [Set.conjClosure, or_comm] using h.1
    refine ⟨oM (Gf.supportedOn_le_trivialOn ?_ hg.2), mem_localLevel.2 fun u _ ↦ ?_⟩
    · exact fun u hu ↦ ⟨fun hs ↦ off u hs hu, fun hs ↦ off (star u) hs
        (star_mem_placesAbove.2 hu)⟩
    · by_cases above : u ∈ placesAbove E' {w}
      · rw [h.2 u above]
        exact mem_Kf_iff.1 hg.1 u
      · have trivial := Gf.mem_supportedOn.1 hg.2 u (fun hu ↦ above (s hu))
          (fun hu ↦ above (star_mem_placesAbove.1 (s hu)))
        rw [trivial]
        exact one_mem _
  let j (u : FinPlace E') (e : u.below E ∈ X) : X' :=
    ⟨u, ne_of_apply_ne _ ((below_star u).trans_ne e.2.1), e.1.1, kv e.1⟩
  choose Y y oX eZ cover eL using exists_remaining_places (S := Z) (T := X)
    (fun _ hw ↦ by simpa using hw.1.1) (·.property.1.2)
  choose n₀ n₁ n₂ _ using l _ N (by rw [eZ])
  have oL : 𝓛.IsOpen := O.inter n₀
  obtain ⟨oZ, _, _, T, -, hT⟩ := (Gf.supportedOn_le_trivialOn (S :=
    placesAbove _ Z) (by simp)).trans (eL ▸ trivialOn_le_localLevel), (stdSpace
    ..).finite_formTranslation_levelSpace κ (K :=
    𝓛.comap _) (continuous_baseChangeGf.isOpen_preimage _ oL),
    (stdSpace ..).finite_formTranslation_levelSpace κ.baseChange oL, exists_inf_trivialOn_le oL
  choose e₁ w st cm R r₀ r₁ r₂ r₃ using exists_commuting_hecke_family a r (𝓛.comap _) (fun _ h ↦
    baseChangeGf_mem_Kf.1 (kK (LK h))) (hF · |>.1) (·.property.2.1) (fun x : X ↦
    ⟨x.property.1.1,
        fun _ h ↦ kv x.property.1 .rfl (h.imp baseChangeGf_mem_Kf.2 baseChangeGf_mem_supportedOn)⟩)
    ha congr($hL ⊓ $((congrArg _ eL).trans (Subgroup.comap_inf ..))) (oZ <|
    baseChangeGf_mem_supportedOn <| ha.1 ·) (c · · |>.1)
  choose e₂ _ st' cm' R' u₀ u₁ u₂ u₃ using exists_commuting_hecke_family _ _ 𝓛 (LK.trans kK)
    (hF · |>.2) (X := X') (·.property.1) (by simp [X']) ha' (eL ▸ rfl) (oZ <| ha'.1 ·) (c · · |>.2)
  have stableLevel : 𝓛.comap (galoisGf σ) = 𝓛 := by
    ext g
    simp only [𝓛, Subgroup.mem_comap, Subgroup.mem_inf, stableRetraction, n₁]
  choose z z₀ t₀ htw tw tr using
    twisted_trace_identity hσ κ kK LK oL stableLevel
      (exists_coboundary_of_complementary_levels Z
        (trivialOn_le_localLevel (n := n) (S := (placesAbove E' Z)ᶜ) (K := m))
        (oM.trans MK) coh (eZ ▸ n₂))
  choose D s₁ s₂ U hU s₃ using exists_hecke_stable_matching (n := n) (S := X) hσ fun _ ↦ .right
  let EigenIndex := Σ' y : X × ℕ, Σ' eigenvalue : ℂ,
    f ∈ End.eigenspace (heckeSplit ((stdSpace E n).formTranslation κ) y.1.property.2.1 y.2)
        eigenvalue
  let sourceIndex : ι ⊕ EigenIndex → J ⊕ (X × ℕ) := Sum.map o fun y ↦ y.1
  let targetIndex : ι ⊕ EigenIndex → J ⊕ (X' × ℕ) :=
    Sum.map o fun y ↦ (j _ (hU _ ▸ y.1.1.property), y.1.2)
  let eigenvalue : ι ⊕ EigenIndex → ℂ := Sum.elim θ fun y ↦ y.2.1
  let operator : J ⊕ (X × ℕ) → End ℂ ((stdSpace E n).forms κ) :=
    Sum.elim A fun y ↦ heckeSplit ((stdSpace E n).formTranslation κ) y.1.property.2.1 y.2
  let sourceLevel := levelSpace ((stdSpace E n).formTranslation κ) (𝓛.comap baseChangeGf)
  let auxiliaryLevel :=
    levelSpace ((stdSpace E n).formTranslation κ) (Gf.trivialOn n Z ⊓ 𝓛.comap baseChangeGf)
  let localGeneralized :=
    ⨅ y : EigenIndex, (operator (.inr y.1)).maxGenEigenspace y.2.1
  let stableSubrepresentation : Subrepresentation ρ := ⟨auxiliaryLevel ⊓ localGeneralized,
    fun k x h ↦ ⟨(w k).1 _ h.1, (Submodule.mem_iInf _).2 fun y ↦
      End.mapsTo_maxGenEigenspace_of_comm ((w k).2 y.1) _ ((Submodule.mem_iInf _).1 h.2 y)⟩⟩
  have levels : (sourceLevel ⊓ ⨅ i, (operator (sourceIndex i)).maxGenEigenspace (eigenvalue i)) =
      (V ⊓ ⨅ i, (A (o i)).maxGenEigenspace (θ i)) ⊓ stableSubrepresentation.toSubmodule := by
    dsimp only [sourceLevel, sourceIndex, eigenvalue, operator, stableSubrepresentation,
      auxiliaryLevel, localGeneralized]
    rw [e₁, iInf_sum, inf_inf_inf_comm]
    rfl
  have baseFixed : f ∈ auxiliaryLevel := fun g ↦ by
    simp only [MonoidHom.one_apply, one_smul]
    apply Subtype.ext
    exact _root_.funext (n₄ fun u _ ↦ by_cases
      (by simp +contextual [placesAbove, or_imp, atPlace_baseChangeGf,
        Gf.mem_trivialOn.1 g.property.1, Gf.atPlace_star_eq_one_iff.1]) (g.property.2.2 u))
  have spectral : f ∈ localGeneralized :=
    (Submodule.mem_iInf _).2 (End.eigenspace_le_maxGenEigenspace ·.2.2)
  have nonzeroTrace : ∀ preserves, ((A j₀).restrict preserves).trace ℂ
      ↥(sourceLevel ⊓ ⨅ i, (operator (sourceIndex i)).maxGenEigenspace (eigenvalue i)) ≠ 0 :=
    trace_restrict_nonzero_of_submodule_eq _ levels
      (pos stableSubrepresentation ⟨baseFixed, spectral⟩
        (Submodule.finiteDimensional_of_le (e₁.trans_ge fun _ ↦ .imp (·.1) (·.1))))
  let targetLevel := levelSpace ((stdSpace E' n).formTranslation κ.baseChange) 𝓛
  let targetOperator : J ⊕ (X' × ℕ) → End ℂ ((stdSpace E' n).forms κ.baseChange) :=
    Sum.elim A' fun y ↦ heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) y.1.property.1 y.2
  let operators : Set (End ℂ sourceLevel × End ℂ targetLevel) :=
    {t | ∃ k ∈ P, ∃ x ∈ D, R k t.1 x.1 ∧ R' k t.2 x.2}
  have matchingTrace : ∀ t ∈ operators,
      (t.2 * t₀.restrict tw).trace ℂ targetLevel = z * t.1.trace ℂ sourceLevel := by
    rintro t ⟨k, p, x, i, e, d⟩
    apply tr _ _ _ _ _ (r₁ _ e) (u₁ _ d)
    dsimp only [N]
    rw [eL]
    exact isMatchingPair_of_three_regions y cover (Q p) (s₂ x i) (l Y _ rfl).2.2.2
  have closedUnder : ∀ t ∈ operators, ∀ g : ι ⊕ EigenIndex,
      (((operator (sourceIndex g)).restrict (st _)),
        ((targetOperator (targetIndex g)).restrict (st' _))) * t ∈ operators := by
    rintro t ⟨k, p, x, i, e, d⟩ (g | g)
    · obtain ⟨a, b, c, d'⟩ := M g k p
      exact ⟨a, b, x, i, r₂ _ e c, u₂ _ d d'⟩
    · exact ⟨k, p, _, s₃ _ x i .., r₃ _ e _ fun _ h ↦ oX (baseChangeGf_mem_supportedOn
        (Gf.supportedOn_mono (by simp) h)),
        u₃ _ d _ (oX.trans' (by simp [Gf.supportedOn_mono, placesAbove, j, *]))⟩
  choose Θ f' v t₁ t₂ t₅ t₃ t₄ using exists_eigenvector_of_trace_identity st rfl
    sourceIndex targetIndex (.inl j₀) _ eigenvalue cm cm' nonzeroTrace z₀ operators
    ⟨_, h₀, _, s₁, r₀ _, u₀ _⟩ fun t h ↦ ⟨matchingTrace t h, closedUnder t h⟩
  let polynomials (x : X') := heckePoly x.val.q (Fintype.card n) fun i ↦ Θ (.inr (x, i))
  have eig (x : X') : HasHeckePolyAt f'.val.val x.val x.property.1 (polynomials x) :=
    (hasHeckePolyAt_iff x.property.1).2 ⟨levelSpace_anti x.property.2.2 f'.property, _, rfl,
      fun i ↦ congrArg Subtype.val (t₄ (.inr (x, i)))⟩
  choose! H hH using (Exists.intro _ <| eig ⟨·, ·⟩)
  use f', H, ⟨by simpa, .mp (tendsto_place_comap_cofinite _ hZ.cj.compl_mem_cofinite)
    ((T.eventually_all.2 (by simp [↓eventually_and])).mono fun u b a p ↦ ⟨_,
    hH u ⟨isSplit_of_q_prime p, a, (inf_le_inf_left _ (Gf.supportedOn_le_trivialOn b)).trans hT⟩⟩)⟩,
    ⟨hZ, ?_⟩, (e₂.le f'.property).1, ⟨_, (e₂.le
    v.property).1, t₅ ▸ rfl⟩, fun i ↦ congr($(t₄ _).val).trans congr($t₂ (.inl i) • _)
  rintro _ a u rfl; use fun b
    c ↦ by simpa [Subtype.ext_iff, -Gf.mem_supportedOn] using! levelSpace_anti (kv ⟨a,
    un _ b (by simpa [LE.le, funext_iff] using c)⟩) f'.property
  simp_rw [hasHeckePolyAt_iff (f := f)]; rintro b hw _ ⟨c, t, rfl, ht⟩
  let x : X := ⟨_, ⟨a, un _ (fun u e ↦ ⟨⟨_, notMem_inertia_of_comap_ne ((b.2 u e).2 σ hσ)⟩,
    fun _ _ ↦ (e ▸ b).1 _⟩) (by simpa [Subtype.ext_iff, funext_iff, LE.le] using! c)⟩, hw, b⟩
  let P (u : FinPlace E') := ∀ (e : u.below E ∈ X) (i : ℕ), Θ (.inr (j u e, i)) = t i
  have h (u : FinPlace E') (a : P u) : P (u.comap σ) := by
    intro e i
    have off : u.below E ∈ X := below_comap σ u ▸ e
    let source : X' := j u off
    let destinationPlace : FinPlace E' := u.comap (σ : E' →+* E')
    have destinationMember : destinationPlace.below E ∈ X := e
    let destination : X' := @j destinationPlace destinationMember
    have fixed : targetLevel ≤ sphericalAt ((stdSpace E' n).formTranslation κ.baseChange) u :=
      levelSpace_anti source.property.2.2
    have related := restricted_heckeSplit_intertwines
      source.property.1 destination.property.1 t₀ htw targetLevel fixed tw i
      (st' (.inr (source, i))) (st' (.inr (destination, i)))
    exact (t₁ (.inr (destination, i)) (.inr (source, i)) related).trans (a off i)
  have initial : P (U x) := by
    intro e i
    let sourceEigenvalue : EigenIndex :=
      ⟨(x, i), t i, End.mem_eigenspace_iff.2 (ht i)⟩
    exact congrFun t₂ (.inr sourceEigenvalue)
  have result : P u := baseChange_place_induction hσ h (hU x) initial
  let destination : X' := j u x.property
  use destination.property.1
  have eigenvalues : (fun i ↦ Θ (.inr (destination, i))) = t := funext (result x.property)
  have qEqual : destination.val.q = (u.below E).q := (b.2 u rfl).1
  have polynomial : polynomials destination = heckePoly (u.below E).q (Fintype.card n) t := by
    dsimp only [polynomials]
    rw [eigenvalues, qEqual]
  exact polynomial ▸ eig destination

open Finset Valued

private lemma IsLocalRetraction.reindexTarget {F m A B : Type*} [Field F] [CMType F] [Fintype m]
    [Group A] [Group B] {a : A →* Gf F m} {r : Gf F m →* A} {S : Set (FinPlace F)}
    (h : IsLocalRetraction a r S) (ε : A ≃* B) :
    IsLocalRetraction (a.comp ε.symm.toMonoidHom) (ε.toMonoidHom.comp r) S := by
  refine ⟨fun g ↦ h.1 (ε.symm g), fun g ↦ ?_, ?_⟩
  · change ε (r (a (ε.symm g))) = g
    rw [h.2.1, ε.apply_symm_apply]
  · rw [← h.2.2]
    ext g
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← ε.map_one, ε.injective.eq_iff]

private lemma exists_proIwahori_norm_unit (h : ∀ u', .below E u' = u.below E ↔ u' = u)
    {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u) (x : LocField (u.below E))
    (b : v (locMap (algebraMap E E') rfl x - 1 : LocField u) < 1) :
    ∃ z : (LocField u)ˣ, v (z.val - 1) < 1 ∧
      ∏ i ∈ range (finrank E E'), (locMap (τ : E' →+* E') hs ^ i) z =
        locMap (algebraMap E E') rfl x := by
  obtain ⟨C, -, T⟩ := exists_isTameAtLevel_intAdeleMap hτ
  let a : Ô E' := ⟨singleAdele u _, by
    simpa +contextual [mem_Ô, ← and_forall_ne u] using b.le⟩
  have hm : ∀ o, reduceAt o a = 0 := by simp +contextual [b, a, ← and_forall_ne u]
  have fixed : intAdeleMap (τ : E' →+* E') a = a := Subtype.ext
    (mem_range_finAdeleIncl_iff.1 ⟨singleAdele _ (x - 1), by
      simp +contextual [DFunLike.ext_iff, ← and_forall_ne u, a, h, adeleMap_apply]⟩ τ)
  have tame := T a fixed (by tauto)
  obtain ⟨z, d, -, hb⟩ := tame.exists_norm (.inr isProfiniteRing_intAdeles)
    (x := 1 + a) (by simp [v.map_one_add_of_lt, ← reduceAt_eq_zero, hm]) (by simp [tame.1])
    (by simp)
  let l := (@Function.Semiconj.iterate_right (𝔸f E') _ (· u) _ _ (adeleMap_apply _ hs) · |>.eq)
  exact ⟨z.map ((evalAt u).domRestrict _).toMonoidHom,
    by simpa [hm, -map_sub] using map_dvd (reduceAt u) d,
    by simpa [l, a] using congr(evalAt u $hb)⟩

private lemma proIwahori_matching_above (hw : (u.below E).IsSplit)
    (h : ∀ u', .below E u' = u.below E ↔ u' = u)
    (hD : ∀ x, μ (locIdele (u.below E) x) = 1) {τ : Gal(E'/E)} (hτ : τ ≠ 1)
    (hs : u.comap τ = u) :
    let ε := Fintype.equivFin n'
    let ρ := (reindexGL ε).toMonoidHom.comp (Gf.atPlace u)
    let r := (reindexGL ε).toMonoidHom.comp (Gf.atPlace (u.below E))
    ∀ (t : dominantTorus), StrictMono (v <| t.val · |>.val) →
      IsMatchingPairAbove τ μ {u.below E} (proIwahori.comap ρ)
        ((iwahoriDoubleCoset (localNorm E u ∘ t)).indicator 1 ∘ r)
        ((iwahoriDoubleCoset t.val).indicator 1 ∘ ρ) := by
  intro ε ρ r
  have hv := v_locMap_eq_of_surjective _ hs τ.surjective
  let l := (@Function.Semiconj.iterate_right (𝔸f E') _ (· u) _ _ (adeleMap_apply _ hs) · |>.eq)
  have hσ x := by simpa using
    (l ..).symm.trans congr($adeleMap_pow_finrank_eq_one (singleAdele u x) u)
  have tw (δ : Gf E' n') : ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs) :=
    congrArg (reindexGL ε) (atPlace_galoisGf τ δ hs)
  have normMap := map_twistedNorm ρ tw (finrank E E')
  have cp (g : Gf E' n') : (ρ g).val.charpoly = (g.val.val.charpoly).map (evalAt u) :=
    (charpoly_reindex ..).trans (charpoly_map ..)
  have mem (k : Gf E' n') : ρ (galoisGf τ k) ∈ proIwahori ↔ ρ k ∈ proIwahori := by
    rw [tw]
    exact map_mem_proIwahori_iff_of_isometry hv
  refine fun t ht ↦ ⟨?invariance, fun
    | _, ⟨g, c, rfl⟩, _ =>
      ((map_surjective (evalAt u) (⟨singleAdele u ·, by simp⟩)).exists.1
      (proIwahori_doubleCoset_match hv (RingHom.ext hσ) hμ.out.pos
      (by fun_prop) (fun x e ↦ (adeleMap_galois_descent hτ (x := singleAdele u x)
      (by ext1 o; obtain rfl | _ := em (o = u) <;> simp [*, ← (h _).ne, adeleMap_apply])).imp' (· _)
      (by simp_all [← adeleMap_apply])) (isEquiv_comap_locMap _ rfl)
      (exists_proIwahori_norm_unit h hτ hs) ht
      (by simp_all [StrictMono, ← toNormedField.norm_lt_iff]) ?_ _ ⟨ρ g, c.imp (fun ⟨_, a, b⟩ ↦ ⟨_,
      Set.mem_of_indicator_ne_zero a, b ▸ rfl⟩)
      (.imp' ρ (fun a ha ↦ ⟨Set.mem_of_indicator_ne_zero ha.1,
        (normMap a).symm.trans (congrArg ρ ha.2)⟩)), cp g⟩)).elim fun y ⟨Z, B⟩ ↦
      ⟨1 + idem {u} • (y - 1), (hμ.isNormRoot_of_one_side rfl (by simpa) (by simpa) (by simp_all)
      (by simp only [twistedNorm_map_eq_prod, Set.mem_singleton_iff, h, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_smul, RingHom.coe_pow, Polynomial.map_sub,
      Polynomial.map_prod, evalAt_apply, forall_eq] at Z ⊢; convert Z; ext; simp [l])).imp_right
      fun H γ a b c ↦ (B _ (ρ a) (cp γ |>.trans (congrArg (Polynomial.map (evalAt u)) b))
      (.trans (congrArg (reindexAlgEquiv (LocField u) _ ε) (by simp [H _ a c]))
      (aeval_algHom_apply (reindexAlgEquiv (LocField u) _ ε) ..).symm)).imp
      (fun B g i k ↦ by
        exact if_congr (B _ (i ▸ rfl) ((normMap a).symm.trans (congrArg ρ k))) rfl rfl)
      (fun restriction δ hn hm ↦ by
        change ρ (a⁻¹ * δ) ∈ proIwahori
        rw [map_mul, map_inv]
        exact restriction (ρ δ) (Set.mem_of_indicator_ne_zero hm)
          ((normMap δ).symm.trans (congrArg ρ hn)))⟩⟩
  case invariance =>
    rename_i t ht
    intro k hk δ
    change (iwahoriDoubleCoset t.val).indicator (1 : GL (Fin (Fintype.card n')) (LocField u) → ℂ)
      (ρ (k⁻¹ * δ * galoisGf τ k)) =
      (iwahoriDoubleCoset t.val).indicator 1 (ρ δ)
    have invariant := isBiInvariant_doubleCoset (A := ℂ) isOpen_proIwahori (diagGL t.val)
    rw [map_mul, map_mul, map_inv]
    rw [(invariant.2 _ _ ((mem k).2 hk)).1, (invariant.2 _ _ (inv_mem hk)).2]
  ext1
  simp only [GeneralLinearGroup.val_map_apply, coe_diagGL, Function.comp_apply, map_zero,
    diagonal_map, twistedNorm_diagGL, RingHom.coe_pow, diagonal_eq_diagonal_iff]
  intro
  erw [← adeleMap_apply, finAdeleIncl_adeleNorm, map_prod (evalAt _), prod_range,
    ← (bijective_pow_gal hτ).prod_comp]; simp [← adeleMap_gal_pow, l]

/-- For a step (E'/E, μ), u split, the only place above a split w, and μ_w trivial: the
indicators of the pro-p Iwahori double cosets of N(t) at w and t at u are matching local
data (`IsLocalMatching`), paired for t strictly dominant. -/
lemma isLocalMatching_proIwahori (h : ∀ u', .below E u' = u.below E ↔ u' = u) (hD : ∀ x,
  μ (locIdele (u.below E) x) = 1) : IsLocalMatching (n' := n') μ {u.below E} (embedAtSplit hw)
  (embedAtSplit hu) proIwahori proIwahori {t : dominantTorus | StrictMono (v <| t.val
  · |>.val)} (fun t ↦ (iwahoriDoubleCoset (localNorm E u ∘ t)).indicator 1) fun t ↦
  (iwahoriDoubleCoset t.val).indicator 1 := by
  let ε := Fintype.equivFin n'
  obtain ⟨Q, τ, hτ⟩ := isLocalRetraction_atSplit n' h hu hw, hμ.exists_gal_ne_one
  obtain ⟨hs, C, -, T⟩ := (h _).1 (below_comap τ u), exists_isTameAtLevel_intAdeleMap hτ
  obtain ⟨⟨c, _, hc⟩, hv, l⟩ := (T 0 (by simp) (by simp)).2.1,
    v_locMap_eq_of_surjective _ hs τ.surjective,
    (@Function.Semiconj.iterate_right (𝔸f E') _ (· u) _ _ (adeleMap_apply _ hs) · |>.eq)
  have hσ x := by simpa using
    (l ..).symm.trans congr($adeleMap_pow_finrank_eq_one (singleAdele u x) u)
  let ρ := (reindexGL ε).toMonoidHom.comp (Gf.atPlace u)
  let r := (reindexGL ε).toMonoidHom.comp (Gf.atPlace (u.below E))
  have tw (δ : Gf E' n') : ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs) :=
    congrArg (reindexGL ε) (atPlace_galoisGf τ δ hs)
  have hret : IsLocalRetraction (embedAtSplit hu) ρ (placesAbove E' {u.below E}) :=
    Q.2.1.reindexTarget (reindexGL ε)
  have R : IsLocalRetraction (embedAtSplit hw) r {u.below E} :=
    Q.1.reindexTarget (reindexGL ε)
  have mem (k : Gf E' n') : ρ (galoisGf τ k) ∈ proIwahori ↔ ρ k ∈ proIwahori := by
    rw [tw]
    exact map_mem_proIwahori_iff_of_isometry hv
  have hr : (proIwahori.comap ρ).comap baseChangeGf = proIwahori.comap r := by
    ext g
    change (r g).map (locMap (algebraMap E E') rfl) ∈ proIwahori ↔ r g ∈ proIwahori
    exact map_mem_proIwahori_iff_of_isEquiv (isEquiv_comap_locMap _ _)
  have hoop : (proIwahori.comap ρ).IsOpen :=
    isOpen_proIwahori.preimage (.comp (.units_map _ (by
      simp only [RingEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        RingEquiv.coe_toMulEquiv, coe_reindexRingEquiv]
      fun_prop)) (by fun_prop))
  have hlevel : proIwahori.comap ρ ≤ localLevel n' (placesAbove E' {u.below E}) :=
    fun _ h ↦ by simpa [Q, mem_intGL, reindex_equiv ε.symm, ρ] using h.1
  have cocycles : CocyclesSplit (finrank E E') (idem (placesAbove E' {u.below E}))
      (proIwahori.comap ρ) (galoisGf τ) := by
    intro δ s e
    have hnorm : twistedNorm (.map (locMap (τ : E' →+* E') hs)) (finrank E E') (ρ δ) = 1 := by
      rw [← map_twistedNorm ρ tw, e, map_one]
    obtain ⟨t, ht, ht'⟩ := exists_coboundary_proIwahori hv (RingHom.ext hσ) (mem_Ô.1 c.property _)
      (by simpa [l] using congr(evalAt u ($hc + 1))) s hnorm
    refine ⟨embedAtSplit hu t, ?_, ?_, ?_⟩
    · rwa [Subgroup.mem_comap, hret.2.1]
    · rw [← idem_compl, idem_smul_eq_iff_mem_trivialOn]
      simpa [Gf.trivialOn, Gf.supportedOn, Subgroup.mem_iInf] using hret.1 t
    · rw [idem_smul_eq_iff_mem_trivialOn, ← hret.2.2, MonoidHom.mem_ker, map_mul, map_mul,
        map_inv, tw, hret.2.1, mul_assoc, ht', inv_mul_cancel]
  refine ⟨τ, hτ, r, ρ, ⟨fun _ ↦ ⟨isBiInvariant_doubleCoset isOpen_proIwahori _,
      isBiInvariant_doubleCoset isOpen_proIwahori _⟩,
    R, hret, Set.finite_singleton _, mem⟩, hr, hoop, proIwahori.comap ρ, ⟨le_rfl, hlevel⟩,
    cocycles, proIwahori_matching_above (n' := n') hw h hD hτ hs⟩

attribute [-simp] MonoidHom.coe_comp exists_const mem_levelSpace

/-- Base change along a step E'/E with compatible CM types, at a split w with μ_w = 1 and one
split place u above: if f has eigencharacter ξ at w, some eigenform f' over E' matches f off
w (`IsWeakBaseChange`) with eigencharacter ξ∘Nm at u.

Known result: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching). -/
lemma exists_baseChange_isIwahoriEigen (h : ∀ u', .below E u' = u.below E ↔ u' = u)
    (hD : ∀ x, μ (locIdele (u.below E) x) = 1) {m} [Fintype m] [StablyUnram E'] {κ f θ}
    (H : IsIwahoriEigen (localFormRep (stdSpace E m) κ hw) (torusChar θ) f) : ∃ f' :
  (stdSpace ..).forms κ.baseChange, ∃ P, IsEigenform f'.val P ∧
  IsWeakBaseChange μ {u.below E} f.val f'.val ∧
      IsIwahoriEigen (localFormRep _ _ hu) (torusChar fun i ↦
  (θ i).comp (localNorm E u)) f' := have ⟨_, s, _⟩ :=
    exists_iwahoriHeckeHom_injective (localFormRep (stdSpace _ m) κ.baseChange hu) (v_uniformizer u)
  by refine have dN n (t : Fin n → _) : localNorm E u ∘ t ∈ dominantTorus ↔ t ∈ dominantTorus :=
      (by simp [dominantTorus, Monotone, ←
      toNormedField.norm_le_iff]); have M a t := (by constructor <;> intros <;> simp only [*,
        SetLike.coe_mem, hecke_dominant_eq_iwahoriDegree_smul, map_smul, compactMean_mem_levelSpace,
        iwahori_operator_mul (ρ := localFormRep ..), smul_smul] <;> simp
        <;> ring_nf); (exists_isWeakBaseChange_of_matching f (isLocalMatching_proIwahori hu h hD)
        (·) (fun a ↦ iwahoriDegree a.val * torusChar θ (localNorm E u ∘ a)) ⟨_, s.monotone⟩ s (by
        simp +contextual [M, mul_comm, -hecke_dominant_eq_iwahoriDegree_smul]) (fun a t ht ↦ ⟨a *
        t, by simpa using! a.property.mul_strictMono ht (by simp [pos_iff_ne_zero]) (by
        simp), M a t⟩) fun
            _ y
        _ ↦ trace_restrict_ne_zero (by simp [prod_ne_zero_iff]) (H.1 <| ·.le
        ⟨⟨H.2.1, by simpa using fun a h ↦ ⟨1, by simp [*, H.2, mul_smul]⟩⟩, y⟩) fun _ h ↦
        (Submodule.mem_iInf _).1 h.1.2 _).imp fun _ ⟨_, e, o, k, _, L⟩ ↦
        ⟨_, e, o, ne_of_apply_ne _ e.1, k, by simpa [*, mul_smul, prod_eq_zero_iff, torusChar,
        Pi.monoidHomMulEquiv, MonoidHom.comp_apply, coe_normAbsChar_locField] using L⟩

end GRH
