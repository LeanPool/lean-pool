/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Torsion
public import Mathlib.GroupTheory.Nilpotent
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.GaloisCohomology.DiscreteUnits

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Finiteness of the cokernel of the Cartan map, and Higman's criterion. It is stated
here for rational multiplicative functions on finite modules killed by a prime on which one element,
central modulo the level, fixes no nonzero vector, and projective is read as Higman's property. The
proof uses functions on two parallel affine hyperplanes, with no Brauer characters or Artin
induction. Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the
route by induction from cyclic subgroups in the local Euler characteristic formula, Milne,
Arithmetic Duality Theorems, I 2.10-2.12.

This file: Multiplicative function trivial on projective modules is trivial; Higman criterion,
dévissage. -/

@[expose] public section

namespace GRH

namespace DiscreteModule

open MulAction Equiv QuotientGroup Finset Finite Submonoid Function commutatorElement Subgroup
  Module.End Fintype Fint
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (l n : ℕ) [F : Fact l.Prime]
  (U : OpenNormalSubgroup G) (Q : Subgroup G) [i : Finite (G ⧸ Q)] (z : G) (m j : ℕ) (A :
  DiscreteModule R G)

/-- Higman's criterion relative to Q of finite index: some additive τ : A → A has ∑ gτg⁻¹ = 1,
summed over chosen representatives g of G/Q. -/
def IsHigmanProjective := ∃ τ : A →+ A, ∀ a, ∑ g : G ⧸ Q, A.ρ g.out (τ (A.ρ g.out⁻¹ a)) = a

/-- The condition that the subgroup Q of G acts trivially on A. -/
abbrev TrivialOn := ∀ g ∈ Q, ∀ m, A.ρ g m = m

/-- The G-module A is finite, killed by n, fixed by the subgroup Q, and the endomorphism z − m
of A (z in G, m a natural number) is injective. -/
def FiniteKilledFixedInj := Finite A ∧ (∀ a : A, n • a = 0) ∧ A.TrivialOn Q ∧ Injective ⇑(A.ρ z - m)

attribute [local simp] mul_smul QuotientGroup.eq compHom_smul_def TrivialOn

/-- For a finite set Y with an action of a discrete group Δ, the (G × Δ)-module of functions f :
Y → A, with ((g, δ)f)(x) = g f(δ⁻¹x). -/
abbrev permModule {Δ} [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] Y [Finite Y] [MulAction Δ
  Y] := of ⟨⟨fun g : G × Δ ↦ .pi fun x : Y ↦ A.ρ g.1 ∘ₗ .proj (g.2⁻¹ • x), by aesop⟩, by aesop⟩

variable {l n U Q i z m j A} (φ : ∀ A : DiscreteModule R G,
  FiniteKilledFixedInj l U.toOpenSubgroup.toSubgroup z 1 A → ℚ≥0)

lemma FiniteKilledFixedInj.of_isShortExact {B M ι π} (s : A.IsShortExact ι (π : Hom B M)) :
  B.FiniteKilledFixedInj n Q z m → A.FiniteKilledFixedInj n Q z m ∧ M.FiniteKilledFixedInj n Q z
  m := by refine s.rec fun r ⟨_, s⟩ ⟨_, _, _, t⟩ ↦ have := of_surjective _ s; ⟨⟨of_injective _
    r, ?_, ?_, fun a b e ↦ r (t ?_)⟩, this, ?_, ?_, injective_iff_surjective.2 ((s.comp
  t.bijective_of_finite.2).forall.2 (⟨π ·, ?_⟩))⟩ <;>
  simp_all [← r.eq_iff, ι.isIntertwining, s.forall, ← map_nsmul π n, ← π.isIntertwining]

/-- If A is finite, killed by n and fixed by Q, and the index of Q is prime to n, then A has
Higman's property `DiscreteModule.IsHigmanProjective` for Q. -/
lemma FiniteKilledFixedInj.isHigmanProjective_of_coprime (c : A.FiniteKilledFixedInj n Q z m) (h :
  n.Coprime Q.index) : A.IsHigmanProjective Q := have ⟨_, b, e⟩ := h.isCoprime
  ⟨b • .id _, (by simpa [add_smul, c.2, mul_comm b, index] using congr($e • ·))⟩

/-- Dévissage: for P normal, a property that holds for modules fixed by P and killed by l and is
stable under extensions holds for every finite l^j-torsion module on which each g in P has
some g^(l^i) acting trivially. -/
@[elab_as_elim] lemma devissage_induction (e : l ^ j = n) (P Q : Subgroup G) [P.Normal] {p : ∀ A :
  DiscreteModule R G, FiniteKilledFixedInj n Q z m A → Prop} (H : ∀ g ∈ P, ∃ i, g ^ l ^ i ∈ Q) (h :
  ∀ A c, FiniteKilledFixedInj l P z m A → p A c) (k : ∀ {A B C ι π} (s : IsShortExact ι π) c,
  p A (c.of_isShortExact s).1 → p C (c.of_isShortExact s).2 → p B c) : ∀ B c, p B c :=
  (invImage (Module.length R ·.V) inferInstance).wf.fix fun B ih ⟨f, a, t, i⟩ ↦
  (IsPGroup.card_eq_or_dvd (G := Multiplicative B) (⟨j, e ▸ a ·⟩)).elim (h _ _ ⟨f,
  card_le_one_iff_subsingleton.1 ·.le |>.rec (by tauto)⟩) fun d ↦ (exists_prime_addOrderOf_dvd_card'
  (G := FixedPoints.addSubgroup (P.map B.ρ.toHomUnits) B) l (((IsPGroup.card_modEq_card_fixedPoints
  (fun ⟨_, g, h, rfl⟩ ↦ by
    obtain ⟨i, hi⟩ := H g h
    refine ⟨i, ?_⟩
    ext
    simpa [← map_pow] using t (g ^ l ^ i) hi _ ) B).dvd_iff dvd_rfl).1 d)).rec
  fun ⟨b, o⟩ e ↦ let W := (B.restrictTo P).H0 ⊓ (l • LinearMap.id).ker; k (B.isShortExact_submodule
    W fun g b ↦ .imp (B.ρ.le_comap_invariants _ g ·) (by simp_all [← map_nsmul])) _ ((fun c ↦
    h _ c (c.imp_right (by simp [W, ← SetLike.coe_eq_coe]; tauto))) _) (ih _ (W.length_quotient_lt
  (F.out.ne_one <| e ▸ by simpa using ·.le ⟨(o ⟨_, _, ·.property, rfl⟩), e ▸ by simp⟩)) _)

variable (R l U) [IsTopologicalGroup G] [CompactSpace G] (w : ∀ g, ⁅z, g⁆ ∈ U) (h : ∀ {A B D ι π}
  (s : IsShortExact ι π) c, φ B c = φ A (c.of_isShortExact s).1 * φ D (c.of_isShortExact s).2) (c :
  A.FiniteKilledFixedInj l U z 1) (k : ∀ {B} c, B.IsHigmanProjective U → φ B c = 1)

/-- Sylow's theorem for G/U: for a compact group G, an open normal subgroup U and a prime l,
some open subgroup P ⊇ U has index prime to l, and each g in P has g^(l^k) ∈ U for some k. -/
lemma exists_open_sylow : ∃ P : OpenSubgroup G, U.toOpenSubgroup.toSubgroup ≤ P ∧
    l.Coprime P.toSubgroup.index ∧
  ∀ g ∈ P, ∃ k, g ^ l ^ k ∈ U := have P : Sylow l _ := default
  ⟨⟨_, isOpen_mono (le_comap_mk' _ P.toSubgroup) U.toOpenSubgroup.isOpen'⟩, le_comap_mk' .., by
      simp [P.not_dvd_index,
  index_comap, F.out.coprime_iff_not_dvd],
    (by simpa [Subtype.ext_iff, ← mk_pow] using! P.isPGroup ⟨·, ·⟩)⟩

include w in
/-- Let z be central modulo U. Some normal S in Δ = G/U satisfies: for finite A killed by l,
fixed by U, with z − 1 injective, and finite Δ/S-sets Y, Fun(Y, A) keeps these properties,
and meets Higman's criterion for U if some Y → ℤ/l has trace 1 over Δ/S. -/
lemma exists_permModule_isHigmanProjective : ∃ S : Subgroup (G ⧸ U.toOpenSubgroup.toSubgroup),
    ∃ _ : S.Normal,
  ∀ {A : DiscreteModule R G}, A.FiniteKilledFixedInj l U z 1 →
  ∀ Y [Finite Y] [MulAction (_ ⧸ S) Y], let := compHom Y (mk' S)
  let B :=
    (A.permModule Y).restrictAlong ⟨.prod (.id G) (mk' U.toOpenSubgroup),
        .prodMk continuous_id continuous_mk⟩
  B.FiniteKilledFixedInj l U z 1 ∧ ∀ a : Y → ZMod l, (∀ y, ∑ g : _ ⧸ S, a (g⁻¹ • y) = 1) →
    B.IsHigmanProjective U :=
  by
    obtain ⟨j, n, notDivides, orderEq⟩ :=
      WfDvdMonoid.max_power_factor (orderOf_pos (@mk _ _ U z)).ne' F.out
    let S : Subgroup (G ⧸ U.toOpenSubgroup.toSubgroup) := zpowers (↑z ^ l ^ j)
    have normalS : S.Normal := ⟨by
      rintro _ ⟨i, rfl⟩ ⟨g⟩
      exact ⟨i, eq_mul_inv_of_mul_eq (((commutatorElement_eq_one_iff_commute.1
        ((eq_one_iff _).2 (w g))).pow_left _).zpow_left i)⟩⟩
    have cardS : Nat.card S = n := by
      simp [S, card_zpowers, orderOf_pow, orderEq, F.out.pos]
    have powerInS : (↑z : G ⧸ U.toOpenSubgroup.toSubgroup) ^ l ^ j ∈ S := mem_zpowers _
    refine ⟨S, normalS, ?_⟩
    intro A ⟨_, killed, trivial, injective⟩ Y _ _ _ B
    let : Module (ZMod l) A := AddCommGroup.zmodModule killed
    have action (g : G) (f : B) (y : Y) :
        B.ρ g f y = A.ρ g (f ((mk' S (↑g : G ⧸ U.toOpenSubgroup.toSubgroup))⁻¹ • y)) := rfl
    refine ⟨⟨Pi.finite, fun f ↦ funext fun y ↦ killed (f y), ?_, ?_⟩, ?_⟩
    · intro g hg f
      funext y
      rw [action, (eq_one_iff g).2 hg, map_one, inv_one, one_smul, trivial g hg]
    · apply Function.Injective.of_ker
      intro f hf
      have fixed : B.ρ z f = f := by simpa [sub_eq_zero] using hf
      have fixedPower : B.ρ (z ^ l ^ j) f = f := by
        simp [pow_apply_eq_iterate, iterate_fixed fixed]
      funext y
      have value : (A.ρ z ^ l ^ j) (f y) = f y := by
        have fixedValue : B.ρ (z ^ l ^ j) f y = f y := congrFun fixedPower y
        have powerActsTrivially : (mk' S) ((↑(z ^ l ^ j)) : G ⧸ U.toOpenSubgroup.toSubgroup) =
            1 := by
          change mk' S ((↑z : G ⧸ U.toOpenSubgroup.toSubgroup) ^ l ^ j) = 1
          exact (eq_one_iff _).2 powerInS
        rw [action, powerActsTrivially, inv_one, one_smul, map_pow] at fixedValue
        exact fixedValue
      have frobenius (x : A) : (A.ρ z ^ l ^ j) x = ((A.ρ z - 1) ^ l ^ j) x + x := by
        simpa [killed] using LinearMap.congr_fun
          ((Commute.one_right (A.ρ z - 1)).add_pow_prime_pow_eq F.out j) x
      exact iterate_injective injective (l ^ j) (a₂ := 0)
        (by simpa [frobenius, ← pow_apply_eq_iterate] using value)
    · intro a trace
      have cardNonzero : (Nat.card S : ZMod l) ≠ 0 := by
        simpa only [cardS, ne_eq, ZMod.natCast_eq_zero_iff] using notDivides
      refine ⟨.pi fun y ↦ (a y / Nat.card S) • Pi.evalAddMonoidHom (fun _ ↦ A) y,
        fun f ↦ funext fun y ↦ ?_⟩
      have traceOverGroup :
          ∑ g : G ⧸ U.toOpenSubgroup.toSubgroup, a ((mk' S g)⁻¹ • y) = (Nat.card S : ZMod l) :=
        calc
          _ = ∑ p : ((G ⧸ U.toOpenSubgroup.toSubgroup) ⧸ S) × S, a (p.1⁻¹ • y) :=
            S.groupEquivQuotientProdSubgroup.sum_comp fun p ↦ a (p.1⁻¹ • y)
          _ = Nat.card S := by simp [sum_prod_type_right, trace y]
      change (∑ g : G ⧸ U.toOpenSubgroup.toSubgroup, fun x : Y ↦ B.ρ g.out
        ((AddMonoidHom.pi fun y ↦ (a y / Nat.card S) • Pi.evalAddMonoidHom (fun _ ↦ A) y)
          (B.ρ g.out⁻¹ f)) x) y = f y
      simp only [Finset.sum_apply, action, AddMonoidHom.pi_apply, AddMonoidHom.smul_apply,
        Pi.evalAddMonoidHom_apply, ZMod.map_smul, QuotientGroup.mk_inv, map_inv, inv_inv,
        smul_inv_smul,
        Representation.self_inv_apply, Quotient.out_eq, ← sum_smul, ← sum_div, traceOverGroup,
        div_self cardNonzero, one_smul]

/-- Let f, from finite Δ-sets (Δ finite) to ℚ≥0, be 1 on empty sets, with f(Y) = f(Y − Δy)
f(Δ/Stab y). If X has a fixed point and f(X × Δ/K) = 1 for all subgroups K, then f(Δ/K) = 1
for all K. -/
lemma eq_one_of_prod_quotient.{u, v} (Δ : Type (max u v)) {X : Type v} [Group Δ] [Finite Δ]
  [Finite X] [MulAction Δ X] (f : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y], ℚ≥0)
  (x : fixedPoints Δ X) (h : ∀ Y
  [Finite Y] [MulAction Δ Y], (IsEmpty Y → f Y = 1) ∧ ∀ y : Y, f Y = f ↥(SubMulAction.mk (orbit Δ y)
  (mem_orbit_of_mem_orbit ·))ᶜ * f (Δ ⧸ stabilizer Δ y)) (H : ∀ K : Subgroup Δ, f (X × Δ ⧸ K) = 1) :
  ∀ K : Subgroup Δ, f (Δ ⧸ K) = 1 := WellFoundedLT.fix fun K ih ↦ by
  rw [← pow_eq_one_iff_left, ← H, (h (X × Δ ⧸ K)).2 (x, ⟦1⟧), pow_succ, (by aesop :
  stabilizer Δ _ = K), ← (((measure _).wf.fix fun Y r _ _ p ↦ (isEmpty_or_nonempty Y).elim
  (fun _ ↦ by simp [h]) fun ⟨y⟩ ↦ (p
  y).exists_rep.rec fun g e ↦ (h _).2 (g⁻¹ • y) ▸ mul_mem (r _ (card_subtype_lt (by tauto)) ⟨(p ·),
  by simp⟩) ((eq_or_lt_of_le (b := K) fun _ a ↦ by simpa [← e] using congr(p $a)).elim (· ▸
  mem_powers _) (by simp [ih, ·])) : ∀ Y [Finite Y] [MulAction Δ Y], (Y →[Δ] Δ ⧸ K) → f Y ∈ powers
  (f (Δ ⧸ K))) (Subtype _) ⟨(·.val.2), by simp⟩).choose_spec]; simp

omit F in
include h k in
private lemma value_eq_of_equiv {B D : DiscreteModule R G}
    {a : B.FiniteKilledFixedInj l U z 1} {b : D.FiniteKilledFixedInj l U z 1}
    (u : (ρ B).Equiv (ρ D)) : φ B a = φ D b := by
  let Z : DiscreteModule R G := of (V := Unit) 1
  have exactness : IsShortExact (0 : Z.Hom B) u.toIntertwiningMap :=
    ⟨injective_of_subsingleton _, fun a ↦ by simp, u.surjective⟩
  rw [h exactness a, k (a.of_isShortExact exactness).1 ⟨0, fun _ ↦ rfl⟩, one_mul]

include h k in
private lemma restrictAlong_value_eq {H : Type} [Group H] [TopologicalSpace H]
    (P : Subgroup H) [P.Normal] (power : ∀ g ∈ P, g ^ l = 1) {s t : G →ₜ* H}
    (difference : ∀ g : G, (t g)⁻¹ * s g ∈ P) (B : DiscreteModule R H)
    (a : (B.restrictAlong s).FiniteKilledFixedInj l U z 1)
    (b : (B.restrictAlong t).FiniteKilledFixedInj l U z 1) :
    φ (B.restrictAlong s) a = φ (B.restrictAlong t) b := by
  have finiteKilled : B.FiniteKilledFixedInj l ⊥ 1 0 :=
    a.imp_right (by simp; tauto)
  revert a b
  refine devissage_induction (z := 1) (m := 0) l.pow_one P ⊥ (fun g hg ↦ ⟨1, by simp [power g hg]⟩)
    ?_ ?_ B finiteKilled
  · intro D _ fixed a b
    exact value_eq_of_equiv (R := R) (l := l) (U := U) φ h k
      (.mk 1 fun g ↦ D.ρ.eq_iff.2 (LinearMap.ext (fixed.2.2.1 _ (difference g))))
  · intro A B C i p exactness _ ihA ihC a b
    rw [h (exactness.restrictAlong s) a, h (exactness.restrictAlong t) b, ihA, ihC]

include h k w

/-- Let l be prime, U open normal in the compact group G, z central modulo U, and φ, with values in
ℚ≥0, multiplicative in short exact sequences of finite l-torsion modules fixed by U on which z − 1
is injective. If φ = 1 on those with Higman's property, then φ = 1 on all.

Known result: The Cartan map has finite cokernel; Higman's criterion. -/
lemma IsMultiplicative.eq_one_of_isHigmanProjective :
  φ A c = 1 := have ⟨S, _, P⟩ := exists_permModule_isHigmanProjective R l U w; by
    have I {A B a b} (u : (ρ A).Equiv (ρ B)) : φ A a = φ B b :=
      value_eq_of_equiv (R := R) (l := l) (U := U) φ h k u
    let Δ := _ ⧸ S
    let Λ := AddMonoidHom.mk' _ (@sum_add_distrib Δ (ZMod l) univ _)
    let := @arrowAction Δ
    let act e := (Λ.fiberEquivKer e).symm.mulAction Δ (β := SubMulAction.mk _ fun g a ↦
      (sum_comp (.mulLeft g⁻¹) (a ·)).trans)
    let := act 0
    obtain ⟨⟨⟩, _⟩ := PSigma.mk _ (discreteTopology_bot (Perm Λ.ker)), @Unique.mk' (Δ ⧸ ⊤) _
      subsingleton_quotient_top
    let H : Subgroup (G × Perm Λ.ker) := ⟨⟨⟨{p | ∀ y z, (p.2 y).val - p.2 z = (p.1 : Δ) • (y -
      z)}, by simp_all [-Subtype.forall]⟩, by simp⟩, (by simp [eq_inv_smul_iff, ← · _])⟩
    let s e : G →ₜ* H :=
      .mk (.mk' (fun g ↦ ⟨(g, (act e).toPerm ↑↑g), fun _ _ ↦ by
        (repeat erw [add_sub_add_left_eq_sub])
        rfl⟩) (by simp [← toPermHom_apply])) (by
          apply Continuous.subtype_mk
          change Continuous (fun g : G ↦ (g, (act e).toPerm (↑↑g : Δ)))
          fun_prop)
    let P₀ := ((MonoidHom.fst ..).domRestrict H).ker
    have power (g : H) (hg : g ∈ P₀) : g ^ l = 1 := by
      change g.val.1 = 1 at hg
      ext <;> simp [hg, congr($(ext (g := .addLeft (g.val.2 0)) (by simpa [hg, Subtype.ext_iff,
        sub_eq_iff_eq_add'] using (g.property · 0))) ^ l)]
    have tw e B a : ∀ b, φ (restrictAlong B (s 0)) a = φ (restrictAlong B (s e)) b :=
      restrictAlong_value_eq (R := R) (l := l) (U := U) φ h k P₀ power
        (fun g ↦ inv_mul_cancel g) B a
    have onProduct (K : Subgroup Δ) : φ _ (P c (Λ.ker × Δ ⧸ K)).1 = 1 := by
      let C e := @P _ (P c (Δ ⧸ K)).1 (↥Λ.ker) _ (act e)
      let e₁ : Δ → ZMod l := Pi.single 1 1
      have higman : _ := (C e₁).2 (·.val 1 + 1) fun ⟨_, _⟩ ↦ by
        repeat erw [sum_add_distrib]
        simpa [Δ, e₁]
      exact (I (b := (C 0).1) (.mk (.curry ..) (by tauto))).trans
        ((tw e₁ ((permModule ..).restrictTo H) (C 0).1 (C e₁).1).trans (k (C e₁).1 higman))
    let value (Y : Type) [Finite Y] [MulAction Δ Y] := φ _ (P c Y).1
    have empty (Y : Type) [Finite Y] [MulAction Δ Y] (hY : IsEmpty Y) : value Y = 1 :=
      k _ ⟨0, by simp [funext_iff]⟩
    have orbitLaw (Y : Type) [Finite Y] [MulAction Δ Y] (y : Y) :
        value Y = value ↥(SubMulAction.mk (orbit Δ y) (mem_orbit_of_mem_orbit ·))ᶜ *
          value (Δ ⧸ stabilizer Δ y) := by
      let complement := (SubMulAction.mk (orbit Δ y) (mem_orbit_of_mem_orbit ·))ᶜ
      let e : (Δ ⧸ stabilizer Δ y) ⊕ complement ≃ Y :=
        ((orbitEquivQuotientStabilizer Δ y).symm.sumCongr (.refl _)).trans
          (sumCompl fun x : Y ↦ x ∈ orbit Δ y)
      let E : (Y → A) ≃ₗ[R] ((Δ ⧸ stabilizer Δ y) → A) × (complement → A) :=
        LinearEquiv.funCongrLeft R A e ≪≫ₗ .sumArrowLequivProdArrow ..
      let includeComplement : (complement → A) →ₗ[R] (Y → A) :=
        E.symm.toLinearMap ∘ₗ LinearMap.inr R ((Δ ⧸ stabilizer Δ y) → A) (complement → A)
      let restrictOrbit : (Y → A) →ₗ[R] ((Δ ⧸ stabilizer Δ y) → A) :=
        LinearMap.fst R ((Δ ⧸ stabilizer Δ y) → A) (complement → A) ∘ₗ E.toLinearMap
      have exactness : Exact includeComplement restrictOrbit :=
        (E.conj_symm_exact_iff_exact ..).2 .inr_fst
      have restriction (v : Y → A) (d : Δ) : restrictOrbit v (d : Δ ⧸ stabilizer Δ y) =
          v (d • y) := rfl
      have outsideOrbit (v : complement → A) (x : complement) :
          includeComplement v x = v x := by
        change includeComplement v (e (.inr x)) = v x
        simp [includeComplement, E]
      have onOrbit (v : complement → A) (d : Δ) : includeComplement v (d • y) = 0 := by
        simp [← restriction, exactness.apply_apply_eq_zero]
      refine @h _ _ _ ⟨includeComplement, ?_⟩ ⟨restrictOrbit, ?_⟩
        ⟨E.symm.injective.comp LinearMap.inr_injective, exactness,
          Prod.fst_surjective.comp E.surjective⟩ _
      · intro g
        apply LinearMap.ext
        intro v
        funext x
        let δ : Δ := ↑↑g
        change includeComplement (fun x : complement ↦ A.ρ g (v (δ⁻¹ • x))) x =
          A.ρ g (includeComplement v (δ⁻¹ • x))
        by_cases mem : x ∈ orbit Δ y
        · obtain ⟨d, rfl⟩ := mem
          simp [onOrbit, ← mul_smul]
        · let x' : complement := ⟨x, mem⟩
          change includeComplement (fun x : complement ↦ A.ρ g (v (δ⁻¹ • x))) x' =
            A.ρ g (includeComplement v (δ⁻¹ • x' : complement))
          rw [outsideOrbit, outsideOrbit]
      · intro g
        apply LinearMap.ext
        intro v
        funext x
        induction x using Quotient.inductionOn with
        | _ d =>
          let δ : Δ := ↑↑g
          change restrictOrbit (fun x ↦ A.ρ g (v (δ⁻¹ • x))) (d : Δ ⧸ stabilizer Δ y) =
            A.ρ g (restrictOrbit v (δ⁻¹ • (d : Δ ⧸ stabilizer Δ y)))
          rw [restriction, MulAction.Quotient.smul_mk, restriction]
          exact congrArg (fun x ↦ A.ρ g (v x)) (mul_smul δ⁻¹ d y).symm
    have point : φ A c = value (Δ ⧸ (⊤ : Subgroup Δ)) :=
      I (.mk (.symm (.funUnique ..)) (by tauto))
    exact point.trans (eq_one_of_prod_quotient Δ value
      ⟨0, fun _ ↦ one_smul Δ 0⟩ (fun Y ↦ ⟨empty Y, orbitLaw Y⟩) onProduct ⊤)

end DiscreteModule

end GRH
