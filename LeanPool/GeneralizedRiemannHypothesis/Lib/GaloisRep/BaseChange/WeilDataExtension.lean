/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.GroupTheory.GroupAction.Period
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.BaseChange.UnitaryRoots

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: An adelic polynomial root of the norm can be corrected to a rational one. Splitting data
for the Weil representation pass to suitably unramified CM extensions. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

attribute [-simp] Subtype.forall

open NumberField Matrix Polynomial UniqueFactorizationMonoid AdjoinRoot MulAction Function
  Norms.L2Operator Algebra AlgEquiv MulDistribMulAction Ideal ComplexConjugate Ring

private lemma exists_orbit_representatives {α : Type} [Finite α] (τ : α ≃ α) :
    ∃ (r : α → α) (j : α → ℕ),
      (∀ a : α, r (τ a) = r a) ∧
      (∀ a : α, j a < minimalPeriod τ (r a)) ∧
      (∀ a : α, a = τ^[j a] (r a)) ∧
      ∀ a : α, j (τ a) = (j a + 1) % minimalPeriod τ (r a) := by
  let r (a : α) : α :=
    haveI : Nonempty α := ⟨a⟩
    invFun (periodicOrbit τ) (periodicOrbit τ a)
  have h_mem (a : α) : r (τ a) = r a ∧ a ∈ periodicOrbit τ (r a) := by
    simp [r, τ.injective.mem_periodicPts, invFun_eq, periodicOrbit_apply_eq]
  have h_orbit (a : α) : r (τ a) = r a ∧ ∃ j < minimalPeriod τ (r a), a = τ^[j] (r a) := by
    simpa [periodicOrbit] using h_mem a
  choose r_τ j j_lt hr using h_orbit
  refine ⟨r, j, r_τ, j_lt, hr, fun a ↦ ?_⟩
  rw [← r_τ a]
  -- both sides are the position of `τ a` on the orbit of `r (τ a)`
  have h_iter : τ^[j (τ a)] (r (τ a)) = τ^[(j a + 1) % minimalPeriod τ (r (τ a))] (r (τ a)) := by
    rw [← hr (τ a), iterate_mod_minimalPeriod_eq, r_τ, iterate_succ_apply', ← hr a]
  exact iterate_injOn_Iio_minimalPeriod (j_lt (τ a)) (Nat.mod_lt _ (j_lt (τ a)).pos) h_iter

/-- Transport along the orbits of `τ`. Let `θ a` read `B` in a star ring `A a`, with
`θ (τ a) (T b) = u (τ a) * g a (θ a b)` for units `u`. If at each `a` some `b` with `θ a b` a unit
and `y` in `Y a` make `star (θ a b) * (ι a y * θ a (T^[period of a] b))` self-adjoint, then some
`y a`, `c a` make `ι a (y a) * θ a (T b)` a unit and `star (θ a b)` times it self-adjoint, at every
`a`, whenever `θ a b = θ a (c a)` for all `a`. -/
private lemma exists_isSelfAdjoint_along_orbits {α B : Type} [Finite α] {A Y : α → Type}
    [∀ a : α, CommRing (A a)] [∀ a : α, StarRing (A a)] [∀ a : α, Monoid (Y a)] (τ : α ≃ α)
    (θ : ∀ a : α, B → A a) (ι : ∀ a : α, Y a →* (A a)ˣ) (g : ∀ a : α, A a →+* A (τ a))
    {u : ∀ a : α, A a} (hu : ∀ a : α, IsUnit (u a)) {T : B → B}
    (hT : ∀ (a : α) (b : B), θ (τ a) (T b) = u (τ a) * g a (θ a b))
    (h_period : ∀ a : α, ∃ (y : Y a) (b : B), IsUnit (θ a b) ∧
      IsSelfAdjoint (star (θ a b) * ((ι a y).val * θ a (T^[minimalPeriod τ a] b)))) :
    ∃ (y : ∀ a : α, Y a) (c : α → B), ∀ b : B, (∀ a : α, θ a b = θ a (c a)) → ∀ a : α,
      IsUnit ((ι a (y a)).val * θ a (T b)) ∧
        IsSelfAdjoint (star (θ a b) * ((ι a (y a)).val * θ a (T b))) := by
  -- With `a = τ^[j a] (r a)`, take `c a = T^[j a] (b₀ (r a))`, and the given factor at the
  -- representatives of the orbits, `1` elsewhere.
  choose y b₀ b₀_unit b₀_adj using h_period
  obtain ⟨r, j, r_τ, j_lt, hr, j_succ⟩ := exists_orbit_representatives τ
  refine ⟨fun a ↦ if j a = 0 then y a else 1, fun a ↦ T^[j a] (b₀ (r a)), fun b hb a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := τ.surjective a
  have T_unit (i : ℕ) : IsUnit (θ (τ^[i] (r a)) (T^[i] (b₀ (r a)))) := by
    induction i with
    | zero => exact b₀_unit _
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hT]
      exact (hu _).mul (ih.map _)
  have τ_eq : τ a = τ^[j a + 1] (r a) := by rw [iterate_succ_apply', ← hr]
  have T_eq : θ (τ a) (T b) = θ (τ a) (T^[j a + 1] (b₀ (r a))) := by
    rw [hT, hb, ← hT, iterate_succ_apply']
  have T_succ_unit : IsUnit (θ (τ a) (T^[j a + 1] (b₀ (r a)))) := by
    rw [τ_eq]
    exact T_unit _
  beta_reduce at hb ⊢
  rw [T_eq, hb, r_τ]
  refine ⟨(Units.isUnit _).mul T_succ_unit, ?_⟩
  obtain h_eq | h_lt := Nat.eq_or_lt_of_le (j_lt a)
  · -- `τ a` is the representative
    have hj : j (τ a) = 0 := by rw [j_succ, Nat.add_one, h_eq, Nat.mod_self]
    have h_back : τ a = r a := by rw [τ_eq, Nat.add_one, h_eq, iterate_minimalPeriod]
    rw [ite_eq_left hj, hj, Nat.add_one, h_eq, h_back]
    exact b₀_adj (r a)
  · -- elsewhere the element has the form `star t * t`
    have hj : j (τ a) = j a + 1 := by rw [j_succ, Nat.mod_eq_of_lt h_lt]
    rw [hj, ite_eq_right (Nat.succ_ne_zero _), map_one, Units.val_one, one_mul]
    exact .star_mul_self _

private lemma isUnit_and_rootQuotient_of_evaluations {R ι : Type} {n : Type*}
    [CommRing R] [StarRing R]
    [Fintype n] {A : ι → Type} [∀ i : ι, CommRing (A i)] [∀ i : ι, StarRing (A i)]
    [∀ i : ι, Algebra R (A i)] {γ : U (1 : Matrix n n R)}
    (θ : ∀ i : ι, R[X] →ₐ[R] A i)
    (glue : ∀ f g : R[X], (∀ i : ι, θ i f = θ i g) → aeval γ.val.val f = aeval γ.val.val g)
    {β : R[X] → R[X]} (adjoint : ∀ f : R[X], (aeval γ.val.val f)ᴴ = aeval γ.val.val (β f))
    (evaluationStar : ∀ (i : ι) (f : R[X]), θ i (β f) = star (θ i f)) {x d c : R[X]}
    (inverse : ∀ i : ι, θ i x * θ i d = 1)
    (fixed : ∀ i : ι, IsSelfAdjoint (star (θ i c) * θ i x)) :
    IsUnit (aeval γ.val.val x) ∧ IsRootQuotient γ x ≤ IsRootQuotient γ c := by
  have product := glue (x * d) 1 (fun i ↦ by rw [map_mul, inverse, map_one])
  have unit : IsUnit (aeval γ.val.val x) := .of_mul_eq_one _
    (by simpa only [map_mul, map_one] using product)
  refine ⟨unit, fun a ha ↦ ?_⟩
  have equalAdjoints : aeval γ.val.val (β c) = aeval γ.val.val (β x * (c * d)) := by
    apply glue
    intro i
    have exchange : star (θ i x) * θ i c = star (θ i c) * θ i x := by
      rw [← (fixed i).star_eq, star_mul, star_star]
    rw [map_mul, map_mul, evaluationStar, evaluationStar, ← mul_assoc, exchange, mul_assoc,
      inverse, mul_one]
  change a * (aeval γ.val.val c)ᴴ = aeval γ.val.val c
  change a * (aeval γ.val.val x)ᴴ = aeval γ.val.val x at ha
  calc
    a * (aeval γ.val.val c)ᴴ =
      (a * (aeval γ.val.val x)ᴴ) * aeval γ.val.val (c * d) := by
        rw [adjoint, adjoint, equalAdjoints, map_mul, mul_assoc]
    _ = aeval γ.val.val (c * (x * d)) := by rw [ha, ← map_mul, mul_left_comm]
    _ = aeval γ.val.val c := by
      apply glue
      intro i
      rw [map_mul, map_mul, inverse, mul_one]

private lemma exists_poly_congruent_at_primeFactors {K R : Type}
    [Field K] [CommRing R] (P : K[X]) (k : K →+* R) (x : primeFactors P → R[X]) :
    ∃ r, ∀ q : primeFactors P, q.val.map k ∣ r - x q := by
  have pairwise := pairwise_primeFactors_isRelPrime (a := P).imp fun _ _ ↦
    (·.isCoprime.map (mapRingHom k))
  obtain ⟨r, lifts⟩ := exists_forall_sub_mem_ideal
    ((pairwise.subtype _).mono fun _ _ ↦ (isCoprime_span_singleton_iff ..).2) x
  refine ⟨r, fun q ↦ ?_⟩
  change (mapRingHom k) q.val ∣ r - x q
  exact mem_span_singleton.1 (lifts q)

private lemma evaluations_agree_of_radical {K R : Type} {n : Type*}
    [Field K] [CommRing R] [Fintype n]
    {P : K[X]} (k : K →+* R) (g : Matrix n n R)
    (annihilator : aeval g ((radical P).map k) = 0)
    {A : primeFactors P → Type} [∀ q, CommRing (A q)] [∀ q, Algebra R (A q)]
    (θ : ∀ q : primeFactors P, R[X] →ₐ[R] A q)
    (ker : ∀ (q : primeFactors P) (f : R[X]), θ q f = 0 ↔ q.val.map k ∣ f)
    (f h : R[X]) (agreement : ∀ q, θ q f = θ q h) : aeval g f = aeval g h := by
  have coprime := pairwise_primeFactors_isRelPrime (a := P).imp fun _ _ ↦
    (·.isCoprime.map (mapRingHom k))
  have divisible (q : primeFactors P) : q.val.map k ∣ f - h := by
    apply (ker q (f - h)).1
    rw [map_sub, agreement q, sub_self]
  have product : (∏ q ∈ primeFactors P, q.map k) ∣ f - h :=
    Finset.prod_dvd_of_coprime coprime fun q hq ↦ divisible ⟨q, hq⟩
  have zero := aeval_eq_zero_of_dvd_aeval_eq_zero
    ((map_prod (mapRingHom k) ..).dvd.trans product) annihilator
  exact sub_eq_zero.1 (by simpa only [map_sub] using zero)

private lemma root_quotient_of_component_corrections {K R : Type} {n : Type*} [Field K] [CommRing R]
    [StarRing R] [Fintype n] {P : K[X]} (k : K →+* R)
    {A : primeFactors P → Type} [∀ q, CommRing (A q)] [∀ q, Algebra R (A q)]
    [∀ q, StarRing (A q)] (θ : ∀ q : primeFactors P, R[X] →ₐ[R] A q)
    (ker : ∀ (q : primeFactors P) (f : R[X]), θ q f = 0 ↔ q.val.map k ∣ f)
    (sur : ∀ q, Surjective (θ q)) {γ : U (1 : Matrix n n R)}
    (annihilator : aeval γ.val.val ((radical P).map k) = 0)
    {β : R[X] → R[X]} (adjoint : ∀ f, (aeval γ.val.val f)ᴴ = aeval γ.val.val (β f))
    (evaluationStar : ∀ q f, θ q (β f) = star (θ q f)) {c x : R[X]}
    (corrected : ∀ q, IsUnit (θ q x) ∧ IsSelfAdjoint (star (θ q c) * θ q x)) :
    IsUnit (aeval γ.val.val x) ∧ IsRootQuotient γ x ≤ IsRootQuotient γ c := by
  obtain ⟨d, hd⟩ := exists_poly_congruent_at_primeFactors P k
    fun q ↦ surjInv (sur q) (θ q x)⁻¹ʳ
  have inverse (q : primeFactors P) : θ q x * θ q d = 1 := by
    have zero := (ker q _).2 (hd q)
    rw [map_sub, surjInv_eq (sur q)] at zero
    rw [sub_eq_zero.1 zero]
    obtain ⟨u, hu⟩ := (corrected q).1
    rw [← hu, inverse_unit]
    exact Units.mul_inv _
  have glue := evaluations_agree_of_radical k γ.val.val annihilator θ ker
  exact isUnit_and_rootQuotient_of_evaluations (γ := γ) θ glue adjoint evaluationStar inverse
    (fun q ↦ (corrected q).2)

private lemma correct_fixed_orbit {E E' L B : Type} [Field E] [CMType E] [Field E']
    [Algebra E E'] [Field L] [NumberField L] [IsCMField L] [Algebra E L] [Algebra E' L]
    [IsScalarTower E E' L] [One B] {p : ℕ} {μ : (𝔸f E)ˣ →* ℂˣ} (step : IsStep E' μ)
    {g : Gal(L/E)} {x : L} (fixed : g x = x) (primitive : E'[x] = ⊤) (order_g : orderOf g = p)
    (u : (𝔸f L)ˣ) (normUnit : u ∈ normKer L μ) (θ : B → 𝔸f L) (onto : Surjective θ)
    (evaluationOne : θ 1 = 1) (T : B → B)
    (transport : ∀ f, θ (T f) = u.val * adeleMap g (θ f))
    (twisted : θ (T^[p] 1) = algebraMap L (𝔸f L) x * star (θ (T^[p] 1))) :
    ∃ y c, IsUnit (θ c) ∧ IsSelfAdjoint (star (θ c) * ((principalIdele y).val * θ (T c))) := by
  have commute : Semiconj θ T (u.val * adeleMap g ·) := transport
  have evaluation : θ (T^[p] 1) = (u.val * adeleMap g ·)^[p] 1 := by
    simpa only [evaluationOne] using commute.iterate_right p 1
  have normIdentity : let N := (u.val * adeleMap g ·)^[orderOf g] 1; N = x • star N := by
    simpa only [order_g, evaluation, Algebra.smul_def] using twisted
  obtain ⟨y, c, unit, adjoint⟩ :=
    step.exists_selfAdjoint_of_norm fixed primitive u normUnit normIdentity
  obtain ⟨f, rfl⟩ := onto c
  exact ⟨y, f, unit, by simpa only [transport, Units.val_mul, mul_assoc] using adjoint⟩

/-- For a step E'/E, σ ≠ 1, σ^p = 1, z a root for P = σP = charpoly γ': some rational w and
adelic c make x = w·z·σc invertible at each adelic unitary γ killed by rad P, and a·x(γ)* =
x(γ) implies a·c(γ)* = c(γ). -/
lemma exists_global_root {E E' n} [Field E] [CMType E] [Field E'] [Algebra E E'] [Fintype n]
    {p μ} {σ : Gal(E'/E)} [Fact p.Prime] (ho : σ ^ p = 1) (hσ : σ ≠ 1) [hμ : IsStep (E := E) E' μ]
    {z} {γ' : U (n := n) 1} : let k := algebraMap E' _; let P := γ'.val.val.charpoly; σ • P = P →
    IsNormRoot n (adeleMap σ) p 1 (normKer _ μ) (P.map k) z → ∀ {γ : Gf _ n}, γ.val.val.charpoly =
      P.map k → let T c := z * mapRingHom (adeleMap σ.toRingHom) c; ∃ w c, ∀ x, .map k w * T c = x →
        ∀ γ : Gf _ n, aeval γ.val.val ((radical P).map k) = 0 → IsUnit (aeval γ.val.val x) ∧
        IsRootQuotient γ x ≤ IsRootQuotient γ c := by
  intro k P hγ hz γ e T
  obtain ⟨⟨_, v, hv⟩, hI⟩ := @id (IsCoprime P X) (isUnit_aeval_iff_isCoprime.1 (by simp)), fun {q} ↦
    mem_primeFactors.trans (P.mem_normalizedFactors_iff (p := q) (charpoly_monic _).ne_zero)
  have cj {γ : Gf E' n} (h : aeval γ.val.val (P.map k) = 0) (f : (𝔸f E')[X]) :
      (aeval γ.val.val f)ᴴ = aeval γ.val.val ((f.map conj).comp (v.map k)) := by
    simpa [← aeval_comp, star, by simpa using left_inv_eq_left_inv γ.property (by
      simpa [h] using congr(aeval γ.val.val (map k $hv)))] using! star_aeval (R :=
          𝔸f E') γ.val.val f
  let τ := (toPerm σ).subtypePermOfFintype fun q h ↦ hI.2 ((hI.1 h).imp
    (.map (toMulEquiv _ σ)) (.imp (by simp [smul_eq_map]) (hγ ▸ map_dvd (toMulEquiv _ σ) ·)))
  have twist : T^[p] 1 = twistedNorm (.map (adeleMap σ)) p z := by
    rw [iterate_mul_apply, map_one, mul_one]
    with_unfolding_all rfl
  have cayley : aeval γ.val.val (P.map k) = 0 := e ▸ aeval_self_charpoly _
  have quotient : IsRootQuotient γ (T^[p] 1) γ.val.val := by
    rw [twist]
    have normalized : 1 + (1 : 𝔸f E') • (γ.val.val - 1) = γ.val.val := by simp
    simpa only [normalized] using (hz.2 γ e).2
  let difference := T^[p] 1 - X * ((T^[p] 1).map conj).comp (v.map k)
  have zero : aeval γ.val.val difference = 0 := by
    simp only [difference, map_sub, map_mul, aeval_X, ← cj cayley]
    exact sub_eq_zero.2 quotient.symm
  have powerDvd : P.map k ∣ difference ^ Fintype.card n := by
    have lifted := e.symm.dvd.trans (charpoly_dvd_charpoly_aeval_comp (Y := γ.val.val) difference)
    rwa [zero, charpoly_zero, X_pow_comp] at lifted
  choose hq hm hP using fun q ↦ (hI.1 (Subtype.prop q)).imp_left Fact.mk
  let θ (q : primeFactors P) := aeval (R := 𝔸f E') (root q.val : 𝔸f (AdjoinRoot q.val))
  choose _ rootHermitian sur ker F hβ using fun q ↦ adjoinRoot_cm_presentation (hm q) 1
    (fun φ x h ↦ mod_cast
    (spectrum_subset_unitary_of_mem_unitary (U_one_mem_unitaryGroup ((U.map φ) γ'))
      (mem_spectrum_of_isRoot_charpoly ((isRoot_of_mem_roots h).dvd
        ((charpoly_map ..).substr (map_dvd φ (hP q)))))).2) (refl (θ q)) (.refl k)
  have root_zero (q : primeFactors P) : θ q (P.map k) = 0 :=
    (ker q _).2 (map_dvd k (hP q))
  choose d hd e₀ using fun q ↦ (hz.2 γ e).1 _ (leftMulMatrix (Module.finBasis ..) (θ q X))
    (by simp only [aeval_algHom_apply, aeval_X_left_apply, root_zero, map_zero])
  simp only [aeval_algHom_apply, ← norm_eq_matrix_det, aeval_X_left_apply] at e₀
  have h₁ (q : primeFactors P) : root q.val * star (root q.val) = 1 := by
    simpa only [Rat.cast_one] using rootHermitian q
  have hu q := lmul_isUnit_iff.1 ((LinearMap.isUnit_iff_isUnit_det _).2 ⟨_, e₀ q⟩)
  have hw q := left_inv_eq_right_inv (by simpa [hP, mk_eq_zero.2] using congr(mk q $hv)) (h₁ q)
  let g {q q'} (h : τ q = q') := mapAlgEquiv σ q q' (.of_eq (smul_eq_map E' σ ▸ congr($h)))
  have hT {q q'} h f : θ q' (T f) = θ q' z * adeleMap (@g q q' h) (θ q f) := by
    simp [θ, g, T, aeval_def, hom_eval₂, eval₂_map, algebraMap_eq_finAdeleIncl, RingHom.comp]
  have orbitData (q : primeFactors P) :
      ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]), IsUnit (θ q c) ∧
        IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[period τ q] c))) := by
    have i := isReduced_of_injective (RingHom.pi (evalAt (E :=
      AdjoinRoot q.val))) DFunLike.coe_injective
    have qDvd := (map_dvd k (hP q)).trans powerDvd
    have evaluated := (ker q _).2 qDvd
    obtain ⟨N, _⟩ := by
      simpa [difference, hβ q v _ (hw q), map_X k ▸ F q X] using evaluated
    obtain f | rfl := (eq_or_ne (τ q) q).imp_right
      (minimalPeriod_eq_prime (by simp [τ, ← toPermHom_apply, ← map_pow, *] : (τ ^ p) q = _))
    · have ⟨hg, hx⟩ : Semiconj (of q.val) σ (g f) ∧ g f (root _) = root _ := by simp [g, Semiconj]
      have := orderOf_eq_prime (coe_toAlgHom_injective (by ext <;> simp [iterate_fixed, ← coe_pow σ,
        ← hg.iterate_right p _, *]) : g f ^ p = 1) fun h ↦ hσ (ext (coe_injective' <| h ▸ hg ·))
      have normCompatibility :
          Units.map (adeleNorm E (AdjoinRoot q.val)) (hu q).unit =
            Units.map (adeleNorm E E') (d q) := by
        apply Units.ext
        change adeleNorm E (AdjoinRoot q.val) (θ q z) = adeleNorm E E' ↑(d q)
        calc
          adeleNorm E (AdjoinRoot q.val) (θ q z) =
              adeleNorm E E' (adeleNorm E' (AdjoinRoot q.val) (θ q z)) :=
            (adeleNorm_adeleNorm (θ q z)).symm
          _ = adeleNorm E E' ↑(d q) := congrArg (adeleNorm E E') (e₀ q).symm
      have normUnit : (hu q).unit ∈ normKer (AdjoinRoot q.val) μ :=
        (congrArg μ normCompatibility).trans (hd q)
      have localCorrection := correct_fixed_orbit hμ hx adjoinRoot_eq_top ‹orderOf (g f) = p›
        (hu q).unit normUnit (θ q) (sur q) (map_one _) T (fun f' ↦ by simpa using hT f f') N
      have onePeriod : period τ q = 1 := period_eq_one_iff.2 (show τ • q = q from f)
      simpa only [onePeriod, iterate_one] using localCorrection
    · obtain ⟨w, hw⟩ := exists_star_principalIdele_mul_eq _ N
      exact ⟨w, 1, by simpa [period] using hw⟩
  obtain ⟨y', c', corrected⟩ := exists_isSelfAdjoint_along_orbits τ (fun q f ↦ θ q f)
    (fun _ ↦ principalIdele) (fun q ↦ adeleMap (g (q := q) rfl)) hu (fun q f ↦ hT (q := q) rfl f)
    orbitData
  obtain ⟨c, Y⟩ := exists_poly_congruent_at_primeFactors P k c'
  obtain ⟨w, W⟩ := exists_poly_congruent_at_primeFactors P (.id _) fun q ↦
    surjInv mk_surjective (y' q).val
  refine ⟨w, c, fun x X γ h ↦ ?_⟩
  have read {f g : (𝔸f E')[X]} (q : primeFactors P) (divides : q.val.map k ∣ f - g) :
      θ q f = θ q g := by
    have zero := (ker q _).2 divides
    rw [map_sub] at zero
    exact sub_eq_zero.1 zero
  have cComponents q := read q (Y q)
  have wComponents (q : primeFactors P) : mk q.val w = (y' q).val := by
    have divides : q.val ∣ w - surjInv mk_surjective (y' q).val := by
      simpa only [Polynomial.map_id] using W q
    exact ((mk_eq_mk).2 divides).trans (surjInv_eq mk_surjective _)
  have localProperty (q : primeFactors P) :
      IsUnit (θ q x) ∧ IsSelfAdjoint (star (θ q c) * θ q x) := by
    rw [← X, map_mul, F, wComponents]
    exact corrected c cComponents q
  let β (f : (𝔸f E')[X]) := (f.map conj).comp (v.map k)
  have annihilator : aeval γ.val.val (P.map k) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (map_dvd k (radical_dvd_self (a := P))) h
  have adjoint (f : (𝔸f E')[X]) : (aeval γ.val.val f)ᴴ = aeval γ.val.val (β f) :=
    cj annihilator f
  have evaluationStar (q : primeFactors P) (f : (𝔸f E')[X]) :
      θ q (β f) = star (θ q f) := hβ q v f (hw q)
  refine root_quotient_of_component_corrections (P := P) (γ := γ) (β := β) (c := c) (x := x)
    (A := fun q : primeFactors P ↦ 𝔸f (AdjoinRoot q.val)) k θ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ker
  · exact sur
  · exact h
  · exact adjoint
  · exact evaluationStar
  · exact localProperty


open WithZero Valued IsDedekindDomain HeightOneSpectrum FiniteMultiplicity Finset WeilData RingHom

attribute [local simp] prime of_prime_left differentIdeal_ne_bot im_pos

private lemma nonempty_splittingChar_of_cmOver {E L : Type} [Field E] [CMType E]
    [Field L] [Algebra E L] [h : CMOver E L] [SplittingChar E] : Nonempty (SplittingChar L) := by
  let i := algebraMap E L
  have compat := (by simpa [RingHom.ext_iff] using h.mem_type_iff <| Φ · :
    ∀ w : InfinitePlace L, ∀ x : E, Φ w (i x) = Φ (w.comap i) x)
  let normMap : 𝔸 L →* 𝔸 E := .prodMap (.pi (∏ u with u.comap i = ·,
    Pi.evalMonoidHom _ u)) (adeleNorm E L)
  have continuousNorm : Continuous normMap := by
    simp only [normMap, MonoidHom.coe_prodMap, continuous_prodMap_iff, continuous_adeleNorm,
      and_true, MonoidHom.pi, MonoidHom.finsetProd_apply, Pi.evalMonoidHom_apply,
      MonoidHom.coe_mk, OneHom.coe_mk]
    fun_prop
  refine ⟨⟨⟨υ.val.comp ⟨_, continuousNorm.units_map _⟩,
    fun _ ⟨x, e⟩ ↦ υ.property _ ⟨norm E x, ?_⟩⟩, ?_, ?_⟩⟩
  · ext w
    · simp only [toAdele_apply_fst, Units.coe_map, ← e, MonoidHom.coe_prodMap, Prod.map_fst,
        MonoidHom.pi_apply, MonoidHom.finsetProd_apply, Pi.evalMonoidHom_apply, normMap]
      algebraize [Φ w]
      erw [norm_eq_prod_embeddings]
      refine prod_bij' (fun σ _ ↦ .mk σ) (fun u hu ↦
        { toRingHom := Φ u, commutes' := ?_ }) ?_ ?_ ?_ ?_ ?_
      all_goals simp [algebraMap_toAlgebra, i, ← (h.mem_type_iff _).2]
      all_goals aesop
    · simp [normMap, ← e]
  · intro y hy
    have integrality :
        (Units.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) (Units.map normMap y)) ∈
          (Ô E).units := by
      rw [Submonoid.mem_units_iff] at hy ⊢
      simpa [normMap] using
        And.intro (adeleNorm_mem_Ohat (K := E) hy.1) (adeleNorm_mem_Ohat (K := E) hy.2)
    change (υ.val (Units.map normMap y) : ℂ) = _
    rw [υ_unit _ integrality]
    simp [normMap, prod_fiberwise]
  · intro y
    exact congr(υ.val $(by ext <;> simp [normMap, adeleNorm_star])).trans (υ_star _)

private lemma differentMultiplicity_star {L : Type} [Field L] [CMType L]
    (g : (𝔸f L)ˣ)
    (valuation_g : ∀ u : FinPlace L,
      v (g.val u) = exp (-(multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) : ℤ)))
    (dual_g : ∀ y : 𝔸f L, (∀ c ∈ differentIdeal ℤ (𝓞 L), c • y ∈ Ô L) ↔ g.val * y ∈ Ô L)
    (u : FinPlace L) :
    multiplicity (star u).asIdeal (differentIdeal ℤ (𝓞 L)) =
      multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) := by
  have integral : g.val * star g⁻¹.val ∈ Ô L :=
    (dual_g _).1 (forall_ψf_mul_eq_one.1 (by
      simp_all [↓ψf_star (_ * _), mem_Ô, forall_ψf_mul_eq_one.2 ∘ (dual_g _).2]))
  have comparison (w : FinPlace L) :
      multiplicity (star w).asIdeal (differentIdeal ℤ (𝓞 L)) ≤
        multiplicity w.asIdeal (differentIdeal ℤ (𝓞 L)) := by
    simpa [valuation_g, v_inv, ← log_le_log] using mem_Ô.mp integral w
  exact (comparison u).antisymm (by simpa only [star_star] using comparison (star u))

private lemma differentMultiplicity_of_not_dvd {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] (u : FinPlace L)
    (unramified : ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 L)) :
    multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) =
      u.asIdeal.ramificationIdx (𝓞 E) *
          multiplicity (u.below E).asIdeal (differentIdeal ℤ (𝓞 E)) := by
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 E) (𝓞 L),
    emultiplicity_mul u.prime, emultiplicity_eq_zero.mpr unramified]
  rw [← multiplicity_map_eq_ramificationIdx_mul (u.below E).asIdeal u.asIdeal u.ne_bot,
    ← FiniteMultiplicity.emultiplicity_eq_multiplicity]
  · exact zero_add _
  · exact .of_prime_left u.prime (by simp [map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 L))])

private lemma log_valuation_j_of_star_eq {E : Type} [Field E] [CMType E] [WeilData E]
    (w : FinPlace E) (hw : star w = w) :
    (w.valuation E j).log = multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) - 2 *
        (v (α.val w)).log := by
  have value := congrArg log (self_dual w)
  have nonzero : v ((algebraMap E (𝔸f E) j * α.val * star α.val : 𝔸f E) w) ≠ 0 := by
    rw [self_dual w]
    exact exp_ne_zero
  have alphaNonzero : v (α.val w) ≠ 0 := by simp_all
  have jNonzero : w.valuation E j ≠ 0 := by simpa using j_ne_zero (E := E)
  have logProduct :
      (w.valuation E j).log + (v (α.val w)).log + (v (α.val w)).log =
        multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) := by
    have simplified :
        ((w.valuation E j) * v (α.val w) * v (α.val w)).log =
          multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) := by
      have evaluation :
          v ((algebraMap E (𝔸f E) j * α.val * star α.val : 𝔸f E) w) =
            (w.valuation E j) * v (α.val w) * v (α.val w) := by
        simp only [finAdele_mul_apply, FiniteAdeleRing.algebraMap_apply, finAdele_star_apply,
          map_mul, adicCompletion.valued_ofCompletion_apply, valuedCompletion_apply,
          WithVal.valued_toVal, v_conjLoc, mul_eq_mul_left_iff, mul_eq_zero, map_eq_zero]
        exact Or.inl (congrArg (fun v' : FinPlace E ↦ v (α.val v')) hw)
      rw [← evaluation]
      simpa only [log_exp] using value
    rw [WithZero.log_mul (mul_ne_zero jNonzero alphaNonzero) alphaNonzero,
      WithZero.log_mul jNonzero alphaNonzero] at simplified
    exact simplified
  linarith

/-- If E carries Weil data, so does every stably unramified CM extension L with compatible CM
type such that no place v = vBar of L divides the relative different. -/
lemma nonempty_weilData_of_unramified {E L : Type} [Field E] [CMType E] [Field L] [Algebra E L]
    [h : CMOver E L] [WeilData E] [StablyUnram L]
    (hu : ∀ v : FinPlace L, star v = v → ¬v.asIdeal ∣ differentIdeal (𝓞 E) _) :
    Nonempty (WeilData L) := by
  obtain ⟨_, -, -, g, -, valuation_g, dual_g⟩ :=
    @exists_reduction_and_idele_generator L _ _ (differentIdeal ℤ _) (by simp)
  let i := algebraMap E L
  let s := principalIdele (.map i.toMonoidHom (.mk0 j j_ne_zero)) * g
  have order_s (u : FinPlace L) :
      (v (s.val u)).log =
        (u.valuation L (i j)).log - multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) := by
    simp [s, i, valuation_g, j_ne_zero, sub_eq_add_neg]
  have order_star (u : FinPlace L) : (v (s.val (star u))).log = (v (s.val u)).log := by
    have valuation_j : (star u).valuation L (i j) = u.valuation L (i j) := by
      simpa [i, ← map_star_CM] using valuation_star u (i j)
    rw [order_s, order_s, valuation_j, differentMultiplicity_star g valuation_g dual_g]
  have order_even (u : FinPlace L) (fixed : star u = u) : 2 ∣ (v (s.val u)).log := by
    let w := u.below E
    have fixedBelow : star w = w := by rw [← below_star, fixed]
    refine ⟨-(u.asIdeal.ramificationIdx (𝓞 E) * (v (α.val w)).log), ?_⟩
    rw [order_s, differentMultiplicity_of_not_dvd u (hu u fixed), ← w.valuation_liesOver L,
      log_pow, log_valuation_j_of_star_eq w fixedBelow]
    push_cast
    ring
  obtain ⟨order, _⟩ := exists_wellFoundedLT (FinPlace L)
  let halfOrder (u : FinPlace L) := (ite (u < star u) 1 0 - (v (s.val u)).log) / 2
  have supported : {u | halfOrder u ≠ 0} ⊆ {u | v (s.val u) ≠ 1} := by
    intro u hOrder
    change v (s.val u) ≠ 1
    intro hVal
    apply hOrder
    simp only [halfOrder, hVal, log_one, sub_zero]
    split <;> decide
  obtain ⟨β, order_β⟩ := exists_idele_eq_uniformizer_zpow halfOrder
    ((finite_idele_val_ne_one s).subset supported)
  obtain ⟨splitting⟩ := nonempty_splittingChar_of_cmOver (E := E) (L := L)
  let : SplittingChar L := splitting
  have compat : ∀ u c, Φ u (i c) = Φ (u.comap i) c := by
    exact (by simpa [RingHom.ext_iff] using h.mem_type_iff <| Φ ·)
  have imagPositive (u : InfinitePlace L) : 0 < (Φ u (i j)).im := by
    rw [compat]
    exact im_pos _
  have conjugation : star (i j) = -i j := by
    rw [← map_star_CM i j, star_j, map_neg]
  have integral : IsIntegral ℤ ((1 - (i j)⁻¹) / 2) := by
    simpa [map_ofNat] using map_isIntegral_int i isIntegral_traceOne
  refine ⟨⟨i j, conjugation, imagPositive, β, fun u ↦ ?_, integral,
    exists_eq_principalIdele_mul_norm.2.2⟩⟩
  have halves : halfOrder u + halfOrder (star u) = -(v (s.val u)).log := by
    dsimp only [halfOrder]
    rw [order_star, star_star]
    rcases lt_trichotomy u (star u) with less | same | greater
    · simp only [less, less.not_gt, ite_true, ite_false]
      omega
    · have even := order_even u same.symm
      simp only [← same, lt_irrefl, ite_false]
      omega
    · simp only [greater, greater.not_gt, ite_true, ite_false]
      omega
  have logValue :
      (v ((algebraMap L (𝔸f L) (i j) * β.val * star β.val : 𝔸f L) u)).log =
        (u.valuation L (i j)).log + halfOrder u + halfOrder (star u) := by
    simp [order_β, i, j_ne_zero]
  rw [← exp_log (x := v _) (by simp [i, j_ne_zero, order_β]), exp_inj, logValue]
  linarith [halves, order_s u]

end GRH
