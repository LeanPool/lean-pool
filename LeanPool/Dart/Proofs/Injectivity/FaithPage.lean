/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Finiteness.Prod
public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents
public import LeanPool.Dart.Proofs.Injectivity.NakayamaPermutation

/-! # Faith Page -/

@[expose] public section

namespace DartLean

universe u

namespace FaithPage

variable {R : Type u} [Ring R]

/-- The **corner representative** `e * φ(e)` of an endomorphism `φ` of the principal left ideal
`R e`.  Since `End_R(R e) ≅ (e R e)ᵒᵖ`, every such `φ` is right multiplication by this element. -/
def cornerRep {e : R} (φ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R))) : R :=
  e * (φ ⟨e, Ideal.mem_span_singleton_self e⟩ : R)

variable {e : R}

theorem cornerRep_left_mul (φ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (he : IsIdempotentElem e) : e * cornerRep φ = cornerRep φ := by
  rw [cornerRep, ← mul_assoc, he.eq]

theorem cornerRep_right_mul (φ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (he : IsIdempotentElem e) : cornerRep φ * e = cornerRep φ := by
  rw [cornerRep, mul_assoc, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (φ ⟨e,
    Ideal.mem_span_singleton_self e⟩).property]

/-- Every endomorphism of `R e` is right multiplication by its corner representative. -/
theorem apply_eq_mul_cornerRep (he : IsIdempotentElem e)
    (φ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (x : ↥(Ideal.span ({e} : Set R))) : (φ x : R) = (x : R) * cornerRep φ := by
  have hx : (x : R) * e = (x : R) := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp x.property
  have hxe : x = (x : R) • (⟨e, Ideal.mem_span_singleton_self e⟩ : ↥(Ideal.span ({e} : Set R))) :=
    by
    apply Subtype.ext
    simpa [smul_eq_mul] using hx.symm
  rw [cornerRep, ← mul_assoc, hx]
  conv_lhs => rw [hxe]
  rw [map_smul]
  rfl

/-- Right multiplication by `b` as a linear map `R e →ₗ[R] R g`, available whenever `b * g = b`
(i.e. `b ∈ R g`). -/
def mulRightMap {e g b : R} (hb : b * g = b) (hg : IsIdempotentElem g) :
    ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({g} : Set R)) where
  toFun x := ⟨(x : R) * b, (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr (by rw [mul_assoc,
    hb])⟩
  map_add' x y := by apply Subtype.ext; simp [add_mul]
  map_smul' r x := by apply Subtype.ext; simp [mul_assoc]

@[simp] theorem mulRightMap_apply {e g b : R} (hb : b * g = b) (hg : IsIdempotentElem g)
    (x : ↥(Ideal.span ({e} : Set R))) : (mulRightMap (e := e) hb hg x : R) = (x : R) * b := rfl

/-- If a finite family of endomorphisms of `R e` sums to the identity, their corner
representatives sum to `e`. -/
theorem sum_cornerRep {ι : Type*} {s : Finset ι} (he : IsIdempotentElem e)
    {φ : ι → (↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)))}
    (hsum : ∀ x, ∑ t ∈ s, φ t x = x) :
    ∑ t ∈ s, cornerRep (φ t) = e := by
  have h := congrArg (fun y : ↥(Ideal.span ({e} : Set R)) => (y : R))
    (hsum ⟨e, Ideal.mem_span_singleton_self e⟩)
  simp only [AddSubmonoidClass.coe_finsetSum] at h
  calc ∑ t ∈ s, cornerRep (φ t)
      = e * ∑ t ∈ s, ((φ t ⟨e, Ideal.mem_span_singleton_self e⟩ : ↥(Ideal.span ({e} : Set R))) :
        R) := by
        rw [Finset.mul_sum]; rfl
    _ = e * e := by rw [h]
    _ = e := he.eq

/-- **The peeling lemma.**  If `e` is a *local* idempotent and a finite family of endomorphisms of
`R e` sums to the identity, then one member of the family is a split monomorphism: some `φ t` has
a left inverse.  (Locality of `e` says exactly that `End_R(R e) ≅ (e R e)ᵒᵖ` is local, so in a sum
equal to `1` some summand is a unit.) -/
theorem exists_leftInverse_of_sum_eq_id {ι : Type*} {s : Finset ι} (he : IsLocalIdempotent e)
    {φ : ι → (↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)))}
    (hsum : ∀ x, ∑ t ∈ s, φ t x = x) :
    ∃ t ∈ s, ∃ ψ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)),
      ∀ x, ψ (φ t x) = x := by
  have hei := he.isIdempotentElem
  have hsc := sum_cornerRep hei hsum
  have hex : ∃ t ∈ s, cornerRep (φ t) ∉ Ring.jacobson R := by
    by_contra hno
    push Not at hno
    exact he.not_mem_jacobson (hsc ▸ Ideal.sum_mem _ hno)
  obtain ⟨t, hts, hcJ⟩ := hex
  rcases he.mem_jacobson_or_isUnit (cornerRep (φ t)) (cornerRep_left_mul _ hei)
      (cornerRep_right_mul _ hei) with hmem | ⟨b, _, hbe, hcb, _⟩
  · exact absurd hmem hcJ
  refine ⟨t, hts, mulRightMap hbe hei, fun x => ?_⟩
  apply Subtype.ext
  rw [mulRightMap_apply, apply_eq_mul_cornerRep hei, mul_assoc, hcb]
  exact (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp x.property

/-! ### Local idempotents in a semilocal ring with nil radical -/

/-- **Converse of `IsLocalIdempotent.isAtom_span_quotient`**: an idempotent `e` whose image
generates a *simple* left ideal of `R ⧸ J(R)` is a local idempotent, i.e. the corner ring `e R e`
is local.

Indeed `e R e / e J e ≅ ē RBar ē` is a division ring by Schur's lemma, and lifting an inverse back
across `J(R)` only costs a unit of the form `e - k` with `k ∈ e J e`
(`exists_corner_inv_sub_of_mem_jacobson`). -/
theorem isLocalIdempotent_of_isAtom_span_quotient {e : R} (he : IsIdempotentElem e)
    (hatom : IsAtom (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) e} :
      Ideal (R ⧸ Ring.jacobson R))) : IsLocalIdempotent e := by
  set π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  have hεi : IsIdempotentElem (π e) := he.map π
  have hεne : π e ≠ 0 := by
    intro h
    exact hatom.1 (by rw [h]; simp)
  have he0 : e ≠ 0 := fun h => hεne (by rw [h, map_zero])
  refine isLocalIdempotent_of_leftInv_dichotomy he he0 fun a hea hae => ?_
  by_cases haJ : a ∈ Ring.jacobson R
  · obtain ⟨b, heb, hbe, -, hb⟩ := exists_corner_inv_sub_of_mem_jacobson he hea hae haJ
    exact Or.inr ⟨b, heb, hbe, hb⟩
  refine Or.inl ?_
  -- `π a` generates the same simple ideal as `π e`.
  have hane : π a ≠ 0 := fun h => haJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hle : (Ideal.span {π a} : Ideal (R ⧸ Ring.jacobson R)) ≤ Ideal.span {π e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine (TauCeti.mem_span_singleton_iff_mul_eq_self hεi).mpr ?_
    rw [← map_mul, hae]
  have hne : (Ideal.span {π a} : Ideal (R ⧸ Ring.jacobson R)) ≠ ⊥ := by
    intro h
    exact hane (by simpa [h] using (Ideal.mem_span_singleton_self (π a)))
  have heq : (Ideal.span {π a} : Ideal (R ⧸ Ring.jacobson R)) = Ideal.span {π e} := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hatom.2 _ hlt) hne
    · exact heq
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp
    (heq ▸ Ideal.mem_span_singleton_self (π e))
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  rw [smul_eq_mul, ← map_mul] at hc'
  have hJ : e - c * a ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc', sub_self]
  -- `b₀ * a = e - k` with `k = e * (e - c * a)` in the corner and in `J(R)`
  set b₀ : R := e * c * e with hb₀
  have hb₀a : b₀ * a = e * (c * a) := by rw [hb₀, mul_assoc, mul_assoc, hea, ← mul_assoc]
  set k : R := e - b₀ * a with hk
  have hkJ : k ∈ Ring.jacobson R := by
    have : k = e * (e - c * a) := by rw [hk, hb₀a, mul_sub, he.eq]
    rw [this]
    exact Ideal.mul_mem_left _ _ hJ
  have hek : e * k = k := by
    rw [hk, mul_sub, he.eq, ← mul_assoc, hb₀, ← mul_assoc, ← mul_assoc, he.eq]
  have hke : k * e = k := by rw [hk, sub_mul, he.eq, mul_assoc, hae]
  obtain ⟨b₁, heb₁, hb₁e, -, hb₁⟩ := exists_corner_inv_sub_of_mem_jacobson he hek hke hkJ
  refine ⟨b₁ * b₀, ?_, ?_, ?_⟩
  · rw [← mul_assoc, heb₁]
  · rw [mul_assoc, hb₀, mul_assoc, he.eq]
  · rw [mul_assoc, show b₀ * a = e - k by rw [hk]; abel]
    exact hb₁

/-- **The principal-indecomposable decomposition of a semilocal ring with nil radical**: `1` is a
sum of finitely many orthogonal *local* idempotents.

The family is produced in the semisimple ring `R ⧸ J(R)`
(`exists_completeOrthogonalIdempotents_isSimpleModule`) and lifted along the *nil* ideal `J(R)`
(`CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker`, which needs only elementwise
nilpotence); `isLocalIdempotent_of_isAtom_span_quotient` upgrades "simple top" to "local".

Note that no separate `lift/rad` hypothesis is needed: nilness of `J(R)` supplies it. -/
theorem exists_completeOrthogonalIdempotents_isLocalIdempotent (R : Type u) [Ring R]
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    ∃ (n : ℕ) (e : Fin n → R), CompleteOrthogonalIdempotents e ∧
      ∀ i, IsLocalIdempotent (e i) := by
  have _ : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hss
  have _ : IsNoetherianRing (R ⧸ Ring.jacobson R) := inferInstance
  obtain ⟨n, ē, hcomplete, hsimple⟩ :=
    exists_completeOrthogonalIdempotents_isSimpleModule (R ⧸ Ring.jacobson R)
  have hnil' : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x :=
    fun x hx => hnil x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨e, he, hmap⟩ :=
    CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker (Ideal.Quotient.mk (Ring.jacobson R))
      hnil' hcomplete fun i => RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective (ē i))
  refine ⟨n, e, he, fun i => isLocalIdempotent_of_isAtom_span_quotient (he.idem i) ?_⟩
  rw [show Ideal.Quotient.mk (Ring.jacobson R) (e i) = ē i from congrFun hmap i]
  exact isSimpleModule_iff_isAtom.mp (hsimple i)

/-! ### `R e` splits off any finitely generated faithful module over an FPF ring -/

/-- Right multiplication by `e`, as a map `R →ₗ[R] R e`. -/
def mulRightSelf (he : IsIdempotentElem e) : R →ₗ[R] ↥(Ideal.span ({e} : Set R)) where
  toFun r := ⟨r * e, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, he.eq])⟩
  map_add' x y := by apply Subtype.ext; simp [add_mul]
  map_smul' r x := by apply Subtype.ext; simp [mul_assoc]

@[simp] theorem mulRightSelf_apply (he : IsIdempotentElem e) (r : R) :
    (mulRightSelf he r : R) = r * e := rfl

/-- **`P79` in trace form.**  A surjection `Mⁿ ↠ R` gives functionals `g i : M →ₗ[R] R` and
elements `v i : M` with `∑ i, g i (v i) = 1`, i.e. the trace ideal of `M` is `R`. -/
theorem exists_trace_eq_one {M : Type u} [AddCommGroup M] [Module R M]
    (h : ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f) :
    ∃ (n : ℕ) (g : Fin n → (M →ₗ[R] R)) (v : Fin n → M), ∑ i, g i (v i) = 1 := by
  classical
  obtain ⟨n, f, hf⟩ := h
  obtain ⟨v, hv⟩ := hf 1
  refine ⟨n, fun i => f ∘ₗ LinearMap.single R (fun _ : Fin n => M) i, v, ?_⟩
  have : ∑ i, f (Pi.single i (v i)) = f (∑ i, Pi.single i (v i)) := (map_sum f _ _).symm
  simpa [Finset.univ_sum_single, hv] using this

/-- **The FPF splitting.**  If `e` is a local idempotent and the trace ideal of `M` is all of `R`
(which is what `P79` supplies for finitely generated faithful `M`), then `R e` is isomorphic to a
direct summand of `M`.

`R` being a direct summand of `Mⁿ` is turned into a *single* summand by locality of the corner
ring `e R e = End_R(R e)`: the `n` composites `R e → M → R e` sum to the identity, so one of them
is a unit. -/
theorem exists_split_of_trace {e : R} (he : IsLocalIdempotent e)
    {M : Type u} [AddCommGroup M] [Module R M]
    (htr : ∃ (n : ℕ) (g : Fin n → (M →ₗ[R] R)) (v : Fin n → M), ∑ i, g i (v i) = 1) :
    ∃ (θ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] M) (ρ : M →ₗ[R] ↥(Ideal.span ({e} : Set R))),
      ∀ x, ρ (θ x) = x := by
  classical
  obtain ⟨n, g, v, hsum⟩ := htr
  have hei := he.isIdempotentElem
  set Θ : Fin n → (↥(Ideal.span ({e} : Set R)) →ₗ[R] M) :=
    fun i => LinearMap.toSpanSingleton R M (v i) ∘ₗ (Ideal.span ({e} : Set R)).subtype with hΘ
  set P : Fin n → (M →ₗ[R] ↥(Ideal.span ({e} : Set R))) :=
    fun i => mulRightSelf hei ∘ₗ g i with hP
  have hφ : ∀ x, ∑ i, (P i ∘ₗ Θ i) x = x := by
    intro x
    apply Subtype.ext
    have hx : (x : R) * e = (x : R) := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp
      x.property
    have hcoe : ∀ i, ((P i ∘ₗ Θ i) x : R) = (x : R) * g i (v i) * e := by
      intro i
      simp [hΘ, hP, LinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul, mul_assoc]
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hcoe]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, hx]
  obtain ⟨i, -, ψ, hψ⟩ := exists_leftInverse_of_sum_eq_id he (s := Finset.univ) hφ
  exact ⟨Θ i, ψ ∘ₗ P i, fun x => hψ x⟩

/-- **Binary peeling**: a split monomorphism `R e ↪ X × Y` splits through `X` or through `Y`. -/
theorem exists_split_prod {e : R} (he : IsLocalIdempotent e)
    {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (θ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] X × Y) (ρ : X × Y →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (h : ∀ x, ρ (θ x) = x) :
    (∃ (θ' : ↥(Ideal.span ({e} : Set R)) →ₗ[R] X) (ρ' : X →ₗ[R] ↥(Ideal.span ({e} : Set R))),
      ∀ x, ρ' (θ' x) = x) ∨
    (∃ (θ' : ↥(Ideal.span ({e} : Set R)) →ₗ[R] Y) (ρ' : Y →ₗ[R] ↥(Ideal.span ({e} : Set R))),
      ∀ x, ρ' (θ' x) = x) := by
  classical
  set φ : Bool → (↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R))) :=
    fun b => if b then ρ ∘ₗ LinearMap.inr R X Y ∘ₗ LinearMap.snd R X Y ∘ₗ θ
      else ρ ∘ₗ LinearMap.inl R X Y ∘ₗ LinearMap.fst R X Y ∘ₗ θ with hφdef
  have hsum : ∀ x, ∑ b, φ b x = x := by
    intro x
    have : ∑ b : Bool, φ b x = ρ ((θ x).1, 0) + ρ (0, (θ x).2) := by
      simp [hφdef, add_comm]
    rw [this, ← map_add]
    simpa using h x
  obtain ⟨b, -, ψ, hψ⟩ := exists_leftInverse_of_sum_eq_id he (s := Finset.univ) hsum
  cases b with
  | false =>
    refine Or.inl ⟨LinearMap.fst R X Y ∘ₗ θ, ψ ∘ₗ ρ ∘ₗ LinearMap.inl R X Y, fun x => ?_⟩
    simpa [hφdef] using hψ x
  | true =>
    refine Or.inr ⟨LinearMap.snd R X Y ∘ₗ θ, ψ ∘ₗ ρ ∘ₗ LinearMap.inr R X Y, fun x => ?_⟩
    simpa [hφdef] using hψ x

/-- **Peeling a sum of orthogonal idempotents**: if `f = ∑ j, u j` with the `u j` idempotents
inside `R f`, then a split monomorphism `R e ↪ R f` splits through some `R (u j)`. -/
theorem exists_split_of_sum_idem {e f : R} (he : IsLocalIdempotent e) (hf : IsIdempotentElem f)
    {ι : Type*} [Fintype ι] {u : ι → R} (hu : ∀ j, IsIdempotentElem (u j))
    (huf : ∀ j, u j * f = u j) (hsum : ∑ j, u j = f)
    (θ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({f} : Set R)))
    (ρ : ↥(Ideal.span ({f} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (h : ∀ x, ρ (θ x) = x) :
    ∃ j, ∃ (θ' : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({u j} : Set R)))
      (ρ' : ↥(Ideal.span ({u j} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R))),
      ∀ x, ρ' (θ' x) = x := by
  classical
  set m : ι → (↥(Ideal.span ({f} : Set R)) →ₗ[R] ↥(Ideal.span ({f} : Set R))) :=
    fun j => mulRightMap (huf j) hf with hm
  have hmsum : ∀ y : ↥(Ideal.span ({f} : Set R)), ∑ j, m j y = y := by
    intro y
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hm, mulRightMap_apply]
    rw [← Finset.mul_sum, hsum]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp y.property
  have hφ : ∀ x, ∑ j, (ρ ∘ₗ m j ∘ₗ θ) x = x := by
    intro x
    have hrw : ∑ j, (ρ ∘ₗ m j ∘ₗ θ) x = ρ (∑ j, m j (θ x)) := by simp [map_sum]
    rw [hrw, hmsum, h]
  obtain ⟨j, -, ψ, hψ⟩ := exists_leftInverse_of_sum_eq_id he (s := Finset.univ) hφ
  refine ⟨j, mulRightMap (hu j).eq (hu j) ∘ₗ θ, ψ ∘ₗ ρ ∘ₗ mulRightMap hf.eq hf, fun x => ?_⟩
  have hkey : mulRightMap hf.eq hf (mulRightMap (hu j).eq (hu j) (θ x)) = m j (θ x) := by
    apply Subtype.ext
    simp only [hm, mulRightMap_apply, mul_assoc, huf j]
  simpa [hkey] using hψ x

/-- Two principal indecomposables at local idempotents that split off each other are isomorphic:
the idempotent endomorphism `θ ∘ ρ` of `R g` has an idempotent corner representative, which by
locality is `0` or `g`, and `0` is impossible. -/
theorem nonempty_linearEquiv_of_split {e g : R} (he : IsLocalIdempotent e)
    (hg : IsLocalIdempotent g)
    (θ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({g} : Set R)))
    (ρ : ↥(Ideal.span ({g} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (h : ∀ x, ρ (θ x) = x) :
    Nonempty (↥(Ideal.span ({e} : Set R)) ≃ₗ[R] ↥(Ideal.span ({g} : Set R))) := by
  have hgi := hg.isIdempotentElem
  set p : R := cornerRep (θ ∘ₗ ρ) with hp
  have hpg : g * p = p := cornerRep_left_mul _ hgi
  have hpg' : p * g = p := cornerRep_right_mul _ hgi
  have hidem : IsIdempotentElem p := by
    have hcomp : ∀ z, (θ ∘ₗ ρ) ((θ ∘ₗ ρ) z) = (θ ∘ₗ ρ) z := by
      intro z; simp [h]
    have := congrArg (fun y : ↥(Ideal.span ({g} : Set R)) => (y : R))
      (hcomp ⟨g, Ideal.mem_span_singleton_self g⟩)
    simp only [apply_eq_mul_cornerRep hgi, ← hp] at this
    rw [hpg] at this
    exact this
  rcases hg.mem_jacobson_or_isUnit p hpg hpg' with hmem | ⟨b, -, -, hpb, -⟩
  · exfalso
    have hp0 : p = 0 := eq_zero_of_isIdempotentElem_of_mem_jacobson hidem hmem
    have hzero : ∀ z, (θ ∘ₗ ρ) z = 0 := by
      intro z
      apply Subtype.ext
      rw [apply_eq_mul_cornerRep hgi, ← hp, hp0, mul_zero]
      rfl
    have he0 : (⟨e, Ideal.mem_span_singleton_self e⟩ : ↥(Ideal.span ({e} : Set R))) = 0 := by
      have := h ⟨e, Ideal.mem_span_singleton_self e⟩
      calc (⟨e, Ideal.mem_span_singleton_self e⟩ : ↥(Ideal.span ({e} : Set R)))
          = ρ (θ ⟨e, Ideal.mem_span_singleton_self e⟩) := (h _).symm
        _ = ρ ((θ ∘ₗ ρ) (θ ⟨e, Ideal.mem_span_singleton_self e⟩)) := by simp [h]
        _ = 0 := by rw [hzero, map_zero]
    exact he.ne_zero (congrArg Subtype.val he0)
  · have hpeq : p = g := by
      calc p = p * g := hpg'.symm
        _ = p * (p * b) := by rw [hpb]
        _ = (p * p) * b := by rw [mul_assoc]
        _ = p * b := by rw [hidem.eq]
        _ = g := hpb
    have hid : ∀ z, (θ ∘ₗ ρ) z = z := by
      intro z
      apply Subtype.ext
      rw [apply_eq_mul_cornerRep hgi, ← hp, hpeq]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hgi).mp z.property
    exact ⟨LinearEquiv.ofLinearMap θ ρ (LinearMap.ext hid) (LinearMap.ext h)⟩

/-! ### The Faith–Page core step -/

/-- **Faith–Page 2.2B, core step.**  Let `e` be a local idempotent of a ring with nil Jacobson
radical, let `ιmap : R e ↪ E` be an essential embedding into an injective module `E`, and let `U`
be any submodule of `E` containing the copy of `R e`.  If `R e` is isomorphic to a direct summand
of `U`, then `U` is exactly that copy of `R e`.

The argument: extend the two structure maps to endomorphisms `θTilde, ρTilde` of `E`; the composite
`ρTilde ∘ θTilde` restricts to the identity on the essential submodule `R e`, hence is injective,
hence has
injective (so complemented, so essential-forcing) range — therefore it is an automorphism and
`ρTilde`
is a split epimorphism.  The restriction `α = ρ|_{R e}` is right multiplication by a corner
element `a`; if `a` were nilpotent then a power of a section of `ρTilde` would have range meeting
`R e` trivially, forcing `E = 0`.  So `a ∉ J(R)` (this is where nilness of `J(R)` is used),
locality makes `α` bijective, essentiality kills `ker ρ`, and `ρ` becomes an isomorphism carrying
`U` onto `R e`. -/
theorem eq_range_of_split_of_isEssential {e : R} (he : IsLocalIdempotent e)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    {E : Type u} [AddCommGroup E] [Module R E] (hE : Module.Injective R E)
    {ιmap : ↥(Ideal.span ({e} : Set R)) →ₗ[R] E} (hinj : Function.Injective ιmap)
    (hess : IsEssential (LinearMap.range ιmap))
    {U : Submodule R E} (hUle : LinearMap.range ιmap ≤ U)
    (θ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥U) (ρ : ↥U →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (hρθ : ∀ x, ρ (θ x) = x) :
    U = LinearMap.range ιmap := by
  have hei := he.isIdempotentElem
  have hmemU : ∀ x : ↥(Ideal.span ({e} : Set R)), ιmap x ∈ U := fun x => hUle ⟨x, rfl⟩
  set ι' : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥U := LinearMap.codRestrict U ιmap hmemU with hι'
  obtain ⟨θt, hθt⟩ := hE.out ιmap hinj (U.subtype ∘ₗ θ)
  obtain ⟨ρt, hρt⟩ := hE.out U.subtype U.injective_subtype (ιmap ∘ₗ ρ)
  set hmap : E →ₗ[R] E := ρt ∘ₗ θt with hh
  have hhι : ∀ x, hmap (ιmap x) = ιmap x := by
    intro x
    change ρt (θt (ιmap x)) = ιmap x
    rw [hθt x]
    have h1 := hρt (θ x)
    simp only [LinearMap.coe_comp, Function.comp_apply, hρθ x] at h1
    exact h1
  -- `hmap` is injective
  have hkerbot : LinearMap.ker hmap = ⊥ := by
    by_contra hne
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hne)
    obtain ⟨⟨x, rfl⟩, hz2⟩ := hz
    exact hz0 (by rw [← hhι x]; exact hz2)
  have hminj : Function.Injective hmap := LinearMap.ker_eq_bot.mp hkerbot
  -- and surjective, since its range contains the essential `range ιmap` and is complemented
  have hrangeinj : Module.Injective R ↥(LinearMap.range hmap) :=
    injective_of_linearEquiv (LinearEquiv.ofInjective hmap hminj) hE
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hrangeinj
  have hle : LinearMap.range ιmap ≤ LinearMap.range hmap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ιmap x, hhι x⟩
  have hrtop : LinearMap.range hmap = ⊤ :=
    eq_top_of_isCompl_of_isEssential hC (hess.mono hle)
  have hmsurj : Function.Surjective hmap := LinearMap.range_eq_top.mp hrtop
  set hequiv : E ≃ₗ[R] E := LinearEquiv.ofBijective hmap ⟨hminj, hmsurj⟩ with hqdef
  set σ : E →ₗ[R] E := θt ∘ₗ (hequiv.symm : E →ₗ[R] E) with hσ
  have hρσ : ∀ y, ρt (σ y) = y := fun y => hequiv.apply_symm_apply y
  -- the corner element `a` of the restriction of `ρ`
  set α : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)) := ρ ∘ₗ ι' with hα
  set a : R := cornerRep α with ha
  have hαι : ∀ x, ρt (ιmap x) = ιmap (α x) := by
    intro x
    have h1 := hρt (ι' x)
    simpa [hα, hι'] using h1
  have hαpow : ∀ (m : ℕ) (x : ↥(Ideal.span ({e} : Set R))), ((α ^ m) x : R) = (x : R) * a ^ m := by
    intro m
    induction m with
    | zero => intro x; simp [one_apply_eq_self]
    | succ m ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih, apply_eq_mul_cornerRep hei, ← ha, pow_succ' a m,
        mul_assoc]
  have hρtpow : ∀ (m : ℕ) (x : ↥(Ideal.span ({e} : Set R))),
      (ρt ^ m) (ιmap x) = ιmap ((α ^ m) x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, hαι x, ih, pow_succ, mul_apply_eq_comp]
  have hρσpow : ∀ (m : ℕ) (y : E), (ρt ^ m) ((σ ^ m) y) = y := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ, mul_apply_eq_comp, pow_succ' σ m, mul_apply_eq_comp, hρσ, ih]
  -- `a` is not nilpotent
  have hanil : ¬ IsNilpotent a := by
    rintro ⟨m, hm⟩
    have hker : ∀ x : ↥(Ideal.span ({e} : Set R)), (ρt ^ m) (ιmap x) = 0 := by
      intro x
      rw [hρtpow]
      have hz : ((α ^ m) x : R) = 0 := by rw [hαpow, hm, mul_zero]
      rw [show (α ^ m) x = 0 from Subtype.ext hz, map_zero]
    have hdisj : LinearMap.range ιmap ⊓ LinearMap.range (σ ^ m) = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have h1 : (ρt ^ m) (ιmap x) = 0 := hker x
      have h2 : (ρt ^ m) ((σ ^ m) y) = y := hρσpow m y
      rw [hy] at h2
      rw [h1] at h2
      simp only [← hy, ← h2, map_zero]
      exact Submodule.zero_mem _
    have hrange0 : LinearMap.range (σ ^ m) = ⊥ := by
      by_contra hne
      exact hess _ hne hdisj
    have hσ0 : ∀ y, (σ ^ m) y = 0 := by
      intro y
      have hmem : (σ ^ m) y ∈ LinearMap.range (σ ^ m) := ⟨y, rfl⟩
      rw [hrange0] at hmem
      exact hmem
    have hEzero : ∀ y : E, y = 0 := fun y => by rw [← hρσpow m y, hσ0 y, map_zero]
    have : ιmap ⟨e, Ideal.mem_span_singleton_self e⟩ = ιmap 0 := by rw [hEzero (ιmap _), map_zero]
    exact he.ne_zero (congrArg Subtype.val (hinj this))
  -- so `a` is a unit of the corner ring, and `α` is bijective
  have haJ : a ∉ Ring.jacobson R := fun hmem => hanil (hnil a hmem)
  obtain ⟨d, hed, hde, had, hda⟩ := (he.mem_jacobson_or_isUnit a (cornerRep_left_mul _ hei)
    (cornerRep_right_mul _ hei)).resolve_left haJ
  have hαzero : ∀ x, α x = 0 → x = 0 := by
    intro x hx
    apply Subtype.ext
    have hxa : (x : R) * a = 0 := by
      rw [ha, ← apply_eq_mul_cornerRep hei α x, hx, ZeroMemClass.coe_zero]
    calc (x : R) = (x : R) * e := ((TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp
      x.property).symm
      _ = (x : R) * (a * d) := by rw [had]
      _ = 0 := by rw [← mul_assoc, hxa, zero_mul]
  have hαsurj : Function.Surjective α := by
    intro y
    refine ⟨⟨(y : R) * d, (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mpr (by rw [mul_assoc,
      hde])⟩, ?_⟩
    apply Subtype.ext
    rw [apply_eq_mul_cornerRep hei, ← ha]
    change (y : R) * d * a = (y : R)
    rw [mul_assoc, hda]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp y.property
  -- essentiality kills `ker ρ`
  have hρinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    have hmapne : Submodule.map U.subtype (LinearMap.ker ρ) ≠ ⊥ := by
      intro hc
      refine hne (le_bot_iff.mp fun y hy => ?_)
      have hmem : U.subtype y ∈ Submodule.map U.subtype (LinearMap.ker ρ) := ⟨y, hy, rfl⟩
      rw [hc, Submodule.mem_bot] at hmem
      exact (Submodule.mem_bot _).mpr (Subtype.ext hmem)
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hmapne)
    obtain ⟨⟨x, rfl⟩, w, hw, hwz⟩ := hz
    have hweq : w = ι' x := Subtype.ext hwz
    have hax : α x = 0 := by
      have : α x = ρ (ι' x) := rfl
      rw [this, ← hweq]; exact hw
    exact hz0 (by rw [hαzero x hax, map_zero])
  -- and `ρ` carries `U` onto the copy of `R e`
  refine le_antisymm (fun w hw => ?_) hUle
  obtain ⟨x, hx⟩ := hαsurj (ρ ⟨w, hw⟩)
  have hxw : ι' x = ⟨w, hw⟩ := hρinj (by rw [show ρ (ι' x) = α x from rfl, hx])
  exact ⟨x, congrArg Subtype.val hxw⟩

/-! ### Assembly: the semiperfect Faith–Page theorem

`R` decomposes as `⊕ᵢ R cᵢ` along a complete family of orthogonal local idempotents, so it is
enough to prove each principal indecomposable `R cᵢ` injective; and *that* is proved by showing
that the injective hull `E` of `R cᵢ` is already `R cᵢ`.

The FPF hypothesis is spent on the module `U × R g`, where `U` is a finitely generated submodule
of `E` containing (the copy of) `R cᵢ` and `g` is the sum of those `c j` whose principal
indecomposable is **not** isomorphic to `R cᵢ`.  That module is finitely generated and faithful,
so `P79` makes it a generator, so `R cᵢ` splits off it; the second factor cannot absorb the
splitting, by the very choice of `g`, so `R cᵢ` splits off `U`, and Faith–Page 2.2B
(`eq_range_of_split_of_isEssential`) forces `U = R cᵢ`. -/

section Assembly

variable {n : ℕ} {c : Fin n → R}

/-- **The Peirce decomposition of `R` as a left module.**  A complete family of orthogonal
idempotents `1 = ∑ᵢ cᵢ` decomposes `R` as `∏ᵢ R cᵢ`, via `r ↦ (r cᵢ)ᵢ` with inverse `x ↦ ∑ᵢ xᵢ`. -/
def piEquivOfCompleteOrthogonalIdempotents (hc : CompleteOrthogonalIdempotents c) :
    R ≃ₗ[R] ((i : Fin n) → ↥(Ideal.span ({c i} : Set R))) where
  toFun r i := ⟨r * c i, (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem i)).mpr (by
    rw [mul_assoc, (hc.idem i).eq])⟩
  map_add' x y := by funext i; exact Subtype.ext (add_mul _ _ _)
  map_smul' r x := by funext i; exact Subtype.ext (mul_assoc _ _ _)
  invFun x := ∑ i, (x i : R)
  left_inv r := by
    change ∑ i, r * c i = r
    rw [← Finset.mul_sum, hc.complete, mul_one]
  right_inv x := by
    funext j
    apply Subtype.ext
    change (∑ i, (x i : R)) * c j = (x j : R)
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp (x j).property
    · intro k _ hkj
      rw [← (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem k)).mp (x k).property, mul_assoc,
        hc.ortho hkj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h

/-- If every principal indecomposable `R cᵢ` of a complete orthogonal family is injective, then
so is `R` itself: `R ≅ ∏ᵢ R cᵢ` and a finite product of injectives is injective. -/
theorem injective_of_forall_injective_span_singleton (hc : CompleteOrthogonalIdempotents c)
    (hinj : ∀ i, Module.Injective R ↥(Ideal.span ({c i} : Set R))) :
    Module.Injective R R := by
  have : ∀ i, Module.Injective R ↥(Ideal.span ({c i} : Set R)) := hinj
  exact injective_of_linearEquiv (piEquivOfCompleteOrthogonalIdempotents hc).symm
    (Module.Injective.pi R _)

/-- **The Faith–Page semiperfect theorem, one principal indecomposable at a time.**

Let `R` be a ring with nil Jacobson radical whose identity decomposes into orthogonal *local*
idempotents `1 = ∑ⱼ cⱼ`, and suppose `R` is left FPF (every finitely generated faithful left
module is a generator).  Then each `R cᵢ` is an injective module. -/
theorem injective_span_singleton_of_fpf (hc : CompleteOrthogonalIdempotents c)
    (hloc : ∀ j, IsLocalIdempotent (c j))
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (hFPF : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → FaithfulSMul R M →
      ∃ (m : ℕ) (F : (Fin m → M) →ₗ[R] R), Function.Surjective F)
    (i : Fin n) : Module.Injective R ↥(Ideal.span ({c i} : Set R)) := by
  classical
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) ↥(Ideal.span ({c i} : Set R))
  -- `S`: the indices whose principal indecomposable is *not* isomorphic to `R cᵢ`.
  set S : Finset (Fin n) := {j | ¬ Nonempty (↥(Ideal.span ({c i} : Set R)) ≃ₗ[R]
    ↥(Ideal.span ({c j} : Set R)))} with hSdef
  have hmemS : ∀ j, j ∈ S ↔ ¬ Nonempty (↥(Ideal.span ({c i} : Set R)) ≃ₗ[R]
      ↥(Ideal.span ({c j} : Set R))) := by
    intro j; rw [hSdef]; simp
  set g : R := ∑ j ∈ S, c j with hgdef
  have hmulg : ∀ j ∈ S, c j * g = c j := by
    intro j hj
    rw [hgdef, Finset.mul_sum, Finset.sum_eq_single j (fun k _ hkj => hc.ortho (Ne.symm hkj))
      (fun h => absurd hj h)]
    exact (hc.idem j).eq
  have hgmul : ∀ j ∈ S, g * c j = c j := by
    intro j hj
    rw [hgdef, Finset.sum_mul, Finset.sum_eq_single j (fun k _ hkj => hc.ortho hkj)
      (fun h => absurd hj h)]
    exact (hc.idem j).eq
  have hgidem : IsIdempotentElem g := by
    change g * g = g
    conv_lhs => rw [hgdef]
    rw [Finset.sum_mul, Finset.sum_congr rfl hmulg]
  -- Every element of the hull already lies in the copy of `R cᵢ`.
  have hsurj : Function.Surjective ι := by
    intro y
    set U : Submodule R E := LinearMap.range ι ⊔ Submodule.span R {y} with hUdef
    have hUle : LinearMap.range ι ≤ U := le_sup_left
    have hyU : y ∈ U := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
    have hfinRe : Module.Finite R ↥(Ideal.span ({c i} : Set R)) :=
      Module.Finite.of_fg ⟨{c i}, by simp⟩
    have hUfg : U.FG := by
      refine Submodule.FG.sup ?_ (Submodule.fg_span_singleton y)
      rw [LinearMap.range_eq_map]
      exact (Module.Finite.fg_top (R := R) (M := ↥(Ideal.span ({c i} : Set R)))).map ι
    have : Module.Finite R ↥U := Module.Finite.of_fg hUfg
    have : Module.Finite R ↥(Ideal.span ({g} : Set R)) := Module.Finite.of_fg ⟨{g}, by simp⟩
    -- `U × R g` is faithful: it kills nothing, because `R cᵢ ≤ U` and the missing `R cⱼ`'s are
    -- isomorphic to `R cᵢ`, hence have the same annihilator.
    have hfaith : FaithfulSMul R (↥U × ↥(Ideal.span ({g} : Set R))) := by
      constructor
      intro r₁ r₂ hr
      rw [← sub_eq_zero]
      set r : R := r₁ - r₂ with hrdef
      have hz : ∀ z : ↥U × ↥(Ideal.span ({g} : Set R)), r • z = 0 := by
        intro z; rw [hrdef, sub_smul, hr z, sub_self]
      have hkillRe : ∀ x : ↥(Ideal.span ({c i} : Set R)), r • x = 0 := by
        intro x
        have hmemU : ι x ∈ U := hUle ⟨x, rfl⟩
        have h1 := congrArg (fun w : ↥U × ↥(Ideal.span ({g} : Set R)) => (w.1 : E))
          (hz (⟨ι x, hmemU⟩, 0))
        refine hhull.injective_map ?_
        rw [map_smul, map_zero]
        exact h1
      have hkillg : r * g = 0 := by
        have h1 := congrArg
          (fun w : ↥U × ↥(Ideal.span ({g} : Set R)) => (w.2 : R))
          (hz (0, ⟨g, Ideal.mem_span_singleton_self g⟩))
        simpa using h1
      have hall : ∀ j, r * c j = 0 := by
        intro j
        by_cases hj : j ∈ S
        · rw [← hgmul j hj, ← mul_assoc, hkillg, zero_mul]
        · obtain ⟨φ⟩ : Nonempty (↥(Ideal.span ({c i} : Set R)) ≃ₗ[R]
              ↥(Ideal.span ({c j} : Set R))) := by
            by_contra hcon
            exact hj ((hmemS j).mpr hcon)
          obtain ⟨x, hx⟩ := φ.surjective ⟨c j, Ideal.mem_span_singleton_self (c j)⟩
          have hzero : r • (⟨c j, Ideal.mem_span_singleton_self (c j)⟩ :
              ↥(Ideal.span ({c j} : Set R))) = 0 := by
            rw [← hx, ← map_smul, hkillRe x, map_zero]
          simpa using congrArg Subtype.val hzero
      calc r = r * 1 := (mul_one r).symm
        _ = r * ∑ j, c j := by rw [hc.complete]
        _ = ∑ j, r * c j := Finset.mul_sum _ _ _
        _ = 0 := by simp [hall]
    -- FPF: `R cᵢ` splits off `U × R g`.
    obtain ⟨m, F, hF⟩ := hFPF (↥U × ↥(Ideal.span ({g} : Set R))) inferInstance hfaith
    obtain ⟨θ, ρ, hρθ⟩ := exists_split_of_trace (hloc i) (exists_trace_eq_one ⟨m, F, hF⟩)
    rcases exists_split_prod (hloc i) θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
    · -- it splits off `U`, so Faith–Page 2.2B collapses `U` onto the copy of `R cᵢ`
      have hUeq : U = LinearMap.range ι :=
        eq_range_of_split_of_isEssential (hloc i) hnil hhull.injective_module
          hhull.injective_map hhull.essential_range hUle θ' ρ' h'
      rw [hUeq] at hyU
      exact hyU
    · -- it cannot split off `R g`: that would make `R cᵢ ≅ R cⱼ` for some `j ∈ S`
      exfalso
      have hsum : ∑ j : {j // j ∈ S}, c j.val = g := by
        rw [hgdef]; exact Finset.sum_coe_sort S c
      obtain ⟨j, θ'', ρ'', h''⟩ := exists_split_of_sum_idem (hloc i) hgidem
        (u := fun j : {j // j ∈ S} => c j.val) (fun j => hc.idem j.val)
        (fun j => hmulg j.val j.property) hsum θ' ρ' h'
      exact ((hmemS j.val).mp j.property)
        (nonempty_linearEquiv_of_split (hloc i) (hloc j.val) θ'' ρ'' h'')
  exact injective_of_linearEquiv
    (LinearEquiv.ofBijective ι ⟨hhull.injective_map, hsurj⟩).symm hhull.injective_module

/-- **Faith–Page: a semiperfect left FPF ring with nil radical is left self-injective.** -/
theorem injective_self_of_fpf (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (hFPF : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → FaithfulSMul R M →
      ∃ (m : ℕ) (F : (Fin m → M) →ₗ[R] R), Function.Surjective F) :
    Module.Injective R R := by
  obtain ⟨n, c, hc, hloc⟩ := exists_completeOrthogonalIdempotents_isLocalIdempotent R hss hnil
  exact injective_of_forall_injective_span_singleton hc
    fun i => injective_span_singleton_of_fpf hc hloc hnil hFPF i

end Assembly

end FaithPage

end DartLean
