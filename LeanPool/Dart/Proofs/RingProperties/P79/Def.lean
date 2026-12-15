/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.RingProperties.P87.Def
public import LeanPool.Dart.Proofs.RingProperties.P74.Def
public import Mathlib.RingTheory.Finiteness.Prod

/-! # Database of Ring Theory property 000079 -/

@[expose] public section

namespace DartLean

universe u

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- DART `PROP_000079`, "finitely pseudo-Frobenius" (FPF): *"every finitely generated faithful
right module is a generator for the category of `R` modules"*.

Per this project's left-handed convention this is formalized on the **left**: every
finitely generated faithful *left* `R`-module is a generator. DART records `symmetric = false`
(left FPF and right FPF genuinely differ — Faith–Page's book on FPF rings is largely about the
one-sided theory), so this is a plain `RingProperty`.

**"Faithful"** is `FaithfulSMul R M` (`(∀ m, r₁ • m = r₂ • m) → r₁ = r₂`), which for a module
over a ring is the usual "the annihilator of `M` is zero".

**"Generator for the category of `R`-modules"** is spelled by its elementary module-theoretic
characterization rather than through categorical machinery: `M` is a generator iff its trace
ideal is all of `R`, iff `R` is a quotient of a *finite* direct sum of copies of `M`, i.e.
`∃ n, ∃ f : (Fin n → M) →ₗ[R] R, Surjective f`. (Finiteness of `n` is automatic: `1 ∈ R` is hit
by a finite sum of images, and conversely such a surjection splits since `R` is projective, so
`R` is even a direct summand of `Mⁿ`, whence every module is a quotient of a direct sum of
copies of `M`.)

**Universe of the quantifier.** `RingProperty.toPred` fixes `R : Type u`, so `M` is quantified
over `Type u`. Note the **explicit `RingProperty.{u}` ascription**: without it Lean gives the
definition a *second*, free universe parameter for `M`, decoupled from `R`'s, and then
`P79.left R` as a **hypothesis** is unusable (it speaks only about modules in some unrelated
universe, and is in fact false for `R` large and `M`'s universe small) — this bit `T231`.
This is the same convention as `P81`; it loses nothing here, since a finitely
generated `M` is a quotient of `Rⁿ` and hence has a representative of its isomorphism class in
`Type u`, and both `Module.Finite`, `FaithfulSMul` and the existence of a surjection onto `R`
are stable under `ULift`.

**`well_defined`.** Given `φ : R ≃+* S` and an `S`-module `M`, restrict scalars along `φ`
(`Module.compHom M φ`, i.e. `r •_R m := φ r •_S m`). The identity function is then a bijective
`φ.symm`-semilinear map between the two structures, so `(⊤ : Submodule R M).FG` follows from
`(⊤ : Submodule S M).FG` by `Submodule.FG.map`, and `FaithfulSMul R M` follows from
`FaithfulSMul S M` by injectivity of `φ`. The hypothesis then yields an `R`-linear surjection
`g : (Fin n → M) →ₗ[R] R`, and `φ ∘ g` is `S`-linear for the original `S`-structure because
`s •_S v = (φ.symm s) •_R v`. -/
@[dart_property]
def P79 : RingProperty.{u} where
  toPred R := ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → FaithfulSMul R M →
    ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f
  well_defined {R S} _ _ φ h M _ _ hfin hfaith := by
    have : RingHomSurjective (φ : R →+* S) := ⟨φ.surjective⟩
    have : RingHomSurjective (φ.symm : S →+* R) := ⟨φ.symm.surjective⟩
    -- Restrict scalars along `φ`: `r •_R m := φ r •_S m`.
    let _ : Module R M := Module.compHom M (φ : R →+* S)
    have hsmul : ∀ (s : S) (m : M), s • m = (φ.symm s : R) • m := by
      intro s m
      change s • m = φ (φ.symm s) • m
      rw [φ.apply_symm_apply]
    -- The identity function as a `φ.symm`-semilinear equivalence between the two structures.
    let l : M ≃ₛₗ[(φ.symm : S →+* R)] M :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun s m => hsmul s m
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    -- `M` is finitely generated over `R`, since it is over `S` and the actions have equal orbits.
    have hfinR : Module.Finite R M := by
      refine ⟨?_⟩
      have := (Module.Finite.fg_top (R := S) (M := M)).map l.toLinearMap
      rwa [Submodule.map_top, LinearMap.range_eq_top.mpr l.surjective] at this
    -- `M` is faithful over `R`, since `φ` is injective.
    have hfaithR : FaithfulSMul R M := by
      refine ⟨fun {r₁ r₂} hr => φ.injective ?_⟩
      refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_
      have h₁ : (φ r₁) • m = r₁ • m := rfl
      have h₂ : (φ r₂) • m = r₂ • m := rfl
      rw [h₁, h₂, hr m]
    obtain ⟨n, g, hg⟩ := h M hfinR hfaithR
    -- Push `g` forward: the same function composed with `φ` is `S`-linear.
    refine ⟨n, ?_, ?_⟩
    · exact
        { toFun := fun v => φ (g v)
          map_add' := fun v w => by rw [g.map_add, map_add]
          map_smul' := fun s v => by
            have hv : s • v = (φ.symm s : R) • v := by
              funext i; exact hsmul s (v i)
            simp only [hv, g.map_smul, smul_eq_mul, map_mul, φ.apply_symm_apply,
              RingHom.id_apply] }
    · intro s
      obtain ⟨v, hv⟩ := hg (φ.symm s)
      exact ⟨v, by simp [hv, φ.apply_symm_apply]⟩

section

universe u1 u2 v w

/-- `FaithfulSMul` transfers along an `R`-linear equivalence (same base ring). -/
theorem P79.faithfulSMul_transport {R : Type*} {M : Type*} {M' : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M')
    (h : FaithfulSMul R M) : FaithfulSMul R M' :=
  ⟨fun {r1 r2} hs => h.eq_of_smul_eq_smul (α := M) fun m => by
    apply e.injective
    rw [e.map_smul, e.map_smul]
    exact hs (e m)⟩

/-- **Universe erasure.** `P79`'s defining quantifier ranges over a finite faithful module `M` in
the ring's own universe. Since `Module.Finite R M` already forces `M` to be (`R`-linearly
equivalent to) a quotient `(Fin m → R) ⧸ K` for some `m : ℕ` and `K` — an object that lives in
`R`'s own universe *regardless of `M`'s* — the property is equivalent to a reformulation with no
leftover module-universe quantifier at all: quantify over the finite data `(m, K)` instead of `M`
itself. -/
theorem P79.reduce {R : Type u} [Ring R] :
    (∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → FaithfulSMul R M →
      ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f) ↔
    (∀ (m : ℕ) (K : Submodule R (Fin m → R)), FaithfulSMul R ((Fin m → R) ⧸ K : Type u) →
      ∃ (n : ℕ) (f : (Fin n → ((Fin m → R) ⧸ K : Type u)) →ₗ[R] R), Function.Surjective f) := by
  constructor
  · intro h m K hfaith
    exact h ((Fin m → R) ⧸ K) (Module.Finite.quotient R K) hfaith
  · intro h M _ _ hfin hfaith
    obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
    set g : (Fin m → R) →ₗ[R] M := Fintype.linearCombination R s with hg
    have hgrange : g.range = ⊤ := by rw [hg, Fintype.range_linearCombination, hs]
    have hgsurj : Function.Surjective g := LinearMap.range_eq_top.mp hgrange
    set e : ((Fin m → R) ⧸ LinearMap.ker g : Type u) ≃ₗ[R] M :=
      LinearMap.quotKerEquivOfSurjective g hgsurj with he
    have hfaith0 : FaithfulSMul R ((Fin m → R) ⧸ LinearMap.ker g : Type u) :=
      P79.faithfulSMul_transport e.symm hfaith
    obtain ⟨n, f0, hf0⟩ := h m (LinearMap.ker g) hfaith0
    refine ⟨n, f0.comp (LinearEquiv.piCongrRight (fun _ => e.symm)).toLinearMap, ?_⟩
    exact hf0.comp (LinearEquiv.piCongrRight (fun _ => e.symm)).surjective

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- The `(m, K)`-reformulation of `P79` (from `P79.reduce`) transfers along a ring isomorphism,
heterogeneously: reindex `K` along the `φ`-semilinear equivalence `Fin m → R ≃ₛₗ[φ] Fin m → S`
(`P87ULift.piCongr`, already built for `P87`), transfer faithfulness of the
quotient via `P74.faithful_transfer` (also already built, for `P74`), and push the
generating surjection forward by conjugating with `φ` pointwise. -/
theorem P79.transfer {R : Type u1} {S : Type u2} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ (m : ℕ) (K : Submodule R (Fin m → R)), FaithfulSMul R ((Fin m → R) ⧸ K : Type u1) →
      ∃ (n : ℕ) (f : (Fin n → ((Fin m → R) ⧸ K : Type u1)) →ₗ[R] R), Function.Surjective f) :
    ∀ (m : ℕ) (K' : Submodule S (Fin m → S)), FaithfulSMul S ((Fin m → S) ⧸ K' : Type u2) →
      ∃ (n : ℕ) (f : (Fin n → ((Fin m → S) ⧸ K' : Type u2)) →ₗ[S] S), Function.Surjective f := by
  intro m K' hfaith'
  set p : (Fin m → R) ≃ₛₗ[(φ : R →+* S)] (Fin m → S) := P87ULift.piCongr m with hp
  set K : Submodule R (Fin m → R) := Submodule.comap (p : (Fin m → R) →ₛₗ[(φ : R →+* S)] (Fin m →
    S)) K'
    with hK
  have hmapK : Submodule.map (p : (Fin m → R) →ₛₗ[(φ : R →+* S)] (Fin m → S)) K = K' :=
    Submodule.map_comap_eq_of_surjective p.surjective K'
  set q : ((Fin m → R) ⧸ K : Type u1) ≃ₛₗ[(φ : R →+* S)] ((Fin m → S) ⧸ K' : Type u2) :=
    Submodule.Quotient.equiv K K' p hmapK with hq
  have hfaith : FaithfulSMul R ((Fin m → R) ⧸ K : Type u1) := by
    refine P74.faithful_transfer φ.symm q.symm.toEquiv (fun s x => ?_) hfaith'
    exact map_smulₛₗ q.symm s x
  obtain ⟨n, f, hf⟩ := h m K hfaith
  set F : (Fin n → ((Fin m → S) ⧸ K' : Type u2)) → S := fun v => φ (f (fun i => q.symm (v i)))
    with hF
  have hadd : ∀ v w, F (v + w) = F v + F w := by
    intro v w
    change φ (f (fun i => q.symm ((v + w) i))) =
      φ (f (fun i => q.symm (v i))) + φ (f (fun i => q.symm (w i)))
    have hpt : (fun i => q.symm ((v + w) i)) =
        (fun i => q.symm (v i)) + (fun i => q.symm (w i)) := by
      funext i; exact q.symm.map_add (v i) (w i)
    rw [hpt, f.map_add, map_add]
  have hsmul : ∀ (s : S) (v : Fin n → ((Fin m → S) ⧸ K' : Type u2)), F (s • v) = s • F v := by
    intro s v
    change φ (f (fun i => q.symm ((s • v) i))) = s • φ (f (fun i => q.symm (v i)))
    have hpt : (fun i => q.symm ((s • v) i)) = φ.symm s • (fun i => q.symm (v i)) := by
      funext i; exact map_smulₛₗ q.symm s (v i)
    rw [hpt, f.map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, ← smul_eq_mul]
  refine ⟨n, ⟨⟨F, hadd⟩, hsmul⟩, ?_⟩
  intro s
  obtain ⟨w, hw⟩ := hf (φ.symm s)
  refine ⟨fun i => q (w i), ?_⟩
  change F (fun i => q (w i)) = s
  simp only [hF, LinearEquiv.symm_apply_apply, hw, RingEquiv.apply_symm_apply]

/-- `P79` (finitely pseudo-Frobenius) is invariant under `ULift`. -/
theorem P79.ulift_iff : RingPropertyULifts.{v, w} P79 P79 := fun {R : Type v} [Ring R] => by
  change (∀ (M : Type (max v w)) [AddCommGroup M] [Module (ULift.{w} R) M],
      Module.Finite (ULift.{w} R) M → FaithfulSMul (ULift.{w} R) M →
        ∃ (n : ℕ) (f : (Fin n → M) →ₗ[ULift.{w} R] ULift.{w} R), Function.Surjective f) ↔
    (∀ (M : Type v) [AddCommGroup M] [Module R M], Module.Finite R M → FaithfulSMul R M →
      ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f)
  rw [P79.reduce, P79.reduce]
  exact ⟨P79.transfer ULift.ringEquiv, P79.transfer ULift.ringEquiv.symm⟩

end

namespace FPFRegular

/-- **The FPF test on `R ⧸ L₁ × R ⧸ L₂`.**  If no nonzero `r` has `r R ⊆ L₁` and `r R ⊆ L₂`
(i.e. the cyclic module `R ⧸ L₁ ⊕ R ⧸ L₂` is faithful), a left FPF ring writes `1` as a finite
sum `∑ s₁ᵢ z₁ᵢ + s₂ᵢ z₂ᵢ` where `L₁ z₁ᵢ = 0` and `L₂ z₂ᵢ = 0` (the `z`'s are the images of `1`
under homomorphisms `R ⧸ Lⱼ → R`). -/
theorem exists_sum_eq_one_of_faithful {R : Type*} [Ring R] (hfpf : P79.left R) (L₁ L₂ : Ideal R)
    (hfaith : ∀ r : R, (∀ s, r * s ∈ L₁) → (∀ s, r * s ∈ L₂) → r = 0) :
    ∃ (n : ℕ) (s₁ z₁ s₂ z₂ : Fin n → R), (∀ i, ∀ l ∈ L₁, l * z₁ i = 0) ∧
      (∀ i, ∀ l ∈ L₂, l * z₂ i = 0) ∧ ∑ i, (s₁ i * z₁ i + s₂ i * z₂ i) = 1 := by
  classical
  have hfa : FaithfulSMul R ((R ⧸ L₁) × (R ⧸ L₂)) := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    have key : ∀ m : (R ⧸ L₁) × (R ⧸ L₂), (r₁ - r₂) • m = 0 := fun m => by
      rw [sub_smul, h m, sub_self]
    refine sub_eq_zero.mp (hfaith _ (fun s => ?_) (fun s => ?_))
    · have := congrArg Prod.fst (key (Submodule.Quotient.mk s, 0))
      rw [Prod.smul_fst, ← Submodule.Quotient.mk_smul, smul_eq_mul] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    · have := congrArg Prod.snd (key (0, Submodule.Quotient.mk s))
      rw [Prod.smul_snd, ← Submodule.Quotient.mk_smul, smul_eq_mul] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
  have : Module.Finite R (R ⧸ L₁) := Module.Finite.of_surjective L₁.mkQ L₁.mkQ_surjective
  have : Module.Finite R (R ⧸ L₂) := Module.Finite.of_surjective L₂.mkQ L₂.mkQ_surjective
  obtain ⟨n, f, hf⟩ := hfpf ((R ⧸ L₁) × (R ⧸ L₂)) inferInstance hfa
  obtain ⟨v, hv⟩ := hf 1
  choose a ha using fun i => Submodule.Quotient.mk_surjective L₁ (v i).1
  choose b hb using fun i => Submodule.Quotient.mk_surjective L₂ (v i).2
  set e₁ : (R ⧸ L₁) × (R ⧸ L₂) := (Submodule.Quotient.mk 1, 0)
  set e₂ : (R ⧸ L₁) × (R ⧸ L₂) := (0, Submodule.Quotient.mk 1)
  refine ⟨n, a, fun i => f (Pi.single i e₁), b, fun i => f (Pi.single i e₂), ?_, ?_, ?_⟩
  · intro i l hl
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul]
    have : l • e₁ = 0 := by
      simp only [e₁, Prod.smul_mk, smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        mul_one, Prod.mk_eq_zero, and_true]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hl
    rw [this, Pi.single_zero, map_zero]
  · intro i l hl
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul]
    have : l • e₂ = 0 := by
      simp only [e₂, Prod.smul_mk, smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        mul_one, Prod.mk_eq_zero, true_and]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hl
    rw [this, Pi.single_zero, map_zero]
  · have hvi : ∀ i, v i = a i • e₁ + b i • e₂ := by
      intro i
      ext
      · simp [e₁, e₂, ← ha i, ← Submodule.Quotient.mk_smul]
      · simp [e₁, e₂, ← hb i, ← Submodule.Quotient.mk_smul]
    rw [← hv, ← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvi i, Pi.single_add, Pi.single_smul, Pi.single_smul, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]

end FPFRegular

end DartLean
