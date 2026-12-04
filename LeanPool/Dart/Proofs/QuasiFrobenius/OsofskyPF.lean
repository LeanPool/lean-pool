/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.QuasiFrobenius.CogeneratorRing

/-! # `R` a left cogenerator `+` right Kasch `⟹` `R` left self-injective

The `←` direction of `T87` (DART `LOG_000087`), i.e. Nicholson–Yousif, *Quasi-Frobenius Rings*,
Theorem 1.56 `(5) ⟹ (3)` (Azumaya–Kato–Osofsky–Utumi), mirrored to this repo's left-handed
convention.

N&Y route this through the intermediate condition (1) *"every faithful right module is a
generator"* and then through (2) *"every cogenerator is a generator"*, applying (2) to the big
cogenerator `⊕_i E(K_i)` of Proposition 1.43.  **Proposition 1.43 is not needed**: (1) applies to
*any* faithful module, and there is a much cheaper faithful injective module lying around, namely
any injective module `E` containing `_R R` (Mathlib's `EnoughInjectives` gives one —
`exists_injective_embedding`).  `E ⊇ R` is faithful for free, so it is a generator, so `_R R` is
a direct summand of a finite power `E ^ n` and hence injective.

So the whole direction is:

1. `trace_R(E) = R` — the trace ideal argument, `trace_eq_top_of_faithful`.  This is the only
   place the right Kasch hypothesis is used, and it is used through
   `exists_ne_zero_mul_eq_zero_of_p81_right`: over a right Kasch ring every **proper two-sided**
   ideal has nonzero left annihilator.
2. `1 = Σ λᵢ(mᵢ)` splits `_R R` off a finite power of `E` (`injective_of_retract`).

Nothing here assumes anything about `R` beyond the two hypotheses.
-/

@[expose] public section

universe u v

namespace DartLean



variable {R : Type u} [Ring R]

/-! ## Retracts of injective modules -/

/-- **A retract of an injective module is injective.**  (`injective_of_isCompl` in
`DartLean/Slop/Injectivity/InjectiveHull.lean` is the special case of a direct summand of a
    module.) -/
theorem injective_of_retract {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hN : Module.Injective R N)
    (σ : M →ₗ[R] N) (θ : N →ₗ[R] M) (hσθ : ∀ x, θ (σ x) = x) : Module.Injective R M := by
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨h, hh⟩ := hN.out f hf (σ ∘ₗ g)
  refine ⟨θ ∘ₗ h, fun x => ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, hh x]
  exact hσθ (g x)

/-! ## The Kasch annihilator condition -/

/-- **Over a right Kasch ring every proper two-sided ideal has nonzero left annihilator.**

Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 1.44 (1) `⟹` (3), read on the right.
`T` is given as a left ideal of `R` together with closure under right multiplication (`hT2`);
that is exactly the data of a left ideal of `Rᵐᵒᵖ`, which is enlarged to a maximal one and then
embedded in `Rᵐᵒᵖ` by the Kasch hypothesis. -/
theorem exists_ne_zero_mul_eq_zero_of_p81_right (hk : P81.right R) {T : Ideal R}
    (hT2 : ∀ x ∈ T, ∀ r : R, x * r ∈ T) (hne : T ≠ ⊤) :
    ∃ a : R, a ≠ 0 ∧ ∀ x ∈ T, a * x = 0 := by
  -- `T`, read as a left ideal of `Rᵐᵒᵖ`.
  let T' : Ideal Rᵐᵒᵖ :=
    { carrier := {x : Rᵐᵒᵖ | x.unop ∈ T}
      add_mem' := fun hx hy => T.add_mem hx hy
      zero_mem' := T.zero_mem
      smul_mem' := fun c x hx => by
        change (c * x).unop ∈ T
        simpa using hT2 _ hx c.unop }
  have hT'ne : T' ≠ ⊤ := by
    intro htop
    refine hne ((Ideal.eq_top_iff_one T).mpr ?_)
    have h1 : MulOpposite.op (1 : R) ∈ T' := by rw [htop]; trivial
    exact h1
  obtain ⟨m, hmmax, hTm⟩ := Ideal.exists_le_maximal T' hT'ne
  have hsimple : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ m) := isSimpleModule_iff_isCoatom.mpr hmmax.out
  obtain ⟨I, -, ⟨g⟩⟩ := hk (Rᵐᵒᵖ ⧸ m) hsimple
  set α : Rᵐᵒᵖ := ((g (Submodule.Quotient.mk 1) : I) : Rᵐᵒᵖ) with hα
  have hg : ∀ r : Rᵐᵒᵖ, ((g (Submodule.Quotient.mk r) : I) : Rᵐᵒᵖ) = r * α := by
    intro r
    have hmk : (Submodule.Quotient.mk r : Rᵐᵒᵖ ⧸ m) = r • (Submodule.Quotient.mk 1 : Rᵐᵒᵖ ⧸ m) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hmk, map_smul, hα, Submodule.coe_smul, smul_eq_mul]
  have hα0 : α ≠ 0 := by
    intro hc
    have hzero : g (Submodule.Quotient.mk 1) = 0 := Subtype.ext (by simpa [hα] using hc)
    have : (Submodule.Quotient.mk (1 : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ m) = 0 := by
      simpa using congrArg g.symm hzero
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact hmmax.ne_top ((Ideal.eq_top_iff_one m).mpr this)
  refine ⟨α.unop, ?_, ?_⟩
  · intro hc
    exact hα0 (by simpa using congrArg MulOpposite.op hc)
  · intro x hx
    have hxm : MulOpposite.op x ∈ m := hTm (show MulOpposite.op x ∈ T' from hx)
    have h0 : MulOpposite.op x * α = 0 := by
      rw [← hg, (Submodule.Quotient.mk_eq_zero m).mpr hxm, map_zero, ZeroMemClass.coe_zero]
    have h1 : MulOpposite.op (α.unop * x) = MulOpposite.op x * α := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
    exact MulOpposite.op_injective ((h1.trans h0).trans MulOpposite.op_zero.symm)

/-! ## The trace ideal -/

variable (R) in
/-- The **trace ideal** `trace_R(M) = Σ_{λ ∈ Hom_R(M, R)} λ(M)` of a left module `M`, as the
supremum of the ranges of all `R`-linear maps `M →ₗ[R] R`.  It is a left ideal by construction and
a right ideal by `traceIdeal_mul_mem`. -/
def traceIdeal (M : Type v) [AddCommGroup M] [Module R M] : Ideal R :=
  ⨆ f : M →ₗ[R] R, LinearMap.range f

variable {M : Type v} [AddCommGroup M] [Module R M]

theorem mem_traceIdeal_of_apply (f : M →ₗ[R] R) (m : M) : f m ∈ traceIdeal R M :=
  Submodule.mem_iSup_of_mem f ⟨m, rfl⟩

/-- The trace ideal is a **two-sided** ideal: `λ(-) * r` is again `R`-linear. -/
theorem traceIdeal_mul_mem {x : R} (hx : x ∈ traceIdeal R M) (r : R) :
    x * r ∈ traceIdeal R M := by
  have hle : traceIdeal R M ≤ Submodule.comap (LinearMap.mulRight R r) (traceIdeal R M) := by
    refine iSup_le fun f => ?_
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_iSup_of_mem (LinearMap.mulRight R r ∘ₗ f) ⟨y, rfl⟩
  exact hle hx

/-- **The trace ideal of a faithful module over a left cogenerator ring, right Kasch, is `R`.**

Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 1.56 `(5) ⟹ (1)`, mirrored: if
`a * trace_R(M) = 0` then `f (a • m) = a * f m = 0` for every `f : M →ₗ[R] R` and `m : M`, so
`a • M = 0` because `_R R` cogenerates `M`, so `a = 0` by faithfulness.  Right Kasch then forbids
`trace_R(M)` from being proper. -/
theorem traceIdeal_eq_top (hcog : P102.{u}.left R) (hk : P81.right R)
    (hfaith : ∀ a : R, (∀ m : M, a • m = 0) → a = 0) : traceIdeal R M = ⊤ := by
  by_contra hne
  obtain ⟨a, ha0, hann⟩ :=
    exists_ne_zero_mul_eq_zero_of_p81_right hk (fun x hx r => traceIdeal_mul_mem hx r) hne
  refine ha0 (hfaith a fun m => ?_)
  by_contra hm
  obtain ⟨f, hf⟩ := cogenerates_of_p102 hcog M (a • m) hm
  exact hf (by rw [map_smul, smul_eq_mul]; exact hann _ (mem_traceIdeal_of_apply f m))

/-! ## The main theorem -/

/-- **`_R R` a cogenerator `+` `R` right Kasch `⟹` `_R R` injective.**

Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 1.56 `(5) ⟹ (3)`, mirrored.  Pick any
injective module `E` containing `_R R` (`exists_injective_embedding`).  It is faithful, so
`trace_R(E) = R` (`traceIdeal_eq_top`); writing `1 = Σ_{i ∈ s} fᵢ(mᵢ)`, the maps
`σ : r ↦ (r • mᵢ)ᵢ` and `θ : (xᵢ)ᵢ ↦ Σ fᵢ(xᵢ)` exhibit `_R R` as a retract of the injective module
`E ^ s`, so `_R R` is injective. -/
theorem injective_of_p102_of_p81_right (hcog : P102.{u}.left R) (hk : P81.right R) :
    Module.Injective R R := by
  classical
  obtain ⟨E, _, _, ι, hι, hE⟩ := exists_injective_embedding (R := R) R
  have hE' : Module.Injective R E := hE
  -- `E` is faithful because it contains `_R R`.
  have hfaith : ∀ a : R, (∀ y : E, a • y = 0) → a = 0 := by
    intro a ha
    have h1 : ι a = 0 := by
      have : a • ι 1 = 0 := ha (ι 1)
      rwa [← map_smul, smul_eq_mul, mul_one] at this
    have : ι a = ι 0 := by rw [h1, map_zero]
    exact hι this
  have htop : traceIdeal R E = ⊤ := traceIdeal_eq_top hcog hk hfaith
  -- `1` is a finite sum of values of linear functionals.
  have hone : (1 : R) ∈ ⨆ f : E →ₗ[R] R, LinearMap.range f := by
    rw [← traceIdeal, htop]
    trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hone
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ 1).mp hs
  choose m hm using fun f : {x // x ∈ s} => (μ f.val).property
  -- the splitting maps
  set σ : R →ₗ[R] ({x // x ∈ s} → E) :=
    LinearMap.pi (fun f => LinearMap.toSpanSingleton R E (m f)) with hσ
  set θ : ({x // x ∈ s} → E) →ₗ[R] R :=
    ∑ f : {x // x ∈ s}, (f.val : E →ₗ[R] R) ∘ₗ LinearMap.proj f with hθ
  have hsplit : ∀ r : R, θ (σ r) = r := by
    intro r
    have hval : θ (σ r) = ∑ f : {x // x ∈ s}, (f.val : E →ₗ[R] R) (r • m f) := by
      simp [hθ, hσ, LinearMap.toSpanSingleton]
    rw [hval]
    have : ∀ f : {x // x ∈ s}, (f.val : E →ₗ[R] R) (r • m f) = r * ((μ f.val : R)) := by
      intro f
      rw [map_smul, smul_eq_mul, hm f]
    simp_rw [this, ← Finset.mul_sum]
    rw [show (∑ f : {x // x ∈ s}, ((μ f.val : R))) = 1 from
      (Finset.sum_attach s (fun i => ((μ i : R)))).trans hμ, mul_one]
  exact injective_of_retract (Module.Injective.pi R _) σ θ hsplit

end DartLean
