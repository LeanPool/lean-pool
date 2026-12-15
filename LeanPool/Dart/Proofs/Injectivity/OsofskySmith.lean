/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.GoldieDimension
public import LeanPool.Dart.Proofs.Injectivity.HereditaryInjective

/-!
# The Osofsky–Smith theorem: all cyclics injective ⟹ finite uniform dimension

This file formalizes the uniform-dimension half of **Osofsky's theorem** (Lam, *Lectures on
Modules and Rings*, (6.47)) following **Osofsky–Smith, "Cyclic modules whose quotients have all
complement submodules direct summands", J. Algebra 139 (1991) 342–354, Theorem 1**.

Osofsky–Smith Theorem 1 reads: *let `N` be a cyclic module such that every cyclic submodule of `N`
is completely CS; then `N` is a finite direct sum of uniform modules.*  Its proof has two steps.
Here the hypothesis is specialized to the stronger, self-improving one that is available in
`T272`: **every cyclic left `R`-module is injective** (which for a left hereditary left
self-injective ring is `forall_injective_quotient_of_hereditary_of_selfInjective`).  Under that
hypothesis the family `P` = "cyclic" of Osofsky–Smith's categorical formalism is closed under
quotients and direct summands *and* consists of injective — hence CS — modules, which removes all
of the (P1)/(P2) bookkeeping.

The specialization also shortens **Step 1** of the paper drastically.  Osofsky–Smith build the
independent family of summands by an infinite sequence of projections; here "all cyclics
injective" gives von Neumann regularity (`isVonNeumannRegular_of_forall_injective_quotient`), and
in a von Neumann regular ring an infinite independent family of nonzero left ideals can be
replaced outright by an infinite **orthogonal family of idempotents**
(`exists_orthogonal_idempotents_of_not_hasFiniteUniformDimension`), for which the partial sums
`e₀ + ⋯ + eₙ` are idempotents whose associated projections kill all later `Reⱼ`.  That is exactly
the property the paper's `Kₙ`-recursion is designed to produce.

**Step 2** is the paper's own argument, transcribed.
-/

@[expose] public section

namespace DartLean

universe u



open Submodule

section Helpers

variable {R : Type u} [Ring R]

/-- **A direct summand of a cyclic module is cyclic.** -/
theorem isPrincipal_of_isCompl_of_isPrincipal_top {M : Type u} [AddCommGroup M] [Module R M]
    (htop : (⊤ : Submodule R M).IsPrincipal) {D D' : Submodule R M} (h : IsCompl D D') :
    D.IsPrincipal := by
  obtain ⟨g, hg⟩ := htop
  set f : M →ₗ[R] M := D.subtype ∘ₗ D.projectionOnto D' h with hf
  have hfD : ∀ x ∈ D, f x = x := by
    intro x hx
    have := Submodule.projectionOnto_apply_left h ⟨x, hx⟩
    simpa [hf] using congrArg (fun y : D => (y : M)) this
  have hmap : Submodule.map f ⊤ = D := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      exact (D.projectionOnto D' h x).property
    · exact fun x hx => ⟨x, trivial, hfD x hx⟩
  refine ⟨f g, ?_⟩
  rw [← hmap, hg, Submodule.map_span]
  simp

/-- The submodule `↥A` of a module is a cyclic module exactly when `A` is a principal
submodule. -/
theorem isPrincipal_top_coe {M : Type u} [AddCommGroup M] [Module R M] {A : Submodule R M}
    (hA : A.IsPrincipal) : (⊤ : Submodule R A).IsPrincipal := by
  obtain ⟨a, ha⟩ := hA
  have hmem : a ∈ A := by rw [ha]; exact Submodule.mem_span_singleton_self a
  refine ⟨⟨a, hmem⟩, ?_⟩
  refine Submodule.map_injective_of_injective (A.injective_subtype) ?_
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  simpa using ha

/-- A quotient of a cyclic module is cyclic. -/
theorem isPrincipal_top_quotient {M : Type u} [AddCommGroup M] [Module R M]
    (htop : (⊤ : Submodule R M).IsPrincipal) (N : Submodule R M) :
    (⊤ : Submodule R (M ⧸ N)).IsPrincipal := by
  obtain ⟨g, hg⟩ := htop
  refine ⟨N.mkQ g, ?_⟩
  have : (Submodule.span R {N.mkQ g}) = Submodule.map N.mkQ (Submodule.span R {g}) := by
    rw [Submodule.map_span, Set.image_singleton]
  rw [this, ← hg, Submodule.map_top, Submodule.range_mkQ]

/-- `R` is cyclic over itself. -/
theorem isPrincipal_top_self : (⊤ : Submodule R R).IsPrincipal :=
  ⟨1, by simp [Ideal.span_singleton_one]⟩

end Helpers


/-! ### Step 1a: infinite orthogonal families of idempotents -/

section OrthogonalIdempotents

variable {R : Type u} [Ring R]

/-- **In a von Neumann regular ring an infinite independent family of nonzero left ideals produces
an infinite orthogonal family of nonzero idempotents.**

This replaces the projection recursion of Osofsky–Smith's Step 1 (the sequences `Eⱼ`, `Kⱼ`, `φⱼ`
of the paper, p. 344): what that recursion is for is to make each partial sum `E₀ ⊕ ⋯ ⊕ Eₙ` a
direct summand of the ambient module *with a complement containing all the later `Eⱼ`*, and for
`Eⱼ = R ∙ eⱼ` with `(eⱼ)` orthogonal idempotents the projection `x ↦ x * (e₀ + ⋯ + eₙ)` does
exactly that.

Construction (the classical one): pick `0 ≠ aₙ ∈ Nₙ`, let `pₙ = e₀ + ⋯ + eₙ₋₁`, correct `aₙ` to
`bₙ = aₙ(1 - pₙ)`, take an idempotent generator `gₙ` of `R ∙ bₙ` (von Neumann regularity) and set
`eₙ = (1 - pₙ)gₙ`.  Then `gₙpₙ = 0` forces `eₙ` idempotent and orthogonal to `e₀, …, eₙ₋₁`, and
`eₙ ≠ 0` because `bₙ ≠ 0` — which in turn uses `R ∙ pₙ ≤ N₀ + ⋯ + Nₙ₋₁` and the independence of
the `Nᵢ`. -/
theorem exists_orthogonal_idempotents_of_not_hasFiniteUniformDimension
    (hreg : IsVonNeumannRegular R) (h : ¬ HasFiniteUniformDimension R R) :
    ∃ e : ℕ → R, (∀ n, IsIdempotentElem (e n)) ∧ (∀ n, e n ≠ 0) ∧
      ∀ m n, m ≠ n → e m * e n = 0 := by
  classical
  simp only [HasFiniteUniformDimension, not_not] at h
  obtain ⟨N, hN0, hNind⟩ := h
  choose a ha hane using fun n => (Submodule.ne_bot_iff (N n)).mp (hN0 n)
  choose gen hgenIdem hgenMul hgenMem hgenSpan using
    exists_isIdempotentElem_span_singleton_eq hreg
  obtain ⟨p, hp0, hps⟩ : ∃ p : ℕ → R, p 0 = 0 ∧
      ∀ n, p (n + 1) = p n + (1 - p n) * gen (a n * (1 - p n)) :=
    ⟨fun n => Nat.rec (0 : R) (fun k pk => pk + (1 - pk) * gen (a k * (1 - pk))) n,
      rfl, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → R, ∀ n, b n = a n * (1 - p n) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → R, ∀ n, g n = gen (b n) := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → R, ∀ n, e n = (1 - p n) * g n := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → Submodule R R, ∀ n, J n = ⨆ i ∈ Finset.range n, N i :=
    ⟨_, fun _ => rfl⟩
  have hpe : ∀ n, p (n + 1) = p n + e n := by
    intro n; rw [hps, he, hg, hb]
  have hJmono : ∀ n, J n ≤ J (n + 1) := by
    intro n
    rw [hJ, hJ]
    refine iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_range.mpr ?_) le_rfl
    exact Nat.lt_succ_of_lt (Finset.mem_range.mp hi)
  have hJne : ∀ n, J n ≤ ⨆ j, ⨆ (_ : j ≠ n), N j := by
    intro n
    rw [hJ]
    exact iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_range.mp hi).ne le_rfl
  -- the per-stage facts, given the two invariants at stage `n`
  have stage : ∀ n, IsIdempotentElem (p n) → p n ∈ J n →
      b n ≠ 0 ∧ g n * p n = 0 ∧ IsIdempotentElem (e n) ∧ e n ≠ 0 ∧ e n * p n = 0 ∧
        p n * e n = 0 ∧ e n ∈ J (n + 1) := by
    intro n hidem hmem
    have hbp : b n * p n = 0 := by
      rw [hb, mul_assoc, sub_mul, one_mul, hidem.eq, sub_self, mul_zero]
    have hb0 : b n ≠ 0 := by
      intro hcon
      have h2 : a n * (1 - p n) = 0 := by rw [← hb n]; exact hcon
      rw [mul_sub, mul_one, sub_eq_zero] at h2
      have hmem2 : a n * p n ∈ J n := by
        simpa [smul_eq_mul] using (J n).smul_mem (a n) hmem
      have hain : a n ∈ N n ⊓ ⨆ j, ⨆ (_ : j ≠ n), N j :=
        ⟨ha n, hJne n (h2 ▸ hmem2)⟩
      rw [(disjoint_iff.mp (hNind n))] at hain
      exact hane n (by simpa using hain)
    have hgmem : g n ∈ Ideal.span {b n} := by rw [hg n]; exact hgenMem (b n)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hgmem
    have hgp : g n * p n = 0 := by rw [← hr, mul_assoc, hbp, mul_zero]
    have hgg : g n * g n = g n := by rw [hg n]; exact hgenIdem (b n)
    have hbg : b n * g n = b n := by rw [hg n]; exact hgenMul (b n)
    have hidemE : IsIdempotentElem (e n) := by
      change e n * e n = e n
      rw [he n]
      calc (1 - p n) * g n * ((1 - p n) * g n)
          = (1 - p n) * (g n * (1 - p n) * g n) := by
            simp only [mul_assoc]
        _ = (1 - p n) * ((g n - g n * p n) * g n) := by rw [mul_sub, mul_one]
        _ = (1 - p n) * g n := by rw [hgp, sub_zero, hgg]
    have heP : e n * p n = 0 := by rw [he n, mul_assoc, hgp, mul_zero]
    have hPe : p n * e n = 0 := by
      rw [he n, ← mul_assoc, mul_sub, mul_one, hidem.eq, sub_self, zero_mul]
    have he0 : e n ≠ 0 := by
      intro hcon
      have h2 : (1 - p n) * g n = 0 := by rw [← he n]; exact hcon
      rw [sub_mul, one_mul, sub_eq_zero] at h2
      refine hb0 ?_
      calc b n = b n * g n := hbg.symm
        _ = b n * (p n * g n) := by rw [← h2]
        _ = b n * p n * g n := by rw [mul_assoc]
        _ = 0 := by rw [hbp, zero_mul]
    have heJ : e n ∈ J (n + 1) := by
      have hleN : N n ≤ J (n + 1) := by
        rw [hJ]
        exact le_iSup₂_of_le n (Finset.mem_range.mpr (Nat.lt_succ_self n)) le_rfl
      have haN : a n ∈ J (n + 1) := hleN (ha n)
      have hap : a n * p n ∈ J (n + 1) := by
        simpa [smul_eq_mul] using (J (n + 1)).smul_mem (a n) (hJmono n hmem)
      have hbJ : b n ∈ J (n + 1) := by
        rw [hb, mul_sub, mul_one]
        exact Submodule.sub_mem _ haN hap
      have hgJ : g n ∈ J (n + 1) := by
        rw [← hr]; simpa [smul_eq_mul] using (J (n + 1)).smul_mem r hbJ
      have hpgJ : p n * g n ∈ J (n + 1) := by
        simpa [smul_eq_mul] using (J (n + 1)).smul_mem (p n) hgJ
      rw [he n, sub_mul, one_mul]
      exact Submodule.sub_mem _ hgJ hpgJ
    exact ⟨hb0, hgp, hidemE, he0, heP, hPe, heJ⟩
  -- the invariants
  have key : ∀ n, IsIdempotentElem (p n) ∧ p n ∈ J n ∧
      ∀ i, i < n → e i * p n = e i ∧ p n * e i = e i := by
    intro n
    induction n with
    | zero =>
        refine ⟨by change p 0 * p 0 = p 0; rw [hp0]; simp, ?_, by omega⟩
        rw [hp0]; exact Submodule.zero_mem _
    | succ n ih =>
        obtain ⟨hidem, hmem, horth⟩ := ih
        obtain ⟨-, hgp, hidemE, -, heP, hPe, heJ⟩ := stage n hidem hmem
        have horthL : ∀ i, i < n → e i * e n = 0 := by
          intro i hi
          rw [he n]
          calc e i * ((1 - p n) * g n) = e i * (1 - p n) * g n := by rw [mul_assoc]
            _ = (e i - e i * p n) * g n := by rw [mul_sub, mul_one]
            _ = 0 := by rw [(horth i hi).1, sub_self, zero_mul]
        have horthR : ∀ i, i < n → e n * e i = 0 := by
          intro i hi
          rw [he n]
          calc (1 - p n) * g n * e i = (1 - p n) * (g n * e i) := by rw [mul_assoc]
            _ = (1 - p n) * (g n * (p n * e i)) := by rw [(horth i hi).2]
            _ = (1 - p n) * (g n * p n * e i) := by rw [mul_assoc]
            _ = 0 := by rw [hgp, zero_mul, mul_zero]
        refine ⟨?_, ?_, ?_⟩
        · change p (n + 1) * p (n + 1) = p (n + 1)
          rw [hpe]
          calc (p n + e n) * (p n + e n)
              = p n * p n + p n * e n + (e n * p n + e n * e n) := by
                simp only [add_mul, mul_add]; abel
            _ = p n + e n := by rw [hidem.eq, hPe, heP, hidemE.eq]; abel
        · rw [hpe]
          exact Submodule.add_mem _ (hJmono n hmem) heJ
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact ⟨by rw [hpe, mul_add, (horth i hi').1, horthL i hi', add_zero],
              by rw [hpe, add_mul, (horth i hi').2, horthR i hi', add_zero]⟩
          · exact ⟨by rw [hpe, mul_add, heP, hidemE.eq, zero_add],
              by rw [hpe, add_mul, hPe, hidemE.eq, zero_add]⟩
  refine ⟨e, fun n => (stage n (key n).1 (key n).2.1).2.2.1,
    fun n => (stage n (key n).1 (key n).2.1).2.2.2.1, ?_⟩
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · obtain ⟨-, hgp, -, -, -, -, -⟩ := stage n (key n).1 (key n).2.1
    have hkm := ((key n).2.2 m hlt).1
    rw [he n]
    calc e m * ((1 - p n) * g n) = e m * (1 - p n) * g n := by rw [mul_assoc]
      _ = (e m - e m * p n) * g n := by rw [mul_sub, mul_one]
      _ = 0 := by rw [hkm, sub_self, zero_mul]
  · obtain ⟨-, hgp, -, -, -, -, -⟩ := stage m (key m).1 (key m).2.1
    have hkm := ((key m).2.2 n hlt).2
    rw [he m]
    calc (1 - p m) * g m * e n = (1 - p m) * (g m * e n) := by rw [mul_assoc]
      _ = (1 - p m) * (g m * (p m * e n)) := by rw [hkm]
      _ = (1 - p m) * (g m * p m * e n) := by rw [mul_assoc]
      _ = 0 := by rw [hgp, zero_mul, mul_zero]

end OrthogonalIdempotents


/-! ### Step 1b: the projections `x ↦ x * (e₀ + ⋯ + eₙ)` -/

section RightMul

variable {R : Type u} [Ring R]

/-- **Right multiplication by an idempotent that stabilizes `L` descends to an idempotent
endomorphism of `R ⧸ L`**, with range the image of the principal left ideal `R ∙ c`. -/
theorem exists_proj_of_isIdempotentElem (L : Ideal R) {c : R} (hc : IsIdempotentElem c)
    (hstab : ∀ x ∈ L, x * c ∈ L) :
    ∃ q : (R ⧸ L) →ₗ[R] (R ⧸ L),
      (∀ x : R, q (L.mkQ x) = L.mkQ (x * c)) ∧
      LinearMap.range q = Submodule.map L.mkQ (Ideal.span {c}) ∧
      IsIdempotentElem q := by
  have hle : L ≤ Submodule.comap (LinearMap.mulRight R c) L := fun x hx => hstab x hx
  refine ⟨Submodule.mapQ L L (LinearMap.mulRight R c) hle, fun x => by
    simp [Submodule.mapQ_apply], ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := L.mkQ_surjective z
      exact ⟨x * c, Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩, by simp [Submodule.mapQ_apply]⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨L.mkQ s, by simp [Submodule.mapQ_apply]⟩
  · refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := L.mkQ_surjective z
    simp [Submodule.mapQ_apply, mul_assoc, hc.eq]

end RightMul



/-! ### Semisimple-lattice and finiteness toolkit for Step 2 -/

section Toolkit

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The image of a principal submodule is principal. -/
theorem isPrincipal_map {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    {P : Submodule R M} (h : P.IsPrincipal) : (Submodule.map f P).IsPrincipal := by
  obtain ⟨x, hx⟩ := h
  exact ⟨f x, by rw [hx, Submodule.map_span, Set.image_singleton]⟩

/-- **A direct summand is a closed submodule.** -/
theorem isClosedSubmodule_of_isCompl {D D' : Submodule R M} (h : IsCompl D D') :
    IsClosedSubmodule D := by
  intro E hE
  have hED : E ⊓ D' = ⊥ := by
    by_contra hcon
    refine hE.2 (E ⊓ D') inf_le_left hcon (le_bot_iff.mp ?_)
    exact le_trans (inf_le_inf_left D inf_le_right) (le_of_eq (disjoint_iff.mp h.disjoint))
  calc E = (D ⊔ D') ⊓ E := by rw [h.sup_eq_top, top_inf_eq]
    _ = D ⊔ D' ⊓ E := sup_inf_assoc_of_le _ hE.le
    _ = D := by rw [inf_comm, hED, sup_bot_eq]

/-- A submodule of a semisimple submodule is semisimple. -/
theorem isSemisimpleModule_of_le {S V : Submodule R M} (hS : IsSemisimpleModule R S)
    (hVS : V ≤ S) : IsSemisimpleModule R V := by
  have := hS
  have : IsSemisimpleModule R ↥(Submodule.comap S.subtype V) := inferInstance
  exact IsSemisimpleModule.congr (Submodule.comapSubtypeEquivOfLe hVS).symm

/-- **A nonzero submodule of a semisimple submodule contains a simple submodule.**

`↥T` is semisimple, so the supremum of its simple submodules is `⊤ ≠ ⊥`; in particular it has one,
and pushing it forward along `T.subtype` gives a simple submodule of `M` inside `T`. -/
theorem exists_isSimpleModule_le_of_le_isSemisimpleModule {S T : Submodule R M}
    (hS : IsSemisimpleModule R S) (hTS : T ≤ S) (hT : T ≠ ⊥) :
    ∃ U : Submodule R M, U ≤ T ∧ IsSimpleModule R ↥U := by
  have : IsSemisimpleModule R ↥T := isSemisimpleModule_of_le hS hTS
  by_contra hcon
  push Not at hcon
  have hempty : {m : Submodule R ↥T | IsSimpleModule R m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hm
    have := hm
    exact hcon (Submodule.map T.subtype m) (Submodule.map_subtype_le T m)
      (IsSimpleModule.congr (Submodule.equivMapOfInjective T.subtype T.injective_subtype m).symm)
  have htop : (⊤ : Submodule R ↥T) = ⊥ := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top (R := R) (M := ↥T), hempty, sSup_empty]
  obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff T).mp hT
  have : (⟨x, hxT⟩ : ↥T) ∈ (⊥ : Submodule R ↥T) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at this
  exact hx0 (congrArg Subtype.val this)

/-- The image of a semisimple submodule under a linear map is semisimple. -/
theorem isSemisimpleModule_map {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    {S : Submodule R M} (hS : IsSemisimpleModule R S) :
    IsSemisimpleModule R (Submodule.map f S) := by
  have := hS
  have hmem : ∀ x : ↥S, f x ∈ Submodule.map f S := fun x => ⟨x, x.property, rfl⟩
  set g : ↥S →ₗ[R] ↥(Submodule.map f S) :=
    LinearMap.codRestrict _ (f.domRestrict S) hmem with hg
  have hgs : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact IsSemisimpleModule.congr (LinearMap.quotKerEquivOfSurjective g hgs).symm

/-- A finitely generated semisimple module is Noetherian. -/
theorem isNoetherian_of_isSemisimpleModule_of_fg {P : Submodule R M}
    (hP : IsSemisimpleModule R P) (hfg : P.FG) : IsNoetherian R P := by
  have := hP
  have hfin : Module.Finite R ↥P := by rw [Module.Finite.iff_fg]; exact hfg
  have htfae := IsSemisimpleModule.finite_tfae (R := R) (M := ↥P)
  exact (htfae.out 1 2).mp hfin

/-- **A Noetherian submodule contains no infinite independent family of nonzero submodules.** -/
theorem not_iSupIndep_of_isNoetherian {P : Submodule R M} (hP : IsNoetherian R P)
    {Z : ℕ → Submodule R M} (hle : ∀ k, Z k ≤ P) (hne : ∀ k, Z k ≠ ⊥) (hind : iSupIndep Z) :
    False := by
  have := hP
  have ht : iSupIndep (fun k => (⟨Z k, hle k⟩ : Set.Iic P)) := by
    refine iSupIndep.of_coe_Iic_comp ?_
    exact hind
  have hind' : iSupIndep (fun k => Submodule.comap P.subtype (Z k)) :=
    ht.map_orderIso (P.mapIic).symm
  have hne' : ∀ k, Submodule.comap P.subtype (Z k) ≠ ⊥ := by
    intro k hcon
    refine hne k ?_
    have h1 : Submodule.map P.subtype (Submodule.comap P.subtype (Z k)) = P ⊓ Z k :=
      Submodule.map_comap_subtype _ _
    rw [hcon, Submodule.map_bot, inf_eq_right.mpr (hle k)] at h1
    exact h1.symm
  exact hasFiniteUniformDimension_of_isNoetherian (R := R) (M := ↥P) ⟨_, hne', hind'⟩

/-- **Complements inside a semisimple submodule.** -/
theorem exists_compl_le_of_isSemisimpleModule {S : Submodule R M} (hS : IsSemisimpleModule R S)
    {U V : Submodule R M} (hUV : U ≤ V) (hVS : V ≤ S) :
    ∃ D : Submodule R M, D ≤ V ∧ U ⊔ D = V ∧ Disjoint U D := by
  have := isSemisimpleModule_of_le hS hVS
  have hinj : Function.Injective (V.subtype) := V.injective_subtype
  obtain ⟨C, hC⟩ := exists_isCompl (Submodule.comap V.subtype U)
  have hmc : Submodule.map V.subtype (Submodule.comap V.subtype U) = U := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hUV]
  refine ⟨Submodule.map V.subtype C, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rw [← hmc, ← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · rw [disjoint_iff, ← hmc, ← Submodule.map_inf V.subtype hinj, (disjoint_iff.mp hC.disjoint),
      Submodule.map_bot]

/-- **An essential submodule of a semisimple module is the whole thing.** -/
theorem eq_of_isEssentialIn_of_le_isSemisimpleModule {S : Submodule R M}
    (hS : IsSemisimpleModule R S) {U V : Submodule R M} (hVS : V ≤ S)
    (hUV : IsEssentialIn U V) : U = V := by
  obtain ⟨D, hDV, hUD, hdisj⟩ := exists_compl_le_of_isSemisimpleModule hS hUV.le hVS
  have hD0 : D = ⊥ := by
    by_contra hD
    exact hUV.2 D hDV hD (disjoint_iff.mp hdisj)
  rw [← hUD, hD0, sup_bot_eq]

/-- **Relative Eckmann–Schopf inside a cyclic injective submodule**: a submodule `N` of an
injective *cyclic* submodule `A` of `M` is essential in a **cyclic** submodule `Y ≤ A`. -/
theorem exists_isEssentialIn_isPrincipal_of_injective {A : Submodule R M}
    (hAinj : Module.Injective R A) (hAcyc : A.IsPrincipal) (N : Submodule R M) (hNA : N ≤ A) :
    ∃ Y : Submodule R M, Y ≤ A ∧ IsEssentialIn N Y ∧ Y.IsPrincipal := by
  obtain ⟨E, hEess, -, ⟨E', hE'⟩, -⟩ :=
    exists_isCompl_isEssentialIn_of_injective hAinj (Submodule.comap A.subtype N)
  have hinj : Function.Injective (A.subtype) := A.injective_subtype
  have hmc : Submodule.map A.subtype (Submodule.comap A.subtype N) = N := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hNA]
  refine ⟨Submodule.map A.subtype E, Submodule.map_subtype_le _ _, ⟨?_, ?_⟩, ?_⟩
  · rw [← hmc]; exact Submodule.map_mono hEess.le
  · intro K hK hK0 hcon
    have hKA : K ≤ A := hK.trans (Submodule.map_subtype_le _ _)
    have hmK : Submodule.map A.subtype (Submodule.comap A.subtype K) = K := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hKA]
    have hK'le : Submodule.comap A.subtype K ≤ E := by
      rw [← Submodule.map_le_map_iff_of_injective hinj, hmK]
      exact hK
    have hK'0 : Submodule.comap A.subtype K ≠ ⊥ := by
      intro hcon'
      rw [hcon', Submodule.map_bot] at hmK
      exact hK0 hmK.symm
    have hne := hEess.2 _ hK'le hK'0
    refine hne (le_bot_iff.mp ?_)
    rw [← Submodule.map_le_map_iff_of_injective hinj, Submodule.map_bot,
      Submodule.map_inf A.subtype hinj, hmc, hmK]
    exact le_of_eq hcon
  · exact isPrincipal_map _ (isPrincipal_of_isCompl_of_isPrincipal_top
      (isPrincipal_top_coe hAcyc) hE')

end Toolkit


/-! ### The five reusable steps of the Osofsky–Smith argument -/

section Steps

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- If `N` is essential in `P` and `N` lies in a semisimple submodule `S`, then `P ⊓ S = N`.
(Used four times in Step 2: `Xᵥ ⊓ S = S⁽ᵛ⁾`, `(⨆ᵥ∈F Xᵥ) ⊓ S = ⨆ᵥ∈F S⁽ᵛ⁾`, `Y ⊓ S = ⨆ᵥ Tᵥ`.) -/
theorem inf_eq_of_isEssentialIn_of_isSemisimpleModule {S : Submodule R M}
    (hSss : IsSemisimpleModule R S) {N P : Submodule R M} (hess : IsEssentialIn N P)
    (hNS : N ≤ S) : P ⊓ S = N := by
  have h1 : IsEssentialIn ((P ⊓ S) ⊓ N) (P ⊓ S) := hess.inf_of_le inf_le_left
  rw [inf_eq_right.mpr (le_inf hess.le hNS)] at h1
  exact (eq_of_isEssentialIn_of_le_isSemisimpleModule hSss inf_le_right h1).symm

/-- **Finitely generated submodules of the socle are direct summands.**  If `S` is semisimple and
is the union of an increasing chain `Wₙ` of direct summands of `M`, then every finitely generated
`T ≤ S` is a direct summand of `M`.  (Osofsky–Smith's Step 1 conclusion "every finitely generated
submodule of `S` is a direct summand of `M`".) -/
theorem exists_isCompl_of_fg_le_isSemisimpleModule {S : Submodule R M}
    (hSss : IsSemisimpleModule R S) {W : ℕ → Submodule R M} (hWmono : Monotone W)
    (hWle : ∀ n, W n ≤ S) (hSW : S = ⨆ n, W n) (hWsum : ∀ n, ∃ D, IsCompl (W n) D)
    {T : Submodule R M} (hTS : T ≤ S) (hTfg : T.FG) : ∃ D, IsCompl T D := by
  classical
  have hdir : Directed (· ≤ ·) W := hWmono.directed_le
  have key : ∀ G : Finset M, (∀ x ∈ G, x ∈ S) → ∃ n, ∀ x ∈ G, x ∈ W n := by
    intro G
    induction G using Finset.induction with
    | empty => exact fun _ => ⟨0, by simp⟩
    | insert a G ha ih =>
        intro hsub
        obtain ⟨n, hn⟩ := ih fun x hx => hsub x (Finset.mem_insert_of_mem hx)
        have haS : a ∈ S := hsub a (Finset.mem_insert_self a G)
        rw [hSW] at haS
        obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed W hdir).mp haS
        refine ⟨max n m, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hWmono (le_max_right n m) hm
        · exact hWmono (le_max_left n m) (hn x hx)
  obtain ⟨G, hG⟩ := hTfg
  obtain ⟨n, hn⟩ := key G fun x hx => hTS (by rw [← hG]; exact Submodule.subset_span hx)
  have hTW : T ≤ W n := by rw [← hG, Submodule.span_le]; exact fun x hx => hn x hx
  obtain ⟨D₁, hD₁le, hD₁sup, hD₁disj⟩ :=
    exists_compl_le_of_isSemisimpleModule hSss hTW (hWle n)
  obtain ⟨D₂, hD₂⟩ := hWsum n
  refine ⟨D₁ ⊔ D₂, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxT, hxD⟩
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Submodule.mem_sup.mp hxD
    have hd₂W : d₂ ∈ W n := by
      have hx : d₁ + d₂ - d₁ = d₂ := by abel
      rw [← hx]
      exact Submodule.sub_mem _ (hTW hxT) (hD₁le hd₁)
    have hd₂0 : d₂ = 0 := by simpa using hD₂.disjoint.le_bot ⟨hd₂W, hd₂⟩
    subst hd₂0
    have hmem : d₁ + 0 ∈ T ⊓ D₁ := ⟨hxT, by simpa using hd₁⟩
    simpa using hD₁disj.le_bot hmem
  · rw [codisjoint_iff, eq_top_iff, ← hD₂.sup_eq_top, ← hD₁sup]
    exact le_of_eq (sup_assoc T D₁ D₂)

/-- **Essential extensions of an independent family stay independent and essential**, uniformly
over finite subfamilies. -/
theorem isEssentialIn_biSup {N X : ℕ → Submodule R M} (hindep : iSupIndep N)
    (hess : ∀ v, IsEssentialIn (N v) (X v)) (F : Finset ℕ) :
    IsEssentialIn (⨆ v ∈ F, N v) (⨆ v ∈ F, X v) := by
  classical
  induction F using Finset.induction with
  | empty => simpa using isEssentialIn_self (⊥ : Submodule R M)
  | insert u G hu ih =>
      have hdisj : Disjoint (⨆ v ∈ G, X v) (X u) :=
        disjoint_of_isEssentialIn ih (hess u)
          (hindep.disjoint_biSup (x := u) (y := (G : Set ℕ)) (by simpa using hu)).symm
      have hkey := ih.sup_disjoint (hess u) hdisj
      rw [Finset.iSup_insert, Finset.iSup_insert, sup_comm (N u), sup_comm (X u)]
      exact hkey

/-- If `Tᵥ ≤ Nᵥ` with `(Nᵥ)` independent, then `(⨆ᵥ Tᵥ) ⊓ (⨆_{v ∈ F} Nᵥ) = ⨆_{v ∈ F} Tᵥ`. -/
theorem iSup_inf_biSup_eq {N T : ℕ → Submodule R M} (hindep : iSupIndep N)
    (hTN : ∀ v, T v ≤ N v) (F : Finset ℕ) :
    (⨆ v, T v) ⊓ (⨆ v ∈ F, N v) = ⨆ v ∈ F, T v := by
  classical
  refine le_antisymm ?_ (le_inf (iSup₂_le fun v _ => le_iSup T v)
    (iSup₂_le fun v hv => le_iSup₂_of_le v hv (hTN v)))
  rintro x ⟨hx1, hx2⟩
  have hsplit : (⨆ v, T v) ≤ (⨆ v ∈ (F : Set ℕ), T v) ⊔ ⨆ v ∈ ((F : Set ℕ)ᶜ), T v := by
    refine iSup_le fun v => ?_
    by_cases hv : v ∈ F
    · exact le_sup_of_le_left (le_iSup₂_of_le v (by simpa using hv) le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le v (by simpa using hv) le_rfl)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hsplit hx1)
  have haN : a ∈ ⨆ v ∈ (F : Set ℕ), N v := (iSup₂_mono fun v _ => hTN v) ha
  have hbN : b ∈ ⨆ v ∈ ((F : Set ℕ)ᶜ), N v := (iSup₂_mono fun v _ => hTN v) hb
  have hb2 : b ∈ ⨆ v ∈ (F : Set ℕ), N v := by
    have hx : a + b - a = b := by abel
    rw [← hx]
    exact Submodule.sub_mem _ hx2 haN
  have hb0 : b = 0 := by
    simpa using (hindep.disjoint_biSup_biSup
      (s := (F : Set ℕ)) (t := ((F : Set ℕ)ᶜ)) disjoint_compl_right).le_bot ⟨hb2, hbN⟩
  subst hb0
  simpa using ha

/-- Grouping an independent family along `Nat.pair` into countably many countable blocks keeps it
independent.  (Osofsky–Smith's "let `u` be a disjoint union of countable sets `{Aᵥ | v ∈ ω}`".) -/
theorem iSupIndep_pairGroup {N : ℕ → Submodule R M} (hindep : iSupIndep N) :
    iSupIndep fun v => ⨆ k, N (Nat.pair v k) := by
  have hblock : ∀ v : ℕ, (⨆ k, N (Nat.pair v k))
      = ⨆ j ∈ {j : ℕ | (Nat.unpair j).1 = v}, N j := by
    intro v
    refine le_antisymm (iSup_le fun k => le_iSup₂_of_le (Nat.pair v k) ?_ le_rfl)
      (iSup₂_le fun j hj => ?_)
    · simp [Nat.unpair_pair]
    · refine le_iSup_of_le (Nat.unpair j).2 ?_
      have hj' : Nat.pair v (Nat.unpair j).2 = j := by rw [← hj, Nat.pair_unpair]
      rw [hj']
  intro v
  dsimp only
  have h2 : (⨆ w, ⨆ (_ : w ≠ v), ⨆ k, N (Nat.pair w k))
      = ⨆ j ∈ {j : ℕ | (Nat.unpair j).1 ≠ v}, N j := by
    refine le_antisymm (iSup₂_le fun w hw => ?_) (iSup₂_le fun j hj => ?_)
    · refine iSup_le fun k => le_iSup₂_of_le (Nat.pair w k) ?_ le_rfl
      simp [Nat.unpair_pair, hw]
    · refine le_iSup₂_of_le (Nat.unpair j).1 hj ?_
      refine le_iSup_of_le (Nat.unpair j).2 ?_
      rw [Nat.pair_unpair]
  rw [hblock v, h2]
  exact hindep.disjoint_biSup_biSup (by simp [Set.disjoint_left])

/-- The blocks of `iSupIndep_pairGroup` cover the whole family. -/
theorem iSup_pairGroup (N : ℕ → Submodule R M) :
    (⨆ v, ⨆ k, N (Nat.pair v k)) = ⨆ j, N j := by
  refine le_antisymm (iSup_le fun v => iSup_le fun k => le_iSup N _) (iSup_le fun j => ?_)
  refine le_iSup_of_le (Nat.unpair j).1 (le_iSup_of_le (Nat.unpair j).2 ?_)
  rw [Nat.pair_unpair]

/-- `k ↦ Nat.pair v k` is injective. -/
theorem natPair_right_injective (v : ℕ) : Function.Injective fun k => Nat.pair v k := by
  intro k k' h
  have h2 := congrArg Nat.unpair h
  simpa [Nat.unpair_pair] using h2

/-- **The finite-colength step of Osofsky–Smith's Step 2.**  If `U ≤ V ≤ A ⊔ S` with `S`
semisimple, `V` cyclic and `U ⊓ A = ⊥`, then `U` is finitely generated.

In the paper: `π[Xᵥ] ⊆ T` has finite length because `Xᵥ` is finitely generated, so
`Xᵥ ∩ A ∩ S` has finite colength in `S⁽ᵛ⁾`.  Here the projection along `A` is replaced by the
quotient map `M → M ⧸ A`, whose image of `S` is semisimple. -/
theorem fg_of_inf_eq_bot_of_le_sup {S A U V : Submodule R M}
    (hSss : IsSemisimpleModule R S) (hVprin : V.IsPrincipal) (hUV : U ≤ V)
    (hVAS : V ≤ A ⊔ S) (hUA : U ⊓ A = ⊥) : U.FG := by
  have hmapA : Submodule.map A.mkQ A = ⊥ := by simp
  have hmapVle : Submodule.map A.mkQ V ≤ Submodule.map A.mkQ S := by
    refine le_trans (Submodule.map_mono hVAS) ?_
    rw [Submodule.map_sup, hmapA, bot_sup_eq]
  have hmapVfg : (Submodule.map A.mkQ V).FG := by
    obtain ⟨x, hx⟩ := hVprin
    rw [hx, Submodule.map_span, Set.image_singleton]
    exact Submodule.fg_span_singleton _
  have hnoeth : IsNoetherian R (Submodule.map A.mkQ V) :=
    isNoetherian_of_isSemisimpleModule_of_fg
      (isSemisimpleModule_of_le (isSemisimpleModule_map A.mkQ hSss) hmapVle) hmapVfg
  have hinj : Function.Injective (A.mkQ.domRestrict U) := by
    rw [← LinearMap.ker_eq_bot]
    refine le_bot_iff.mp fun z hz => ?_
    have hz' : (z : M) ∈ A := by
      have hz0 : A.mkQ (z : M) = 0 := hz
      simpa [Submodule.Quotient.mk_eq_zero] using hz0
    have hmem : (z : M) ∈ U ⊓ A := ⟨z.property, hz'⟩
    rw [hUA] at hmem
    exact (Submodule.mem_bot R).mpr (Subtype.ext (by simpa using hmem))
  have hmapUle : Submodule.map A.mkQ U ≤ Submodule.map A.mkQ V := Submodule.map_mono hUV
  have hmapUfg : (Submodule.map A.mkQ U).FG := by
    have := hnoeth
    have h1 : (Submodule.comap (Submodule.map A.mkQ V).subtype
        (Submodule.map A.mkQ U)).FG := IsNoetherian.noetherian _
    have h2 := h1.map (Submodule.map A.mkQ V).subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hmapUle] at h2
  have he : ↥U ≃ₗ[R] ↥(Submodule.map A.mkQ U) :=
    (LinearEquiv.ofInjective _ hinj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
  have : Module.Finite R ↥(Submodule.map A.mkQ U) := Module.Finite.of_fg hmapUfg
  exact Module.Finite.iff_fg.mp (Module.Finite.equiv he.symm)

end Steps

/-! ### Step 2 of Osofsky–Smith, Theorem 1 -/

section StepTwo

variable {R : Type u} [Ring R]

/-- **Step 2 of Osofsky–Smith, Theorem 1** (J. Algebra 139 (1991) 344), specialized to the
hypothesis "every cyclic module is injective".

Input (= the output of the paper's Step 1): a **cyclic** module `M` containing a countable
independent family `S' : ℕ → Submodule R M` of **simple** submodules whose finite partial sums
`S'₀ ⊕ ⋯ ⊕ S'ₙ` are **direct summands of `M`**.  In the paper this is "`M` is cyclic, essential
over its countably but not finitely generated socle `S`, every finitely generated submodule of `S`
is a direct summand of `M`, and every cyclic submodule of `M` is completely CS".

The injectivity hypotheses are exactly the three instances of "cyclic ⟹ injective" that the
argument consumes: `M` itself, the quotients of `M`, and the **cyclic submodules** of `M`.  (The
global form "every cyclic left `R`-module is injective" implies all three; see
`osofskySmith_stepTwo_of_forall_cyclic_injective`.)

The third one is needed only for a cyclic submodule that **contains a simple submodule**, and the
hypothesis is stated in that weakened form: that is what makes the theorem usable over a left PCI
domain, where a cyclic submodule `R ∙ y` fails to be injective exactly when `y` has zero
annihilator, i.e. when `R ∙ y ≅ R` — and such a submodule has zero socle. -/
theorem osofskySmith_stepTwo
    {M : Type u} [AddCommGroup M] [Module R M]
    (hMinj : Module.Injective R M)
    (hquot : ∀ N : Submodule R M, Module.Injective R (M ⧸ N))
    (hsub : ∀ A U : Submodule R M, A.IsPrincipal → U ≤ A → IsSimpleModule R ↥U →
      Module.Injective R ↥A)
    (hM : (⊤ : Submodule R M).IsPrincipal)
    (S' : ℕ → Submodule R M) (hsimple : ∀ j, IsSimpleModule R (S' j))
    (hindep : iSupIndep S')
    (hsum : ∀ n : ℕ, ∃ D : Submodule R M, IsCompl (⨆ j ∈ Finset.range n, S' j) D) :
    False := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule R M, ∀ n, W n = ⨆ j ∈ Finset.range n, S' j :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Submodule R M, S = ⨆ j, S' j := ⟨_, rfl⟩
  have hS'le : ∀ j, S' j ≤ S := fun j => by rw [hS]; exact le_iSup S' j
  have hS'ne : ∀ j, S' j ≠ ⊥ := fun j => (isSimpleModule_iff_isAtom.mp (hsimple j)).1
  have hWle : ∀ n, W n ≤ S := fun n => by rw [hW]; exact iSup₂_le fun j _ => hS'le j
  have hWmono : Monotone W := by
    intro a b hab
    rw [hW, hW]
    exact iSup₂_le fun j hj => le_iSup₂_of_le j
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hab)) le_rfl
  have hSW : S = ⨆ n, W n := by
    refine le_antisymm ?_ (iSup_le hWle)
    rw [hS]
    refine iSup_le fun j => le_iSup_of_le (j + 1) ?_
    rw [hW]
    exact le_iSup₂_of_le j (Finset.mem_range.mpr (Nat.lt_succ_self j)) le_rfl
  have hWsum : ∀ n, ∃ D, IsCompl (W n) D := fun n => by rw [hW]; exact hsum n
  have hSss : IsSemisimpleModule R S := by
    have h := isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
      (R := R) (M := M) (s := (Set.univ : Set ℕ)) (p := S')
      (fun j _ => by have := hsimple j; infer_instance)
    rw [iSup_univ] at h
    rwa [hS]
  -- the countable partition of the socle
  obtain ⟨Sv, hSv⟩ : ∃ Sv : ℕ → Submodule R M, ∀ v, Sv v = ⨆ k, S' (Nat.pair v k) :=
    ⟨_, fun _ => rfl⟩
  have hSvle : ∀ v, Sv v ≤ S := fun v => by rw [hSv]; exact iSup_le fun k => hS'le _
  have hSvIndep : iSupIndep Sv := by
    have h := iSupIndep_pairGroup hindep
    rwa [show (fun v => ⨆ k, S' (Nat.pair v k)) = Sv from funext fun v => (hSv v).symm] at h
  have hSvsup : S = ⨆ v, Sv v := by
    rw [hS, ← iSup_pairGroup S']
    exact iSup_congr fun v => (hSv v).symm
  -- essential closures of the blocks
  have hXex : ∀ v, ∃ X : Submodule R M, IsEssentialIn (Sv v) X ∧ ∃ X', IsCompl X X' := by
    intro v
    obtain ⟨E, hEess, -, hE', -⟩ := exists_isCompl_isEssentialIn_of_injective hMinj (Sv v)
    exact ⟨E, hEess, hE'⟩
  choose X hXess hXcompl using hXex
  have hXprin : ∀ v, (X v).IsPrincipal := fun v =>
    (hXcompl v).elim fun _ h => isPrincipal_of_isCompl_of_isPrincipal_top hM h
  have hXfin : ∀ F : Finset ℕ, IsEssentialIn (⨆ v ∈ F, Sv v) (⨆ v ∈ F, X v) :=
    isEssentialIn_biSup hSvIndep hXess
  have hXfinS : ∀ F : Finset ℕ, (⨆ v ∈ F, X v) ⊓ S = ⨆ v ∈ F, Sv v := fun F =>
    inf_eq_of_isEssentialIn_of_isSemisimpleModule hSss (hXfin F) (iSup₂_le fun v _ => hSvle v)
  -- the cyclic module `A` produced by the CS property of `M ⧸ S`
  have hQcyc : (⊤ : Submodule R (M ⧸ S)).IsPrincipal := isPrincipal_top_quotient hM S
  obtain ⟨Abar, hBess, -, ⟨Abar', hAbar'⟩, -⟩ :=
    exists_isCompl_isEssentialIn_of_injective (hquot S)
      (Submodule.map S.mkQ (⨆ v, X v))
  obtain ⟨ybar, hybar⟩ := isPrincipal_of_isCompl_of_isPrincipal_top hQcyc hAbar'
  obtain ⟨y, rfl⟩ := S.mkQ_surjective ybar
  obtain ⟨A, hA⟩ : ∃ A : Submodule R M, A = Submodule.span R {y} := ⟨_, rfl⟩
  have hAprin : A.IsPrincipal := ⟨y, hA⟩
  have hAmap : Submodule.map S.mkQ A = Abar := by
    rw [hA, Submodule.map_span, Set.image_singleton, ← hybar]
  have hXA : ∀ v, X v ≤ A ⊔ S := by
    intro v
    calc X v ≤ Submodule.comap S.mkQ (Submodule.map S.mkQ (X v)) := Submodule.le_comap_map _ _
      _ ≤ Submodule.comap S.mkQ Abar :=
          Submodule.comap_mono ((Submodule.map_mono (le_iSup X v)).trans hBess.le)
      _ = Submodule.comap S.mkQ (Submodule.map S.mkQ A) := by rw [hAmap]
      _ = A ⊔ S := by rw [Submodule.comap_map_eq, Submodule.ker_mkQ]
  -- each block meets `A` nontrivially
  have hSvA : ∀ v, Sv v ⊓ A ≠ ⊥ := by
    intro v hcon
    have hSvfg : (Sv v).FG :=
      fg_of_inf_eq_bot_of_le_sup hSss (hXprin v) (hXess v).le (hXA v) hcon
    refine not_iSupIndep_of_isNoetherian
      (isNoetherian_of_isSemisimpleModule_of_fg (isSemisimpleModule_of_le hSss (hSvle v)) hSvfg)
      (Z := fun k => S' (Nat.pair v k))
      (fun k => by rw [hSv]; exact le_iSup (fun k => S' (Nat.pair v k)) k)
      (fun k => hS'ne _) (hindep.comp (natPair_right_injective v))
  choose t ht ht0 using fun v => (Submodule.ne_bot_iff (Sv v ⊓ A)).mp (hSvA v)
  obtain ⟨Tv, hTv⟩ : ∃ Tv : ℕ → Submodule R M, ∀ v, Tv v = Submodule.span R {t v} :=
    ⟨_, fun _ => rfl⟩
  have hTvne : ∀ v, Tv v ≠ ⊥ := fun v => by
    rw [hTv]; simpa [Submodule.span_singleton_eq_bot] using ht0 v
  have hTvSv : ∀ v, Tv v ≤ Sv v := fun v => by
    rw [hTv, Submodule.span_le, Set.singleton_subset_iff]; exact (ht v).1
  have hTvA : ∀ v, Tv v ≤ A := fun v => by
    rw [hTv, Submodule.span_le, Set.singleton_subset_iff]; exact (ht v).2
  have hTvIndep : iSupIndep Tv := hSvIndep.mono hTvSv
  have hTvS : (⨆ v, Tv v) ≤ S := iSup_le fun v => (hTvSv v).trans (hSvle v)
  -- `Y`: a cyclic essential extension of `⨆ Tv` inside `A`
  obtain ⟨U, hUT, hUsimple⟩ :=
    exists_isSimpleModule_le_of_le_isSemisimpleModule hSss ((hTvSv 0).trans (hSvle 0)) (hTvne 0)
  obtain ⟨Y, hYA, hYess, hYprin⟩ :=
    exists_isEssentialIn_isPrincipal_of_injective (hsub A U hAprin (hUT.trans (hTvA 0)) hUsimple)
      hAprin (⨆ v, Tv v) (iSup_le hTvA)
  have hYS : Y ⊓ S = ⨆ v, Tv v :=
    inf_eq_of_isEssentialIn_of_isSemisimpleModule hSss hYess hTvS
  have hYnotS : ¬ Y ≤ S := by
    intro hle
    have hYeq : Y = ⨆ v, Tv v := by rw [← hYS, inf_eq_left.mpr hle]
    have hYfg : Y.FG := by
      obtain ⟨x, hx⟩ := hYprin; rw [hx]; exact Submodule.fg_span_singleton _
    exact not_iSupIndep_of_isNoetherian
      (isNoetherian_of_isSemisimpleModule_of_fg (isSemisimpleModule_of_le hSss hle) hYfg)
      (Z := Tv) (fun v => by rw [hYeq]; exact le_iSup Tv v) hTvne hTvIndep
  -- `Y` meets every finite partial sum of the `Xᵥ` inside the socle
  have hZF : ∀ F : Finset ℕ, Y ⊓ (⨆ v ∈ F, X v) ≤ S := by
    intro F
    have hfg : (⨆ v ∈ F, Tv v).FG := by
      refine Submodule.fg_biSup F Tv fun v _ => ?_
      rw [hTv]; exact Submodule.fg_span_singleton _
    have hle : (⨆ v ∈ F, Tv v) ≤ S := iSup₂_le fun v _ => (hTvSv v).trans (hSvle v)
    obtain ⟨D, hD⟩ :=
      exists_isCompl_of_fg_le_isSemisimpleModule hSss hWmono hWle hSW hWsum hle hfg
    have h2 : (Y ⊓ ⨆ v ∈ F, X v) ⊓ (⨆ v, Tv v) = ⨆ v ∈ F, Tv v := by
      have e1 : (Y ⊓ ⨆ v ∈ F, X v) ⊓ (⨆ v, Tv v) = (⨆ v ∈ F, X v) ⊓ ⨆ v, Tv v := by
        rw [inf_assoc]
        exact inf_eq_right.mpr (le_trans inf_le_right hYess.le)
      calc (Y ⊓ ⨆ v ∈ F, X v) ⊓ (⨆ v, Tv v) = (⨆ v ∈ F, X v) ⊓ ⨆ v, Tv v := e1
        _ = (⨆ v ∈ F, X v) ⊓ (S ⊓ ⨆ v, Tv v) := by rw [inf_eq_right.mpr hTvS]
        _ = ((⨆ v ∈ F, X v) ⊓ S) ⊓ ⨆ v, Tv v := by rw [inf_assoc]
        _ = (⨆ v ∈ F, Sv v) ⊓ ⨆ v, Tv v := by rw [hXfinS F]
        _ = (⨆ v, Tv v) ⊓ ⨆ v ∈ F, Sv v := inf_comm _ _
        _ = ⨆ v ∈ F, Tv v := iSup_inf_biSup_eq hSvIndep hTvSv F
    have hess : IsEssentialIn (⨆ v ∈ F, Tv v) (Y ⊓ ⨆ v ∈ F, X v) := by
      have h1 : IsEssentialIn ((Y ⊓ ⨆ v ∈ F, X v) ⊓ ⨆ v, Tv v) (Y ⊓ ⨆ v ∈ F, X v) :=
        hYess.inf_of_le inf_le_left
      rwa [h2] at h1
    rw [isClosedSubmodule_of_isCompl hD _ hess]
    exact hle
  -- pass to the arbitrary sum and conclude
  obtain ⟨XF, hXF⟩ : ∃ XF : ℕ → Submodule R M, ∀ n, XF n = ⨆ v ∈ Finset.range n, X v :=
    ⟨_, fun _ => rfl⟩
  have hXFmono : Monotone XF := by
    intro a b hab
    rw [hXF, hXF]
    exact iSup₂_le fun v hv => le_iSup₂_of_le v
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hv) hab)) le_rfl
  have hXFsup : (⨆ v, X v) = ⨆ n, XF n := by
    refine le_antisymm (iSup_le fun v => le_iSup_of_le (v + 1) ?_)
      (iSup_le fun n => by rw [hXF]; exact iSup₂_le fun v _ => le_iSup X v)
    rw [hXF]
    exact le_iSup₂_of_le v (Finset.mem_range.mpr (Nat.lt_succ_self v)) le_rfl
  have hYX : Y ⊓ (⨆ v, X v) ≤ S := by
    rintro x ⟨hxY, hxX⟩
    rw [hXFsup] at hxX
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed XF hXFmono.directed_le).mp hxX
    rw [hXF] at hn
    exact hZF (Finset.range n) ⟨hxY, hn⟩
  have hSX : S ≤ ⨆ v, X v := by
    rw [hSvsup]; exact iSup_mono fun v => (hXess v).le
  have hYmapne : Submodule.map S.mkQ Y ≠ ⊥ := by
    obtain ⟨z, hzY, hzS⟩ : ∃ z ∈ Y, z ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hYnotS hcon
    refine (Submodule.ne_bot_iff _).mpr ⟨S.mkQ z, ⟨z, hzY, rfl⟩, ?_⟩
    intro hcon
    exact hzS ((Submodule.Quotient.mk_eq_zero S).mp hcon)
  have hYmapLe : Submodule.map S.mkQ Y ≤ Abar := by
    rw [← hAmap]; exact Submodule.map_mono hYA
  refine hBess.2 (Submodule.map S.mkQ Y) hYmapLe hYmapne (le_bot_iff.mp ?_)
  rintro z ⟨hz1, hz2⟩
  obtain ⟨x, hxX, hxz⟩ := hz1
  obtain ⟨w, hwY, hwz⟩ := hz2
  have hxy : x - w ∈ S := by
    have hzero : S.mkQ (x - w) = 0 := by rw [map_sub, hxz, hwz, sub_self]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    exact hzero
  have hwX : w ∈ ⨆ v, X v := by
    have hx : x - (x - w) = w := by abel
    rw [← hx]
    exact Submodule.sub_mem _ hxX (hSX hxy)
  have hwS : w ∈ S := hYX ⟨hwY, hwX⟩
  rw [← hwz, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hwS

end StepTwo

/-! ### Step 1: assembling the input of Step 2 -/

section StepOne

variable {R : Type u} [Ring R]

/-- **Step 1 of Osofsky–Smith, Theorem 1**, in the form the von Neumann regular case allows.

From an infinite orthogonal family of nonzero idempotents `(eⱼ)` one builds, exactly as on p. 344
of the paper: maximal submodules `Lⱼ ⊂ Eⱼ = R ∙ eⱼ` (here `Lⱼ = 𝔪ⱼ ⊓ Eⱼ` for a maximal left ideal
`𝔪ⱼ ⊇ R ∙ (1 - eⱼ)`), the quotient `M' = R ⧸ ⊕ⱼ Lⱼ`, and the simple submodules
`S'ⱼ = (Eⱼ + L)/L ≅ Eⱼ/Lⱼ` of `M'`.  Orthogonality of the `eⱼ` makes `fₙ = e₀ + ⋯ + eₙ₋₁`
idempotent, and right multiplication by `fₙ` descends to `M'` as a projection onto
`S'₀ ⊕ ⋯ ⊕ S'ₙ₋₁`; that is the paper's requirement that the finite partial sums of the socle be
direct summands. -/
theorem false_of_orthogonal_idempotents
    (hcyc : ∀ (X : Type u) [AddCommGroup X] [Module R X],
      (⊤ : Submodule R X).IsPrincipal → Module.Injective R X)
    (e : ℕ → R) (hidem : ∀ n, IsIdempotentElem (e n)) (hne : ∀ n, e n ≠ 0)
    (horth : ∀ m n, m ≠ n → e m * e n = 0) : False := by
  classical
  -- `R ∙ (1 - eⱼ)` is proper, so it sits in a maximal left ideal `𝔪ⱼ`.
  have hnetop : ∀ j, (Ideal.span {1 - e j} : Ideal R) ≠ ⊤ := by
    intro j hcon
    refine hne j ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hcon ▸ Submodule.mem_top (x := (1 : R)))
    have h1 : e j = r * (1 - e j) * e j := by rw [hr, one_mul]
    rwa [mul_assoc, sub_mul, one_mul, (hidem j).eq, sub_self, mul_zero] at h1
  choose mm hmm hmmle using fun j => Ideal.exists_le_maximal (Ideal.span {1 - e j}) (hnetop j)
  obtain ⟨Ei, hEi⟩ : ∃ Ei : ℕ → Ideal R, ∀ j, Ei j = Ideal.span {e j} := ⟨_, fun _ => rfl⟩
  obtain ⟨Li, hLi⟩ : ∃ Li : ℕ → Ideal R, ∀ j, Li j = mm j ⊓ Ei j := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal R, L = ⨆ j, Li j := ⟨_, rfl⟩
  -- elementary facts about the `Eⱼ`
  have hEmem : ∀ j x, x ∈ Ei j → ∃ r : R, x = r * e j := by
    intro j x hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hEi j ▸ hx)
    exact ⟨r, hr.symm⟩
  have hfix : ∀ j x, x ∈ Ei j → x * e j = x := by
    intro j x hx
    obtain ⟨r, rfl⟩ := hEmem j x hx
    rw [mul_assoc, (hidem j).eq]
  have hkill : ∀ i j, i ≠ j → ∀ x ∈ Ei i, x * e j = 0 := by
    intro i j hij x hx
    obtain ⟨r, rfl⟩ := hEmem i x hx
    rw [mul_assoc, horth i j hij, mul_zero]
  have hLiE : ∀ j, Li j ≤ Ei j := fun j => by rw [hLi]; exact inf_le_right
  have hLim : ∀ j, Li j ≤ mm j := fun j => by rw [hLi]; exact inf_le_left
  have hLiL : ∀ j, Li j ≤ L := fun j => by rw [hL]; exact le_iSup _ j
  -- right multiplication by `eⱼ` maps `L` into `Lⱼ`
  have hstabE : ∀ j, ∀ x ∈ L, x * e j ∈ Li j := by
    intro j x hx
    have hle : L ≤ Submodule.comap (LinearMap.mulRight R (e j)) (Li j) := by
      rw [hL]
      refine iSup_le fun i y hy => ?_
      rcases eq_or_ne i j with rfl | hij
      · simpa [hfix i y (hLiE i hy)] using hy
      · simp [hkill i j hij y (hLiE i hy)]
    exact hle hx
  have hstabL : ∀ j, ∀ x ∈ L, x * e j ∈ L := fun j x hx => hLiL j (hstabE j x hx)
  -- `r * eⱼ ∈ L ↔ r ∈ 𝔪ⱼ`
  have hmemL : ∀ j r, r * e j ∈ L ↔ r ∈ mm j := by
    intro j r
    constructor
    · intro hmem
      have hmemE : r * e j ∈ Ei j := by
        rw [hEi]; exact Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
      have h1 : r * e j ∈ mm j := by
        have h := hLim j (hstabE j (r * e j) hmem)
        rwa [hfix j _ hmemE] at h
      have h2 : r * (1 - e j) ∈ mm j := by
        have : r • ((1 : R) - e j) ∈ mm j :=
          (mm j).smul_mem r (hmmle j (Ideal.mem_span_singleton_self _))
        simpa [smul_eq_mul] using this
      have : r = r * e j + r * (1 - e j) := by rw [← mul_add]; simp
      rw [this]
      exact Submodule.add_mem _ h1 h2
    · intro hr
      refine hLiL j ?_
      rw [hLi]
      refine ⟨?_, ?_⟩
      · have h2 : r * (1 - e j) ∈ mm j := by
          have : r • ((1 : R) - e j) ∈ mm j :=
            (mm j).smul_mem r (hmmle j (Ideal.mem_span_singleton_self _))
          simpa [smul_eq_mul] using this
        have : r * e j = r - r * (1 - e j) := by rw [mul_sub, mul_one]; abel
        rw [this]
        exact Submodule.sub_mem _ hr h2
      · rw [hEi]
        exact Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
  -- the ambient module and its simple submodules
  obtain ⟨S', hS'⟩ : ∃ S' : ℕ → Submodule R (R ⧸ L), ∀ j, S' j = Submodule.map L.mkQ (Ei j) :=
    ⟨_, fun _ => rfl⟩
  have hS'span : ∀ j, S' j = Submodule.span R {L.mkQ (e j)} := by
    intro j
    rw [hS', hEi, Submodule.map_span, Set.image_singleton]
  -- simplicity
  have hsimple : ∀ j, IsSimpleModule R (S' j) := by
    intro j
    set φ : R →ₗ[R] R ⧸ L := LinearMap.toSpanSingleton R (R ⧸ L) (L.mkQ (e j)) with hφ
    have hrange : LinearMap.range φ = S' j := by
      rw [hφ, LinearMap.range_toSpanSingleton, hS'span]
    have hker : LinearMap.ker φ = mm j := by
      ext r
      have hval : φ r = L.mkQ (r * e j) := by
        rw [hφ, LinearMap.toSpanSingleton_apply, ← LinearMap.map_smul, smul_eq_mul]
      rw [LinearMap.mem_ker, hval, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmemL j r
    have hq : IsSimpleModule R (R ⧸ LinearMap.ker φ) := by
      rw [hker]
      exact isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (hmm j))
    have := (LinearMap.quotKerEquivRange φ).isSimpleModule_iff.mp hq
    rwa [hrange] at this
  -- independence
  have hindep : iSupIndep S' := by
    intro j
    obtain ⟨q, hqapp, hqrange, hqidem⟩ :=
      exists_proj_of_isIdempotentElem L (hidem j) (hstabL j)
    have hrange : LinearMap.range q = S' j := by rw [hqrange, hS', hEi]
    have hcompl : IsCompl (S' j) (LinearMap.ker q) := by
      have := ((q.isProj_range_iff_isIdempotentElem).mpr hqidem).isCompl
      rwa [hrange] at this
    refine hcompl.disjoint.mono_right (iSup₂_le fun i hij => ?_)
    rw [hS']
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, ← Submodule.mkQ_apply, hqapp,
      hkill i j hij x hx]
    simp
  -- the partial sums are direct summands
  have heF1 : ∀ j n, j < n → e j * (∑ i ∈ Finset.range n, e i) = e j := by
    intro j n hj
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · exact (hidem j).eq
    · intro i _ hij; exact horth j i (Ne.symm hij)
    · intro hcon; exact absurd (Finset.mem_range.mpr hj) hcon
  have heF0 : ∀ j n, ¬ j < n → e j * (∑ i ∈ Finset.range n, e i) = 0 := by
    intro j n hj
    rw [Finset.mul_sum, Finset.sum_eq_zero]
    intro i hi
    exact horth j i (fun h => hj (h ▸ Finset.mem_range.mp hi))
  have hFidem : ∀ n, IsIdempotentElem (∑ i ∈ Finset.range n, e i) := by
    intro n
    change (∑ i ∈ Finset.range n, e i) * (∑ i ∈ Finset.range n, e i) = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => heF1 i n (Finset.mem_range.mp hi)
  have hstabF : ∀ n, ∀ x ∈ L, x * (∑ i ∈ Finset.range n, e i) ∈ L := by
    intro n x hx
    have hle : L ≤ Submodule.comap (LinearMap.mulRight R (∑ i ∈ Finset.range n, e i)) L := by
      refine (le_of_eq hL).trans (iSup_le fun i y hy => ?_)
      obtain ⟨r, rfl⟩ := hEmem i y (hLiE i hy)
      by_cases hi : i < n
      · simp only [Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc, heF1 i n hi]
        exact hLiL i hy
      · simp only [Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc, heF0 i n hi, mul_zero]
        exact L.zero_mem
    exact hle hx
  have hspanF : ∀ n, (Ideal.span {∑ i ∈ Finset.range n, e i} : Ideal R)
      = ⨆ j ∈ Finset.range n, Ei j := by
    intro n
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hle : Ei i ≤ ⨆ j ∈ Finset.range n, Ei j := le_iSup₂_of_le i hi le_rfl
      exact hle (by rw [hEi]; exact Ideal.mem_span_singleton_self _)
    · refine iSup₂_le fun j hj => ?_
      rw [hEi, Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨e j, heF1 j n (Finset.mem_range.mp hj)⟩
  have hsum : ∀ n : ℕ, ∃ D : Submodule R (R ⧸ L),
      IsCompl (⨆ j ∈ Finset.range n, S' j) D := by
    intro n
    obtain ⟨q, hqapp, hqrange, hqidem⟩ :=
      exists_proj_of_isIdempotentElem L (hFidem n) (hstabF n)
    refine ⟨LinearMap.ker q, ?_⟩
    have hrange : LinearMap.range q = ⨆ j ∈ Finset.range n, S' j := by
      rw [hqrange, hspanF n]
      simp only [Submodule.map_iSup, hS']
    have := ((q.isProj_range_iff_isIdempotentElem).mpr hqidem).isCompl
    rwa [hrange] at this
  have hQcyc : (⊤ : Submodule R (R ⧸ L)).IsPrincipal :=
    isPrincipal_top_quotient isPrincipal_top_self L
  exact osofskySmith_stepTwo (hcyc _ hQcyc)
    (fun N => hcyc _ (isPrincipal_top_quotient hQcyc N))
    (fun A _ hA _ _ => hcyc _ (isPrincipal_top_coe hA)) hQcyc S' hsimple hindep hsum

end StepOne


/-! ### Osofsky's theorem (the uniform-dimension half) -/

section Main

variable {R : Type u} [Ring R]

/-- Over a ring all of whose cyclic modules `R ⧸ I` are injective, **every** cyclic module is
injective (a cyclic module is `R ⧸ ker` for the map `r ↦ r • x`). -/
theorem injective_of_isPrincipal_top
    (h : ∀ I : Ideal R, Module.Injective R (R ⧸ I))
    (X : Type u) [AddCommGroup X] [Module R X] (hX : (⊤ : Submodule R X).IsPrincipal) :
    Module.Injective R X := by
  obtain ⟨x, hx⟩ := hX
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton R X x) := by
    intro y
    have hy : y ∈ (⊤ : Submodule R X) := Submodule.mem_top
    rw [hx, Submodule.mem_span_singleton] at hy
    obtain ⟨r, hr⟩ := hy
    exact ⟨r, by simpa [LinearMap.toSpanSingleton_apply] using hr⟩
  exact injective_of_linearEquiv
    (LinearMap.quotKerEquivOfSurjective _ hsurj) (h (LinearMap.ker _))

/-- **Osofsky's theorem, the uniform-dimension half** (Lam, *Lectures on Modules and Rings*
(6.47), via Osofsky–Smith, *J. Algebra* **139** (1991) 342–354).

If every cyclic left `R`-module is injective, then `R` has **finite left uniform (Goldie)
dimension**.

This is exactly the part of Osofsky–Smith's **Theorem 1** proved by their Steps 1 and 2 — "`N`
contains no infinite direct sum of nonzero submodules" — instantiated at the cyclic module
`N = R` and with "every cyclic submodule of `N` is completely CS" strengthened to "every cyclic
module is injective".  (Their concluding sentence, upgrading this to "`N` is a finite direct sum
of uniform modules" by standard techniques, is not needed here and is not formalized.) -/
theorem hasFiniteUniformDimension_of_forall_cyclic_injective
    (h : ∀ I : Ideal R, Module.Injective R (R ⧸ I)) : HasFiniteUniformDimension R R := by
  by_contra hcon
  have hreg : IsVonNeumannRegular R := isVonNeumannRegular_of_forall_injective_quotient h
  obtain ⟨e, hidem, hne, horth⟩ :=
    exists_orthogonal_idempotents_of_not_hasFiniteUniformDimension hreg hcon
  exact false_of_orthogonal_idempotents (injective_of_isPrincipal_top h) e hidem hne horth

/-- **A left hereditary left self-injective ring has finite left uniform dimension.**

This is the missing input of Lam (7.52)(2): hereditary + self-injective makes every cyclic module
injective (`forall_injective_quotient_of_hereditary_of_selfInjective`), and Osofsky's theorem then
bounds the uniform dimension. -/
theorem hasFiniteUniformDimension_of_hereditary_of_selfInjective
    (hher : ∀ I : Ideal R, Module.Projective R I) (hinj : Module.Injective R R) :
    HasFiniteUniformDimension R R :=
  hasFiniteUniformDimension_of_forall_cyclic_injective
    (forall_injective_quotient_of_hereditary_of_selfInjective hher hinj)

end Main

end DartLean
