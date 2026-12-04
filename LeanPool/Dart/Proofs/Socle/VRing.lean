/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-! # Toward Villamayor's criterion for V rings

`P75` ("V ring") is spelled in this repo as *the radical of every left module vanishes*
(`sInf {N : Submodule R M | IsCoatom N} = ⊥` for every `M`), while every classical argument
about V rings runs through one of the other two standard characterizations:

1. `rad M = 0` for every left `R`-module `M`   (this is `P75`),
2. every simple left `R`-module is injective   (Villamayor's original definition),
3. every left ideal is an intersection of maximal left ideals.

This file collects the infrastructure for that circle of ideas together with the pieces that
Mathlib is missing, and proves what is needed downstream. See the section headers for what is
proved and the docstrings for what is not. -/

@[expose] public section

namespace DartLean

universe u



/-! ## The Zorn step: a submodule maximal with respect to not containing `x`

This is the standard first move of every `rad M = 0` argument and has no Mathlib counterpart. -/

section Zorn

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For `x ≠ 0` in a module `M` there is a submodule `N` maximal with respect to `x ∉ N`:
`x ∉ N`, and every submodule strictly containing `N` contains `x`.

This differs from `Submodule.exists_le_maximal` and friends, which are about
*maximal* submodules, whose existence requires more, e.g. finite generation. -/
theorem exists_maximal_notMem {x : M} (hx : x ≠ 0) :
    ∃ N : Submodule R M, x ∉ N ∧ ∀ P : Submodule R M, N < P → x ∈ P := by
  have hchains : ∀ c ⊆ {N : Submodule R M | x ∉ N}, IsChain (· ≤ ·) c →
      ∃ ub ∈ {N : Submodule R M | x ∉ N}, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, by simpa using hx, by simp⟩
    · refine ⟨sSup c, fun hmem => ?_, fun z hz => le_sSup hz⟩
      obtain ⟨y, hyc, hxy⟩ := (Submodule.mem_sSup_of_directed hne hchain.directedOn).1 hmem
      exact hcs hyc hxy
  obtain ⟨N, hN⟩ := zorn_le₀ {N : Submodule R M | x ∉ N} hchains
  refine ⟨N, hN.1, fun P hP => ?_⟩
  by_contra hxP
  exact absurd (hN.2 hxP hP.le) (not_le_of_gt hP)

/-- `rad M = 0` (in the `P75` spelling) says exactly that every nonzero element of `M` is
avoided by some maximal submodule. -/
theorem sInf_coatoms_eq_bot_iff :
    sInf {N : Submodule R M | IsCoatom N} = ⊥ ↔
      ∀ x : M, x ≠ 0 → ∃ N : Submodule R M, IsCoatom N ∧ x ∉ N := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h x hx
    by_contra hc
    refine hx (h x (Submodule.mem_sInf.2 fun N hN => ?_))
    by_contra hxN
    exact hc ⟨N, hN, hxN⟩
  · intro h x hx
    by_contra hx0
    obtain ⟨N, hN, hxN⟩ := h x hx0
    exact hxN (Submodule.mem_sInf.1 hx N hN)

end Zorn


/-! ## Strongly regular rings are left V rings

This is the content of `T379` (and of the open direction of `T172`). The proof below is
self-contained and does *not* route through injectivity of simple modules: it uses only the
Zorn step, centrality of idempotents, and the fact that in a strongly regular ring every
element `a` satisfies `a * e = a` for a central idempotent `e ∈ R a`. -/

section StronglyRegular

variable {R : Type*} [Ring R] [IsReduced R]

/-- In a strongly regular ring, for every `a` the element `e = x * a` coming from `a = a * x * a`
is a **central** idempotent lying in the left ideal `R a`, and it satisfies `a * e = a`. -/
theorem exists_central_idempotent (hreg : IsVonNeumannRegular R) (a : R) :
    ∃ x : R, IsIdempotentElem (x * a) ∧ (∀ r : R, (x * a) * r = r * (x * a)) ∧
      a * (x * a) = a := by
  obtain ⟨x, hx⟩ := hreg a
  have hidem : IsIdempotentElem (x * a) := by
    change x * a * (x * a) = x * a
    rw [mul_assoc, ← mul_assoc a x a, ← hx]
  exact ⟨x, hidem, fun r => IsIdempotentElem.mul_comm_of_isReduced hidem r,
    by rw [← mul_assoc]; exact hx.symm⟩

/-- Over a strongly regular ring, a module with a nonzero element contained in **every** nonzero
submodule is simple.

This is the heart of "strongly regular ⟹ left V ring". Writing `𝔪 = ann(q)`, the key point is
that `𝔪` annihilates all of `Q`: for `a ∈ 𝔪` pick the central idempotent `e ∈ R a ⊆ 𝔪` with
`a * e = a`; then `e • Q` is a submodule (centrality!), and it cannot be nonzero, since
otherwise it would contain `q = e • w`, giving `q = e • q = 0`. Hence `a • y = a • (e • y) = 0`.
Consequently every nonzero `y : Q` has `ann(y) = 𝔪`, which is a maximal left ideal because
`R q` is simple; so `R y` is simple too, and `R q ≤ R y` forces `R y = R q ∋ y`. -/
theorem isSimpleModule_of_mem_of_ne_bot (hreg : IsVonNeumannRegular R)
    {Q : Type*} [AddCommGroup Q] [Module R Q] {q : Q} (hq : q ≠ 0)
    (hA : ∀ P : Submodule R Q, P ≠ ⊥ → q ∈ P) : IsSimpleModule R Q := by
  -- `R q` is an atom, hence a simple module.
  have hatomq : IsAtom (Submodule.span R {q}) := by
    refine ⟨fun h => hq ?_, fun P hP => ?_⟩
    · have : q ∈ (⊥ : Submodule R Q) := by
        rw [← h]; exact Submodule.mem_span_singleton_self q
      simpa using this
    · by_contra hPne
      exact absurd (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hA P hPne)))
        (not_le_of_gt hP)
  have hsimpq : IsSimpleModule R (Submodule.span R {q}) := isSimpleModule_iff_isAtom.mpr hatomq
  -- `𝔪 = ann(q)` is a maximal left ideal.
  set 𝔪 : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R Q q) with h𝔪
  have hcoatom : IsCoatom 𝔪 := by
    have hsurj : Function.Surjective
        ((LinearMap.toSpanSingleton R Q q).codRestrict (Submodule.span R {q})
          (fun r => Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)) := by
      rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨r, rfl⟩
    have := LinearMap.isCoatom_ker_of_surjective hsurj
    rwa [LinearMap.ker_codRestrict] at this
  -- `𝔪` annihilates all of `Q`.
  have hann : ∀ a ∈ 𝔪, ∀ y : Q, a • y = 0 := by
    intro a ha y
    obtain ⟨t, hidem, hcen, hae⟩ := exists_central_idempotent hreg a
    have haq : a • q = 0 := by simpa [h𝔪] using ha
    have heq0 : (t * a) • q = 0 := by rw [mul_smul, haq, smul_zero]
    let f : Q →ₗ[R] Q :=
      { toFun := fun w => (t * a) • w
        map_add' := fun u v => smul_add _ _ _
        map_smul' := fun r u => by simp only [RingHom.id_apply, smul_smul, hcen r] }
    have hrange : LinearMap.range f = ⊥ := by
      by_contra hne
      obtain ⟨w, hw⟩ := hA _ hne
      have : (t * a) • q = q := by
        rw [← hw]; exact (smul_smul _ _ w).trans (by rw [hidem]; rfl)
      rw [heq0] at this
      exact hq this.symm
    have hey : (t * a) • y = 0 := by
      have hmem : f y ∈ LinearMap.range f := ⟨y, rfl⟩
      rw [hrange] at hmem
      simpa [f] using hmem
    calc a • y = (a * (t * a)) • y := by rw [hae]
      _ = a • ((t * a) • y) := mul_smul _ _ _
      _ = 0 := by rw [hey, smul_zero]
  -- Every nonzero `y` generates the same submodule as `q`.
  have hgen : ∀ y : Q, y ≠ 0 → y ∈ Submodule.span R {q} := by
    intro y hy
    have hle : 𝔪 ≤ LinearMap.ker (LinearMap.toSpanSingleton R Q y) := by
      intro a ha
      simpa using hann a ha y
    have hnetop : LinearMap.ker (LinearMap.toSpanSingleton R Q y) ≠ ⊤ := by
      intro h
      refine hy ?_
      have : (1 : R) ∈ LinearMap.ker (LinearMap.toSpanSingleton R Q y) := by
        rw [h]; exact Submodule.mem_top
      simpa using this
    have hkeq : LinearMap.ker (LinearMap.toSpanSingleton R Q y) = 𝔪 := by
      rcases eq_or_lt_of_le hle with h | h
      · exact h.symm
      · exact absurd (hcoatom.2 _ h) hnetop
    have hsimpy : IsSimpleModule R (LinearMap.range (LinearMap.toSpanSingleton R Q y)) := by
      have : IsSimpleModule R (R ⧸ LinearMap.ker (LinearMap.toSpanSingleton R Q y)) :=
        isSimpleModule_iff_isCoatom.mpr (by rw [hkeq]; exact hcoatom)
      exact IsSimpleModule.congr (LinearMap.quotKerEquivRange _).symm
    have hatomy : IsAtom (Submodule.span R {y}) := by
      have := isSimpleModule_iff_isAtom.mp hsimpy
      rwa [LinearMap.range_toSpanSingleton] at this
    have hqy : q ∈ Submodule.span R {y} := by
      refine hA _ fun h => hy ?_
      have : y ∈ (⊥ : Submodule R Q) := by
        rw [← h]; exact Submodule.mem_span_singleton_self y
      simpa using this
    have hspanle : Submodule.span R {q} ≤ Submodule.span R {y} :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqy)
    rcases eq_or_lt_of_le hspanle with h | h
    · rw [h]; exact Submodule.mem_span_singleton_self y
    · exact absurd (hatomy.2 _ h) hatomq.1
  have : Nontrivial (Submodule R Q) := by
    refine ⟨⊥, ⊤, fun h => hq ?_⟩
    have : q ∈ (⊥ : Submodule R Q) := by rw [h]; exact Submodule.mem_top
    simpa using this
  have : IsSimpleOrder (Submodule R Q) := by
    refine ⟨fun P => ?_⟩
    rcases eq_or_ne P ⊥ with h | h
    · exact Or.inl h
    · refine Or.inr (top_le_iff.mp fun y _ => ?_)
      rcases eq_or_ne y 0 with rfl | hy
      · exact P.zero_mem
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hA P h)) (hgen y hy)
  exact ⟨⟩

/-- **Strongly regular rings are left V rings** (in the `P75` spelling: the radical of every
left module vanishes). -/
theorem sInf_coatoms_eq_bot_of_stronglyRegular (hreg : IsVonNeumannRegular R)
    (M : Type*) [AddCommGroup M] [Module R M] :
    sInf {N : Submodule R M | IsCoatom N} = ⊥ := by
  rw [sInf_coatoms_eq_bot_iff]
  intro x hx
  obtain ⟨N, hxN, hmax⟩ := exists_maximal_notMem (R := R) hx
  refine ⟨N, ?_, hxN⟩
  have hq : (Submodule.Quotient.mk x : M ⧸ N) ≠ 0 := by
    simpa [Submodule.Quotient.mk_eq_zero] using hxN
  have hA : ∀ P : Submodule R (M ⧸ N), P ≠ ⊥ → (Submodule.Quotient.mk x : M ⧸ N) ∈ P := by
    intro P hP
    have hle : N ≤ P.comap N.mkQ := by
      intro m hm
      change N.mkQ m ∈ P
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hm]
      exact P.zero_mem
    have hne : N ≠ P.comap N.mkQ := by
      intro heq
      refine hP (Submodule.eq_bot_iff _ |>.mpr fun y hy => ?_)
      obtain ⟨m, rfl⟩ := N.mkQ_surjective y
      have hmN : m ∈ N := by rw [heq]; exact hy
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hmN]
    exact hmax _ (lt_of_le_of_ne hle hne)
  exact isSimpleModule_iff_isCoatom.mp (isSimpleModule_of_mem_of_ne_bot hreg hq hA)

end StronglyRegular

/-! ## Villamayor's criterion, direction (1) ⟹ (3)

"Every left ideal is an intersection of maximal left ideals" is the form in which the V-ring
condition is actually *used* in the literature (Michler–Villamayor, Prop. 2.1: every two-sided
ideal of a V ring is idempotent; the prime/Noetherian structure theory built on top of it). -/

section Villamayor

variable {R : Type u} [Ring R]

/-- **Villamayor's criterion, the easy direction.** If the radical of every left `R`-module
vanishes (the `P75` spelling of "left V ring"), then for every left ideal `I` and every
`a ∉ I` there is a maximal left ideal containing `I` but not `a`. Equivalently: every left
ideal is the intersection of the maximal left ideals containing it. -/
theorem exists_isMaximal_notMem_of_vRing
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥)
    (I : Ideal R) {a : R} (ha : a ∉ I) :
    ∃ 𝔪 : Ideal R, 𝔪.IsMaximal ∧ I ≤ 𝔪 ∧ a ∉ 𝔪 := by
  have hne : (Submodule.Quotient.mk a : R ⧸ I) ≠ 0 := by
    simpa [Submodule.Quotient.mk_eq_zero] using ha
  obtain ⟨N, hN, haN⟩ := sInf_coatoms_eq_bot_iff.mp (hV (R ⧸ I)) _ hne
  have : IsSimpleModule R ((R ⧸ I) ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  have hsurj : Function.Surjective (N.mkQ.comp I.mkQ) :=
    N.mkQ_surjective.comp I.mkQ_surjective
  have hcoatom : IsCoatom (LinearMap.ker (N.mkQ.comp I.mkQ)) :=
    LinearMap.isCoatom_ker_of_surjective hsurj
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at hcoatom
  refine ⟨N.comap I.mkQ, Ideal.isMaximal_def.mpr hcoatom, fun x hx => ?_, ?_⟩
  · change I.mkQ x ∈ N
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr hx]
    exact N.zero_mem
  · exact haN

/-- Restated as an intersection: every left ideal of a left V ring is the infimum of the maximal
left ideals containing it. -/
theorem sInf_isMaximal_eq_of_vRing
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥)
    (I : Ideal R) :
    sInf {𝔪 : Ideal R | 𝔪.IsMaximal ∧ I ≤ 𝔪} = I := by
  refine le_antisymm (fun a ha => ?_) (le_sInf fun 𝔪 h𝔪 => h𝔪.2)
  by_contra haI
  obtain ⟨𝔪, hmax, hle, hnot⟩ := exists_isMaximal_notMem_of_vRing hV I haI
  exact hnot (Submodule.mem_sInf.mp ha 𝔪 ⟨hmax, hle⟩)

end Villamayor

/-! ## Ideals of a left V ring are idempotent

Michler & Villamayor, *On rings whose simple modules are injective*, J. Algebra **25** (1973)
185–201, **Corollary 2.2** (p. 187): *if every simple `R` module is injective then every right
ideal of `R` is idempotent*.  Mirrored to this repo's left-handed convention.

The form proved here is the one that is actually usable: for a left ideal `I` that is also closed
under right multiplication (i.e. a two-sided ideal) and `a ∈ I`, the element `a` lies in `I * a`.
Taking `I = R a + ...` this is exactly `I = I²` read elementwise, and it is the only consequence
of idempotence that the downstream arguments use. -/

section Idempotent

variable {R : Type u} [Ring R]

/-- **Every two-sided ideal of a left V ring is idempotent**, in elementwise form: if `I` is a
left ideal closed under right multiplication and `a ∈ I`, then `a = u * a` for some `u ∈ I`.

This is Michler–Villamayor Cor. 2.2 mirrored to the left.  Proof: the set `I * a = {u * a | u ∈ I}`
is a *left* ideal (because `I` is), so if `a ∉ I * a` then `exists_isMaximal_notMem_of_vRing`
supplies a maximal left ideal `𝔪 ⊇ I * a` with `a ∉ 𝔪`.  Maximality gives `𝔪 ⊔ R a = ⊤`, so
`1 = m + r * a` with `m ∈ 𝔪`; multiplying on the **left** by `a` gives
`a = a * m + (a * r) * a`.  Here `a * m ∈ 𝔪` because `𝔪` is a left ideal, and `(a * r) * a ∈ I * a`
because `I` is closed under right multiplication — so `a ∈ 𝔪`, a contradiction.

Note both sidedness conditions are load-bearing and pull in opposite directions: `𝔪` must be a
*left* ideal and `I` must absorb multiplication on the *right*. -/
theorem exists_mem_mul_self_of_vRing
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥)
    {I : Ideal R} (hI : ∀ x ∈ I, ∀ r : R, x * r ∈ I) {a : R} (ha : a ∈ I) :
    ∃ u ∈ I, a = u * a := by
  by_contra hcon
  push Not at hcon
  -- `J = I * a`, a left ideal since `I` is one.
  set J : Ideal R :=
    { carrier := {z | ∃ u ∈ I, z = u * a}
      add_mem' := by
        rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u + v, I.add_mem hu hv, (add_mul _ _ _).symm⟩
      zero_mem' := ⟨0, I.zero_mem, (zero_mul a).symm⟩
      smul_mem' := by
        rintro r x ⟨u, hu, rfl⟩
        exact ⟨r * u, I.mul_mem_left r hu, (mul_assoc r u a).symm⟩ } with hJ
  have haJ : a ∉ J := by rintro ⟨u, hu, h⟩; exact hcon u hu h
  obtain ⟨𝔪, hmax, hle, hnot⟩ := exists_isMaximal_notMem_of_vRing hV J haJ
  -- `𝔪` is maximal and `a ∉ 𝔪`, so `𝔪 ⊔ R a = ⊤`.
  have htop : 𝔪 ⊔ Ideal.span {a} = ⊤ := by
    refine hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hnot ?_)
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have h1 : (1 : R) ∈ 𝔪 ⊔ Ideal.span {a} := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨m, hm, x, hx, hsum⟩ := h1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
  refine hnot ?_
  have hxa : x = r * a := hr.symm
  have hexp : a = a * m + (a * r) * a := by
    have h2 : a * (m + x) = a * 1 := by rw [hsum]
    rw [mul_add, mul_one, hxa, ← mul_assoc] at h2
    exact h2.symm
  rw [hexp]
  refine 𝔪.add_mem (𝔪.mul_mem_left a hm) (hle ⟨a * r, hI a ha r, rfl⟩)

/-- **Michler–Villamayor Lemma 2.3(a)** (p. 187), mirrored to the left: over a left V ring, a
two-sided ideal containing a **left-regular** element `c` (one with `x * c = 0 → x = 0`) is the
whole ring.

Michler's statement is `R = R c R` for `c` right regular; the proof is the same: idempotence gives
`c = u * c` with `u ∈ I`, so `(1 - u) * c = 0` and left regularity forces `1 = u ∈ I`. -/
theorem one_mem_of_leftRegular_of_vRing
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥)
    {I : Ideal R} (hI : ∀ x ∈ I, ∀ r : R, x * r ∈ I) {c : R} (hc : c ∈ I)
    (hreg : ∀ x : R, x * c = 0 → x = 0) : (1 : R) ∈ I := by
  obtain ⟨u, hu, hcu⟩ := exists_mem_mul_self_of_vRing hV hI hc
  have : (1 - u) * c = 0 := by rw [sub_mul, one_mul, ← hcu, sub_self]
  have h1u : (1 : R) - u = 0 := hreg _ this
  have hone : (1 : R) = u := sub_eq_zero.mp h1u
  rw [hone]; exact hu

end Idempotent

end DartLean
