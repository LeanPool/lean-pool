/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.GoldieDimension

/-! # Goldie's theorem: a semiprime left Goldie ring is a left Ore ring

This file develops the ring-theoretic half of Goldie theory, on top of
the uniform-dimension theory of `DartLean/Slop/ChainConditions/GoldieDimension.lean` and the
    singular-ideal theory
of `DartLean/Slop/Annihilators/Singular.lean`, and proves the **left Ore condition** for the
    regular elements
of a semiprime left Goldie ring — the content of DART's `LOG_000254`.

The source is Lam, *Lectures on Modules and Rings* (GTM 189), §11B, (11.13) and (11.14), read in
the mirror (Lam works on the right; this repo's convention is left-handed, so every
statement below is the `Rᵐᵒᵖ` reading of Lam's).  Lam's chain of implications is

  `R` is a left order in a semisimple ring ↔ `R` is semiprime left Goldie
    ↔ `R` is semiprime, `u.dim(_R R) < ∞`, ACC on left annihilators of elements
    ↔ `R` is semiprime, left nonsingular, `u.dim(_R R) < ∞`
    ↔ (a left ideal is essential ↔ it contains a regular element).

Formalized here: **semiprime + left Goldie ⟹ left nonsingular** (via Mewborn–Winton),
**(11.14)** in full, and the left Ore condition that (11.13) deduces from it.  What is *not* here
is the semisimplicity of the resulting quotient ring, which needs a further `OreLocalization`
    development
(see the module docstring section "What is missing" below).

Vocabulary.  Throughout, `Ideal R = Submodule R R` is the lattice of **left** ideals, and

* "`a` has zero left annihilator" is `∀ x, x * a = 0 → x = 0`, i.e. `l(a) = leftAnnihilator {a}`
  is `⊥`.  (Beware: Mathlib's `IsRightRegular a` is this condition, while Lam calls it *left*
  regularity; the statements below avoid both names and spell the condition out.)
* `a ∈ nonZeroDivisors R` is the **two-sided** condition — `a` is *regular* in Lam's sense.  This
  is the monoid Goldie's theorem inverts.

## Main results

* `isLeftNonsingular_of_semiprime` — semiprime + ACC on left annihilators ⟹ left nonsingular.
  (Lam (7.19); the hard half is Mewborn–Winton, already in
    `DartLean/Slop/Annihilators/Singular.lean`.)
* `isEssential_range_mulRight` — Lam (11.14)(a), first half: if `l(a) = 0` and `u.dim(_R R) < ∞`
  then `R·a` is an essential left ideal.
* `mem_nonZeroDivisors_of_leftAnnihilator_eq_bot` — Lam (11.14)(a), second half: over a left
  nonsingular ring of finite left uniform dimension, `l(a) = 0` already makes `a` regular.
* `exists_inf_leftAnnihilator_eq_bot` — Lam (11.14)(b): every left ideal `A` contains an `a` with
  `l(a) ⊓ A = ⊥`.
* `exists_mem_nonZeroDivisors_of_isEssential` / `isEssential_iff_exists_mem_nonZeroDivisors` —
  Lam (11.14)(5): a left ideal of a semiprime left Goldie ring is essential iff it contains a
  regular element.
* `exists_ore` — the **left Ore condition**: for `r : R` and regular `s`, there are a regular `u`
  and a `v` with `u * r = v * s`.

## What is missing

Only the "semisimple" half of Goldie's theorem, i.e. `(5) ⟹ (1)` of (11.13) beyond the Ore
condition: that `Q = Q^ℓ_cl(R)` is semisimple.  Mathlib's `OreLocalization` builds `Q` as a ring
but has no theory of contraction/extension of ideals along `R → Q`, which is what that argument
runs on.  Nothing in this file needs it.
-/

@[expose] public section

namespace DartLean

universe u



namespace Goldie

/-! ### A relative comap lemma for essential submodules

`DartLean/Slop/Injectivity/Essential.lean`'s `essential_comap` needs `E` essential in the *whole*
    codomain.  Goldie's
argument only ever has `B` essential in a submodule `A` that the map happens to land in, which is
enough.  **This belongs in `DartLean/Slop/Injectivity/Essential.lean`** next to `essential_comap`
    (of which it is a
strict generalization, `A = ⊤`); it is proved here to avoid rebuilding that file's dependents. -/

section Comap

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]


end Comap

section Semiprime

variable {R : Type*} [Ring R]

/-- **A nilpotent left ideal of a semiprime ring is zero.**

Semiprimeness is used in its elementwise form `a R a = 0 → a = 0` (DART's `PROP_000011`, `P11`).
Note that no two-sidedness is needed: if `a ∈ I ^ (n+1)` then `r * a ∈ I ^ (n+1)` because that is
a *left* ideal, so `a * r * a = a * (r * a) ∈ I ^ (2n+2) ≤ I ^ (n+2) = ⊥`. -/
theorem eq_bot_of_isNilpotent (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {I : Ideal R} (h : IsNilpotent I) : I = ⊥ := by
  have key : ∀ n : ℕ, I ^ (n + 1) = ⊥ → I = ⊥ := by
    intro n
    induction n with
    | zero => intro h1; rwa [zero_add, Submodule.pow_one] at h1
    | succ n ih =>
        intro h1
        refine ih (eq_bot_iff.mpr fun a ha => ?_)
        rw [Submodule.mem_bot]
        refine hsemi a fun r => ?_
        have h2 : a * (r * a) ∈ I ^ (n + 1) * I ^ (n + 1) :=
          Submodule.mul_mem_mul ha (Ideal.mul_mem_left _ r ha)
        rw [← I.pow_add (show n + 1 ≠ 0 by omega)] at h2
        have h3 : a * (r * a) = 0 := by
          have := Ideal.pow_le_pow_right (I := I) (show n + 1 + 1 ≤ n + 1 + (n + 1) by omega) h2
          rw [h1, Submodule.mem_bot] at this
          exact this
        rw [mul_assoc]
        exact h3
  obtain ⟨n, hn⟩ := h
  rw [Ideal.zero_eq_bot] at hn
  cases n with
  | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top] at hn
      have h1 : (1 : R) = 0 := by
        have hmem : (1 : R) ∈ (⊥ : Ideal R) := hn ▸ Submodule.mem_top
        simpa using hmem
      have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
      exact eq_bot_iff.mpr fun x _ => (Submodule.mem_bot _).mpr (Subsingleton.elim x 0)
  | succ n => exact key n hn

/-- **A semiprime ring with ACC on left annihilators is left nonsingular** (Lam, *Lectures on
Modules and Rings*, (7.19), left-handed).

Mewborn–Winton (`isNilpotent_of_wellFoundedGT_leftAnnihilator`) makes the left singular ideal
`Z(_R R)` nilpotent, and `eq_bot_of_isNilpotent` then kills it.  The chain condition is exactly
the second conjunct of DART's `PROP_000086` (Goldie). -/
theorem isLeftNonsingular_of_semiprime (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hacc : WellFoundedGT {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X}) :
    IsLeftNonsingular R := by
  rw [isLeftNonsingular_iff_singularSubmodule_eq_bot]
  refine eq_bot_of_isNilpotent hsemi (isNilpotent_of_wellFoundedGT_leftAnnihilator hacc ?_ ?_)
  · exact fun a ha r => mem_singularSubmodule_self.mpr
      (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.mp ha) r)
  · exact fun a ha => mem_singularSubmodule_self.mp ha

end Semiprime

section Regular

variable {R : Type*} [Ring R]

/-- Right multiplication by `a` (`LinearMap.mulRight R a : R →ₗ[R] R`, `x ↦ x * a`) is injective
exactly when `a` has zero left annihilator. -/
theorem injective_mulRight {a : R} (ha : ∀ x : R, x * a = 0 → x = 0) :
    Function.Injective (LinearMap.mulRight R a) := by
  intro x y hxy
  have : (x - y) * a = 0 := by
    simp only [sub_mul]
    exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp (ha _ this)

/-- The range of `LinearMap.mulRight R a` is the principal left ideal `R · a`. -/
theorem mem_range_mulRight {a x : R} :
    x ∈ LinearMap.range (LinearMap.mulRight R a) ↔ ∃ v : R, v * a = x := Iff.rfl

/-- **Lam (11.14)(a), first half** (left-handed): over a ring of finite left uniform dimension, if
`a` has zero left annihilator then `R · a` is an **essential** left ideal.

If a nonzero left ideal `L` met `R·a` trivially, then `L, L a, L a², …` would be an infinite
independent family; concretely, right multiplication by `a` is an injective endomorphism, so it
carries an independent chain of length `n` inside `R·a`, and `L` extends it to one of length
`n + 1`.  Finite uniform dimension caps those lengths. -/
theorem isEssential_range_mulRight (hdim : HasFiniteUniformDimension R R) {a : R}
    (ha : ∀ x : R, x * a = 0 → x = 0) :
    IsEssential (LinearMap.range (LinearMap.mulRight R a)) := by
  intro L hL hcon
  have hinj : Function.Injective (LinearMap.mulRight R a) := injective_mulRight ha
  have key : ∀ n : ℕ, HasIndepChain n (⊤ : Submodule R R) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
        refine ⟨L, LinearMap.range (LinearMap.mulRight R a), hL, le_top, le_top,
          disjoint_iff.mpr ?_, ?_⟩
        · rw [inf_comm]; exact hcon
        · have hmap := ih.map hinj
          rwa [Submodule.map_top] at hmap
  exact udim_ne_top hdim (udim_eq_top_of_forall_hasIndepChain key)

/-- **Lam (11.14)(a), second half** (left-handed): over a left nonsingular ring of finite left
uniform dimension, an element with zero left annihilator is already **regular**.

`R·a` is essential by `isEssential_range_mulRight`; if `a * y = 0` then `R·a ≤ l(y)`, so `l(y)` is
essential and left nonsingularity gives `y = 0`. -/
theorem mem_nonZeroDivisors_of_leftAnnihilator_eq_bot (hdim : HasFiniteUniformDimension R R)
    (hns : IsLeftNonsingular R) {a : R} (ha : ∀ x : R, x * a = 0 → x = 0) :
    a ∈ nonZeroDivisors R := by
  refine ⟨fun y hy => ?_, ha⟩
  refine hns y (IsEssential.mono ?_ (isEssential_range_mulRight hdim ha))
  rintro x ⟨v, rfl⟩
  simp only [mem_leftAnnihilator_singleton, LinearMap.mulRight_apply, mul_assoc, hy, mul_zero]

end Regular

section Goldie

variable {R : Type*} [Ring R]

/-- **Lam (11.14)(b), the uniform case** (left-handed): a uniform left ideal `U` of a semiprime,
left nonsingular ring contains an element `a` with `l(a) ⊓ U = ⊥`.

Semiprimeness gives `y ∈ U` and `r` with `y * r * y ≠ 0`; put `a := r * y ∈ U`, so that
`y * a ≠ 0`.  If `B := l(a) ⊓ U` were nonzero it would be essential in `U` (uniformity), hence
`{x | x * y ∈ B}` would be essential in `R` (it is the preimage of `B` under `x ↦ x * y`, which
lands in `U`), and every `x` in it satisfies `x * (y * a) = 0`; so `l(y * a)` is essential and
nonsingularity forces `y * a = 0`, a contradiction. -/
theorem exists_inf_leftAnnihilator_eq_bot_of_uniform
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    {U : Ideal R} (hU : IsUniformSubmodule U) :
    ∃ a ∈ U, leftAnnihilator {a} ⊓ U = ⊥ := by
  obtain ⟨y, hyU, hy0⟩ := (Submodule.ne_bot_iff U).mp hU.ne_bot
  have hex : ¬ ∀ r : R, y * r * y = 0 := fun h => hy0 (hsemi y h)
  push Not at hex
  obtain ⟨r, hr⟩ := hex
  refine ⟨r * y, Ideal.mul_mem_left _ r hyU, ?_⟩
  by_contra hB
  have hBU : IsEssentialIn (leftAnnihilator {r * y} ⊓ U) U := hU.isEssentialIn inf_le_right hB
  have hD : IsEssential
      (Submodule.comap (LinearMap.mulRight R y) (leftAnnihilator {r * y} ⊓ U)) :=
    isEssential_comap_of_isEssentialIn (LinearMap.mulRight R y) hBU
      (fun x => Ideal.mul_mem_left _ x hyU)
  have hle : Submodule.comap (LinearMap.mulRight R y) (leftAnnihilator {r * y} ⊓ U)
      ≤ leftAnnihilator {y * (r * y)} := by
    intro x hx
    have hxB : x * y ∈ leftAnnihilator {r * y} :=
      (Submodule.mem_inf.mp (Submodule.mem_comap.mp hx)).1
    rw [mem_leftAnnihilator_singleton] at hxB ⊢
    rw [← mul_assoc]
    exact hxB
  have hzero : y * (r * y) = 0 := hns _ (IsEssential.mono hle hD)
  rw [← mul_assoc] at hzero
  exact hr hzero

/-- **Lam (11.14)(b)** (left-handed), the inductive core: if the left ideal `A` has an essential
direct sum `E` of `n` uniform left ideals, then `A` contains an `a` with `l(a) ⊓ A = ⊥`.

Induction on `n`, following Lam.  Write `E = U ⊕ F` with `F` a sum of `n` uniforms; the inductive
hypothesis applied to `F` gives `a₀ ∈ F` with `l(a₀) ⊓ F = ⊥`.  If `U' := l(a₀) ⊓ A` is zero,
`a₀` already works.  Otherwise `F` and `U'` are disjoint, so `U'` must be **uniform** — two
independent nonzero submodules inside it would give an independent chain of length `n + 2` in
`A`, which `IsUniformSum.hasIndepChain_le` caps at `n + 1` — and the uniform case supplies
`u ∈ U'` with `l(u) ⊓ U' = ⊥`.  Then `a := u + a₀` works, because `x * u ∈ U'` and `x * a₀ ∈ F`
are forced to vanish separately. -/
theorem exists_inf_leftAnnihilator_eq_bot_aux
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R) :
    ∀ (n : ℕ) (A E : Ideal R), IsUniformSum n E → IsEssentialIn E A →
      ∃ a ∈ A, leftAnnihilator {a} ⊓ A = ⊥ := by
  intro n
  induction n with
  | zero =>
      intro A E hE hEA
      rw [isUniformSum_zero_iff] at hE
      subst hE
      have hA : A = ⊥ := eq_bot_of_isEssentialIn_bot hEA
      subst hA
      exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
      rintro A E ⟨U, F, hU, hF, hdUF, rfl⟩ hEA
      obtain ⟨a₀, ha₀F, ha₀⟩ := ih F F hF (isEssentialIn_self F)
      have hFA : F ≤ A := le_sup_right.trans hEA.le
      by_cases hU'0 : leftAnnihilator {a₀} ⊓ A = ⊥
      · exact ⟨a₀, hFA ha₀F, hU'0⟩
      have hFU' : Disjoint F (leftAnnihilator {a₀} ⊓ A) := by
        rw [disjoint_iff, ← le_bot_iff, ← ha₀]
        exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
      have hU'uni : IsUniformSubmodule (leftAnnihilator {a₀} ⊓ A) := by
        refine ⟨hU'0, fun K L hKU' hLU' hK0 hL0 hKL => ?_⟩
        have h2 : HasIndepChain 2 (leftAnnihilator {a₀} ⊓ A) :=
          ⟨K, L, hK0, hKU', hLU', disjoint_iff.mpr hKL, hasIndepChain_one_iff.mpr hL0⟩
        have hadd : HasIndepChain (n + 2) (F ⊔ (leftAnnihilator {a₀} ⊓ A)) :=
          HasIndepChain.add hFU' hF.hasIndepChain h2
        have hchain : HasIndepChain (n + 2) A := hadd.mono (sup_le hFA inf_le_right)
        have hle := (show IsUniformSum (n + 1) (U ⊔ F) from ⟨U, F, hU, hF, hdUF, rfl⟩)
          |>.hasIndepChain_le hEA hchain
        omega
      obtain ⟨u, huU', hu⟩ := exists_inf_leftAnnihilator_eq_bot_of_uniform hsemi hns hU'uni
      refine ⟨u + a₀, Submodule.add_mem _ huU'.2 (hFA ha₀F), eq_bot_iff.mpr fun x hx => ?_⟩
      obtain ⟨hxann, hxA⟩ := Submodule.mem_inf.mp hx
      rw [mem_leftAnnihilator_singleton, mul_add] at hxann
      have hxu : x * u ∈ leftAnnihilator {a₀} ⊓ A := Ideal.mul_mem_left _ x huU'
      have hxa₀ : x * a₀ ∈ F := Ideal.mul_mem_left _ x ha₀F
      have hxueq : x * u = -(x * a₀) := by
        rw [eq_neg_iff_add_eq_zero]; exact hxann
      have hxu0 : x * u = 0 := by
        have hmem : x * u ∈ F ⊓ (leftAnnihilator {a₀} ⊓ A) :=
          ⟨by rw [hxueq]; exact F.neg_mem hxa₀, hxu⟩
        rw [hFU'.eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      have hxa₀0 : x * a₀ = 0 := by
        have := hxueq
        rw [hxu0, eq_comm, neg_eq_zero] at this
        exact this
      have hxU' : x ∈ leftAnnihilator {a₀} ⊓ A :=
        ⟨mem_leftAnnihilator_singleton.mpr hxa₀0, hxA⟩
      have : x ∈ leftAnnihilator {u} ⊓ (leftAnnihilator {a₀} ⊓ A) :=
        ⟨mem_leftAnnihilator_singleton.mpr hxu0, hxU'⟩
      rw [hu, Submodule.mem_bot] at this
      exact this

/-- **Lam (11.14)(b)** (left-handed): in a semiprime, left nonsingular ring of finite left uniform
dimension, every left ideal `A` contains an element `a` with `l(a) ⊓ A = ⊥`. -/
theorem exists_inf_leftAnnihilator_eq_bot
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    (hdim : HasFiniteUniformDimension R R) (A : Ideal R) :
    ∃ a ∈ A, leftAnnihilator {a} ⊓ A = ⊥ := by
  obtain ⟨n, E, hE, hEA⟩ := exists_isUniformSum_isEssentialIn hdim A
  exact exists_inf_leftAnnihilator_eq_bot_aux hsemi hns n A E hE hEA

/-- **Lam (11.14)(5), `⟹`** (left-handed): an **essential left ideal of a semiprime left Goldie
ring contains a regular element**.  This is the heart of Goldie's theorem.

Take `a ∈ A` with `l(a) ⊓ A = ⊥` (Lam (11.14)(b)); essentiality of `A` upgrades that to
`l(a) = ⊥`, and Lam (11.14)(a) upgrades *that* to regularity of `a`. -/
theorem exists_mem_nonZeroDivisors_of_isEssential
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    (hdim : HasFiniteUniformDimension R R) {A : Ideal R} (hA : IsEssential A) :
    ∃ a ∈ A, a ∈ nonZeroDivisors R := by
  obtain ⟨a, haA, ha⟩ := exists_inf_leftAnnihilator_eq_bot hsemi hns hdim A
  have hann : leftAnnihilator {a} = ⊥ := by
    by_contra hne
    exact hA _ hne (by rw [inf_comm]; exact ha)
  refine ⟨a, haA, mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns fun x hx => ?_⟩
  have : x ∈ leftAnnihilator {a} := mem_leftAnnihilator_singleton.mpr hx
  rw [hann, Submodule.mem_bot] at this
  exact this

/-- **Lam (11.14)(5)** (left-handed), both directions: over a semiprime left Goldie ring a left
ideal is essential **iff** it contains a regular element. -/
theorem isEssential_iff_exists_mem_nonZeroDivisors
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    (hdim : HasFiniteUniformDimension R R) {A : Ideal R} :
    IsEssential A ↔ ∃ a ∈ A, a ∈ nonZeroDivisors R := by
  refine ⟨exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim, ?_⟩
  rintro ⟨a, haA, ha⟩
  refine IsEssential.mono ?_ (isEssential_range_mulRight hdim ha.2)
  rintro x ⟨v, rfl⟩
  exact Ideal.mul_mem_left _ v haA

/-! ### The semisimple half of Goldie's theorem, in the case `Q = R`

Lam's `(5) ⟹ (1)` shows the classical left quotient ring `Q` is semisimple by extending a
complement `A ⊕ A' ≤ₑ R` to `Q`.  When every regular element of `R` is *already* a unit — so that
`R` is its own classical quotient ring — the extension step disappears and the argument collapses
to two lines.  This is the form Artinian-type applications need (`T241`). -/

/-- **A semiprime left Goldie ring in which every regular element is a unit is semisimple**
(Lam (11.13), `(5) ⟹ (1)`, in the case `Q = R`).

Every left ideal `A` has a complement `A'` with `A ⊕ A'` essential (Zorn); by Goldie's theorem
`A ⊕ A'` contains a regular element, which is a unit here, so `A ⊔ A' = ⊤` and `A` is a direct
summand. -/
theorem isSemisimpleRing_of_forall_isUnit
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    (hdim : HasFiniteUniformDimension R R)
    (hunit : ∀ a ∈ nonZeroDivisors R, IsUnit a) : IsSemisimpleRing R := by
  refine (isSemisimpleModule_iff R R).mpr ⟨fun A => ?_⟩
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential A
  obtain ⟨c, hcmem, hcreg⟩ := exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hess
  exact ⟨C, hdisj, codisjoint_iff.mpr (Ideal.eq_top_of_isUnit_mem _ hcmem (hunit c hcreg))⟩

/-- In a **π-regular** ring every regular element is a unit: `aⁿ x aⁿ = aⁿ` with `aⁿ` regular
forces `aⁿ x = x aⁿ = 1`, and a power of `a` being a unit makes `a` one. -/
theorem isUnit_of_mem_nonZeroDivisors_of_piRegular
    (hreg : ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n)
    {a : R} (ha : a ∈ nonZeroDivisors R) : IsUnit a := by
  obtain ⟨x, n, hn, hx⟩ := hreg a
  have han : a ^ n ∈ nonZeroDivisors R := pow_mem ha n
  have h1 : a ^ n * x = 1 :=
    sub_eq_zero.mp (han.2 _ (by rw [sub_mul, one_mul, hx, sub_self]))
  have h2 : x * a ^ n = 1 :=
    sub_eq_zero.mp (han.1 _ (by rw [mul_sub, mul_one, ← mul_assoc, hx, sub_self]))
  have hpow : IsUnit (a ^ n) := ⟨⟨a ^ n, x, h1, h2⟩, rfl⟩
  exact (isUnit_pow_iff hn.ne').mp hpow

/-! ### The left Noetherian case

A left Noetherian ring is left Goldie (Lam (11.10)), so the whole theory applies to it with no
chain-condition bookkeeping at the call site.  This is the shape `T409` needs. -/


/-- **A left Noetherian ring is left Goldie**, in the two pieces the theory consumes. -/
theorem wellFoundedGT_submodule_of_isNoetherianRing (h : IsNoetherianRing R) :
    WellFoundedGT (Submodule R R) :=
  isNoetherian_iff.mp (isNoetherianRing_iff.mp h)

/-- **Goldie's theorem for left Noetherian rings**: an essential left ideal of a semiprime left
Noetherian ring contains a regular element. -/
theorem exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hnoeth : IsNoetherianRing R)
    {A : Ideal R} (hA : IsEssential A) : ∃ a ∈ A, a ∈ nonZeroDivisors R := by
  have hwf : WellFoundedGT (Submodule R R) := wellFoundedGT_submodule_of_isNoetherianRing hnoeth
  have := hwf
  exact exists_mem_nonZeroDivisors_of_isEssential hsemi
    (isLeftNonsingular_of_semiprime hsemi inferInstance)
    (hasFiniteUniformDimension_of_wellFoundedGT hwf) hA

/-! ### Semiprimitive rings, and the π-regular case

Two small bridges used by the Artinian-type applications (`T241`). -/

/-- If `a R a = 0` then `a` lies in the Jacobson radical: `1 + a y` is a unit, with inverse
`1 - a y`.  (Equivalently: the nilpotent left ideal `R a` is contained in `J(R)`.) -/
theorem mem_jacobson_of_mul_mul_eq_zero {a : R} (ha : ∀ r : R, a * r * a = 0) :
    a ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  refine ⟨1 - y * a, ?_⟩
  have hz : y * (a * y * a) = 0 := by rw [ha y, mul_zero]
  have he : (1 - y * a) * y * a + (1 - y * a) - 1 = -(y * (a * y * a)) := by noncomm_ring
  rw [he, hz, neg_zero]
  exact Submodule.zero_mem _

/-- **A semiprimitive left Noetherian π-regular ring is semisimple.**

All four inputs of `isSemisimpleRing_of_forall_isUnit` are available: semiprimeness from
semiprimitivity, left nonsingularity from semiprimeness plus ACC on left annihilators, finite
uniform dimension from ACC on left ideals, and "regular ⟹ unit" from π-regularity.  This is the
`R ⧸ J(R)` half of "left Noetherian + π-regular ⟹ semiprimary" (`T241`). -/
theorem isSemisimpleRing_of_jacobson_eq_bot_of_piRegular (hnoeth : IsNoetherianRing R)
    (hjac : Ring.jacobson R = ⊥)
    (hreg : ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n) :
    IsSemisimpleRing R := by
  have hwf : WellFoundedGT (Submodule R R) := wellFoundedGT_submodule_of_isNoetherianRing hnoeth
  have := hwf
  have hsemi := semiprime_of_jacobson_eq_bot hjac
  exact isSemisimpleRing_of_forall_isUnit hsemi
    (isLeftNonsingular_of_semiprime hsemi inferInstance)
    (hasFiniteUniformDimension_of_wellFoundedGT hwf)
    (fun a ha => isUnit_of_mem_nonZeroDivisors_of_piRegular hreg ha)

/-! ### Prime rings

A prime ring is semiprime, and its nonzero two-sided ideals are essential as left ideals — the
input Goldie's theorem takes in the applications (`T409`). -/

/-- A **prime** ring is semiprime: take `b = a` in `a R b = 0 → a = 0 ∨ b = 0`. -/
theorem semiprime_of_prime (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (a : R) (ha : ∀ r : R, a * r * a = 0) : a = 0 :=
  (hprime a a ha).elim id id

/-- **In a prime ring every nonzero two-sided ideal is an essential left ideal.**

If the left ideal `L` met `I` trivially, then for `a ∈ I`, `b ∈ L` and any `r` the element
`a * r * b` lies in `I` (which absorbs multiplication on both sides) and in `L` (a left ideal),
hence is `0`; primeness then forces `a = 0` or `b = 0`. -/
theorem isEssential_of_prime (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {I : Ideal R} (hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I) (hI : I ≠ ⊥) : IsEssential I := by
  intro L hL hcon
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨b, hbL, hb0⟩ := (Submodule.ne_bot_iff L).mp hL
  have hkill : ∀ r : R, a * r * b = 0 := by
    intro r
    have hmem : a * r * b ∈ I ⊓ L :=
      ⟨hIr (a * r) (hIr a haI r) b, Ideal.mul_mem_left _ _ hbL⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact hmem
  exact (hprime a b hkill).elim ha0 hb0

/-- **The left Ore condition for a semiprime, left nonsingular ring of finite left uniform
dimension** (Lam (11.13), `(3) ⟹ (1)`, left-handed).

For `r : R` and a regular `s`, the left ideal `R·s` is essential, hence so is its preimage
`{x | x * r ∈ R·s}` under right multiplication by `r`, hence that preimage contains a regular
`u`; unwinding `u * r ∈ R·s` gives `v` with `u * r = v * s`, i.e. `S r ∩ R s ≠ ∅`. -/
theorem exists_ore_of_nonsingular (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hns : IsLeftNonsingular R) (hdim : HasFiniteUniformDimension R R) (r : R)
    (s : nonZeroDivisors R) : ∃ (u : nonZeroDivisors R) (v : R), (u : R) * r = v * (s : R) := by
  have hs : IsEssential (LinearMap.range (LinearMap.mulRight R (s : R))) :=
    isEssential_range_mulRight hdim s.property.2
  have hD : IsEssential (Submodule.comap (LinearMap.mulRight R r)
      (LinearMap.range (LinearMap.mulRight R (s : R)))) := essential_comap _ hs
  obtain ⟨u, huD, hureg⟩ := exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hD
  obtain ⟨v, hv⟩ := Submodule.mem_comap.mp huD
  exact ⟨⟨u, hureg⟩, v, hv.symm⟩

/-- **The left Ore condition for a semiprime left Goldie ring** — Goldie's theorem in the form
DART's `LOG_000254` asks for (Lam (11.13), `(5) ⟹ (1)`, left-handed): ACC on left annihilators
enters only through left nonsingularity (`isLeftNonsingular_of_semiprime`). -/
theorem exists_ore (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hacc : WellFoundedGT {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X})
    (hdim : HasFiniteUniformDimension R R) (r : R) (s : nonZeroDivisors R) :
    ∃ (u : nonZeroDivisors R) (v : R), (u : R) * r = v * (s : R) :=
  exists_ore_of_nonsingular hsemi (isLeftNonsingular_of_semiprime hsemi hacc) hdim r s

end Goldie

end Goldie

end DartLean
