/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Ideal.Maps

/-! # One-sided annihilators in a (possibly noncommutative) ring

Mathlib only has *one* of the four one-sided annihilators of a noncommutative ring:
`Submodule.annihilator N = Module.annihilator R N` is the **left** annihilator of a **left**
ideal (see `leftAnnihilator_eq_annihilator`). It does not cover the left annihilator of an arbitrary
*subset* — `l(X)` and `l(R·X)` genuinely differ when `R` is noncommutative — nor either right
annihilator, so this file supplies the missing pieces once and for all — together with the
annihilator `ann(m)` of an element of an arbitrary module (`elemAnnihilator`), which Mathlib also
lacks in a directly usable form.

Everything here is stated so that the membership lemmas are `Iff.rfl`, which is what lets the
downstream files hand a bare `fun x hx => …` to a membership goal. -/

@[expose] public section

namespace DartLean



variable {R : Type*} [Ring R]

/-- The **left annihilator** `l(X) = {r : R | ∀ x ∈ X, r * x = 0}` of a subset `X ⊆ R`, bundled
as a *left* ideal of `R` (closure under left multiplication is `(c * r) * x = c * (r * x)`). -/
def leftAnnihilator (X : Set R) : Ideal R where
  carrier := {r : R | ∀ x ∈ X, r * x = 0}
  zero_mem' x _ := zero_mul x
  add_mem' {a b} ha hb x hx := by rw [add_mul, ha x hx, hb x hx, add_zero]
  smul_mem' c a ha x hx := by rw [smul_eq_mul, mul_assoc, ha x hx, mul_zero]

@[simp] theorem mem_leftAnnihilator {X : Set R} {r : R} :
    r ∈ leftAnnihilator X ↔ ∀ x ∈ X, r * x = 0 := Iff.rfl

theorem coe_leftAnnihilator (X : Set R) :
    (leftAnnihilator X : Set R) = {r : R | ∀ x ∈ X, r * x = 0} := rfl

theorem mem_leftAnnihilator_singleton {x y : R} :
    y ∈ leftAnnihilator {x} ↔ y * x = 0 := by simp

theorem leftAnnihilator_antitone : Antitone (leftAnnihilator (R := R)) :=
  fun _ _ hXY _ hr x hx => hr x (hXY hx)

/-! ### Left annihilators of a single element

The elementary algebra of `l(x) = leftAnnihilator {x}` as `x` varies, used throughout the
singular-ideal theory in `DartLean/Slop/Annihilators/Singular.lean`: `l(0) = R`, `l(-x) = l(x)`,
`l(x) ⊓ l(y) ≤ l(x + y)`, `l(r * x) = (l x).comap (· * r)` and `l(x) ≤ l(x * r)` — i.e. exactly
the closure properties that make `{x | l(x) essential}` a two-sided ideal. (Each is the case
`M = R` of the corresponding `elemAnnihilator` lemma below, but downstream code works with the
`leftAnnihilator {x}` form throughout, so both are stated.) -/

@[simp] theorem leftAnnihilator_singleton_zero : leftAnnihilator ({0} : Set R) = ⊤ := by
  ext y; simp

@[simp] theorem leftAnnihilator_singleton_neg (x : R) :
    leftAnnihilator {-x} = leftAnnihilator {x} := by
  ext y; simp

theorem inf_le_leftAnnihilator_singleton_add (x y : R) :
    leftAnnihilator {x} ⊓ leftAnnihilator {y} ≤ leftAnnihilator {x + y} := fun z hz => by
  simp only [mem_leftAnnihilator_singleton, mul_add, mem_leftAnnihilator_singleton.mp hz.1,
    mem_leftAnnihilator_singleton.mp hz.2, add_zero]

/-- `l(r * x)` is the preimage of `l(x)` under right multiplication by `r`. -/
theorem leftAnnihilator_singleton_mul (r x : R) :
    leftAnnihilator {r * x} = Submodule.comap (LinearMap.mulRight R r) (leftAnnihilator {x}) := by
  ext y; simp [mul_assoc]

/-- Left annihilators only grow under right multiplication: `l(x) ≤ l(x * r)`. -/
theorem leftAnnihilator_singleton_le_mul_right (x r : R) :
    leftAnnihilator {x} ≤ leftAnnihilator {x * r} := fun y hy => by
  simp only [mem_leftAnnihilator_singleton, ← mul_assoc, mem_leftAnnihilator_singleton.mp hy,
    zero_mul]

/-! ### Annihilators of elements of a module

The same notion for a general left `R`-module: `ann(m) = {r | r • m = 0}`, of which
`leftAnnihilator {x}` is the case `M = R` (`elemAnnihilator_eq_leftAnnihilator`). This is what
lets the *singular submodule* of `DartLean/Slop/Annihilators/Singular.lean` be stated for an
    arbitrary module
and not just for `R` itself. -/

section ElemAnnihilator

variable {M : Type*} [AddCommGroup M] [Module R M]

variable (R) in
/-- The annihilator `ann(m) = {r : R | r • m = 0}` of a single element of a left `R`-module,
bundled as a *left* ideal of `R`.

At `M = R` this is the left annihilator of the singleton `{m}`
(`elemAnnihilator_eq_leftAnnihilator`); the point of the separate definition is that the singular
*submodule* of a general module needs annihilators of elements that are not ring elements. -/
def elemAnnihilator (m : M) : Ideal R where
  carrier := {r : R | r • m = 0}
  zero_mem' := zero_smul R m
  add_mem' {a b} ha hb := show (a + b) • m = 0 by rw [add_smul, ha, hb, add_zero]
  smul_mem' c a ha := show (c • a) • m = 0 by rw [smul_eq_mul, mul_smul, ha, smul_zero]

@[simp] theorem mem_elemAnnihilator {m : M} {r : R} :
    r ∈ elemAnnihilator R m ↔ r • m = 0 := Iff.rfl

/-- At `M = R` the annihilator of an element is the left annihilator of the corresponding
singleton, `ann(x) = l(x) = {y | y * x = 0}`. -/
theorem elemAnnihilator_eq_leftAnnihilator (x : R) :
    elemAnnihilator R x = leftAnnihilator {x} := by
  ext y; simp

@[simp] theorem elemAnnihilator_zero : elemAnnihilator R (0 : M) = (⊤ : Ideal R) := by
  ext r; simp

@[simp] theorem elemAnnihilator_neg (m : M) :
    elemAnnihilator R (-m) = elemAnnihilator R m := by
  ext r; simp

/-- `ann(m) ⊓ ann(n) ≤ ann(m + n)`. -/
theorem inf_le_elemAnnihilator_add (m n : M) :
    elemAnnihilator R m ⊓ elemAnnihilator R n ≤ elemAnnihilator R (m + n) := fun r hr => by
  simp only [mem_elemAnnihilator, smul_add, mem_elemAnnihilator.mp hr.1,
    mem_elemAnnihilator.mp hr.2, add_zero]

/-- `ann(c • m)` is the preimage of `ann(m)` under right multiplication by `c`. -/
theorem elemAnnihilator_smul (c : R) (m : M) :
    elemAnnihilator R (c • m)
      = Submodule.comap (LinearMap.mulRight R c) (elemAnnihilator R m) := by
  ext r; simp [mul_smul]

end ElemAnnihilator

/-- The **right annihilator** `r(X) = {y : R | ∀ x ∈ X, x * y = 0}` of a subset `X ⊆ R`. It is a
*right* ideal, i.e. a submodule of `R` over `Rᵐᵒᵖ` (Mathlib's `Ideal R = Submodule R R` is the
lattice of *left* ideals, so a right ideal cannot be bundled as an `Ideal R`). -/
def rightAnnihilator (X : Set R) : Submodule Rᵐᵒᵖ R where
  carrier := {y : R | ∀ x ∈ X, x * y = 0}
  zero_mem' x _ := mul_zero x
  add_mem' {a b} ha hb x hx := by rw [mul_add, ha x hx, hb x hx, add_zero]
  smul_mem' c a ha x hx := by
    rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, ha x hx, zero_mul]

@[simp] theorem mem_rightAnnihilator {X : Set R} {y : R} :
    y ∈ rightAnnihilator X ↔ ∀ x ∈ X, x * y = 0 := Iff.rfl

theorem coe_rightAnnihilator (X : Set R) :
    (rightAnnihilator X : Set R) = {y : R | ∀ x ∈ X, x * y = 0} := rfl

theorem mem_rightAnnihilator_singleton {x y : R} :
    y ∈ rightAnnihilator {x} ↔ x * y = 0 := by simp

theorem rightAnnihilator_antitone : Antitone (rightAnnihilator (R := R)) :=
  fun _ _ hXY _ hr x hx => hr x (hXY hx)

/-- Left and right annihilators are exchanged by passing to the opposite ring: only one of the
two is really a separate definition. -/
theorem op_mem_leftAnnihilator_op_image {X : Set R} {y : R} :
    MulOpposite.op y ∈ leftAnnihilator (MulOpposite.op '' X) ↔ y ∈ rightAnnihilator X := by
  simp [MulOpposite.op_eq_zero_iff, ← MulOpposite.op_mul]

theorem subset_leftAnnihilator_rightAnnihilator (X : Set R) :
    X ⊆ (leftAnnihilator (rightAnnihilator X : Set R) : Set R) :=
  fun _x hx _y hy => hy _ hx

theorem subset_rightAnnihilator_leftAnnihilator (X : Set R) :
    X ⊆ (rightAnnihilator (leftAnnihilator X : Set R) : Set R) :=
  fun _x hx _y hy => hy _ hx

/-- The one case Mathlib already covers: the left annihilator of a *left* ideal is
`Submodule.annihilator` (`= Module.annihilator R I`), because the left action of `R` on itself
is left multiplication. -/
theorem leftAnnihilator_eq_annihilator (I : Ideal R) : leftAnnihilator (I : Set R) = I.annihilator
    := by
  ext r; simp [Submodule.mem_annihilator]

/-- A ring isomorphism carries left annihilators to left annihilators. -/
theorem map_leftAnnihilator {S : Type*} [Ring S] (φ : R ≃+* S) (X : Set R) :
    Ideal.map (φ : R →+* S) (leftAnnihilator X) = leftAnnihilator (φ '' X) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    rintro r hr _ ⟨x, hx, rfl⟩
    rw [RingHom.coe_coe, ← map_mul, hr x hx, map_zero]
  · intro s hs
    have hr : φ.symm s ∈ leftAnnihilator X := fun x hx => by
      have h2 : φ.symm (s * φ x) = 0 := by rw [hs (φ x) ⟨x, hx, rfl⟩, map_zero]
      simpa using h2
    simpa using Ideal.mem_map_of_mem (φ : R →+* S) hr

/-- Contravariant form of `map_leftAnnihilator`: the order isomorphism of ideal lattices induced
by a ring isomorphism carries left annihilators to left annihilators. -/
theorem comap_leftAnnihilator {S : Type*} [Ring S] (φ : R ≃+* S) (X : Set S) :
    φ.idealComapOrderIso (leftAnnihilator X) = leftAnnihilator (φ.symm '' X) := by
  ext r
  simp only [RingEquiv.idealComapOrderIso, RelIso.coe_fn_mk, mem_leftAnnihilator, Set.mem_image,
    forall_exists_index, and_imp]
  refine ⟨fun h _ x hx hxr => hxr ▸ ?_, fun h x hx => ?_⟩
  · apply φ.injective
    calc
      φ (r * φ.symm x) = φ r * φ (φ.symm x) := by rw [map_mul]
      _ = ((φ : R →+* S) r) * x := by
        simp only [RingHom.coe_coe, φ.apply_symm_apply]
      _ = 0 := h x hx
      _ = φ 0 := by simp only [map_zero]
  · have := h (φ.symm x) x hx rfl
    have : φ (r * φ.symm x) = 0 := by rw [this, map_zero]
    rwa [map_mul, φ.apply_symm_apply] at this

/-- The right annihilator `r(I) = {x | ∀ j ∈ I, j * x = 0}` of a **two-sided** ideal `I`,
bundled as a *left* ideal of `R`. Two-sidedness of `I` is exactly what makes `r(I)` closed
under left multiplication: `j * (c * x) = (j * c) * x` with `j * c ∈ I`.

It has the same underlying set as `rightAnnihilator (I : Set R)`
(`coe_rightAnnihilatorIdeal`); the point of the separate bundling is that many statements — e.g.
`rightAnnihilatorIdeal_jacobson_le_socle` — compare `r(I)` with other *left* ideals. -/
def rightAnnihilatorIdeal (I : Ideal R) [I.IsTwoSided] : Ideal R where
  carrier := {x : R | ∀ j ∈ I, j * x = 0}
  zero_mem' j _ := mul_zero j
  add_mem' {u v} hu hv j hj := by rw [mul_add, hu j hj, hv j hj, add_zero]
  smul_mem' c x hx j hj := by
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (j * c) (I.mul_mem_right c hj)

@[simp] theorem mem_rightAnnihilatorIdeal {I : Ideal R} [I.IsTwoSided] {x : R} :
    x ∈ rightAnnihilatorIdeal I ↔ ∀ j ∈ I, j * x = 0 := Iff.rfl

theorem coe_rightAnnihilatorIdeal (I : Ideal R) [I.IsTwoSided] :
    (rightAnnihilatorIdeal I : Set R) = (rightAnnihilator (I : Set R) : Set R) := rfl

/-- **The left annihilator of `1 - e` for an idempotent `e` is `R e`.**  (And dually, by
substituting `1 - e` for `e`, `l(e) = R(1 - e)`.)  This is the annihilator form of the Peirce
splitting `x = x e + x (1 - e)`. -/
theorem leftAnnihilator_singleton_one_sub {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) : leftAnnihilator {(1 : R) - e} = Ideal.span {e} := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_leftAnnihilator_singleton, mul_sub, mul_one, sub_eq_zero] at hx
    exact Ideal.mem_span_singleton'.mpr ⟨x, hx.symm⟩
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mem_leftAnnihilator_singleton, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]

/-! ### Annihilators and subrings

Left/right annihilators computed *inside* a subring `S ≤ R` are not the trace on `S` of
annihilators computed in `R` of an arbitrary `S`-generating-set-extended-to-`R` — a subring's own
right ideals need not extend canonically to right ideals of `R`. What *does* hold, and is all
that's needed for `MP3` (subrings) of `PROP_000089`/`PROP_000090` (ACC/DCC annihilator), are two
narrower facts about the *same* generating set `X ⊆ S`, both immediate from associativity and
`S.subtype` being an injective ring hom. -/

/-- The left annihilator of `X : Set S`, computed intrinsically in `S`, is exactly the preimage
under `S.subtype` of the left annihilator (computed in `R`) of `X`'s image in `R` — i.e.
`l_S(X) = S ∩ l_R(X)`, since multiplication of elements of `S` agrees whether computed in `S` or
in `R`. -/
theorem Subring.preimage_leftAnnihilator {R : Type*} [Ring R] (S : Subring R) (X : Set S) :
    S.subtype ⁻¹' (leftAnnihilator (S.subtype '' X) : Set R) = (leftAnnihilator X : Set S) := by
  ext a
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_leftAnnihilator, Set.forall_mem_image]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← map_mul, ← map_zero S.subtype, S.subtype_injective.eq_iff]

/-- If `X : Set S` generates the (intrinsic, `S`-computed) left annihilator `l_S(X)`, then `X`'s
image in `R` lies in the *right* annihilator (computed in `R`) of `l_S(X)`'s image in `R`: for
`x ∈ X` and `a ∈ l_S(X)`, `a * x = 0` in `S` by definition, hence `(S.subtype a) * (S.subtype x)
= S.subtype (a * x) = 0` in `R`. This is the one-line "index-chasing" fact that lets `MP3`'s
subring argument bridge from a generating set of an `S`-annihilator to an `R`-annihilator of its
image. -/
theorem Subring.image_subset_rightAnnihilator_image_leftAnnihilator {R : Type*} [Ring R]
    (S : Subring R) (X : Set S) :
    S.subtype '' X ⊆ (rightAnnihilator (S.subtype '' (leftAnnihilator X : Set S)) : Set R) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩
  rw [← map_mul, ← map_zero S.subtype, S.subtype_injective.eq_iff]
  exact ha x hx

/-! ### Nilpotence transfer through left annihilators -/

section NilpotentTransfer

variable {R : Type*} [Ring R]

/-- If `I` is nilpotent and `K` kills `l(I)` on the left, then `K` is nilpotent (induction:
`Kᵐ Iᵖ = 0` for `m + p = N`). -/
theorem isNilpotent_of_mul_leftAnnihilator {I K : Ideal R} [K.IsTwoSided] (hI : IsNilpotent I)
    (hK : ∀ k ∈ K, ∀ x : R, (∀ z ∈ I, x * z = 0) → k * x = 0) : IsNilpotent K := by
  obtain ⟨N, hN⟩ := hI
  have key : ∀ m p : ℕ, m + p = N → ∀ x ∈ K ^ m, ∀ z ∈ I ^ p, x * z = 0 := by
    intro m
    induction m with
    | zero =>
      intro p hp x _ z hz
      rw [zero_add] at hp
      subst hp
      rw [hN, Submodule.zero_eq_bot, Submodule.mem_bot] at hz
      rw [hz, mul_zero]
    | succ m ih =>
      intro p hp x hx z hz
      rw [Ideal.IsTwoSided.pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro k hk y hy
        rw [mul_assoc]
        refine hK k hk _ fun w hw => ?_
        rw [mul_assoc]
        apply ih (p + 1) (by omega) y hy
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul hz hw
      · intro a b ha hb
        rw [add_mul, ha, hb, add_zero]
  refine ⟨N, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro x hx
  have := key N 0 (add_zero N) x hx 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
  rw [mul_one] at this
  rw [this]
  exact zero_mem _

end NilpotentTransfer

end DartLean
