/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.RingProperties.P67.Def
public import Mathlib.RingTheory.Bezout
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

/-!
# Metaproperties of `P67` (Bezout)

DART records positive `METAPROP_000002` (matrix rings), `_000004` (quotients), `_000005`
    (finite
products) and `_000006` (arbitrary products) for `PROP_000067`; `METAPROP_000001` (Morita) is
**not recorded at all** for this property (no `has_metaproperty` row).

**`M₂(ℤ[√-5])` is not Bézout.**  `M₂` of a Dedekind domain is *not* Bézout in general; see the
`MP1`/`MP7`/`MP8` sections at the foot of this file.  This is backed
by the Lean theorem `matrix_isBezout_iff` (`Mₙ(R)` is left Bézout **iff** every f.g.
    `R`-submodule
of `Rⁿ` is `n`-generated) — and `A ⊕ 𝔭 ⊆ A²` is *not* `2`-generated for a non-principal `𝔭`.
**A correct witness**: the first Weyl algebra `A₁(k)`, `char k = 0`
(McConnell–Robson 7.11.7/7.11.8), so `MP1`/`MP7`/`MP8` for `PROP_000067` are **REFUTED**
— see the section at the foot of this file. None of this affects `MP2_P67` below, which is
proved outright.

* `MP6_P67` is proved directly, from general (any `Semiring`, not just
  `CommRing`) facts about `IsBezout` that generalize Mathlib's `CommRing`-only
  `Function.Surjective.isBezout` / `IsBezout.iff_span_pair_isPrincipal`
  (`Mathlib/RingTheory/Bezout.lean`) — the same generalization `P67/Def.lean` already
    made for
  `IsBezout.of_bijective`.
* `MP5_P67` is the free bridge from `MP6_P67` (`MP5_of_MP6`).
* `MP2_P67` (matrix rings) is proved via `IsBezout.matrix`, reproving DART's citation
  (`CITE_000585` → Warfield, *Bezout rings and serial rings*, Comm. Algebra 7 (1979) 533–545,
  Lemma 1; the proof here is independent). The
  two-sided correspondence `TwoSidedIdeal.orderIsoMatrix` does not apply to the one-sided
    `Ideal`
  that `IsBezout` uses, so the two ingredients are developed here:
  `IsBezout.exists_generating_family_pi` (over a left Bézout ring every f.g. submodule of
    `Rⁿ` is
  `n`-generated) and `mem_matrix_span_singleton_iff` (`C ∈ Mₙ(R) ∙ A ↔` every row of `C`
    lies in the
  `R`-row-span of `A`). Notably **no Hermite / elementary-divisor hypothesis is needed**: the
  induction never performs an invertible row operation, it only swaps one generating
    family for
  another. (This matters: commutative Bézout ⇏ Hermite, by Gillman–Henriksen, *Some
    remarks about
  elementary divisor rings*, Trans. Amer. Math. Soc. **82** (1956) 362–365.)
-/

@[expose] public section



universe u

namespace DartLean

section BezoutGeneral

/-- **Generalization of `Function.Surjective.isBezout` to any `Semiring`** (Mathlib's version,
`Mathlib/RingTheory/Bezout.lean`, needs `CommRing` throughout since it goes via `gcd`). A
    surjective
image of a (one-sided) Bézout semiring is again Bézout: lift a finite generating set of a
    f.g. ideal
of the target along the surjection, combine the lifts into a single generator in the
    source (`R` is
Bézout), and push forward. -/
theorem IsBezout.of_surjective {R : Type*} {S : Type*} [Semiring R] [Semiring S] [IsBezout R]
    (f : R →+* S) (hf : Function.Surjective f) : IsBezout S where
  isPrincipal_of_FG J hJ := by
    classical
    obtain ⟨s, hs⟩ := hJ
    set g : S → R := Function.surjInv hf with hgdef
    have hg : ∀ x, f (g x) = x := fun x => Function.surjInv_eq hf x
    set s' : Finset R := s.image g with hs'def
    obtain ⟨y, hy⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (s' : Set R)) ⟨s', rfl⟩
    refine ⟨f y, ?_⟩
    have hmap : Ideal.map f (Ideal.span (s' : Set R)) = J := by
      rw [Ideal.map_span, hs'def, Finset.coe_image, ← Set.image_comp]
      have : f ∘ g = id := funext hg
      rw [this, Set.image_id, ← hs]
    rw [← hmap, hy, Ideal.map_span, Set.image_singleton]

/-- **Generalization of `IsBezout.iff_span_pair_isPrincipal` to any `Semiring`**
    (Mathlib's version
needs `CommRing` for the same reason). It suffices to check every 2-generator ideal is
    principal;
the general case follows by `Submodule.fg_induction` (itself already stated for any
    `Semiring`). -/
theorem IsBezout.of_span_pair_isPrincipal {R : Type*} [Semiring R]
    (H : ∀ x y : R, (Ideal.span {x, y} : Ideal R).IsPrincipal) : IsBezout R where
  isPrincipal_of_FG := by
    apply Submodule.fg_induction
    · exact fun _ => ⟨⟨_, rfl⟩⟩
    · rintro _ _ _ _ ⟨⟨x, rfl⟩⟩ ⟨⟨y, rfl⟩⟩
      rw [← Submodule.span_insert]
      exact H _ _

end BezoutGeneral

/-- **`MP6` for `P67` (Bezout is stable under arbitrary products).** Combine two elements
`a b : ∀ i, R i` coordinatewise: in each `R i`, `IsBezout.span_pair_isPrincipal` gives a
    generator
`c i` of `span {a i, b i}`, and pointwise membership in a singleton/pair span (`a ∈ span {x} ↔
∃ r, r * x = a`, general for any `Semiring`) is exactly coordinatewise membership for `∀
    i, R i`, so
the coordinatewise generators assemble into a single generator `c` of `span {a, b}`. -/
@[dart_metaproperty]
theorem MP6_P67 : MP6 P67 := by
  dsimp [MP6, P67]
  intro ι _ R _ h
  refine IsBezout.of_span_pair_isPrincipal ?_
  intro a b
  classical
  have hgen : ∀ i, ∃ c : R i, Ideal.span ({a i, b i} : Set (R i)) = Ideal.span {c} := by
    intro i
    have := @h i
    obtain ⟨c, hc⟩ := IsBezout.span_pair_isPrincipal (a i) (b i)
    exact ⟨c, hc⟩
  choose c hc using hgen
  refine ⟨c, ?_⟩
  ext x
  simp only [Ideal.mem_span_pair, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨p, q, rfl⟩
    have hcoord : ∀ i, ∃ r : R i, r * c i = p i * a i + q i * b i := by
      intro i
      have hmem : p i * a i + q i * b i ∈ Ideal.span ({a i, b i} : Set (R i)) :=
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      rw [hc i, Ideal.mem_span_singleton'] at hmem
      exact hmem
    choose r hr using hcoord
    exact ⟨r, funext hr⟩
  · rintro ⟨r, rfl⟩
    have hcoord : ∀ i, ∃ p q : R i, p * a i + q * b i = r i * c i := by
      intro i
      have hmem : r i * c i ∈ Ideal.span ({a i, b i} : Set (R i)) := by
        rw [hc i]; exact Ideal.mem_span_singleton'.mpr ⟨r i, rfl⟩
      rw [Ideal.mem_span_pair] at hmem
      exact hmem
    choose p q hpq using hcoord
    exact ⟨p, q, funext hpq⟩

/-- **`MP5` for `P67`, free from `MP6`.** -/
@[dart_metaproperty]
theorem MP5_P67 : MP5 P67 := MP5_of_MP6 MP6_P67

section MatrixBezout

variable {R : Type*} [Ring R]

/-- Inserting a `0` in front, `(Fin n → R) →ₗ[R] (Fin (n + 1) → R)`; the linear
    isomorphism onto
the kernel of the projection to coordinate `0`. -/
def consZeroₗ (n : ℕ) (R : Type*) [Ring R] : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun x := Fin.cons 0 x
  map_add' x y := by funext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c x := by funext i; refine Fin.cases ?_ ?_ i <;> simp

@[simp]
theorem consZeroₗ_apply (n : ℕ) (x : Fin n → R) : consZeroₗ n R x = Fin.cons 0 x := rfl

/-- **Over a left Bézout ring, every finitely generated submodule of `Rⁿ` is generated by
    (at most)
`n` elements.** This is the module-theoretic core of Warfield's Lemma 1, and it needs *no*
Hermite/elementary-divisor hypothesis: the induction never performs an invertible row
    operation, it
only replaces a generating family by another generating family of the same submodule.

Induction on `n`. Let `π : Rⁿ⁺¹ → R` be the projection to coordinate `0`. The image
    `π(N)` is a
finitely generated *left ideal*, hence principal, `π(N) = R·d`; pick `w ∈ N` with `π w =
    d`. Writing
`π (vᵢ) = rᵢ * d` for a finite generating family `v` of `N`, the elements `uᵢ := vᵢ - rᵢ
    • w` lie in
`ker π ≅ Rⁿ`, and `vᵢ = uᵢ + rᵢ • w` gives `N = R·w + span {uᵢ}`. The span of the `uᵢ` is a
finitely generated submodule of `Rⁿ`, so by induction it has `n` generators; adjoining
    `w` gives
`n + 1` generators of `N`. -/
theorem IsBezout.exists_generating_family_pi [IsBezout R] :
    ∀ (n : ℕ) (N : Submodule R (Fin n → R)), N.FG →
      ∃ g : Fin n → (Fin n → R), Submodule.span R (Set.range g) = N := by
  intro n
  induction n with
  | zero =>
    intro N _
    refine ⟨Fin.elim0, ?_⟩
    rw [Set.range_eq_empty, Submodule.span_empty]
    symm
    rw [Submodule.eq_bot_iff]
    exact fun x _ => funext fun i => i.elim0
  | succ n ih =>
    intro N hN
    classical
    obtain ⟨k, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hN
    set π : (Fin (n + 1) → R) →ₗ[R] R := LinearMap.proj 0 with hπ
    obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (N.map π) (hN.map π)).principal
    have hdmem : d ∈ N.map π := by rw [hd]; exact Submodule.mem_span_singleton_self d
    obtain ⟨w, hwN, hw⟩ := hdmem
    have hvN : ∀ i, v i ∈ N := fun i => hv ▸ Submodule.subset_span ⟨i, rfl⟩
    have hr : ∀ i, ∃ r : R, r * d = π (v i) := by
      intro i
      have hmem : π (v i) ∈ N.map π := Submodule.mem_map_of_mem (hvN i)
      rw [hd, Submodule.mem_span_singleton] at hmem
      obtain ⟨r, hr⟩ := hmem
      exact ⟨r, by simpa [smul_eq_mul] using hr⟩
    choose r hrv using hr
    set u : Fin k → (Fin (n + 1) → R) := fun i => v i - r i • w with hu
    have huN : ∀ i, u i ∈ N :=
      fun i => Submodule.sub_mem _ (hvN i) (Submodule.smul_mem _ _ hwN)
    have hu0 : ∀ i, u i 0 = 0 := by
      intro i
      have hπu : π (u i) = 0 := by
        simp only [hu, map_sub, map_smul, hw, smul_eq_mul, hrv i, sub_self]
      simpa [hπ] using hπu
    -- the `uᵢ`, viewed in `Rⁿ` after dropping the (zero) `0`th coordinate
    obtain ⟨g₀, hg₀⟩ := ih (Submodule.span R (Set.range fun i => Fin.tail (u i)))
      (Submodule.fg_span (Set.finite_range _))
    have he : ∀ i, consZeroₗ n R (Fin.tail (u i)) = u i := by
      intro i
      have h := Fin.cons_self_tail (u i)
      rw [hu0 i] at h
      exact h
    refine ⟨Fin.cons w fun i => consZeroₗ n R (g₀ i), ?_⟩
    have hmap : Submodule.span R (Set.range fun i => consZeroₗ n R (g₀ i))
        = Submodule.span R (Set.range u) := by
      have h1 : (Set.range fun i => consZeroₗ n R (g₀ i)) = consZeroₗ n R '' Set.range g₀
        := by
        rw [← Set.range_comp]; rfl
      have h2 : (Set.range fun i => consZeroₗ n R (Fin.tail (u i)))
          = consZeroₗ n R '' Set.range fun i => Fin.tail (u i) := by
        rw [← Set.range_comp]; rfl
      have h3 : (Set.range fun i => consZeroₗ n R (Fin.tail (u i))) = Set.range u :=
        congrArg Set.range (funext he)
      rw [h1, Submodule.span_image, hg₀, ← Submodule.span_image, ← h2, h3]
    rw [Fin.range_cons, Submodule.span_insert, hmap]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hwN
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact huN i
    · rw [← hv, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hvi : v i = u i + r i • w := by simp [hu]
      rw [SetLike.mem_coe, hvi]
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
        (Submodule.mem_sup_left (Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self w)))

/-- `IsBezout.exists_generating_family_pi` packaged with the `n` generators assembled
    into the rows
of a single `n × n` matrix. -/
theorem IsBezout.exists_generating_matrix [IsBezout R] (n : ℕ) (N : Submodule R (Fin n → R))
    (hN : N.FG) : ∃ A : Matrix (Fin n) (Fin n) R, Submodule.span R (Set.range A) = N := by
  obtain ⟨g, hg⟩ := IsBezout.exists_generating_family_pi n N hN
  exact ⟨Matrix.of g, hg⟩

/-- Row `i` of a matrix product is the corresponding `R`-linear combination of the rows of the
right factor. -/
theorem Matrix.row_mul {n : ℕ} (X A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (X * A) i = ∑ j, X i j • A j := by
  funext m
  simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]

/-- **The one-sided ideal/row-space correspondence.** `C` lies in the principal *left* ideal
generated by `A` in `Mₙ(R)` exactly when every row of `C` lies in the `R`-span of the
    rows of `A`.
(Mathlib only has the analogous statement for *two-sided* ideals,
    `TwoSidedIdeal.orderIsoMatrix`.)
-/
theorem mem_matrix_span_singleton_iff {n : ℕ} (A C : Matrix (Fin n) (Fin n) R) :
    C ∈ Submodule.span (Matrix (Fin n) (Fin n) R) {A} ↔
      ∀ i, C i ∈ Submodule.span R (Set.range A) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨X, rfl⟩ i
    rw [smul_eq_mul, Matrix.row_mul]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j, rfl⟩)
  · intro h
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun (R := R)).mp (h i)
    refine ⟨Matrix.of fun i j => c i j, ?_⟩
    rw [smul_eq_mul]
    funext i
    rw [Matrix.row_mul]
    exact hc i

/-- **Matrix rings over a (left) Bézout ring are (left) Bézout** — Warfield, *Bezout rings and
serial rings*, Comm. Algebra **7** (1979), Lemma 1, which is DART's `CITE_000585` for
`METAPROP_000002` of `PROP_000067`.

A finitely generated left ideal `J` of `Mₙ(R)`, generated by `B₁, …, B_k`, corresponds to the
`R`-submodule `N ⊆ Rⁿ` spanned by all the rows of all the `Bⱼ`. By
`IsBezout.exists_generating_family_pi`, `N` is spanned by `n` vectors, i.e. by the rows
    of a single
matrix `A`, and `mem_matrix_span_singleton_iff` turns "same row space" into `J = span {A}`. -/
theorem IsBezout.matrix [IsBezout R] (n : ℕ) : IsBezout (Matrix (Fin n) (Fin n) R) where
  isPrincipal_of_FG J hJ := by
    classical
    obtain ⟨k, B, hB⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
    obtain ⟨A, hA⟩ := IsBezout.exists_generating_matrix (R := R) n
      (Submodule.span R (Set.range fun p : Fin k × Fin n => B p.1 p.2))
      (Submodule.fg_span (Set.finite_range _))
    refine ⟨A, le_antisymm ?_ ?_⟩
    · rw [← hB, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, mem_matrix_span_singleton_iff]
      intro i
      rw [hA]
      exact Submodule.subset_span ⟨(j, i), rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have hrow : ∀ i, A i ∈ Submodule.span R (Set.range fun p : Fin k × Fin n => B p.1
        p.2) := by
        intro i
        rw [← hA]
        exact Submodule.subset_span ⟨i, rfl⟩
      choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun (R := R)).mp
        (hrow i)
      have hsum : A = ∑ j : Fin k, (Matrix.of fun i m => c i (j, m)) * B j := by
        funext i m
        rw [Matrix.sum_apply]
        have hmul : ∀ j : Fin k, ((Matrix.of fun i m => c i (j, m)) * B j) i m
            = ∑ l, c i (j, l) * B j l m := fun j => Matrix.mul_apply
        simp only [hmul]
        have hci : ∑ p : Fin k × Fin n, c i p * B p.1 p.2 m = A i m := by
          have h := congrFun (hc i) m
          simpa [Finset.sum_apply, smul_eq_mul] using h
        rw [← hci, Fintype.sum_prod_type]
      rw [SetLike.mem_coe, hsum]
      exact Submodule.sum_mem _ fun j _ =>
        Ideal.mul_mem_left _ _ (hB ▸ Submodule.subset_span ⟨j, rfl⟩)

end MatrixBezout

/-- **`MP2` for `P67` (Bezout passes to matrix rings).** DART cites Warfield 1979, Lemma 1
(`CITE_000585`); `IsBezout.matrix` above is a self-contained proof of it. Note `0 < n` is not
needed: `M₀(R)` is the zero ring, which is (vacuously) Bézout. -/
@[dart_metaproperty]
theorem MP2_P67 : MP2 P67 := by
  dsimp [MP2, P67]
  intro R _ n _ h
  exact IsBezout.matrix n

/-- **A localization of a Bézout ring is Bézout.**  The reusable half of `MP9_P67`,
    kept separate
because `P68` (Bézout *domain*) needs exactly this statement too.

The argument is the "every finitely generated ideal of `S⁻¹R` is extended from a finitely generated
ideal of `R`" principle, in the smallest case that matters: by
`IsBezout.iff_span_pair_isPrincipal` it suffices to make `span {x, y}` principal for `x y
    : S⁻¹R`.
Write `x · f(s) = f(a)` and `y · f(t) = f(b)` (`IsLocalization.surj`); since `f(s)`,
    `f(t)` are
units, `span {x, y} = f_* (span {a, b})`.  Bézout-ness of `R` makes `span {a, b} = span
    {c}`, and
extension of a principal ideal is principal (`Ideal.map_span`), so `span {x, y} = span {f c}`.

Classical: Bourbaki, *Commutative Algebra*, Ch. VII §1 (Bézout rings are stable under
    localization
and quotients); the finitely-generated-ideals-extend principle is Stacks
[02C7](https://stacks.math.columbia.edu/tag/02C7). -/
theorem IsBezout.of_localization {R : Type u} [CommRing R] [IsBezout R] (S : Submonoid R) :
    IsBezout (Localization S) := by
  classical
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  set f := algebraMap R (Localization S) with hfdef
  obtain ⟨⟨a, s⟩, hxa⟩ := IsLocalization.surj S x
  obtain ⟨⟨b, t⟩, hyb⟩ := IsLocalization.surj S y
  obtain ⟨us, hus⟩ := (IsLocalization.map_units (Localization S) s).exists_left_inv
  obtain ⟨ut, hut⟩ := (IsLocalization.map_units (Localization S) t).exists_left_inv
  obtain ⟨c, hc⟩ := (IsBezout.iff_span_pair_isPrincipal.mp ‹IsBezout R› a b).principal
  -- `x` and `y` are `f a`, `f b` up to the units `f s`, `f t`.
  have hx : x = f a * us := by
    rw [← hxa, mul_assoc, mul_comm (f (s : R)) us, hus, mul_one]
  have hy : y = f b * ut := by
    rw [← hyb, mul_assoc, mul_comm (f (t : R)) ut, hut, mul_one]
  have hmem : ∀ z ∈ ({a, b} : Set R), z ∈ Ideal.span ({a, b} : Set R) := fun z hz =>
    Ideal.subset_span hz
  have key : Ideal.span {x, y} = Ideal.map f (Ideal.span ({a, b} : Set R)) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.map_le_iff_le_comap.mpr
      (Ideal.span_le.mpr ?_))
    · rintro z (rfl | rfl)
      · exact hx ▸ Ideal.mul_mem_right _ _
          (Ideal.mem_map_of_mem f (hmem a (by simp)))
      · exact hy ▸ Ideal.mul_mem_right _ _
          (Ideal.mem_map_of_mem f (hmem b (by simp)))
    · rintro z (rfl | rfl)
      · change f z ∈ Ideal.span {x, y}
        exact hxa ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · change f z ∈ Ideal.span {x, y}
        exact hyb ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  exact ⟨f c, by rw [key, hc, Ideal.map_span, Set.image_singleton]⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000067`).

Immediate from `IsBezout.of_localization` above.  `MP9`'s `Nontrivial (Localization S)` side
condition is not used — the zero ring is Bézout, every ideal being `⊥ = span {0}`. -/
@[dart_metaproperty]
theorem MP9_P67 : MP9 P67 := by
  dsimp [MP9, P67, RingProperty.left]
  intro R _ S _ h
  have : IsBezout R := h
  exact IsBezout.of_localization S

/-! ### A ring with `_R R ≅ _R R ⊕ _R R` is left Bézout

The engine behind the `MP10` refutation `not_MP10_P67` (`P67/MetaRefutations.lean`) and a
reusable observation in its own right:
a ring that contains a `2 × 2` system of "matrix-unit halves" — `πᵢ ιⱼ = δᵢⱼ`, i.e. `_R R` has
`_R R ⊕ _R R` as a direct summand — is **left Bézout on the nose**, with an explicit
    generator.
No fullness, no idempotent-lifting, no Noetherian hypothesis. -/

/-- **If `R` contains `ι₁, ι₂, π₁, π₂` with `πᵢ ιⱼ = δᵢⱼ`, then `R` is left Bézout**, and the
generator of `Ra + Rb` can be taken to be `ι₁ a + ι₂ b`.

Indeed `ι₁ a + ι₂ b ∈ Ra + Rb` trivially, and conversely `π₁ (ι₁ a + ι₂ b) = a`,
`π₂ (ι₁ a + ι₂ b) = b`, so `Ra + Rb ⊆ R (ι₁ a + ι₂ b)`.  The remaining reduction from
    arbitrary
f.g. left ideals to two generators is `IsBezout.of_span_pair_isPrincipal` above.

The hypotheses say exactly that `r ↦ (r ι₁, r ι₂)` splits `_R R ⊕ _R R` off `_R R`; they
    hold in
`End_A(M)` for **any** module with `M ≅ M ⊕ M` (take the two inclusions and projections
    of a fixed
isomorphism), and in any Leavitt-type ring `R ≅ M₂(R)`.  Note that no such `R` is left
    Noetherian
(left Noetherian rings have IBN), and none is a domain (`ι₁π₁`, `ι₂π₂` are nonzero orthogonal
idempotents) — which is why this engine settles `P67` but **not** `P65`/`P66`/`P68`. -/
theorem IsBezout.of_splitting_pair {R : Type*} [Semiring R] (ι₁ ι₂ π₁ π₂ : R)
    (h₁₁ : π₁ * ι₁ = 1) (h₂₂ : π₂ * ι₂ = 1) (h₁₂ : π₁ * ι₂ = 0) (h₂₁ : π₂ * ι₁ = 0) :
    IsBezout R := by
  apply IsBezout.of_span_pair_isPrincipal
  intro x y
  refine ⟨⟨ι₁ * x + ι₂ * y, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Submodule.mem_span_singleton.mpr ⟨π₁, ?_⟩,
      Submodule.mem_span_singleton.mpr ⟨π₂, ?_⟩⟩
    · simp only [smul_eq_mul, mul_add, ← mul_assoc, h₁₁, h₁₂, one_mul, zero_mul, add_zero]
    · simp only [smul_eq_mul, mul_add, ← mul_assoc, h₂₂, h₂₁, one_mul, zero_mul, zero_add]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-! ### `MP1` / `MP7` / `MP8` — **REFUTED.**

**`MP7`:** a *cheaper, non-full* witness: `End_C(C^ℕ)` (`C = ULift R64`) is left Bézout
    since it
is `≅` its own square, and its corner at the `0`-th coordinate projection is `≅ C`.
**`MP8` formalized:** `not_MP8_P67` in `P67/MetaRefutations.lean`, with the Weyl-algebra
    witness below
(`M₂(A₁)` left Bézout: `DartLean/Slop/Rings/R66/MatrixPrincipal.lean`).

DART-unrecorded (`METAPROP_000001`/`_000007`/`_000008` have no record for `PROP_000067`).
See the note on `M₂(ℤ[√-5])` further down
before proposing any commutative candidate.

**Witness: the first Weyl algebra `A := A₁(k) = k[x][y; d/dx]`, `char k = 0`.**  Source:
McConnell & Robson, *Noncommutative Noetherian Rings*, Graduate Studies in Mathematics 30, AMS
    (2001),
**§7.11, p. 293** — which states the counterexample outright:

* **7.11.3(ii)**: `A₁(k)` is a *simple Dedekind domain* in their sense, i.e. `S = R[x;
    δ]` with
  `R = k[x]` a commutative Dedekind domain (indeed a PID) and `S` simple.
* **7.11.6**: for such `S`, a f.g. torsion-free module is `≅ I` (a right ideal) or
  `≅ Sⁿ ⊕ AS` with `A ⊴ R`; when `R` is a PID and the module is not uniform it is **free**.
* **7.11.7**: *"If `R` is a principal ideal domain and `S` is simple then `Mₙ(S)` is a prime
  principal ideal ring for each `n ≥ 2`."*  Proof (three lines, all of it): under the Morita
  equivalence an *essential* right ideal `E ≤ Mₙ(S)` corresponds to an essential submodule
  `M ≤ Sⁿ`; `M` is not uniform for `n ≥ 2`, so `M ≅ Sⁿ` by 7.11.6, so `E ≅ Mₙ(S)` is cyclic;
  and every right ideal is a direct summand of an essential one, hence also cyclic.
* **7.11.8**: *"The right ideal `I` of `A₁(k)` generated by `x²` and `1 + xy` is not principal."*

So `M₂(A)` is a principal ideal ring — a fortiori Bézout — while `A` is Noetherian and has a
f.g. non-principal right ideal, hence is **not** Bézout.  `M₂(A)` is Morita equivalent to `A`
(`IsMoritaEquivalent.matrix`) and `E₁₁ ∈ M₂(A)` is a full idempotent with corner `≅ A`, so
`MP1`, `MP8` and (since `MP7 ⟹ MP8`) `MP7` are all false for `PROP_000067`, and the same
witness settles `PROP_000066` (`P66/Meta.lean`).  `A₁(k) ≅ A₁(k)ᵒᵖ` via the transpose
anti-automorphism (`x ↦ x`, `y ↦ -y`), so the left/right convention is immaterial.
This is DART's own `RING_000066`, which carries no `PROP_000066`/`PROP_000067` row.

**Consistency check against `matrix_isBezout_iff` (below).**  The criterion demands that every
f.g. `A`-submodule of `A²` be `2`-generated.  It holds here: `A` is a hereditary Noetherian
domain, so such a submodule is f.g. projective of uniform dimension `≤ 2`; dimension `2`
    gives a
free module of rank `2` (7.11.6), dimension `1` gives a right ideal, and *every* right
    ideal of
`Aₙ(k)` is `2`-generated (Stafford 1978; McConnell–Robson 6.8.3 remark, p. 223).  This is
    exactly
the "noncommutative or non-domain" shape the `⋀²` obstruction below predicted.

**Provenance of the literature claim.**  Abrams–Mantese–Tonolo, *Leavitt path algebras are
Bézout*, arXiv:1605.08317, Remark 20, asserts the Bézout property is not a Morita
    invariant and
cites (crediting L. Small) **Warfield**, Comm. Algebra 7 (1979) 533–545, p. 536, and
    **Robson**,
Proc. LMS (3) 17 (1967) 617–628, p. 625.  Both are now held and were read:

* Warfield p. 536 contains **no** counterexample — only the remark *"a difficulty in this theorem
  is that we cannot conclude that because `Mₙ(D)` is a right Bezout ring, that `D` itself is"*,
  the positive semilocal case, and the Morita dictionary (`End(P_R)` is right Bézout iff every
  f.g. `R`-submodule of `P` is an epimorphic image of `P`).
* Robson p. 625 **does** hold one, as a one-sentence remark after Cor. 4.7: *"Swan has pointed out
  that the ring `A` of [Swan, Ann. of Math. 76 (1962) 55–61, p. 57] is an integral domain
    which is
  not a pri-domain, and yet `A₂` is a prime pri-ring."*  Swan's ring is a maximal order with a
  stably free non-free right ideal; that paper is not needed, since
  McConnell–Robson's Weyl-algebra example above is a complete, self-contained substitute.
  Robson's Thm. 4.8/Cor. 4.9 (p. 625–626, due to Goldie) is the commutative half — `Fₙ` Bézout
  with `F` commutative forces `F` Bézout, via `det` — independently confirming the `⋀²`
  obstruction below.

**Not formalized.**  A Lean witness would need the Weyl
algebra plus the Dedekind-prime-ring module theory of McConnell–Robson §5.7/§7.11 — a
    `RING_`-scale
project, not a metaproperty task.

**Why `M₂(ℤ[√-5])` does not work.**  Consider

```
A := ℤ[√-5]  (Dedekind, class number 2),   R := M₂(A),   e := E₁₁  (full),   eRe ≅ A,
```

One might hope that "over a Dedekind domain every f.g. torsion-free module of rank `≤ 2` is
`≤ 2`-generated (Steinitz)", making `M₂(A)` a left principal ideal ring while `A` is not even
Bézout.  **This fails.**  Steinitz says a f.g. torsion-free module of rank `r`
over a Dedekind domain is `≅ A^{r-1} ⊕ 𝔞`, which is `(r+1)`-generated; it is
    `r`-generated **iff it
is free**, i.e. iff `[𝔞] = 1`.  Indeed a surjection `A^r ↠ A^{r-1} ⊕ 𝔞` splits (the target is
projective) with kernel of rank `0` inside a torsion-free module, hence zero, so `A^r ≅
    A^{r-1}⊕𝔞`
and `𝔞` is principal.  Concretely the submodule `N := A ⊕ 𝔭 = {(a,b) : b ∈ 𝔭} ⊆ A²`, with
`𝔭 = (2, 1+√-5)`, needs **three** generators.

**This is decisive**, because of the criterion `matrix_isBezout_iff` above, which
says `Mₙ(R)` is left Bézout **iff** every f.g. `R`-submodule of `Rⁿ` is `n`-generated (`←` is
Warfield's Lemma 1, `→` is `IsBezout.exists_generating_family_pi_of_matrix`).  So
    `M₂(ℤ[√-5])` is
**not** left Bézout, and a fortiori not a left principal ideal ring.  (All three cells
    are *false*
    by
the Weyl-algebra witness above.)  The same applies verbatim to
`PROP_000066` (see `P66/Meta.lean`).

**No commutative *domain* can supply a replacement of this shape.**  If `A` is a
    commutative domain
and `M₂(A)` is Bézout, then `A` is Bézout: for a f.g. ideal `I`, the criterion `2`-generates
`N = A ⊕ I ⊆ A²`, i.e. gives `A² ↠ N`; the kernel has rank `0` and is torsion-free, hence
    `0`, so
`A² ≅ A ⊕ I`.  Then `I` is projective of rank `1` and `I ≅ ⋀²(A ⊕ I) ≅ ⋀²(A²) ≅ A`, so `I` is
principal.  (Same argument with "f.g." dropped gives it for `P66`.)  So any genuine witness is
**noncommutative, or a commutative non-domain** — and the witness that was eventually found,
`A₁(k)`, is noncommutative, as this predicted.  Robson 1967, Thm. 4.8 (p. 626, due to Goldie),
proves the same commutative statement by a determinant argument.

Note that by `MP1 ↔ MP2 ∧ MP8` with `MP2_P67` proved, the witness *had* to be a corner
failure — a ring `S` with a progenerator `P` such that every f.g. `S`-submodule of `P` is an
epimorphic image of `P` while `S` itself is not Bézout.  `S = A₁(k)`, `P = S²` is exactly
    that. -/

/-- **The conditional form of the `MP1 P67` refutation** — in the idiom of `P147`'s
`isSemisimpleRing_of_isLeftPCIRing_of_MP2` (`DartLean/Slop/RingProperties/P147/Meta.lean`).

`IsMoritaEquivalent ℤ A (Matrix (Fin 2) (Fin 2) A)` (`IsMoritaEquivalent.matrix`), so
    `MP1 P67`
would transport Bézout-ness *backwards* from `M₂(A)` to `A`.  Refuting `MP1 P67` this way
therefore needs a ring `A` that is not Bézout while `M₂(A)` is — equivalently, by
`matrix_isBezout_iff`, a non-Bézout `A` all of whose f.g. submodules of `A²` are
    `2`-generated.
By the `⋀²` argument in the section above **no commutative domain works**, so `A` must be
noncommutative or a non-domain; `ℤ[√-5]` does **not** work,
whereas the first Weyl algebra `A₁(k)` (`char k = 0`) **does** — which is why `MP1 P67` is
false.  See the section above for the McConnell–Robson references.

Together with `MP2_P67` this also gives the corresponding conditional statement for
    `MP8 P67`:
`MP1 ↔ MP2 ∧ MP8` and `MP2 P67` holds, so `¬ MP1 P67 ↔ ¬ MP8 P67`. -/
theorem isBezout_of_MP1_of_matrix (h : MP1.{u} P67) (A : Type u) [Ring A]
    (hA : IsBezout (Matrix (Fin 2) (Fin 2) A)) : IsBezout A := by
  dsimp [MP1, P67, RingProperty.left] at h
  exact h (IsMoritaEquivalent.matrix A (ι := Fin 2) ℤ).symm hA

/-! ### The converse of `IsBezout.matrix`: `Mₙ(R)` Bézout ⟹ f.g. submodules of `Rⁿ` are
`n`-generated

This is the missing half of the row-space dictionary, and it is what makes the criterion
*checkable* — see `matrix_isBezout_iff` below. -/

section MatrixBezoutConverse

variable {R : Type*} [Ring R]

/-- The matrix all of whose rows equal `v`; its row space is exactly `R ∙ v`. -/
private def constRows {n : ℕ} (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ j => v j

/-- **Converse of `IsBezout.exists_generating_family_pi`.**  If `Mₙ(R)` is left Bézout
    then every
finitely generated `R`-submodule of `Rⁿ` is generated by `n` elements.

Encode a generating family `v₁, …, v_k` of `N` as the matrices `Bⱼ` all of whose rows
    equal `vⱼ`.
The left ideal `J = Mₙ(R)·B₁ + ⋯ + Mₙ(R)·B_k` is finitely generated, hence principal, `J
    = Mₙ(R)·A`;
`mem_matrix_span_singleton_iff` says the rows of every element of `J` lie in the row span
    of `A`,
and conversely a `span_induction` over `J` shows every row of every element of `J` lies
    in `N`.
Since each `vⱼ` is a row of `Bⱼ ∈ J` and each row of `A ∈ J`, the two row spans coincide:
    `N` is
the span of the `n` rows of `A`. -/
theorem IsBezout.exists_generating_family_pi_of_matrix (n : ℕ)
    [IsBezout (Matrix (Fin n) (Fin n) R)] (N : Submodule R (Fin n → R)) (hN : N.FG) :
    ∃ g : Fin n → (Fin n → R), Submodule.span R (Set.range g) = N := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Fin.elim0, ?_⟩
    have hsub : ∀ x : Fin 0 → R, x = 0 := fun x => funext fun i => i.elim0
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact i.elim0
    · intro x _; rw [hsub x]; exact Submodule.zero_mem _
  obtain ⟨k, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hN
  set B : Fin k → Matrix (Fin n) (Fin n) R := fun j => constRows (v j) with hB
  set J : Ideal (Matrix (Fin n) (Fin n) R) := Ideal.span (Set.range B) with hJ
  have hJfg : J.FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨A, hA⟩ := (IsBezout.isPrincipal_of_FG J hJfg).principal
  have hvN : ∀ j, v j ∈ N := fun j => hv ▸ Submodule.subset_span ⟨j, rfl⟩
  -- every row of every element of `J` lies in `N`
  have hrows : ∀ C ∈ J, ∀ i, C i ∈ N := by
    intro C hC
    induction hC using Submodule.span_induction with
    | mem C hCmem => obtain ⟨j, rfl⟩ := hCmem; intro i; exact hvN j
    | zero => intro i; exact Submodule.zero_mem N
    | add x y _ _ hx hy => intro i; exact Submodule.add_mem _ (hx i) (hy i)
    | smul X C _ hC =>
        intro i
        rw [smul_eq_mul, Matrix.row_mul]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hC j)
  refine ⟨A, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hrows A (hA ▸ Submodule.mem_span_singleton_self A) i
  · rw [← hv, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hBj : B j ∈ Submodule.span (Matrix (Fin n) (Fin n) R) {A} :=
      hA ▸ Submodule.subset_span ⟨j, rfl⟩
    exact (mem_matrix_span_singleton_iff A (B j)).mp hBj ⟨0, hn⟩

/-- **The row-space criterion for `Mₙ(R)` to be left Bézout**, both directions:
`Mₙ(R)` is left Bézout **iff** every finitely generated `R`-submodule of `Rⁿ` is
    generated by `n`
elements.  (`←` is `IsBezout.matrix` — Warfield's Lemma 1; `→` is
`IsBezout.exists_generating_family_pi_of_matrix`.)

This is the practical form: it turns a question about the (noncommutative) ring `Mₙ(R)` into a
purely module-theoretic count over `R`, and it shows that `M₂(ℤ[√-5])` is not a witness —
    see the
    `MP1`/`MP8` sections. -/
theorem matrix_isBezout_iff (n : ℕ) :
    IsBezout (Matrix (Fin n) (Fin n) R) ↔
      ∀ N : Submodule R (Fin n → R), N.FG →
        ∃ g : Fin n → (Fin n → R), Submodule.span R (Set.range g) = N := by
  refine ⟨fun _ => IsBezout.exists_generating_family_pi_of_matrix n, fun H => ?_⟩
  refine ⟨fun J hJ => ?_⟩
  classical
  obtain ⟨k, B, hB⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  obtain ⟨g, hg⟩ := H (Submodule.span R (Set.range fun p : Fin k × Fin n => B p.1 p.2))
    (Submodule.fg_span (Set.finite_range _))
  set A : Matrix (Fin n) (Fin n) R := Matrix.of g with hAdef
  have hA : Submodule.span R (Set.range A) = _ := hg
  refine ⟨A, le_antisymm ?_ ?_⟩
  · rw [← hB, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_matrix_span_singleton_iff]
    intro i
    rw [hA]
    exact Submodule.subset_span ⟨(j, i), rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hrow : ∀ i, A i ∈ Submodule.span R (Set.range fun p : Fin k × Fin n => B p.1
      p.2) := by
      intro i
      rw [← hA]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun (R := R)).mp (hrow i)
    have hsum : A = ∑ j : Fin k, (Matrix.of fun i m => c i (j, m)) * B j := by
      funext i m
      rw [Matrix.sum_apply]
      have hmul : ∀ j : Fin k, ((Matrix.of fun i m => c i (j, m)) * B j) i m
          = ∑ l, c i (j, l) * B j l m := fun j => Matrix.mul_apply
      simp only [hmul]
      have hci : ∑ p : Fin k × Fin n, c i p * B p.1 p.2 m = A i m := by
        have h := congrFun (hc i) m
        simpa [Finset.sum_apply, smul_eq_mul] using h
      rw [← hci, Fintype.sum_prod_type]
    rw [SetLike.mem_coe, hsum]
    exact Submodule.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (hB ▸ Submodule.subset_span ⟨j, rfl⟩)

end MatrixBezoutConverse

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP16`): `P67` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP16_P67 : MP16 P67 := by
  refine ⟨{.all (.all (.ex (.ex (.ex (.ex (.ex (.eqs {X 2 - (X 3 * X 0 + X 4 * X 1),
    X 0 - X 5 * X 2, X 1 - X 6 * X 2})))))))}, fun {R} _ _ ↦ ?_⟩
  have key : P67.left R ↔
      ∀ a b : R, ∃ s t,
      (∃ u, a = u * (s * a + t * b)) ∧ ∃ v, b = v * (s * a + t * b) := by
    change IsBezout R ↔ _
    refine ⟨fun h a b ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {a, b})
        (Submodule.fg_span (Set.toFinite _))).principal
      have hc' : c ∈ Ideal.span {a, b} := hc ▸ Submodule.mem_span_singleton_self c
      obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hc'
      obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
        (hc ▸ Ideal.subset_span (by simp) : a ∈ Submodule.span R {c})
      obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp
        (hc ▸ Ideal.subset_span (by simp) : b ∈ Submodule.span R {c})
      simp only [smul_eq_mul] at hst hu hv
      exact ⟨s, t, ⟨u, by rw [hst, hu]⟩, ⟨v, by rw [hst, hv]⟩⟩
    · have pair (a b : R) : ∃ z : R, Ideal.span {a} ⊔ Ideal.span {b} = Ideal.span {z} := by
        obtain ⟨s, t, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h a b
        refine ⟨s * a + t * b, le_antisymm (sup_le ?_ ?_) ?_⟩
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
          exact ⟨u, hu.symm⟩
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
          exact ⟨v, hv.symm⟩
        · rw [Ideal.span_singleton_le_iff_mem]
          exact add_mem
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self a)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ t (Ideal.mem_span_singleton_self b)))
      exact ⟨fun I hI ↦ Submodule.fg_induction (motive := fun (I : Submodule R R) _ ↦
        I.IsPrincipal)
        (fun x ↦ ⟨⟨x, rfl⟩⟩)
        (fun _ _ _ _ ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ ↦ by
          obtain ⟨z, hz⟩ := pair x y
          exact ⟨⟨z, by rw [hx, hy]; exact hz⟩⟩) I hI⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
