/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.RingProperties.P70.Def
public import LeanPool.Dart.Proofs.Matrix.MatrixHereditary
public import LeanPool.Dart.Proofs.Matrix.Morita
public import LeanPool.Dart.Proofs.Products.PiModuleProjective
public import Mathlib.RingTheory.LocalProperties.Projective

/-! # Metaproperties of `P70` (hereditary: every left ideal is projective)

DART records `PROP_000070` as having `MP1` (Morita), `MP2` (matrix rings), `MP5` (finite
products), and `MP8` (full-idempotent corner).  All four are proved here: `MP2` and `MP8` are
the two halves of the corner equivalence of `DartLean/Slop/Matrix/CornerMorita.lean`, run in the two
directions, and `MP1` is then free through the generic bridge `MP1_of_MP2_and_MP8`
(`DartLean/Slop/Matrix/Morita.lean`), exactly as for `P63`/`P64`/`P80`. -/

@[expose] public section

namespace DartLean



/-- **Matrix rings over a left hereditary ring are left hereditary.**
`Corner.projective_matrix_ideal` (`DartLean/Slop/Matrix/MatrixHereditary.lean`): `E_{00}` is a full
idempotent of `A = Mₙ(R)` whose corner is `R`, so `M ↦ E_{00} • M` is an equivalence
`ModuleCat A ≌ ModuleCat R`, which *reflects* projective objects.  For a left ideal `I` of `A`,
`E_{00} • I` is a submodule of `E_{00} • A`, which is free of rank `n` over the corner
(`Corner.matrixSubEquiv`: the `e`-part of a matrix ring is its `0`-th row); over a hereditary ring
every submodule of `Rⁿ` is projective (`subProjective_pi`,
    `DartLean/Slop/Modules/Hereditary.lean`), so
`E_{00} • I` is projective and hence so is `I`.

Unlike `MP2` for Artinian/Noetherian-ness, `0 < n` is genuinely used here — only to produce an
index `i₀ : Fin n`; `M₀(R)` is the zero ring, which is trivially hereditary anyway. -/
@[dart_metaproperty]
theorem MP2_P70 : MP2 P70 := by
  dsimp [MP2, P70]
  intro R _ n hn hR I
  exact Corner.projective_matrix_ideal ⟨0, hn⟩ hR I

/-- **Finite products.** An ideal `I` of `∀ i, R i` (`Finite ι`) is, via `Ideal.piOrderIso`,
literally `Ideal.pi J` for `J i := ` the `i`-th projection of `I`; `Ideal.pi J` is linearly
equivalent (over `∀ i, R i`) to `∀ i, ↥(J i)`, which is projective by `projective_pi_finite` since
each `J i` is `R i`-projective (hypothesis). -/
@[dart_metaproperty]
theorem MP5_P70 : MP5 P70 := by
  dsimp [MP5, P70]
  intro ι _ _ R _ hR I
  set J : ∀ i, Ideal (R i) := Ideal.piOrderIso I with hJdef
  have hI : I = Ideal.pi J := (Ideal.piOrderIso.symm_apply_apply I).symm
  have hproj : Module.Projective (∀ i, R i) (∀ i, (J i : Ideal (R i))) :=
    projective_pi_finite R (fun i => (J i : Ideal (R i))) (fun i => hR i (J i))
  rw [hI]
  refine Module.Projective.of_equiv
    ({ toFun := fun x => ⟨fun i => (x i : R i), (Ideal.mem_pi J _).mpr (fun i => (x i).property)⟩
       invFun := fun y i => ⟨(y : ∀ i, R i) i, (Ideal.mem_pi J _).mp y.property i⟩
       left_inv := fun x => by funext i; rfl
       right_inv := fun y => by ext i; rfl
       map_add' := fun x y => by ext i; rfl
       map_smul' := fun c x => by ext i; rfl } :
      (∀ i, (J i : Ideal (R i))) ≃ₗ[∀ i, R i] (Ideal.pi J : Ideal (∀ i, R i)))

/-- **The full-idempotent corner.**  `Corner.projective_corner`
(`DartLean/Slop/Matrix/CornerMorita.lean`).  For a full idempotent `e`, `M ↦ e • M` is an
    equivalence
`ModuleCat R ≌ ModuleCat eRe` (`Corner.equivalence`), hence preserves projective objects; and
`Corner.spanIdealEquiv` identifies `e • (R·K)` with `K` for every left ideal `K` of `eRe`.  So a
left ideal of `eRe` is the image of the left ideal `R·K` of `R`, which is projective by
hypothesis.  Fullness is genuinely used in *this* proof, both to make `M ↦ e • M` an equivalence
and to make `e • (R·K) = K` — but it turns out not to be needed for the conclusion: see
`MP7_P70` below, which strengthens this theorem. -/
@[dart_metaproperty]
theorem MP8_P70 : MP8 P70 := by
  dsimp [MP8, P70]
  intro R _ e idem hfull h
  exact Corner.projective_corner idem hfull h

/-- **Morita invariance.**  Free from `MP2_P70`/`MP8_P70` via the generic
`MP1_of_MP2_and_MP8` bridge (Lam, *Lectures on Modules and Rings*, GTM 189, (18.33)/(18.35):
every ring Morita equivalent to `R` is a full-idempotent corner of a matrix ring over `R`).
Hereditary-ness is of course Morita invariant for the conceptual reason that "every submodule of a
projective module is projective" is a statement about the module category alone; the route taken
here avoids having to formalize that characterization. -/
@[dart_metaproperty]
theorem MP1_P70 : MP1 P70 := MP1_of_MP2_and_MP8 MP2_P70 MP8_P70

/-- **`MP7` for hereditary-ness: every corner `eRe` of a left hereditary ring is left
hereditary.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000070`).  This
    strengthens `MP8_P70`, which needed `e` to be full
(`MP8_of_MP7 MP7_P70` reproves it).

The proof is `Corner.projective_corner'` (`DartLean/Slop/Matrix/CornerMorita.lean`), and it avoids
the following reduction.  That reduction runs: `K` is a
summand of `(eR)^(Λ)` as an `eRe`-module, so it would suffice for `eR` to be a projective left
`eRe`-module.  That is only a sufficient condition, and it is not available in general (already for
`R = [[k, k^(ω)], [0, k]]` and `e = E₁₁`, which is left hereditary by Chase, `eR ≅ k ⊕ k^(ω)` is
not finitely generated over `eRe ≅ k`, though there it happens to stay free).

The argument that does work is a dual basis, indexed by `K` itself instead of by a free `R`-basis.
Write `S := eRe` and `L := R·K`.  The free `R`-module on the *set* `K` surjects onto `L`, and `L`
is projective by hypothesis, so that surjection splits by some `j : L →ₗ[R] (K →₀ R)`.  Truncating
coefficients, `x ↦ (e · j(x)ₖ · e)ₖ`, is `S`-linear (`Corner.proj_val_mul`) and splits the
canonical `(K →₀ S) ↠ K`, because for `x ∈ K`

`∑ₖ (e · j(x)ₖ · e) · k = ∑ₖ e · j(x)ₖ · k = e · (∑ₖ j(x)ₖ · k) = e · x = x`,

using `e·k = k` for `k ∈ K ⊆ eRe` (this is the one place where `K` being an ideal of the *corner*,
rather than an arbitrary `R`-module, is used) and `e·x = x`.  So `K` is a retract of a **free**
`S`-module.

Consistent with the earlier evidence: for a path algebra `A = kQ` and `e` a sum of vertex
idempotents over `S ⊆ Q₀`, `eAe ≅ k(Q_S)` is again a path algebra, hence hereditary; and formal
triangular rings `[[B, N], [0, A]]` cannot separate a hereditary ring from a corner either (Chase,
*A generalization of the ring of triangular matrices*, Nagoya Math. J. **18** (1961) 13–25;
Haghany–Varadarajan, Comm. Algebra **27** (1999) 5507–5525, Cor. 3.4). -/
@[dart_metaproperty]
theorem MP7_P70 : MP7 P70 := by
  dsimp [MP7, P70]
  intro R _ e idem h K
  exact Corner.projective_corner' idem K h

/-! ### Localizations (`MP9`) -/

section Localizations

universe u

/-- **The extension of a projective ideal along a localization is projective.**

`I · S⁻¹R` *is* the localization of `I` as an `R`-module: `Submodule.localized'` packages the
submodule `{i/s : i ∈ I, s ∈ S}` of `S⁻¹R` together with the instance
`Submodule.isLocalizedModule`, and `Submodule.localized'_eq_span` identifies it with
`Ideal.map (algebraMap R (S⁻¹R)) I`.  Projectivity then rides Mathlib's
`Module.projective_of_isLocalizedModule` (base change along the flat map `R → S⁻¹R`).

This is the whole content of `MP9` for `PROP_000070` (hereditary) and `PROP_000071`
(semihereditary), since every ideal of a localization is extended from its contraction.
Cartan–Eilenberg, *Homological Algebra*, VII; Glaz, *Commutative Coherent Rings*, LNM **1371**,
§1. -/
theorem projective_map_of_projective {R : Type u} [CommRing R] (S : Submonoid R) (I : Ideal R)
    (hI : Module.Projective R I) :
    Module.Projective (Localization S) ↥(Ideal.map (algebraMap R (Localization S)) I) := by
  have heq : I.localized' (Localization S) S (Algebra.linearMap R (Localization S))
      = Ideal.map (algebraMap R (Localization S)) I := by
    rw [Submodule.localized'_eq_span]
    rfl
  rw [← heq]
  have : Module.Projective R ↥I := hI
  exact Module.projective_of_isLocalizedModule (Rₛ := Localization S) S
    (I.toLocalized' (Localization S) S (Algebra.linearMap R (Localization S)))

/-- **`MP9` for `PROP_000070` (hereditary)** — DART-unrecorded (`METAPROP_000009` has no record
for `PROP_000070`).

Two standing facts compose.  Every ideal `J` of `Localization S` is *extended*,
`J = (J ∩ R) · S⁻¹R` (Mathlib's `IsLocalization.map_under`, the extended-ideal bridge);
and the extension of a projective ideal is projective (`projective_map_of_projective`, base change
along the flat structure map).  So `P70 R` applied to the contraction settles `J`.

Note this is the *unrestricted* statement — no hypothesis on `S`, not even
`Nontrivial (Localization S)`. -/
@[dart_metaproperty]
theorem MP9_P70 : MP9 P70 := by
  dsimp [MP9, P70, RingProperty.left]
  intro R _ S _ h J
  rw [← IsLocalization.map_under (M := S) (S := Localization S) J]
  exact projective_map_of_projective S (J.under R) (h _)

end Localizations

end DartLean
