/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Matrix.Corner
public import LeanPool.Dart.Proofs.Regular.StableRange

public import Mathlib.LinearAlgebra.Matrix.Reindex


/-!
# Clean rings pass to matrix rings (Han–Nicholson)

DART's `MP2` for `P52` (clean rings): if `R` is clean, so is `Matrix (Fin n) (Fin n) R` for
`n > 0`. Nothing in Mathlib addresses this (no `IsClean`/matrix-ring interaction anywhere), and it
is *not* a consequence of Morita-invariance machinery (Mathlib's `IsMoritaEquivalent` has no
transfer theory at all, see `DartLean/Slop/Regular/StableRange.lean`'s docstring). Instead this
    file proves
it directly, following

> J. Han, W. K. Nicholson, *Extensions of clean rings*, Comm. Algebra 29 (2001), 2589–2595.

The key step (`isClean_of_corner_isClean`) is a general, elementary fact about **any** ring with an
idempotent, not specific to matrices at all: if both Peirce corners `eSe` and `(1-e)S(1-e)` of an
idempotent `e` are clean, then `S` itself is clean. (This does *not* follow from the fact that
corners of clean rings need not be clean, Šter, *Corner rings of a clean ring need not be clean*,
    Comm. Algebra **40** (2012) — that is the converse direction and a
different, harder question; here cleanness of *both* complementary corners is the hypothesis.)

## The Peirce-gluing argument

Write `s = a + b + c + d` for the Peirce decomposition of `s : S` (`a := e*s*e`, `d :=
    (1-e)*s*(1-e)`,
`b := e*s*(1-e)`, `c := (1-e)*s*e`). Clean `(1-e)S(1-e)` decomposes `d = π + v` with `v` a unit of
`(1-e)S(1-e)`, two-sided inverse `w`. The **Schur complement** `a' := a - b*w*c` lies in `eSe`
(`b*w*c` does: `b ∈ eS(1-e)`, `w ∈ (1-e)S(1-e)`, `c ∈ (1-e)Se`, so `b*w*c ∈ eSe`); clean `eSe`
decomposes it as `a' = ε + u`, `u` a unit of `eSe`, inverse `t`. Then:

* `E := ε + π` is idempotent (`ε`, `π` live in complementary Peirce blocks, so `ε*π = π*ε = 0`).
* `s - E = u + v + b + c + b*w*c`, which factors as `(1 + b*w) * (u + v) * (1 + w*c)`: a product of
  three units — `1 + b*w` and `1 + w*c` are units because `b*w` and `w*c` are square-zero (Peirce
  orthogonality kills `w*b` and `c*w`), and `u + v` is a unit with inverse `t + w` (again by Peirce
  orthogonality, the cross terms `u*w`, `w*u`, `t*v`, `v*t` all vanish).

So `s = E + (s - E)` is a clean decomposition of `s`.
-/

@[expose] public section

namespace DartLean

universe u

open Corner

/-- **Cleanness glues across a pair of complementary Peirce corners** (Han–Nicholson 2001,
underlying their matrix-ring theorem, but stated here for an arbitrary idempotent): if `e` is an
idempotent of `S` and both `eSe` and `(1-e)S(1-e)` are clean, then `S` is clean. See the module
docstring for the argument. -/
theorem isClean_of_corner_isClean {S : Type u} [Ring S] {e : S} (he : IsIdempotentElem e)
    (h1 : IsClean he.Corner) (h2 : IsClean he.one_sub.Corner) : IsClean S := by
  have hef0 : e * (1 - e) = 0 := he.mul_one_sub_self
  have hfe0 : (1 - e) * e = 0 := he.one_sub_mul_self
  have hfe : IsIdempotentElem (1 - e) := he.one_sub
  -- **A generic corner-decomposition extractor** (used for both `e` and `1-e`).
  have extract : ∀ {g : S} (hg : IsIdempotentElem g), IsClean hg.Corner → ∀ {x : S},
      g * x = x → x * g = x →
      ∃ ε u t : S, IsIdempotentElem ε ∧ g * ε = ε ∧ ε * g = ε ∧
        g * u = u ∧ u * g = u ∧ g * t = t ∧ t * g = t ∧ u * t = g ∧ t * u = g ∧ x = ε + u := by
    intro g hg hcl x hgx hxg
    obtain ⟨ε, u, hεidem, hu, hxeq⟩ := hcl ⟨x, (Subsemigroup.mem_corner_iff hg).mpr ⟨hgx, hxg⟩⟩
    obtain ⟨U, hU⟩ := hu
    have h1g : (1 : hg.Corner).val = g := rfl
    refine ⟨ε.val, u.val, ((U⁻¹ : hg.Cornerˣ) : hg.Corner).val, ?_, mul_val hg ε, val_mul hg ε,
      mul_val hg u, val_mul hg u, mul_val hg _, val_mul hg _, ?_, ?_, ?_⟩
    · exact congrArg Subtype.val hεidem
    · have := congrArg Subtype.val U.mul_inv
      rwa [hU, h1g] at this
    · have := congrArg Subtype.val U.inv_mul
      rwa [hU, h1g] at this
    · exact congrArg Subtype.val hxeq
  intro s
  -- Peirce components of `s`.
  set a : S := e * s * e with ha
  set b : S := e * s * (1 - e) with hb
  set c : S := (1 - e) * s * e with hc
  set d : S := (1 - e) * s * (1 - e) with hd
  have hsum : a + b + c + d = s := by rw [ha, hb, hc, hd]; noncomm_ring
  have hea : e * a = a := by
    have h : e * a = e * e * s * e := by rw [ha]; noncomm_ring
    rw [h, he.eq]
  have hae : a * e = a := by
    have h : a * e = e * s * (e * e) := by rw [ha]; noncomm_ring
    rw [h, he.eq]
  have heb : e * b = b := by
    have h : e * b = e * e * s * (1 - e) := by rw [hb]; noncomm_ring
    rw [h, he.eq]
  have hbf : b * (1 - e) = b := by
    have h : b * (1 - e) = e * s * ((1 - e) * (1 - e)) := by rw [hb]; noncomm_ring
    rw [h, hfe.eq]
  have hfc : (1 - e) * c = c := by
    have h : (1 - e) * c = (1 - e) * (1 - e) * s * e := by rw [hc]; noncomm_ring
    rw [h, hfe.eq]
  have hce : c * e = c := by
    have h : c * e = (1 - e) * s * (e * e) := by rw [hc]; noncomm_ring
    rw [h, he.eq]
  have hfd : (1 - e) * d = d := by
    have h : (1 - e) * d = (1 - e) * (1 - e) * s * (1 - e) := by rw [hd]; noncomm_ring
    rw [h, hfe.eq]
  have hdf : d * (1 - e) = d := by
    have h : d * (1 - e) = (1 - e) * s * ((1 - e) * (1 - e)) := by rw [hd]; noncomm_ring
    rw [h, hfe.eq]
  -- Decompose `d` (cleanness of `(1-e)S(1-e)`).
  obtain ⟨π, v, w, hπidem, hfπ, hπf, hfv, hvf, hfw, hwf, hvw, hwv, hdeq⟩ :=
    extract hfe h2 hfd hdf
  -- The Schur complement `a' := a - b*w*c ∈ eSe`.
  set a' : S := a - b * w * c with ha'
  have hea' : e * a' = a' := by
    rw [ha', mul_sub]
    have h : e * (b * w * c) = e * b * w * c := by noncomm_ring
    rw [h, hea, heb]
  have hae' : a' * e = a' := by
    rw [ha', sub_mul]
    have h : b * w * c * e = b * w * (c * e) := by noncomm_ring
    rw [h, hae, hce]
  obtain ⟨ε, u, t, hεidem, heε, hεe, heu, hue, het, hte, hut, htu, ha'eq⟩ :=
    extract he h1 hea' hae'
  -- Peirce-orthogonality: cross products between the `e`- and `(1-e)`-blocks vanish.
  have hwe : w * e = 0 := by
    have h1 : w * e = w * (1 - e) * e := by rw [hwf]
    rw [h1, mul_assoc, hfe0, mul_zero]
  have hew : e * w = 0 := by
    have h1 : e * w = e * ((1 - e) * w) := by rw [hfw]
    rw [h1, ← mul_assoc, hef0, zero_mul]
  have hwb : w * b = 0 := by
    have h1 : w * b = w * e * s * (1 - e) := by rw [hb]; noncomm_ring
    rw [h1, hwe, zero_mul, zero_mul]
  have hcw : c * w = 0 := by
    have h1 : c * w = (1 - e) * s * (e * w) := by rw [hc]; noncomm_ring
    rw [h1, hew, mul_zero]
  have hbwv : b * w * v = b := by rw [mul_assoc, hwv, hbf]
  have hvwc : v * (w * c) = c := by rw [← mul_assoc, hvw, hfc]
  have huw : u * w = 0 := by
    have h1 : u * w = u * e * w := by rw [hue]
    rw [h1, mul_assoc, hew, mul_zero]
  have hwu : w * u = 0 := by
    have h1 : w * u = w * (e * u) := by rw [heu]
    rw [h1, ← mul_assoc, hwe, zero_mul]
  have htf : t * (1 - e) = 0 := by
    have h1 : t * (1 - e) = t - t * e := by noncomm_ring
    rw [h1, hte, sub_self]
  have hft : (1 - e) * t = 0 := by
    have h1 : (1 - e) * t = t - e * t := by noncomm_ring
    rw [h1, het, sub_self]
  have hvt : v * t = 0 := by
    have h1 : v * t = v * (1 - e) * t := by rw [hvf]
    rw [h1, mul_assoc, hft, mul_zero]
  have htv : t * v = 0 := by
    have h1 : t * v = t * ((1 - e) * v) := by rw [hfv]
    rw [h1, ← mul_assoc, htf, zero_mul]
  have heps1e : ε * (1 - e) = 0 := by
    have h1 : ε * (1 - e) = ε - ε * e := by noncomm_ring
    rw [h1, hεe, sub_self]
  have hepspi : ε * π = 0 := by
    have h1 : ε * π = ε * ((1 - e) * π) := by rw [hfπ]
    rw [h1, ← mul_assoc, heps1e, zero_mul]
  have hpie : π * e = 0 := by
    have h1 : π * e = π - π * (1 - e) := by noncomm_ring
    rw [h1, hπf, sub_self]
  have hpieps : π * ε = 0 := by
    have h1 : π * ε = π * (e * ε) := by rw [heε]
    rw [h1, ← mul_assoc, hpie, zero_mul]
  -- `E := ε + π` is idempotent.
  have hEidem : IsIdempotentElem (ε + π) := by
    change (ε + π) * (ε + π) = ε + π
    have hexp : (ε + π) * (ε + π) = ε * ε + ε * π + π * ε + π * π := by noncomm_ring
    rw [hexp, hepspi, hpieps, hεidem.eq, hπidem.eq]
    abel
  -- `u + v` is a unit, with inverse `t + w`.
  have huv_inv : (u + v) * (t + w) = 1 := by
    have hexp : (u + v) * (t + w) = u * t + u * w + v * t + v * w := by noncomm_ring
    rw [hexp, hut, huw, hvt, hvw]
    noncomm_ring
  have hinv_uv : (t + w) * (u + v) = 1 := by
    have hexp : (t + w) * (u + v) = t * u + t * v + w * u + w * v := by noncomm_ring
    rw [hexp, htu, htv, hwu, hwv]
    noncomm_ring
  have huv_unit : IsUnit (u + v) := ⟨⟨u + v, t + w, huv_inv, hinv_uv⟩, rfl⟩
  -- `1 + b*w` and `1 + w*c` are units (square-zero perturbations of `1`).
  have hbw_sq : b * w * (b * w) = 0 := by
    have h : b * w * (b * w) = b * (w * b) * w := by noncomm_ring
    rw [h, hwb, mul_zero, zero_mul]
  have hwc_sq : w * c * (w * c) = 0 := by
    have h : w * c * (w * c) = w * (c * w) * c := by noncomm_ring
    rw [h, hcw, mul_zero, zero_mul]
  have hL_unit : IsUnit (1 + b * w) :=
    IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, hbw_sq]⟩
  have hR_unit : IsUnit (1 + w * c) :=
    IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, hwc_sq]⟩
  -- The final factorization: `(1+b*w) * (u+v) * (1+w*c) = u+v+b+c+b*w*c`.
  have hbwu : b * w * u = 0 := by rw [mul_assoc, hwu, mul_zero]
  have huwc : u * (w * c) = 0 := by rw [← mul_assoc, huw, zero_mul]
  have step1 : (1 + b * w) * (u + v) = u + v + b := by
    have hexp1 : (1 + b * w) * (u + v) = u + v + b * w * u + b * w * v := by noncomm_ring
    rw [hexp1, hbwu, hbwv]
    abel
  have step2 : (u + v + b) * (1 + w * c) = u + v + b + c + b * w * c := by
    have hexp2 : (u + v + b) * (1 + w * c) =
        u + v + b + u * (w * c) + v * (w * c) + b * w * c := by noncomm_ring
    rw [hexp2, huwc, hvwc]
    abel
  have hfact : (1 + b * w) * (u + v) * (1 + w * c) = u + v + b + c + b * w * c := by
    rw [step1]; exact step2
  have haval : a = ε + u + b * w * c := by
    have heq : a - b * w * c = ε + u := by rw [← ha', ha'eq]
    exact sub_eq_iff_eq_add.mp heq
  refine ⟨ε + π, u + v + b + c + b * w * c, hEidem, ?_, ?_⟩
  · rw [← hfact]
    exact (hL_unit.mul huv_unit).mul hR_unit
  · calc s = a + b + c + d := hsum.symm
      _ = (ε + u + b * w * c) + b + c + (π + v) := by rw [haval, hdeq]
      _ = (ε + π) + (u + v + b + c + b * w * c) := by abel

/-! ## Application: clean rings pass to matrix rings

`isClean_of_corner_isClean` glues two clean Peirce corners into a clean ring. To induct
`Matrix (Fin n) (Fin n) R` clean ⟹ `Matrix (Fin (n+1)) (Fin (n+1)) R` clean, apply it inside
`Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R` (reindexed to `Fin (n+1)` via `finSumFinEquiv`) to the
block-diagonal idempotent `diag(1, 0)`: its two corners are (ring-isomorphic to) `Matrix (Fin n)
(Fin n) R` and `Matrix (Fin 1) (Fin 1) R ≅ R` respectively. -/

section MatrixCorner

variable {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] {R : Type u}
  [Ring R]

omit [DecidableEq m] in
theorem E0_idem :
    IsIdempotentElem (Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R)) := by
  change Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R) *
      Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R) =
      Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R)
  rw [Matrix.fromBlocks_multiply]; simp

omit [Fintype l] [Fintype m] in
theorem one_sub_E0 :
    (1 : Matrix (l ⊕ m) (l ⊕ m) R) - Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R) =
      Matrix.fromBlocks (0 : Matrix l l R) 0 0 (1 : Matrix m m R) := by
  rw [← Matrix.fromBlocks_one]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

/-- The forward direction of `cornerEquivLeft`: embed a top-left block. -/
def toLeftCorner (A : Matrix l l R) : (E0_idem (l := l) (m := m) (R := R)).Corner :=
  ⟨Matrix.fromBlocks A 0 0 0, ⟨Matrix.fromBlocks A 0 0 0, by
    dsimp only
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp⟩⟩

/-- The corner of the block-diagonal idempotent `diag(1,0)` in a block matrix ring is the
top-left matrix ring. -/
noncomputable def cornerEquivLeft :
    Matrix l l R ≃+* (E0_idem (l := l) (m := m) (R := R)).Corner where
  toFun := toLeftCorner
  invFun X := X.val.toBlocks₁₁
  left_inv A := by simp [toLeftCorner]
  right_inv X := by
    apply Subtype.ext
    change (toLeftCorner (l := l) (m := m) (R := R) X.val.toBlocks₁₁).val = X.val
    unfold toLeftCorner
    dsimp only
    have hX1 := mul_val (E0_idem (l := l) (m := m) (R := R)) X
    have hX2 := val_mul (E0_idem (l := l) (m := m) (R := R)) X
    generalize hY : X.val = Y at hX1 hX2 ⊢
    have hfix : Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R) * Y *
        Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R) = Y :=
      (congrArg (· * Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R)) hX1).trans hX2
    rw [← Matrix.fromBlocks_toBlocks Y, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hfix
    simp only [one_mul, Matrix.zero_mul, add_zero, mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.mul_one, zero_mul, mul_zero, Matrix.fromBlocks_inj, true_and] at hfix
    obtain ⟨h12, h21, h22⟩ := hfix
    exact Matrix.ext_iff_blocks.mpr ⟨rfl, h12, h21, h22⟩
  map_mul' A B := by
    apply Subtype.ext
    change (toLeftCorner (l := l) (m := m) (R := R) (A * B)).val =
      (toLeftCorner (l := l) (m := m) (R := R) A).val *
        (toLeftCorner (l := l) (m := m) (R := R) B).val
    unfold toLeftCorner
    dsimp only
    rw [Matrix.fromBlocks_multiply]; simp
  map_add' A B := by
    apply Subtype.ext
    change (toLeftCorner (l := l) (m := m) (R := R) (A + B)).val =
      (toLeftCorner (l := l) (m := m) (R := R) A).val +
        (toLeftCorner (l := l) (m := m) (R := R) B).val
    unfold toLeftCorner
    dsimp only
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

/-- The forward direction of `cornerEquivRight`: embed a bottom-right block. -/
def toRightCorner (A : Matrix m m R) : (E0_idem (l := l) (m := m) (R := R)).one_sub.Corner :=
  ⟨Matrix.fromBlocks (0 : Matrix l l R) 0 0 A, ⟨Matrix.fromBlocks (0 : Matrix l l R) 0 0 A, by
    dsimp only
    rw [one_sub_E0, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp⟩⟩

/-- The corner of `1 - diag(1,0) = diag(0,1)` in a block matrix ring is the bottom-right matrix
ring. -/
noncomputable def cornerEquivRight :
    Matrix m m R ≃+* (E0_idem (l := l) (m := m) (R := R)).one_sub.Corner where
  toFun := toRightCorner
  invFun X := X.val.toBlocks₂₂
  left_inv A := by simp [toRightCorner]
  right_inv X := by
    apply Subtype.ext
    change (toRightCorner (l := l) (m := m) (R := R) X.val.toBlocks₂₂).val = X.val
    unfold toRightCorner
    dsimp only
    have hX1 := mul_val (E0_idem (l := l) (m := m) (R := R)).one_sub X
    have hX2 := val_mul (E0_idem (l := l) (m := m) (R := R)).one_sub X
    generalize hY : X.val = Y at hX1 hX2 ⊢
    have hfix : (1 - Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R)) * Y *
        (1 - Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R)) = Y :=
      (congrArg (· * (1 - Matrix.fromBlocks (1 : Matrix l l R) 0 0 (0 : Matrix m m R))) hX1).trans
        hX2
    rw [one_sub_E0, ← Matrix.fromBlocks_toBlocks Y, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hfix
    simp only [zero_mul, Matrix.zero_mul, add_zero, mul_zero, Matrix.mul_zero, Matrix.mul_one,
      Matrix.one_mul, zero_add, one_mul, mul_one, Matrix.fromBlocks_inj, and_true] at hfix
    obtain ⟨h11, h12, h21⟩ := hfix
    exact Matrix.ext_iff_blocks.mpr ⟨h11, h12, h21, rfl⟩
  map_mul' A B := by
    apply Subtype.ext
    change (toRightCorner (l := l) (m := m) (R := R) (A * B)).val =
      (toRightCorner (l := l) (m := m) (R := R) A).val *
        (toRightCorner (l := l) (m := m) (R := R) B).val
    unfold toRightCorner
    dsimp only
    rw [Matrix.fromBlocks_multiply]; simp
  map_add' A B := by
    apply Subtype.ext
    change (toRightCorner (l := l) (m := m) (R := R) (A + B)).val =
      (toRightCorner (l := l) (m := m) (R := R) A).val +
        (toRightCorner (l := l) (m := m) (R := R) B).val
    unfold toRightCorner
    dsimp only
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

end MatrixCorner

/-- `Matrix (Fin 1) (Fin 1) R ≃+* R`: a `1×1` matrix ring is just `R`, extracting/embedding the
single entry. (A hand-rolled replacement for `Matrix.uniqueRingEquiv`, whose
    `NonUnitalSemiring`-level
statement does not unify smoothly against `Ring`-derived instances here.) -/
def matrixFin1Equiv {R : Type u} [Ring R] : Matrix (Fin 1) (Fin 1) R ≃+* R where
  toFun M := M 0 0
  invFun r := Matrix.of (fun _ _ => r)
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

/-- **A clean ring stays clean under matrix rings**: if `R` is clean then `Matrix (Fin n) (Fin n)
R` is clean for every `n > 0` (Han–Nicholson 2001). Induction on `n`, via
`isClean_of_corner_isClean` applied to the block-diagonal idempotent `diag(1,0)` inside
`Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R`. -/
theorem IsClean.matrix {R : Type u} [Ring R] (hR : IsClean R) :
    ∀ n : ℕ, 0 < n → IsClean (Matrix (Fin n) (Fin n) R) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      exact hR.of_ringEquiv matrixFin1Equiv.symm
    · have ihn := ih hnpos
      have hleft : IsClean (E0_idem (l := Fin n) (m := Fin 1) (R := R)).Corner :=
        ihn.of_ringEquiv cornerEquivLeft
      have hright : IsClean (E0_idem (l := Fin n) (m := Fin 1) (R := R)).one_sub.Corner :=
        hR.of_ringEquiv (matrixFin1Equiv.symm.trans cornerEquivRight)
      have hsum : IsClean (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R) :=
        isClean_of_corner_isClean (E0_idem (l := Fin n) (m := Fin 1) (R := R)) hleft hright
      exact hsum.of_ringEquiv (Matrix.reindexAlgEquiv ℕ R finSumFinEquiv).toRingEquiv

end DartLean
