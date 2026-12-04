/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P106.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.RingProperties.P89.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.CSContinuous.Continuous
public import LeanPool.Dart.Proofs.Annihilators.ACCAnnihilator
public import LeanPool.Dart.Proofs.RingProperties.P19.Basic

/-!
# Ikeda–Nakayama rings

A ring `R` is a **right IN ring** if `l(T ∩ T') = l(T) + l(T')` for all right ideals `T`, `T'`,
and a **left IN ring** if `r(L ∩ L') = r(L) + r(L')` for all left ideals `L`, `L'`
(Nicholson–Yousif, *Quasi-Frobenius Rings*, §6.6).  DART's `PROP_000106` is stated on the right,
so `P106.left R` is the *left* IN condition and `P106.right R` the *right* one.

This file develops the part of N&Y §6.6 that the quasi-Frobenius rules `LOG_000198`/`LOG_000199`
(Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra 226 (2000), Theorem 13 and
Corollary 14) run through:

* `isAnnSplitRing_of_p106_left` — **N&Y Theorem 6.32**: a left IN ring is left quasi-continuous.
  The work is already done in `DartLean/Slop/CSContinuous/Continuous.lean`: `P106.left` delivers
    condition (4)
  of N&Y Theorem 6.31 (`IsAnnSplitRing`) verbatim, and `p109_of_annSplit`/`isCSRing_of_annSplit`
  turn that into `P109`/`IsCSRing`.
* `maximal_disjoint_symm` / `exists_mul_eq_of_annSplit` — **Mohamed–Müller, *Continuous and
  Discrete Modules*, Proposition 2.10** (= N&Y Theorem 1.33 for `M = _R R`): in a left IN ring
  `R(1 - e)` is `Re`-injective for every idempotent `e`.  This is the missing input to N&Y
  Theorem 4.27 and Lemma 4.11 (4), the two facts that still block `T198`/`T199`.
* `eq_zero_of_mem_lAnn_rAnn_of_disjoint` / `eq_zero_of_mem_rAnn_lAnn_of_disjoint` —
  **N&Y Lemma 6.30 (1)**: every left ideal `L` is *essential* in `l(r(L))` (and the mirror).
* `p91_left_of_IN_of_kasch` / `p91_right_of_IN_of_kasch` — **N&Y Lemma 6.37**: a two-sided IN ring
  that is Kasch on one side is a dual ring on that side, i.e. satisfies DART's `PROP_000091`.
* `p19_of_dual_of_p89_right` — the endgame: a dual ring in which the ACC on right annihilators
  holds is quasi-Frobenius.  (In a dual ring *every* right ideal is a right annihilator, so the
  ACC on right annihilators is plain right-Noetherianness.)
* `p19_of_IN_of_kasch_of_p89_right` — the two previous items combined: this is `LOG_000199` with
  the two-sided Kasch condition taken as a hypothesis.

What is **not** here is the passage from the hypotheses of `LOG_000198`/`LOG_000199` to the Kasch
conditions.
-/

@[expose] public section



universe u

namespace DartLean

namespace IkedaNakayama

variable {R : Type u} [Ring R]

/-! ### N&Y Theorem 6.31/6.32: an IN ring is quasi-continuous -/

/-- **Nicholson–Yousif, Theorem 6.32** (left-handed): a left IN ring satisfies condition (4) of
N&Y Theorem 6.31 — if two left ideals meet in `0` then their right annihilators add up to `R`.

This is immediate from `PROP_000106` applied at `a = 1`: `r(P ⊓ Q) = r(⊥) = R`.  (The same
statement already sits in `DartLean/Slop/RingTheorems/T158.lean` as `isAnnSplitRing_of_p106`; it
is repeated here so that this module does not have to import a `T_<n>` file.  If `T158` is ever
tidied, that lemma should move here.) -/
theorem isAnnSplitRing_of_p106_left (h : P106.left R) : IsAnnSplitRing R := by
  intro P Q hPQ
  refine (h P Q 1).mp ?_
  intro z hz
  rw [disjoint_iff] at hPQ
  rw [hPQ, Submodule.mem_bot] at hz
  simp [hz]

theorem isCSRing_of_p106_left (h : P106.left R) : IsCSRing R :=
  isCSRing_of_annSplit (isAnnSplitRing_of_p106_left h)

/-! ### Relative injectivity (Mohamed–Müller, Proposition 2.10) -/

/-- **A direct summand is a complement of any of its complements.**  If `R = C ⊕ P` and `D` is
maximal among the left ideals disjoint from `C`, then `C` is maximal among those disjoint
from `D`.

(`D ⊔ C` is essential, so a `Y ⊇ C` disjoint from `D` has `Y ⊓ P = ⊥`: a nonzero
`z ∈ (D ⊔ C) ⊓ (Y ⊓ P)` writes as `d + c`, and `d = z - c ∈ D ⊓ Y = ⊥` forces `z ∈ C ⊓ P = ⊥`.
Modularity then gives `Y = C ⊔ (Y ⊓ P) = C`.) -/
theorem maximal_disjoint_symm {C P D : Ideal R} (hCP : IsCompl C P)
    (hmax : Maximal (fun X : Ideal R => Disjoint C X) D) :
    Maximal (fun X : Ideal R => Disjoint D X) C := by
  refine ⟨hmax.1.symm, fun Y hY hCY => ?_⟩
  have hess : IsEssential (C ⊔ D) := isEssential_sup_of_maximal_disjoint hmax
  have hYP : Y ⊓ P = ⊥ := by
    by_contra hne
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (C ⊔ D) ⊓ (Y ⊓ P), z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hess (Y ⊓ P) hne ((Submodule.eq_bot_iff _).mpr hcon)
    obtain ⟨hzCD, hzY, hzP⟩ := hz
    obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp hzCD
    have hdY : d ∈ Y := by
      have hdz : d = z - c := by rw [← hcd]; abel
      rw [hdz]
      exact sub_mem hzY (hCY hc)
    have hd0 : d = 0 := hY.le_bot ⟨hd, hdY⟩
    have hzc : z = c := by rw [← hcd, hd0, add_zero]
    exact hz0 (hCP.disjoint.le_bot ⟨hzc ▸ hc, hzP⟩)
  have hYC : Y = C := by
    calc Y = Y ⊓ ⊤ := (inf_top_eq Y).symm
      _ = Y ⊓ (C ⊔ P) := by rw [hCP.sup_eq_top]
      _ = (C ⊔ P) ⊓ Y := inf_comm ..
      _ = C ⊔ (P ⊓ Y) := sup_inf_assoc_of_le _ hCY
      _ = C := by rw [inf_comm, hYP, sup_bot_eq]
  exact hYC.le

/-- **Mohamed–Müller, *Continuous and Discrete Modules*, Proposition 2.10** (specialized to
`M = _R R`, whose quasi-continuity is `IsAnnSplitRing`, i.e. N&Y Theorem 6.31 (4)): in a left IN
ring the complementary summands of `_R R` are **relatively injective**.

Concretely: `R(1 - e)` is `Re`-injective for every idempotent `e`.  Elementwise, if `X ≤ Re` and
`φ : X →ₗ[R] R` takes values in `R(1 - e)`, then `φ` is right multiplication by a single element.

Proof (Mohamed–Müller p. 22, transcribed).  Put `M₂ = R(1 - e)` and `B = {x - φ x | x ∈ X}`.
Then `B ⊓ M₂ = ⊥`, because `z = x - φ x ∈ M₂` gives `0 = z e = x e = x`.  Let `D ⊇ B` be maximal
disjoint from `M₂`; `M₂` is a summand, so `maximal_disjoint_symm` makes `M₂` and `D` complements
of each other, and `exists_isIdempotentElem_of_maximal_disjoint` (N&Y Theorem 6.31 (4) ⟹ (1))
splits `M₂ = Rg`, `D = R(1 - g)` with `g² = g`.  Right multiplication by `g` is the projection
onto `M₂` along `D`, and it agrees with `φ` on `X`: `x - φ x ∈ D` kills `g`, while `φ x ∈ Rg`
fixes it.

This is the theory (N&Y Theorem 1.33) that N&Y Theorem 4.27 and Lemma 4.11 (4) — the two facts
still missing for `T198`/`T199` — are built on. -/
theorem exists_mul_eq_of_annSplit (h : IsAnnSplitRing R) {e : R} (he : IsIdempotentElem e)
    {X : Ideal R} (hXe : ∀ x ∈ X, x * e = x) (φ : X →ₗ[R] R)
    (hφ : ∀ x : X, (φ x : R) * e = 0) :
    ∃ c : R, ∀ x : X, (φ x : R) = (x : R) * c := by
  set M₂ : Ideal R := Ideal.span {(1 : R) - e} with hM₂
  set f : X →ₗ[R] R := X.subtype - φ with hf
  have hfapp : ∀ x : X, f x = (x : R) - φ x := fun x => rfl
  set B : Ideal R := LinearMap.range f with hB
  have hM₂e : ∀ z ∈ M₂, z * e = 0 := by
    intro z hz
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz
    rw [← hc, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have hφmem : ∀ x : X, (φ x : R) ∈ M₂ := by
    intro x
    exact Ideal.mem_span_singleton'.mpr
      ⟨(φ x : R), by rw [mul_sub, mul_one, hφ x, sub_zero]⟩
  have hdisj : Disjoint M₂ B := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro z ⟨hz₂, x, hx⟩
    have hze : z * e = 0 := hM₂e z hz₂
    have hx0 : (x : R) = 0 := by
      have hxe : (x : R) * e - (φ x : R) * e = 0 := by
        rw [← sub_mul, ← hfapp x, hx, hze]
      rw [hφ x, sub_zero, hXe _ x.property] at hxe
      exact hxe
    rw [← hx, hfapp x, hx0, zero_sub, neg_eq_zero]
    have : x = 0 := Subtype.ext hx0
    rw [this, map_zero]
  obtain ⟨D, hBD, hDmax⟩ := exists_maximal_disjoint_of_le (a := B) (b := M₂) hdisj
  have hcompl : IsCompl M₂ (Ideal.span {e}) := (isCompl_span_singleton_idempotent he).symm
  obtain ⟨g, hg, hM₂g, hDg⟩ :=
    exists_isIdempotentElem_of_maximal_disjoint h hDmax (maximal_disjoint_symm hcompl hDmax)
  refine ⟨g, fun x => ?_⟩
  have hxB : (x : R) - (φ x : R) ∈ D := hBD ⟨x, hfapp x⟩
  have hxD : ((x : R) - (φ x : R)) * g = 0 := by
    rw [hDg] at hxB
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxB
    rw [← hc, mul_assoc, sub_mul, one_mul, hg.eq, sub_self, mul_zero]
  have hφg : (φ x : R) * g = (φ x : R) := by
    have hmem : (φ x : R) ∈ Ideal.span ({g} : Set R) := by rw [← hM₂g]; exact hφmem x
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← hc, mul_assoc, hg.eq]
  rw [sub_mul, hφg, sub_eq_zero] at hxD
  exact hxD.symm

/-! ### N&Y Lemma 6.30 (1): `L ⊆ᵉˢˢ l(r(L))` -/

/-- **Nicholson–Yousif, Lemma 6.30 (1)** (mirrored to the left): in a left IN ring every left
ideal `L` is *essential* in `l(r(L))`.

Elementwise: if `x ∈ l(r(L))` (i.e. `r(L) ⊆ r(x)`) and the left ideals `L` and `Rx` meet in `0`,
then `x = 0`.  Indeed `R = r(L ⊓ Rx) = r(L) + r(x) = r(x)`, so `x = x * 1 = 0`. -/
theorem eq_zero_of_mem_lAnn_rAnn_of_disjoint (h : P106.left R) {L : Ideal R} {x : R}
    (hx : ∀ y : R, (∀ z ∈ L, z * y = 0) → x * y = 0)
    (hdisj : Disjoint L (Ideal.span {x})) : x = 0 := by
  have hsplit : ∀ z ∈ L ⊓ Ideal.span ({x} : Set R), z * (1 : R) = 0 := by
    intro z hz
    rw [disjoint_iff] at hdisj
    rw [hdisj, Submodule.mem_bot] at hz
    simp [hz]
  obtain ⟨b, c, hb, hc, hbc⟩ := (h L (Ideal.span {x}) 1).mp hsplit
  have h1 : x * b = 0 := hx b hb
  have h2 : x * c = 0 := hc x (Submodule.mem_span_singleton_self x)
  calc x = x * 1 := (mul_one x).symm
    _ = x * (b + c) := by rw [← hbc]
    _ = 0 := by rw [mul_add, h1, h2, add_zero]

/-- **Nicholson–Yousif, Lemma 6.30 (1)** on the right: in a right IN ring every *principal* right
ideal `xR` is essential in `r(l(x))`.

Elementwise: if `l(x) ⊆ l(y)` and `yR ∩ xR = 0` then `y = 0`.  This is
`eq_zero_of_mem_lAnn_rAnn_of_disjoint` instantiated at `Rᵐᵒᵖ`. -/
theorem eq_zero_of_mem_rAnn_lAnn_of_disjoint (h : P106.right R) {x y : R}
    (hy : ∀ z : R, z * x = 0 → z * y = 0)
    (hdisj : ∀ a b : R, y * a = x * b → y * a = 0) : y = 0 := by
  have hop : MulOpposite.op y = (0 : Rᵐᵒᵖ) := by
    refine eq_zero_of_mem_lAnn_rAnn_of_disjoint (R := Rᵐᵒᵖ) h
      (L := Ideal.span {MulOpposite.op x}) ?_ ?_
    · intro w hw
      have hxw : w.unop * x = 0 := by
        have h0 := hw (MulOpposite.op x) (Submodule.mem_span_singleton_self _)
        have : MulOpposite.op (w.unop * x) = (0 : Rᵐᵒᵖ) := h0
        simpa using congrArg MulOpposite.unop this
      have : MulOpposite.op (w.unop * y) = (0 : Rᵐᵒᵖ) := by
        rw [hy _ hxw]; rfl
      exact this
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro w ⟨hwx, hwy⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hwx
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hwy
      have hcx : w = MulOpposite.op (x * c.unop) := by
        rw [← hc]; rfl
      have hdy : w = MulOpposite.op (y * d.unop) := by
        rw [← hd]; rfl
      have heq : y * d.unop = x * c.unop := by
        have := hcx.symm.trans hdy
        exact MulOpposite.op_injective this.symm
      rw [hdy, hdisj _ _ heq]
      rfl
  simpa using congrArg MulOpposite.unop hop

/-- **Nicholson–Yousif, Lemma 6.30 (2)** (mirrored to the left): in a left IN ring, a left ideal
whose right annihilator lies in `J(R)` is *essential* in `_R R`.

Elementwise: if `r(L) ⊆ J` and `L ⊓ Rx = ⊥` then `x = 0`.  Indeed `R = r(L) + r(x) ⊆ J + r(x)`
forces `r(x) ∋ 1 - b` with `b ∈ J`, a unit, so `x = 0`. -/
theorem eq_zero_of_rAnn_le_jacobson_of_disjoint (h : P106.left R) {L : Ideal R} {x : R}
    (hJ : ∀ y : R, (∀ z ∈ L, z * y = 0) → y ∈ Ring.jacobson R)
    (hdisj : Disjoint L (Ideal.span {x})) : x = 0 := by
  have hsplit : ∀ z ∈ L ⊓ Ideal.span ({x} : Set R), z * (1 : R) = 0 := by
    intro z hz
    rw [disjoint_iff] at hdisj
    rw [hdisj, Submodule.mem_bot] at hz
    simp [hz]
  obtain ⟨b, c, hb, hc, hbc⟩ := (h L (Ideal.span {x}) 1).mp hsplit
  have hbJ : b ∈ Ring.jacobson R := hJ b hb
  have hcu : IsUnit c := by
    have hcb : c = 1 - b := by rw [eq_sub_iff_add_eq, add_comm, ← hbc]
    rw [hcb]
    exact isUnit_one_sub_of_mem_jacobson hbJ
  have h2 : x * c = 0 := hc x (Submodule.mem_span_singleton_self x)
  obtain ⟨u, hu⟩ := hcu
  have : x * c * (↑u⁻¹ : R) = 0 := by rw [h2, zero_mul]
  rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at this

/-! ### The Kasch condition, elementwise -/

/-- **Left Kasch, elementwise**: in a left Kasch ring every *proper* left ideal has a nonzero
right annihilator.

Given `L ≠ ⊤`, enlarge it to a maximal left ideal `M`; the Kasch hypothesis embeds the simple
module `R ⧸ M` into `_R R` as a minimal left ideal, and the image `c` of `1 + M` is a nonzero
element killed on the left by all of `M ⊇ L`. -/
theorem exists_ne_zero_forall_mul_eq_zero_of_p81_left (h : P81.left R) {L : Ideal R}
    (hL : L ≠ ⊤) : ∃ c : R, c ≠ 0 ∧ ∀ z ∈ L, z * c = 0 := by
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hL
  have hsimple : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM.out
  obtain ⟨I, _, ⟨g⟩⟩ := h (R ⧸ M) hsimple
  set c : R := ((g (Submodule.Quotient.mk 1) : I) : R) with hc
  have hg : ∀ r : R, ((g (Submodule.Quotient.mk r) : I) : R) = r * c := by
    intro r
    have hmk : (Submodule.Quotient.mk r : R ⧸ M) = r • (Submodule.Quotient.mk 1 : R ⧸ M) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hmk, map_smul, hc, Submodule.coe_smul, smul_eq_mul]
  refine ⟨c, ?_, ?_⟩
  · intro h0
    have hz : g (Submodule.Quotient.mk 1) = 0 := Submodule.coe_eq_zero.mp (hc ▸ h0)
    have hone : (Submodule.Quotient.mk 1 : R ⧸ M) = 0 := g.map_eq_zero_iff.mp hz
    rw [Submodule.Quotient.mk_eq_zero] at hone
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr hone)
  · intro z hz
    rw [← hg z, (Submodule.Quotient.mk_eq_zero M).mpr (hLM hz), map_zero, ZeroMemClass.coe_zero]

/-! ### N&Y Lemma 6.37: a two-sided IN, one-sided Kasch ring is dual on that side -/

/-- **Nicholson–Yousif, Lemma 6.37** (mirrored to the left): a left and right IN ring that is
**left** Kasch satisfies `l(r(L)) = L` for every left ideal `L`, i.e. DART's `PROP_000091` on the
left.

Proof (N&Y p. 152, mirrored).  Let `x ∈ l(r(L))` and put `K = {k | k x ∈ L}`, a left ideal with
`K x = L ⊓ Rx` and `l(x) ⊆ K`.  For `y ∈ r(K)`:
* `l(x) ⊆ l(y)`, since `z x = 0` puts `z` in `K`;
* `yR ∩ xR = 0`: if `y a = x b` then every `k ∈ K` kills `k x b = k y a = 0`, so
  `b` right-annihilates `L ⊓ Rx = K x`; the **left** IN hypothesis splits `b = b₁ + c₁` with
  `L b₁ = 0` and `x c₁ = 0`, and `x b₁ = 0` because `x ∈ l(r(L))`, whence `x b = 0`.

So `y = 0` by the **right** IN hypothesis (`eq_zero_of_mem_rAnn_lAnn_of_disjoint`, i.e.
`xR ⊆ᵉˢˢ r(l(x))`).  Thus `r(K) = 0`, and the Kasch hypothesis forces `K = R`, i.e. `x ∈ L`. -/
theorem p91_left_of_IN_of_kasch (hl : P106.left R) (hr : P106.right R)
    (hk : P81.left R) : P91.left R := by
  intro L
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  let K : Ideal R :=
    { carrier := {k : R | k * x ∈ L}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [add_mul]
        exact L.add_mem ha hb
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [smul_eq_mul, mul_assoc]
        exact L.smul_mem c ha }
  have hmemK : ∀ k : R, k ∈ K ↔ k * x ∈ L := fun _ => Iff.rfl
  have hrK : ∀ y : R, (∀ k ∈ K, k * y = 0) → y = 0 := by
    intro y hy
    refine eq_zero_of_mem_rAnn_lAnn_of_disjoint hr (x := x) ?_ ?_
    · intro z hz
      refine hy z ?_
      rw [hmemK, hz]
      exact L.zero_mem
    · intro a b hab
      have hKb : ∀ z ∈ L ⊓ Ideal.span ({x} : Set R), z * b = 0 := by
        intro z hz
        obtain ⟨hzL, hzs⟩ := hz
        obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hzs
        have hkK : k ∈ K := by rw [hmemK, hk]; exact hzL
        have hzk : z * b = k * (x * b) := by rw [← hk, mul_assoc]
        rw [hzk, ← hab, ← mul_assoc, hy k hkK, zero_mul]
      obtain ⟨b₁, c₁, hb₁, hc₁, hsum⟩ := (hl L (Ideal.span {x}) b).mp hKb
      have h1 : x * b₁ = 0 := hx b₁ hb₁
      have h2 : x * c₁ = 0 := hc₁ x (Submodule.mem_span_singleton_self x)
      have hxb : x * b = 0 := by rw [hsum, mul_add, h1, h2, add_zero]
      rw [hab, hxb]
  have hKtop : K = ⊤ := by
    by_contra hne
    obtain ⟨c, hc0, hc⟩ := exists_ne_zero_forall_mul_eq_zero_of_p81_left hk (L := K) hne
    exact hc0 (hrK c hc)
  have h1 : (1 : R) ∈ K := hKtop ▸ Submodule.mem_top
  rw [hmemK, one_mul] at h1
  exact h1

/-- **Nicholson–Yousif, Lemma 6.37**: a left and right IN ring that is **right** Kasch satisfies
`r(l(T)) = T` for every right ideal `T`, i.e. DART's `PROP_000091` on the right. -/
theorem p91_right_of_IN_of_kasch (hl : P106.left R) (hr : P106.right R)
    (hk : P81.right R) : P91.right R :=
  p91_left_of_IN_of_kasch (R := Rᵐᵒᵖ) hr ((RingProperty.left_iff_right_op R).mp hl) hk

/-! ### The endgame: a dual ring with ACC on right annihilators is quasi-Frobenius -/

/-- In a **right dual** ring every right ideal is a right annihilator, so the ascending chain
condition on right annihilators (`P89.right`) is plain right-Noetherianness. -/
theorem isNoetherianRing_op_of_p91_right (hR : P91.right R) (hacc : P89.right R) :
    IsNoetherianRing Rᵐᵒᵖ := by
  rw [isNoetherianRing_iff]
  refine isNoetherian_mk ?_
  refine wellFoundedGT_of_forall_exists_succ_le fun a => ?_
  have hann : ∀ n, ∃ X : Set Rᵐᵒᵖ,
      ((a n : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) = {c : Rᵐᵒᵖ | ∀ x ∈ X, c * x = 0} :=
    fun n => ⟨{y : Rᵐᵒᵖ | ∀ b ∈ (a n : Ideal Rᵐᵒᵖ), b * y = 0}, (hR (a n)).symm⟩
  have hmono : ∀ n, ((a n : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) ⊆ ((a (n + 1) : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) :=
    fun n => by exact_mod_cast a.monotone (Nat.le_succ n)
  obtain ⟨n, hn⟩ := hacc (fun n => ((a n : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ)) hann hmono
  exact ⟨n, by exact_mod_cast hn⟩

/-- **A dual ring with ACC on right annihilators is quasi-Frobenius.**

`P91.right` makes every right ideal a right annihilator, so `P89.right` says `Rᵐᵒᵖ` is
Noetherian; `isArtinianRing_of_P91_left` then makes `R` left Artinian, hence left Noetherian by
Hopkins–Levitzki, and `P19_of_isNoetherianRing_of_dual` (Lam (15.1)) finishes. -/
theorem p19_of_dual_of_p89_right (hL : P91.left R) (hR : P91.right R) (hacc : P89.right R) :
    P19 R := by
  have hn : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_op_of_p91_right hR hacc
  have hart : IsArtinianRing R := isArtinianRing_of_P91_left hn hL
  have hnoeth : IsNoetherianRing R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr hart
  exact P19_of_isNoetherianRing_of_dual hnoeth hL hR

/-- **`LOG_000199` with the two-sided Kasch condition as an extra hypothesis.**  This is
Camillo–Nicholson–Yousif, Corollary 14 (= Nicholson–Yousif, Corollary 6.40) once the Kasch
conditions have been established. -/
theorem p19_of_IN_of_kasch_of_p89_right (hl : P106.left R) (hr : P106.right R)
    (hkl : P81.left R) (hkr : P81.right R) (hacc : P89.right R) : P19 R :=
  p19_of_dual_of_p89_right (p91_left_of_IN_of_kasch hl hr hkl)
    (p91_right_of_IN_of_kasch hl hr hkr) hacc

end IkedaNakayama

end DartLean
