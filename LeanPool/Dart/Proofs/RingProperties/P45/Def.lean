/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
import Mathlib.Tactic.NoncommRing

/-! ### Auxiliary lemmas towards Dischinger's theorem

DART flags `PROP_000045` (strongly π-regular) as `symmetric`, which is Dischinger's theorem
(F. Dischinger, *Sur les anneaux fortement π-réguliers*, C. R. Acad. Sci. Paris Sér. A **283**
(1976), 571–573): a ring is strongly π-regular on the left iff on the right. The lemmas here
implement the modern reduction of that theorem, following the architecture made explicit in
S. J. Dittmer, D. Khurana, P. P. Nielsen, *On a question of Hartwig and Luh*, Bull. Aust. Math.
Soc. **89** (2014), 271–278 (their §3, with the module-theoretic steps of their Lemma 3.3 /
Theorem 3.4 recast below as pure ring-element computations):

1. `mul_eq_one_comm` — a strongly π-regular ring is Dedekind-finite;
2. `exists_regular_witness` — **Dischinger's hard step** (the ring is π-regular; per
   Dittmer–Khurana–Nielsen "the most difficult portion" of Dischinger's proof), proved via
   `dischinger_key_lemma`, T. Y. Lam's simplification of Dischinger's argument (*Excursions in
   Ring Theory*, Springer, 2026, Lemma 4.18 and proof of Theorem 4.17);
3. `exists_left_witness` — given 1 and 2, the side flip `a = w·a²` by an explicit
   idempotent computation (no exchange-ring or module theory needed);
4. `P45.symmetric` — the assembly.

Note that the side symmetry is genuinely a *ring-level* theorem: element-wise it is false
(Dittmer–Khurana–Nielsen construct `a` with `aR = a²R` but `Ra ≠ Ra²` in a Dedekind-finite
ring), so `exists_regular_witness` really must consume the global hypothesis `H`. -/

@[expose] public section

namespace DartLean

namespace P45



variable {R : Type*} [Ring R]

/-- Iterating the strong π-regularity witness: from `aⁿ = aⁿ⁺¹y` we get `aⁿ = aⁿ⁺ᵏyᵏ`. -/
theorem pow_eq_pow_add_mul_pow (a y : R) (n : ℕ) (h : a ^ n = a ^ (n + 1) * y) (k : ℕ) :
    a ^ n = a ^ (n + k) * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : a ^ (n + k) = a ^ (n + k + 1) * y := by
      calc a ^ (n + k) = a ^ k * a ^ n := by rw [add_comm n k, pow_add]
      _ = a ^ k * (a ^ (n + 1) * y) := by rw [← h]
      _ = a ^ (n + k + 1) * y := by
        rw [← mul_assoc, ← pow_add, show k + (n + 1) = n + k + 1 by omega]
    calc a ^ n = a ^ (n + k) * y ^ k := ih
    _ = a ^ (n + k + 1) * y * y ^ k := by rw [← step]
    _ = a ^ (n + (k + 1)) * y ^ (k + 1) := by
      rw [mul_assoc, ← pow_succ' y k, show n + k + 1 = n + (k + 1) by omega]

/-- A strongly π-regular ring is Dedekind-finite: if `uv = 1` then `vu = 1`.
(Apply the hypothesis to `v`: `vⁿ = vⁿ⁺¹c`, left-multiply by `uⁿ` to get `1 = vc`,
then `u = u(vc) = (uv)c = c`.) -/
theorem mul_eq_one_comm (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y)
    (u v : R) (huv : u * v = 1) : v * u = 1 := by
  obtain ⟨n, c, hn, hc⟩ := H v
  have hpow : ∀ k, u ^ k * v ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc u ^ (k + 1) * v ^ (k + 1) = (u ^ k * u) * (v * v ^ k) := by
            rw [pow_succ, pow_succ']
      _ = u ^ k * ((u * v) * v ^ k) := by noncomm_ring
      _ = u ^ k * v ^ k := by rw [huv, one_mul]
      _ = 1 := ih
  have hvc : v * c = 1 := by
    calc v * c = 1 * (v * c) := (one_mul _).symm
    _ = (u ^ n * v ^ n) * (v * c) := by rw [hpow n]
    _ = u ^ n * (v ^ (n + 1) * c) := by rw [pow_succ]; noncomm_ring
    _ = u ^ n * v ^ n := by rw [← hc]
    _ = 1 := hpow n
  have huc : u = c := by
    calc u = u * (v * c) := by rw [hvc, mul_one]
    _ = (u * v) * c := by rw [mul_assoc]
    _ = c := by rw [huv, one_mul]
  rw [huc, hvc]

/-- The key lemma of Dischinger's proof, in T. Y. Lam's simplified form (*Excursions in Ring
Theory*, Springer, 2026, Lemma 4.18; an earlier version of the same argument is in Y. Hirano,
*Some studies on strongly π-regular rings*, Math. J. Okayama Univ. **20** (1978), 141–149):
if `X = X²Y`, `Y = Y²Z`, and `W := Z - X` satisfies `Wᵏ = Wᵏ⁺¹·r` for some `k ≥ 1`, then
`X = XYX`. The proof is a purely equational computation: `X = XYZ` and `XW = 0`, whence
`YᵏWᵏ = YW` for all `k ≥ 1`, so `YW = YW·Wr`; then `XYW = X - XYX` kills itself:
`XYW = (XYW·W)·r = 0` since `(X - XYX)·W = XW - XY(XW) = 0`. -/
theorem dischinger_key_lemma (X Y Z r : R) (k : ℕ) (hk : 0 < k)
    (hX : X = X * X * Y) (hY : Y = Y * Y * Z)
    (hW : (Z - X) ^ k = (Z - X) ^ (k + 1) * r) :
    X = X * Y * X := by
  set W := Z - X with hWdef
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  -- X = XYZ
  have h1 : X = X * Y * Z := by
    calc X = X * X * Y := hX
    _ = X * X * (Y * Y * Z) := by rw [← hY]
    _ = (X * X * Y) * (Y * Z) := by noncomm_ring
    _ = X * (Y * Z) := by rw [← hX]
    _ = X * Y * Z := (mul_assoc _ _ _).symm
  -- XW = 0
  have hXZ : X * X = X * Z := by
    calc X * X = X * (X * Y * Z) := by rw [← h1]
    _ = (X * X * Y) * Z := by noncomm_ring
    _ = X * Z := by rw [← hX]
  have h2 : X * W = 0 := by rw [hWdef, mul_sub, hXZ, sub_self]
  -- Y²W² = YW, hence YᵏWᵏ = YW for all k ≥ 1
  have hbase : Y * Y * (W * W) = Y * W := by
    have expand : Y * Y * (W * W) = (Y * Y * Z) * W - Y * Y * (X * W) := by
      rw [hWdef]; noncomm_ring
    rw [expand, ← hY, h2, mul_zero, sub_zero]
  have h3 : ∀ j : ℕ, Y ^ (j + 1) * W ^ (j + 1) = Y * W := by
    intro j
    induction j with
    | zero => rw [pow_one, pow_one]
    | succ j ih =>
      calc Y ^ (j + 1 + 1) * W ^ (j + 1 + 1) = (Y * Y ^ (j + 1)) * (W ^ (j + 1) * W) := by
            rw [pow_succ' Y (j + 1), pow_succ W (j + 1)]
      _ = Y * (Y ^ (j + 1) * W ^ (j + 1)) * W := by noncomm_ring
      _ = Y * (Y * W) * W := by rw [ih]
      _ = Y * Y * (W * W) := by noncomm_ring
      _ = Y * W := hbase
  -- YW absorbs Wr on the right
  have h4 : Y * W = Y * W * (W * r) := by
    calc Y * W = Y ^ (k' + 1) * W ^ (k' + 1) := (h3 k').symm
    _ = Y ^ (k' + 1) * (W ^ (k' + 1 + 1) * r) := by conv_lhs => rw [hW]
    _ = Y ^ (k' + 1) * (W ^ (k' + 1) * W * r) := by rw [pow_succ W (k' + 1)]
    _ = (Y ^ (k' + 1) * W ^ (k' + 1)) * (W * r) := by noncomm_ring
    _ = Y * W * (W * r) := by rw [h3 k']
  -- XYW = X - XYX and (XYW)·W = 0, so XYW = 0
  have h5 : X * Y * W = X - X * Y * X := by rw [hWdef, mul_sub, ← h1]
  have h6 : (X * Y * W) * W = 0 := by
    calc (X * Y * W) * W = (X - X * Y * X) * W := by rw [h5]
    _ = X * W - X * Y * (X * W) := by noncomm_ring
    _ = 0 := by rw [h2, mul_zero, sub_zero]
  have h7 : X * Y * W = 0 := by
    calc X * Y * W = X * (Y * W) := by rw [mul_assoc]
    _ = X * (Y * W * (W * r)) := by rw [← h4]
    _ = ((X * Y * W) * W) * r := by noncomm_ring
    _ = 0 := by rw [h6, zero_mul]
  have h8 : X - X * Y * X = 0 := by rw [← h5]; exact h7
  exact (sub_eq_zero.mp h8)

/-- **Dischinger's hard step** (π-regularity): in a strongly π-regular ring, every element `a`
with `a = a²x` is von Neumann regular. This is "the most difficult portion" of Dischinger's
proof (Dittmer–Khurana–Nielsen, Bull. Aust. Math. Soc. 89 (2014), remark after Corollary 3.5),
and is genuinely ring-level: in `F⟨a,x : a = a²x⟩` the element `a` is *not* regular, so the
global hypothesis `H` really is consumed — here on the two auxiliary elements `x` and
`cᵐ - aᵐ` (where `c` is the witness for `x` at index `m`). The argument follows T. Y. Lam's
simplification of Dischinger's proof via `dischinger_key_lemma` above, applied to `X := aᵐ`,
`Y := xᵐ`, `Z := cᵐ`. -/
theorem exists_regular_witness
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y)
    (a x : R) (h1 : a * (a * x) = a) : ∃ z : R, a * (z * a) = a := by
  -- `aʲ⁺¹ = aʲ⁺²·x` for every `j`
  have ham : ∀ j : ℕ, a ^ (j + 1) = a ^ (j + 1 + 1) * x := by
    intro j
    induction j with
    | zero => rw [pow_one, sq, mul_assoc, h1]
    | succ j ih =>
      calc a ^ (j + 1 + 1) = a * a ^ (j + 1) := pow_succ' a (j + 1)
      _ = a * (a ^ (j + 1 + 1) * x) := by rw [ih]
      _ = (a * a ^ (j + 1 + 1)) * x := (mul_assoc a _ x).symm
      _ = a ^ (j + 1 + 1 + 1) * x := by rw [pow_succ' a (j + 1 + 1)]
  obtain ⟨m, c, hm, hc⟩ := H x
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  -- `X := aᵐ`, `Y := xᵐ`, `Z := cᵐ` satisfy `X = X²Y` and `Y = Y²Z`
  have hX : a ^ (m' + 1) = a ^ (m' + 1) * a ^ (m' + 1) * x ^ (m' + 1) := by
    have h := pow_eq_pow_add_mul_pow a x (m' + 1) (ham m') (m' + 1)
    rwa [pow_add a (m' + 1) (m' + 1)] at h
  have hY : x ^ (m' + 1) = x ^ (m' + 1) * x ^ (m' + 1) * c ^ (m' + 1) := by
    have h := pow_eq_pow_add_mul_pow x c (m' + 1) hc (m' + 1)
    rwa [pow_add x (m' + 1) (m' + 1)] at h
  -- apply `H` to `W := cᵐ - aᵐ` and feed everything to the key lemma
  obtain ⟨k, r, hk, hw⟩ := H (c ^ (m' + 1) - a ^ (m' + 1))
  have key : a ^ (m' + 1) = a ^ (m' + 1) * x ^ (m' + 1) * a ^ (m' + 1) :=
    dischinger_key_lemma (a ^ (m' + 1)) (x ^ (m' + 1)) (c ^ (m' + 1)) r k hk hX hY hw
  -- `a = aᵐ·(a·xᵐ)`, so `a = aᵐ·xᵐ·a` by the key identity
  have haT : a = a ^ (m' + 1) * (a * x ^ (m' + 1)) := by
    have h := pow_eq_pow_add_mul_pow a x 1 (ham 0) (m' + 1)
    rwa [pow_one, add_comm 1 (m' + 1), pow_succ, mul_assoc] at h
  have hfin : a = a ^ (m' + 1) * x ^ (m' + 1) * a := by
    calc a = a ^ (m' + 1) * (a * x ^ (m' + 1)) := haT
    _ = (a ^ (m' + 1) * x ^ (m' + 1) * a ^ (m' + 1)) * (a * x ^ (m' + 1)) := by rw [← key]
    _ = a ^ (m' + 1) * x ^ (m' + 1) * (a ^ (m' + 1) * (a * x ^ (m' + 1))) := by noncomm_ring
    _ = a ^ (m' + 1) * x ^ (m' + 1) * a := by rw [← haT]
  refine ⟨a ^ m' * x ^ (m' + 1), ?_⟩
  calc a * (a ^ m' * x ^ (m' + 1) * a) = (a * a ^ m') * (x ^ (m' + 1) * a) := by noncomm_ring
  _ = a ^ (m' + 1) * (x ^ (m' + 1) * a) := by rw [← pow_succ' a m']
  _ = a ^ (m' + 1) * x ^ (m' + 1) * a := (mul_assoc _ _ _).symm
  _ = a := hfin.symm

/-- The side flip: if `a = a²x`, `a` is regular, and the ring is Dedekind-finite, then
`a = w·a²`. This is an element-wise recasting of Dittmer–Khurana–Nielsen's Lemma 3.3 +
Theorem 3.4 (specialised to the right ideal `r_R(a)`), with all module/exchange theory
eliminated: writing `e := ya`, one checks `(ya² + 1 - ya)·(yaxya + 1 - ya) = 1` purely
equationally; Dedekind-finiteness flips the product, and then the idempotent
`g := ya - yaxya²` satisfies `g = g·(c'c)·g = 0` since `a²g = 0` and `(1-ya)g = 0`,
which yields `ya = yaxya²` and hence `a = a(ya) = (axy)·a²`. -/
theorem exists_left_witness (hdf : ∀ u v : R, u * v = 1 → v * u = 1)
    (a x y : R) (h1 : a * (a * x) = a) (h2 : a * (y * a) = a) :
    ∃ w : R, a = w * (a * a) := by
  have hA : ∀ t : R, a * (a * (x * t)) = a * t := fun t => by
    calc a * (a * (x * t)) = (a * (a * x)) * t := by noncomm_ring
    _ = a * t := by rw [h1]
  have hB : ∀ t : R, a * (y * (a * t)) = a * t := fun t => by
    calc a * (y * (a * t)) = (a * (y * a)) * t := by noncomm_ring
    _ = a * t := by rw [h2]
  -- c·c' = 1 where c = ya² + 1 - ya and c' = yaxya + 1 - ya
  have hcc' : (y * (a * a) + 1 - y * a) * (y * (a * (x * (y * a))) + 1 - y * a) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hA, hB, h2]
    noncomm_ring
  -- Dedekind-finiteness flips it: c'·c = 1
  have hc'c : (y * (a * (x * (y * a))) + 1 - y * a) * (y * (a * a) + 1 - y * a) = 1 :=
    hdf _ _ hcc'
  -- g := ya - yaxya² is idempotent
  have hgg : (y * a - y * (a * (x * (y * (a * a))))) * (y * a - y * (a * (x * (y * (a * a)))))
      = y * a - y * (a * (x * (y * (a * a)))) := by
    simp only [mul_sub, sub_mul, mul_assoc, hA, hB, h2]
    noncomm_ring
  -- g·(c'c)·g = g by hc'c ...
  have h5 : (y * a - y * (a * (x * (y * (a * a)))))
      * ((y * (a * (x * (y * a))) + 1 - y * a) * (y * (a * a) + 1 - y * a))
      * (y * a - y * (a * (x * (y * (a * a))))) = y * a - y * (a * (x * (y * (a * a)))) := by
    rw [hc'c, mul_one]; exact hgg
  -- ... but the same product vanishes equationally (a²g = 0 and (1-ya)g = 0)
  have h6 : (y * a - y * (a * (x * (y * (a * a)))))
      * ((y * (a * (x * (y * a))) + 1 - y * a) * (y * (a * a) + 1 - y * a))
      * (y * a - y * (a * (x * (y * (a * a))))) = 0 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hA, hB, h2]
    noncomm_ring
  -- hence g = 0, i.e. ya = yaxya²
  have hgeq : y * a = y * (a * (x * (y * (a * a)))) := sub_eq_zero.mp (h5.symm.trans h6)
  refine ⟨a * (x * y), ?_⟩
  calc a = a * (y * a) := h2.symm
  _ = a * (y * (a * (x * (y * (a * a))))) := by rw [← hgeq]
  _ = a * (x * (y * (a * a))) := hB _
  _ = a * (x * y) * (a * a) := by noncomm_ring

end P45

/-- DART's `PROP_000045`, "strongly π-regular".

**Reformulation note.** DART states this literally as: for all `x ∈ R`, the descending chain
of principal ideals `xR ⊇ x²R ⊇ x³R ⊇ …` terminates. Rather than formalizing an infinite
chain of ideals plus a stabilization predicate, we use the standard elementwise equivalent
found throughout the literature: the chain `xⁿR` stabilizes exactly when some term is
contained in the next one, i.e. `xⁿ ∈ xⁿ⁺¹R` for some `n`, since `xⁿ⁺¹R ⊆ xⁿR` always holds
and `xⁿ ∈ xⁿ⁺¹R` forces `xᵐR = xⁿR` for all `m ≥ n`. So:

  `∀ x, ∃ n > 0, ∃ y, x ^ n = x ^ (n + 1) * y`.

**Positivity.** As with `P46` (plain π-regular, the "relaxed" cousin obtained by allowing the
regularity witness at *some* power), we require `0 < n`. With `n = 0` allowed the condition
degenerates to `1 = x * y`, which is *not* vacuous here (it would say every element is left
invertible), so unlike `P46` the `n = 0` case is not trivially satisfiable — but the chain
`xR ⊇ x²R ⊇ …` in DART's phrasing starts at `n = 1`, so `0 < n` is the faithful reading.

**Handedness.** Written as `x ^ n = x ^ (n + 1) * y`, i.e. `xⁿ ∈ xⁿ⁺¹ · R`, matching the
`x ^ n * y`-shaped multiplier convention used elsewhere in this repo (cf. `P46`). Per this
project's convention we do not flip to `Rᵐᵒᵖ` to chase DART's stated side.

**Symmetry.** DART flags `symmetric = true`, and indeed "strongly π-regular on the left" and
"on the right" are classically known to coincide (Dischinger's theorem, 1976). That is a real
theorem, not a syntactic duality: unlike `P46`'s palindromic `aⁿ x aⁿ = aⁿ`, the formula here
privileges a side (`xⁿ = xⁿ⁺¹ y` versus `xⁿ = y xⁿ⁺¹`). The proof below follows the modern
reduction (see the `P45` namespace above): Dedekind-finiteness, Dischinger's hard π-regularity
step (via T. Y. Lam's simplification, `P45.dischinger_key_lemma`), and the explicit side-flip
computation are all fully formalized — the theorem is fully proved. -/
@[dart_property]
def P45 : SymmetricRingProperty where
  toPred R := ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y
  well_defined {R S} _ _ φ h := by
    intro b
    obtain ⟨n, y, hn, hy⟩ := h (φ.symm b)
    refine ⟨n, φ y, hn, ?_⟩
    have := congrArg φ hy
    simpa using this
  symmetric {R} _ h := by
    intro b
    obtain ⟨n, y, hn, hy⟩ := h (MulOpposite.unop b)
    set a := MulOpposite.unop b with ha
    -- `A := aⁿ` satisfies `A·(A·yⁿ) = A`
    have hAA : a ^ n * (a ^ n * y ^ n) = a ^ n := by
      have := P45.pow_eq_pow_add_mul_pow a y n hy n
      rw [← mul_assoc, ← pow_add]
      exact this.symm
    -- Dischinger's hard step: `A` is regular
    obtain ⟨z, hz⟩ := P45.exists_regular_witness h (a ^ n) (y ^ n) hAA
    -- the side flip: `A = w·A²`
    obtain ⟨w, hw⟩ := P45.exists_left_witness (P45.mul_eq_one_comm h) (a ^ n) (y ^ n) z hAA hz
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
    refine ⟨m + 1, MulOpposite.op (w * a ^ m), hn, ?_⟩
    apply MulOpposite.unop_injective
    have hun : ∀ k : ℕ, MulOpposite.unop (b ^ k) = a ^ k := fun k => by
      rw [ha]; exact MulOpposite.unop_pow b k
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, hun, hun]
    calc a ^ (m + 1) = w * (a ^ (m + 1) * a ^ (m + 1)) := hw
    _ = w * (a ^ m * a ^ (m + 1 + 1)) := by
        rw [← pow_add, ← pow_add, show m + 1 + (m + 1) = m + (m + 1 + 1) by omega]
    _ = w * a ^ m * a ^ (m + 1 + 1) := by rw [← mul_assoc]

section

universe v w

private theorem P45.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y) :
    ∀ b : S, ∃ (n : ℕ) (y : S), 0 < n ∧ b ^ n = b ^ (n + 1) * y := by
  intro b
  obtain ⟨n, y, hn, hy⟩ := h (φ.symm b)
  refine ⟨n, φ y, hn, ?_⟩
  have := congrArg φ hy
  simpa using this

/-- `P45` ("pi-regular" / Dischinger) is invariant under `ULift`. -/
theorem P45.ulift_iff : RingPropertyULifts.{v, w} P45 P45 := fun {R : Type v} [Ring R] =>
  ⟨P45.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P45.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
