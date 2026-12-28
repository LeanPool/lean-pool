/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenA
public import LeanPool.MandelbrotLocalConnectivity.LitRenB
public import LeanPool.MandelbrotLocalConnectivity.Fibers

/-! # The literature that replaces `Lit.LitRen`

Statements only. Each field is ONE cited statement; no field is a deduction from several. Sources,
compared with their texts:
* [Mil00b] J. Milnor, *Periodic orbits, externals rays and the Mandelbrot set: an expository
  account*, arXiv math/9905169;
* [McM94] C. McMullen, *Complex dynamics and renormalization*, Annals of Math. Studies 135;
* [DH85] A. Douady, J. H. Hubbard, *On the dynamics of polynomial-like mappings*, Ann. Sci. ENS 18
  (1985).
The proof is in notes-review/LitRen-proof.md and MLC/LitRenE.lean, ... -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (cut)

/-- the angle `θ` has exact period `n` under doubling -/
def PerAng (n : ℕ) (θ : ℝ) : Prop :=
  (∃ m : ℤ, 2 ^ n * θ = θ + m) ∧ ∀ k, 0 < k → k < n → ∀ m : ℤ, 2 ^ k * θ ≠ θ + m

/-- `θ` and `θ'` are on one orbit under doubling -/
def SameOrb (θ θ' : ℝ) : Prop := ∃ (j : ℕ) (m : ℤ), θ' = 2 ^ j * θ + m

/--
**[Mil00b], the parts on orbit portraits that are used for `LitRen`.** ALL FIELDS ARE PROVED where
used (`LitRen.Mil00bQ.full`), for `c ∈ M`. `Crit (R c) (fill c) (f c) n c y t t'` says that the
rays `t < t'` in `(0, 1)`, of exact period `n`, bound the critical value sector, based at `y`.
-/
structure Mil00bP (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  /--
  **Theorem 1.1**: "Let `O` be an orbit of period `p ≥ 1` for `f = f_c`. If there are `v ≥ 2`
  dynamic rays landing at each point of `O`, then there is one and only one sector `S₁` based at
  some point `z₁ ∈ O` which contains the critical value `c = f(0)`, and whose
    closure contains no point other than `z₁` of the orbit `O`." The angles: "let `0 < t₋ < t₊ <
    1` be the angles of the two dynamic rays which bound the critical value sector" (before
    Theorem 1.2); all angles of the portrait have the same period [Lemma 2.3(3)].
  -/
  sector :
    ∀ c ∈ M,
      ∀ (z : ℂ) (n p : ℕ) (θ θ' : ℝ),
        0 < n →
          0 < p →
            (f c)^[p] z = z →
              PerAng n θ →
                Lands R c θ z →
                  Lands R c θ' z →
                    (∀ m : ℤ, θ' ≠ θ + m) →
                      ∃ (j : ℕ) (t t' : ℝ), Crit (R c) (fill c) (f c) n c ((f c)^[j] z) t t'
  /--
  **Lemma 2.7**: "Primitive Case. If `r = 1`, so that every ray which lands on the period `p`
  orbit is mapped to itself by `f^p`, then at most two rays land on each orbit point. Satellite
  Case. If `r > 1`, then `v = r` so that exactly `r` rays land on each orbit point, and
    all of these rays belong to a single cyclic orbit under angle doubling." -/
  cases :
    ∀ c ∈ M,
      ∀ (z : ℂ) (p : ℕ) (θ : ℝ),
        0 < p →
          Function.minimalPeriod (f c) z = p →
            (∃ n, 0 < n ∧ PerAng n θ) →
              Lands R c θ z →
                ((∀ x, Lands R c x z → ∃ m : ℤ, 2 ^ p * x = x + m) ∧
                    ∀ x₁ x₂ x₃,
                      Lands R c x₁ z →
                        Lands R c x₂ z →
                          Lands R c x₃ z →
                            (∃ m : ℤ, x₁ = x₂ + m) ∨
                              (∃ m : ℤ, x₂ = x₃ + m) ∨ ∃ m : ℤ, x₁ = x₃ + m) ∨
                  ∀ x, Lands R c x z → SameOrb θ x
  /--
  **Lemma 8.1**: "The dynamic rays of angle `t₁' = t₋ + ℓ/2^n` and `t₂' = t₊ - ℓ/2^n` land at a
  common point `z' ≠ z₁` in `S ∩ f^{-n}(z₁)`. Let `S' ⊂ S` be the region bounded by `∂S` together
  with these two rays and their common landing point. Then the map `f^n` carries `S'` onto `S` by
  a
    proper map of degree two, with critical value equal to the critical value `f(0) = c`." After
    it, for `z₁` repelling, with a thickened sector `T ⊃ S ∪ D_ε`, `U = T ∩ {G_K < 1}`: "`U'` is
    compactly contained in `U`, and `f_c^n` carries `U'` onto `U` by a proper map of degree two.
    In other words,
    `f_c^n|U'` is a quadratic-like map. Evidently the forward orbit of a point `z ∈ U'` under
    `f_c^n` is contained in `U'` if and only if `z` belongs to the small filled Julia set `K'`",
    and `K'` consists of "all `z` in the closure of `S'` such that the entire forward orbit of `z`
    under `f^n` is
    bounded and contained in" this closure. `U ⊇ closure S ∩ K(f_c)`, since `T` contains `S ∪ D_ε`
    and the two rays. The quadratic-like map is written with Riemann maps, as everywhere in this
    project (`QE`); `e` is its critical point.
  -/
  pull :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' →
          1 < ‖deriv (f c)^[n] y‖ →
            ∃ y' ∈ fill c,
              y' ≠ y ∧
                (f c)^[n] y' = y ∧
                  Lands R c (t + (t' - t) / 2 ^ n) y' ∧
                    Lands R c (t' - (t' - t) / 2 ^ n) y' ∧
                      MapsTo (f c)^[n] (Sec' (R c) n y y' t t') (Sec (R c) y t t') ∧
                        ∃ (U' U : Set ℂ) (e : ℂ),
                          QE (f c)^[n] U' U e ∧
                            (f c)^[n] e = c ∧
                              closure (Sec (R c) y t t') ∩ fill c ⊆ U ∧
                                Kf (f c)^[n] U' =
                                  {z |
                                    z ∈ fill c ∧
                                      ∀ k : ℕ,
                                        ((f c)^[n])^[k] z ∈
                                          closure (Sec' (R c) n y y' t t')}
  /--
  **Theorem 1.2** for a repelling orbit: "The two corresponding parameter rays land at a single
  point `r_P` of the parameter plane. These rays, together with their landing point, cut the plane
  into two open subsets `W_P` and `ℂ ∖ closure W_P` with the following property: A quadratic map
  `f_c` has a repelling
    orbit with portrait `P` if and only if `c ∈ W_P`, and has a parabolic orbit with portrait `P`
    if and only if `c = r_P`"; and "`c = 0` … does not belong to any wake `W_P` with `P ≠ {{0}}`"
    (proof of Corollary 1.3).
  -/
  wake :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' →
          1 < ‖deriv (f c)^[n] y‖ →
            ∃ r,
              Portrait Φ n t t' r ∧
                c ∉ cut Φ t t' r ∧ c ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0
  /--
  **Theorem 1.4**: "If `c` is any parabolic point in `M`, then the portrait `P = P(O)` of its
  parabolic orbit is a non-trivial portrait. That is, if we exclude the special case `c = 1/4`,
  then at least two `K`-rays must land on each parabolic orbit point." Here for the multiplier `1`
  and the
    period `n ≥ 2` (for `c = 1/4` the parabolic point is fixed). -/
  nontrivial :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ),
        2 ≤ n →
          Function.minimalPeriod (f c) y = n →
            deriv (f c)^[n] y = 1 →
              ∃ θ θ' : ℝ, Lands R c θ y ∧ Lands R c θ' y ∧ ∀ m : ℤ, θ' ≠ θ + m
  /--
  **Section 1, before Theorem 1.4**: "suppose that `f_c` has a periodic orbit where the multiplier
  is an `r`-th root of unity, `r ≥ 1`. Then one can show that the ray period for the associated
  portrait is equal to the product `rp`. (See for example [GM].)" Here for `r = 1`.
  (`Orbit.Mil00bL.period` is the
    same statement for `r ≥ 2`.) -/
  rayPeriod :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ),
        0 < n →
          Function.minimalPeriod (f c) y = n →
            deriv (f c)^[n] y = 1 → ∀ θ : ℝ, Lands R c θ y → PerAng n θ
  /--
  **Theorem 1.2** for a parabolic orbit: "A quadratic map `f_c` … has a parabolic orbit with
  portrait `P` if and only if `c = r_P`", where `r_P` is the common landing point of the parameter
  rays `t₋`, `t₊`. Here for the multiplier `1`.
  -/
  root :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' → deriv (f c)^[n] y = 1 → Portrait Φ n t t' c

/--
**[McM94], the parts used for `LitRen`.** ALL FIELDS ARE PROVED where used (`McL.mcM94P'`).
-/
structure McM94P (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  /--
  **Theorem 6.8**: "Conversely, let `x` be a repelling or parabolic periodic point for `f`. Then
  `x` is a landing point, and every ray landing at `x` is periodic with the same period"; here: a
  repelling periodic point is a landing point.
  -/
  landing :
    ∀ c ∈ M,
      ∀ (z : ℂ) (n : ℕ),
        0 < n → (f c)^[n] z = z → 1 < ‖deriv (f c)^[n] z‖ → ∃ θ, Lands R c θ z
  /--
  **Theorem 6.10**: "The `β` fixed point of a quadratic polynomial does not disconnect the filled
  Julia set"; `β` is "the landing point of `R₀`".
  -/
  beta : ∀ y ∈ M, ∀ b, Lands R y 0 b → IsConnected (fill y \ { b })
  /--
  **Theorem 7.3**: "Suppose two distinct small filled Julia sets `K_n(i)` and `K_n(j)` have a
  nonempty intersection. Then `K_n(i) ∩ K_n(j) = {x}`, where `x` is a repelling fixed point of
  `f^n`." The small sets are `K_n(i) = f^i(K_n)`; `f^n : U → V` is a quadratic-like restriction,
  with critical point
    `0`, with connected filled Julia set `K_n`. -/
  almost :
    ∀ (c : ℂ) (n : ℕ) (U V : Set ℂ),
      0 < n →
        TopQL c n U V →
          IsConnected (Kf (f c)^[n] U) →
            ∀ i j,
              i ≤ n →
                j ≤ n →
                  (f c)^[i] '' Kf (f c)^[n] U ≠ (f c)^[j] '' Kf (f c)^[n] U →
                    ∀ x ∈ (f c)^[i] '' Kf (f c)^[n] U ∩ (f c)^[j] '' Kf (f c)^[n] U,
                      (f c)^[n] x = x ∧ 1 < ‖deriv (f c)^[n] x‖

/--
**PROVED** (`Str.strExists`) [DH85, Chapter I, Theorem 1 (the Straightening Theorem) (a)]: "Every
polynomial-like mapping `f : U' → U` of degree `d` is hybrid equivalent to a polynomial `P` of
degree `d`"; for `d = 2` and a connected filled Julia set the polynomial is conjugate to `z² + y`,
`y ∈ M`. The uniqueness is
`Lit.StrUnique`. -/
def StrExists : Prop :=
  ∀ (g : ℂ → ℂ) (U V : Set ℂ),
    QL g U V → 0 ∈ Kf g U → IsConnected (Kf g U) → ∃ y : M, Hyb g (Kf g U) y

/--
**Milnor's small copies are the copies of `T`.** BOTH FIELDS ARE PROVED where used
(`LitRen.portCopies_of'`). `T` lists the small copies as words in the maximal ones.
-/
structure PortCopies (T : TuningData) (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  /--
  [Mil00b, **Theorem 8.2**]: "For each non-trivial orbit portrait `P`, the correspondence `c ↦ P *
  c` defines a continuous embedding of the Mandelbrot set `M` into itself. The image of this
  embedding is just the 'small Mandelbrot set' `P * M ⊂ M` described earlier", and before it "`P *
  (1/4) = r_P`"
    and "`P * c'` varies over the hyperbolic component `H_P`", of period `n`, the ray period
    [Lemma 6.3]. With [Lyu99, **Section 5.1**]: "A Mandelbrot copy is called maximal if it does
    not belong to any other copy except `M₀` itself. These copies are pairwise disjoint, and any
    other copy, except `M₀` itself,
    belongs to a unique maximal one … All the copies `M ≠ M₀` are obtained from `M₀` by iterated
    tunings `M = c_l * … c₁ * M₀`, where `M_k = M_{c_k}` are maximal Mandelbrot copies." So `P *
    M` is the copy of a word. `Fib.Copies` is the converse: the copy of each word is some `P * M`.
  -/
  word :
    ∀ (n : ℕ) (t t' : ℝ) (r : ℂ),
      Portrait Φ n t t' r →
        ∃ u : List T.P,
          u ≠ [] ∧
            T.wordPeriod u = n ∧
              Subtype.val '' T.copy u = copyM Φ R n t t' r ∧ (T.root u : ℂ) = r
  /--
  [Mil00b, **Lemmas 6.1, 6.2**] for the parabolic point `r = r_P`: "having ray period `rp > p`.
  Then `cRoot` lies on the boundary of exactly two hyperbolic components"; "has ray period `rp =
  p`, then `cRoot` lies on the boundary of just one hyperbolic component". And `rp > p` iff `t₋`,
  `t₊` are on one orbit under
    doubling [**Lemma 2.7** and the lines before it; `v ≥ 2`]. The hyperbolic components are the
    main components `T.main v`.
  -/
  attached :
    ∀ (n : ℕ) (t t' : ℝ) (r : ℂ),
      Portrait Φ n t t' r →
        ∀ u : List T.P, u ≠ [] → (T.root u : ℂ) = r → (Prim.Attached T u ↔ SameOrb t t')

end MLC.LitRen
