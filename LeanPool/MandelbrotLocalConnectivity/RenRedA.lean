/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenD
public import LeanPool.MandelbrotLocalConnectivity.RootMap
public import LeanPool.MandelbrotLocalConnectivity.StarRotC

/-! # The ray period at a parabolic point of multiplier one

`rayPeriod`: the field `rayPeriod` of `LitRen.Mil00bP` ([Mil00b, Section 1, before Theorem 1.4],
there quoted from [GM]) from the flower theorem and `Centers.RaysLand`: by `RootMap.rays_fixed` a
ray that lands at `y` is fixed by `f_c^n`, `n` the
period of `y`; it is not fixed by `f_c^k`, `k < n`, because it lands at one point only. `Mil00bQ`
is `Mil00bP` without this field. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (cut)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ}

/-- **The field `rayPeriod` of `Mil00bP`.** -/
theorem rayPeriod (hF : RootMap.Flower) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ),
        0 < n →
          Function.minimalPeriod (f c) y = n →
            deriv (f c)^[n] y = 1 → ∀ θ : ℝ, Lands R c θ y → PerAng n θ :=
  by
  intro c hc n y hn hper hd θ hl
  have hy : (f c)^[n] y = y := by rw [← hper]; exact Function.iterate_minimalPeriod
  have X := StarRot.dyn hR hY hRY hc
  constructor
  · obtain ⟨a, ha⟩ :=
      RootMap.rays_fixed hF hRL (ext_of_boe hY) (Gr_fill (zero_fill hc)) hn hy
        (hd ▸ (Pseudo.f_iter_diff c n y).hasDerivAt) (StarRot.lands_iff hRY hc hl)
    exact ⟨a, by linarith⟩
  · intro k hk hkn m hm
    have h1 : Lands R c (2 ^ k * θ) ((f c)^[k] y) := X.ld_iter hl k
    rw [hm] at h1
    have h2 : (f c)^[k] y = y := tendsto_nhds_unique h1 (X.ld_add m hl)
    have h3 :=
      Function.IsPeriodicPt.minimalPeriod_le hk
        (show Function.IsPeriodicPt (f c) k y from h2)
    omega

/--
**[Mil00b], the parts on orbit portraits that are used for `LitRen`, without the ray period.**
`Mil00bP` without its field `rayPeriod`, which is proved (`Mil00bQ.full`). ALL FIELDS ARE PROVED
where used (`LitRen.Mil00bR.full`), for `c ∈ M`. `Crit (R c) (fill c) (f c) n c y t t'` says that
the rays `t < t'` in `(0, 1)`, of exact period `n`, bound the critical value sector, based at `y`.
-/
structure Mil00bQ (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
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
  **Theorem 1.2** for a parabolic orbit: "A quadratic map `f_c` … has a parabolic orbit with
  portrait `P` if and only if `c = r_P`", where `r_P` is the common landing point of the parameter
  rays `t₋`, `t₊`. Here for the multiplier `1`.
  -/
  root :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' → deriv (f c)^[n] y = 1 → Portrait Φ n t t' c

/-- `Mil00bP` with its field `rayPeriod` proved -/
theorem Mil00bQ.full (P : Mil00bQ Φ R) (hF : RootMap.Flower) (hR : Pseudo.Rays R)
    (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) : Mil00bP Φ R :=
  ⟨P.sector, P.cases, P.pull, P.wake, P.nontrivial, rayPeriod hF hR hY hRY hRL, P.root⟩

end MLC.LitRen
