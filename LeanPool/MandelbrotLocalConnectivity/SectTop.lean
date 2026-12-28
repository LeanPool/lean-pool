/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NontrivA
public import LeanPool.MandelbrotLocalConnectivity.CasesB
public import LeanPool.MandelbrotLocalConnectivity.RayLG

/-! # The top theorem without [Mil00b, Theorem 1.1] and [Mil00b, Theorem 1.4]

`LitRen.Mil00bR` is replaced by `LitRen.Mil00bS`: the fields `sector` (`LitRen.sector_of`) and
`nontrivial` (`LitRen.HypN.nontrivial`) are proved. What remains of [Mil00b] in this structure:
`pull`, `wake`, `root`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (cut)

/--
**[Mil00b], the parts on orbit portraits that are used for `LitRen`, without the ray period,
Theorem 1.1, Theorem 1.4 and Lemma 2.7.** `Mil00bR` without its fields `sector` and `nontrivial`,
which are proved (`Mil00bS.full`). ALL FIELDS ARE PROVED where used (`LitRen.Mil00bT.full`), for
`c ∈ M`. `Crit (R c) (fill c) (f c) n c y t t'` says that the rays `t < t'` in `(0, 1)`, of exact
period `n`, bound the critical value sector, based at `y`.
-/
structure Mil00bS (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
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
  **Theorem 1.2** for a parabolic orbit: "A quadratic map `f_c` … has a parabolic orbit with
  portrait `P` if and only if `c = r_P`", where `r_P` is the common landing point of the parameter
  rays `t₋`, `t₊`. Here for the multiplier `1`.
  -/
  root :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' → deriv (f c)^[n] y = 1 → Portrait Φ n t t' c

/-- `Mil00bR` from `Mil00bS`: the fields `sector` and `nontrivial` are proved -/
theorem Mil00bS.full {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (P : Mil00bS Φ R)
    (hF : RootMap.Flower) (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R)
    (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) : Mil00bR Φ R :=
  ⟨sector_of hJ hR hY hRY hRL, P.pull, P.wake, fun _ hc _ _ hn hp hd =>
    HypN.nontrivial ⟨hJ, hR, hY, hRY, hRL, P.pull⟩ (RootMap.oneCycle hF) hc hn hp hd,
    P.root⟩

end MLC.LitRen

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit

end MLC
