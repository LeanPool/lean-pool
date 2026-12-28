/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullF
public import LeanPool.MandelbrotLocalConnectivity.SectTop

/-! # The top theorem without [Mil00b, Lemma 8.1]

`LitRen.Mil00bS` is replaced by `LitRen.Mil00bT`: the field `pull` ([Mil00b, Lemma 8.1] and the
quadratic-like map constructed after it) is proved (`LitRen.pull_of`). What remains of [Mil00b] in
this structure: `wake`, `root`, both parts of Theorem 1.2.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (cut)

/--
**[Mil00b, Theorem 1.2], the parts that are used for `LitRen`.** `Mil00bS` without its field
`pull`, which is proved (`Mil00bT.full`). BOTH FIELDS ARE PROVED where used
(`LitRen.Mil00bU.full`), for `c ∈ M`. `Crit (R c) (fill c) (f c) n c y t t'` says that the rays `t
< t'` in `(0, 1)`, of exact period `n`, bound the critical value sector, based at `y`.
-/
structure Mil00bT (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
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

/-- `Mil00bS` from `Mil00bT`: the field `pull` is proved -/
theorem Mil00bT.full {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (P : Mil00bT Φ R)
    (hRM : Ident.RiemannMapping) (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R)
    (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) : Mil00bS Φ R :=
  ⟨pull_of hRM hJ hR hY hRY hRL, P.wake, P.root⟩

end MLC.LitRen

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit

end MLC
