/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WakeDD
public import LeanPool.MandelbrotLocalConnectivity.PullTop

/-! # The top theorem without the first part of [Mil00b, Theorem 1.2]

`LitRen.Mil00bT` is replaced by `LitRen.Mil00bU`: the field `wake` is proved (`WakeD.wake_of`).
What remains of [Mil00b] in this structure: `root`, the parabolic part of Theorem 1.2.
-/

@[expose] public section

namespace MLC.LitRen
open MLC.Fib MLC.StarRot
open MLC.Prim (fill)

/--
**[Mil00b, Theorem 1.2], the part for a parabolic orbit.** `Mil00bT` without its field `wake`,
which is proved (`Mil00bU.full`). THE FIELD IS PROVED where used (`RootP.mil00bU`), for `c ∈ M`.
`Crit (R c) (fill c) (f c) n c y t t'` says that the rays `t < t'` in `(0, 1)`, of exact
period `n`, bound the critical value sector, based at `y`. -/
structure Mil00bU (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  /--
  **Theorem 1.2** for a parabolic orbit: "A quadratic map `f_c` … has a parabolic orbit with
  portrait `P` if and only if `c = r_P`", where `r_P` is the common landing point of the parameter
  rays `t₋`, `t₊`. Here for the multiplier `1`.
  -/
  root :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' → deriv (f c)^[n] y = 1 → Portrait Φ n t t' c

/-- `Mil00bT` from `Mil00bU`: the field `wake` is proved -/
theorem Mil00bU.full {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (P : Mil00bU Φ R)
    (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) (hΦ : Crossing.ExtMap Φ)
    (dh : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) : Mil00bT Φ R :=
  ⟨WakeD.wake_of hJ hR hY hRY hRL hΦ dh, P.root⟩

end MLC.LitRen

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit

end MLC
