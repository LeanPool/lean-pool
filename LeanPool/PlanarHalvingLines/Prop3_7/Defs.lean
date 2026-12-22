/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Process
public import LeanPool.PlanarHalvingLines.Segments.Base
public import LeanPool.PlanarHalvingLines.Segments.Lemma4_4
public import LeanPool.PlanarHalvingLines.Segments.Path
public import LeanPool.PlanarHalvingLines.Segments.Descendants
public import LeanPool.PlanarHalvingLines.Segments.Selection
public import LeanPool.PlanarHalvingLines.Segments.SegProps
public import LeanPool.PlanarHalvingLines.Covariance
public import LeanPool.PlanarHalvingLines.MutualInfo.Info
public import LeanPool.PlanarHalvingLines.MutualInfo.Numeric
public import LeanPool.PlanarHalvingLines.MutualInfo.Tree
public import LeanPool.PlanarHalvingLines.MutualInfo.Weights
public import LeanPool.PlanarHalvingLines.MutualInfo.Lemma7_3
public import LeanPool.PlanarHalvingLines.Likelihood
public import LeanPool.PlanarHalvingLines.Prop7_1.CoverAbstract

/-! # Definitions for the segment resampling bound -/

@[expose] public section

noncomputable section


namespace Halving
namespace HorizInfo

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
/-- The link data used by `HorizInfo`, carrying `μ_eq`, `key_eq`, `sc_eq`, `wc_eq`, `dep_le`. -/
structure Link (π : Proc N Φ C) (T : Segments.FlagTree Φ) (θs : ℝ) (dep : C → ℕ) (ky : C → ℤ) :
    Prop where
  μ_eq : ∀ g, π.μ g = T.μ g
  key_eq : ∀ i g, T.key i g = ⌊(π.S g - θs) / 2 * 2 ^ i⌋
  sc_eq : ∀ c, π.sc c = θs + 2 * (ky c : ℝ) / 2 ^ dep c
  wc_eq : ∀ c, π.wc c = 2 / 2 ^ dep c
  dep_le : ∀ l g, dep (π.cell l (π.S g)) ≤ dep (π.cell (l + 1) (π.S g))

section Local

variable (π : Proc N Φ C) (l : ℕ) (g : Φ)

open Classical in
/-- The sum defining the hm in the horiz info calculation. -/
def hm : ℝ := ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g), π.μ g'

open Classical in
/-- The weight given by `if π.hist l g' = π.hist l g then π.μ g' / hm π l g else 0`. -/
def sig (g' : Φ) : ℝ := if π.hist l g' = π.hist l g then π.μ g' / hm π l g else 0

open Classical in
/-- The c0 given by `(π.hist l g).1`. -/
def c0 : C := (π.hist l g).1

open Classical in
/-- The d0 given by `dep (c0 π l g)`. -/
def d0 (dep : C → ℕ) : ℕ := dep (c0 π l g)
open Classical in
/-- The n e given by `dep (π.cOf l g) - dep (c0 π l g)`. -/
def nE (dep : C → ℕ) : ℕ := dep (π.cOf l g) - dep (c0 π l g)

open Classical in
/-- The s n given by `(π.S g' - π.sc (c0 π l g)) / π.wc (c0 π l g)`. -/
def sN (g' : Φ) : ℝ := (π.S g' - π.sc (c0 π l g)) / π.wc (c0 π l g)
open Classical in
/-- The x n given by `(π.x (π.P g') - π.rootX l (π.hist l g)) / rootW (π.hist l g)`. -/
def xN (g' : Φ) : ℝ := (π.x (π.P g') - π.rootX l (π.hist l g)) / rootW (π.hist l g)
open Classical in
/--
The y n given by `(π.y (π.P g') - π.sc (c0 π l g) * π.x (π.P g')) / (π.wc (c0 π l g) * rootW
(π.hist l g))`.
-/
def yN (g' : Φ) : ℝ :=
  (π.y (π.P g') - π.sc (c0 π l g) * π.x (π.P g')) / (π.wc (c0 π l g) * rootW (π.hist l g))

open Classical in
/-- The ccell given by `if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0`. -/
def ccell (j : ℕ) (t : ℝ) : ℕ := if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0

open Classical in
/-- The xn given by `ccell j (xN π l g g')`. -/
def Xn (j : ℕ) (g' : Φ) : ℕ := ccell j (xN π l g g')

end Local

section Pos

variable (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (l : ℕ) (g : Φ)
open Classical in
/-- The sum defining the a seg in the horiz info calculation. -/
def aSeg : ℝ := ∑ p ∈ Ico (d0 π l g dep) (d0 π l g dep + nE π l g dep), T.J p g

end Pos

section Weight

variable (π : Proc N Φ C)

open Classical in
/-- The qc given by `π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g')`. -/
def Qc (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) : ℤ × ℤ :=
  π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g')

open Classical in
/--
The filtered set `(π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧ (Qc π l g (j +
1) g').1 = (Qc π l g (j + 1) g).1` used by `HorizInfo`.
-/
def sameV (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧
    (Qc π l g (j + 1) g').1 = (Qc π l g (j + 1) g).1

open Classical in
/--
The filtered set `(π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧ (Qc π l g (j +
1) g').1 ≠ (Qc π l g (j + 1) g).1` used by `HorizInfo`.
-/
def other (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧
    (Qc π l g (j + 1) g').1 ≠ (Qc π l g (j + 1) g).1

variable {π}

open Classical in
/--
The hw given by `if Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g then Proc.uInfo hH l g j
else 0`.
-/
def hw (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  if Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g then Proc.uInfo hH l g j else 0

open Classical in
/-- The numerical px used in the horiz info estimate. -/
def px (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  (∑ q ∈ univ.filter (fun q => (Proc.treeOf hH l g).cell j q =
      (Proc.treeOf hH l g).cell j (Proc.ptOf hH l g) ∧ ((Proc.treeOf hH l g).cell (j + 1) q).1 =
        ((Proc.treeOf hH l g).cell (j + 1) (Proc.ptOf hH l g)).1), (Proc.treeOf hH l g).σ q) /
    (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g)

variable (π)

open Classical in
/--
The near mid given by `|xN π l g g - (Covariance.dleft j (xN π l g g) + 1 / 2 ^ (j + 1))| <
κx / 2 ^ j`.
-/
def NearMid (κx : ℝ) (l : ℕ) (g : Φ) (j : ℕ) : Prop :=
  |xN π l g g - (Covariance.dleft j (xN π l g g) + 1 / 2 ^ (j + 1))| < κx / 2 ^ j

open Classical in
/-- The sum defining the weight el in the horiz info calculation. -/
def sigEl (l : ℕ) (g : Φ) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    π.vOf l g' = π.vOf l g ∧ (π.selected l g' ↔ π.selected l g)), sig π l g g'

open Classical in
/-- The be big given by `sigEl π l g < (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K))`. -/
def BeBig (T : Segments.FlagTree Φ) (dep : C → ℕ) (ε₁ K : ℝ) (l : ℕ) (g : Φ) : Prop :=
  sigEl π l g < (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K))

end Weight

end HorizInfo
end Halving
