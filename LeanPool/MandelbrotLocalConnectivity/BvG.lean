/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuX

/-! # The strips of the holes are in the rings of the bushes

* `Tw.OnR`: the point is over the ring of the bush in its own filled disk, not over another lift
  of the ring;
* `Tw.Good`, `Tw.ZOn`: this for the strips `T`, `G ∘ T`, and `B₀` of a `Tw`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Funnel MLC.Pt

noncomputable section
namespace MLC.Bus.Tw
variable {K θ C : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
  {pr : ℕ → ℕ → ℕ} {a : ℕ → ℕ → ℝ} {φ : ℕ → ℕ → ℂ → ℂ}

/--
the point of the disk is over the ring of the bush in its own filled disk (and not over another
lift of this ring)
-/
def OnR (W : Tw K θ C c n y pr a φ) (N κ : ℕ) (x : ℂ) : Prop :=
  W.u N (Rz.ptl (n N) κ) x ∈
    W.X N (Rz.ptl (n N) κ) ∪ W.E N (Rz.ptl (n N) κ) '' S (W.hX N (Rz.ptl (n N) κ) / 2)

/-- the strips of the holes and their images are in the rings of the bushes -/
structure Good (W : Tw K θ C c n y pr a φ) : Prop where
  t :
    ∀ N,
      ∀ lam ∈ Icc 1 (n (N + 2)), ∀ z ∈ S θ, W.OnR N lam (W.T N (Rz.ptl (n (N + 1)) lam) z)
  g :
    ∀ N,
      ∀ lam ∈ Icc 1 (n (N + 2)),
        ∀ z ∈ S θ, W.OnR (N + 1) lam (W.G N lam (W.T N (Rz.ptl (n (N + 1)) lam) z))

/-- the same for the level `0` -/
def ZOn (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ) : Prop :=
  ∀ κ ∈ Icc 1 (n 1), ∀ z ∈ S θ, W.OnR 0 κ (B₀ κ z)

lemma bk_on (W : Tw K θ C c n y pr a φ) (_ : Fam K b c n t t' ρ y) {B₀ : ℕ → ℂ → ℂ}
    (gd : W.Good) (zo : W.ZOn B₀) :
    ∀ N, ∀ κ ∈ Icc 1 (n (N + 1)), ∀ z ∈ S θ, W.OnR N κ (W.bk B₀ N κ z)
  | 0, κ, h, z, hz => zo κ h z hz
  | N + 1, κ, h, z, hz => gd.g N κ h z hz

end MLC.Bus.Tw
