/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
public import LeanPool.FPPFluctuations.Shift.Defs
public import LeanPool.FPPFluctuations.Exp.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Resampling.Sigma

/-!
# The definitions of §6–7 (BOUNDJ.md §2; packet BOUNDJ-0, landed as `BoundJ/Defs.lean`)

Source: `paper/growth.tex` l.505 (units), l.515 (interior labels), l.664–668 (selected records),
l.672–675 (eq. `conditional`, the fresh test), l.701–703 (`Z_j`, as the event `AnnTest`), l.754–757
(eq. `endwindow`). Not frozen (D-3). The fresh test is stated with the AB conditional kernel
`Infra.Resampling.sigmaKernel` (R2-4: the determining version of the conditional probability is
the kernel; D5 is resolved for it in `BoundJ/Kernel.lean`).
-/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.BoundJ

universe u

open Strip Gate Record Shift Exp

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The sample space of a noise model is nonempty (it carries a probability measure). Needed to
state the conditional kernel `Infra.Resampling.sigmaKernel`. -/
instance nonempty_Ω {m : ℕ} (N : NoiseModel.{u} m) : Nonempty N.Ω :=
  nonempty_of_isProbabilityMeasure N.P

/-- `k = ⌈A_* log h⌉` (eq. `units`, l.505). -/
noncomputable def unitsK (A h : ℝ) : ℕ := ⌈A * Real.log h⌉₊

/-- The closed annulus `{x : r₁ ≤ |x − z| ≤ r₂}`. -/
def annulus (z : Pt 1) (r₁ r₂ : ℝ) : Set (Pt 1) := {x | r₁ ≤ dist x z ∧ dist x z ≤ r₂}

/-- The interior range of labels (l.515): farther than `h^6000` from both faces. -/
def IsInterior (n h : ℝ) (p : ℤ × ℤ) : Prop :=
  h ^ (6000 : ℝ) < Pt.lon (label p) ∧ h ^ (6000 : ℝ) < n - Pt.lon (label p)

/-- Eq. `goodlow` (l.533) for the outcome `ω'`, in the strip frame of `ω'`. -/
def GoodLow (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ) (θ σ K P ℓ H g : ℝ) (ω' : X.Ω) : Prop :=
  (frameOf X hm hX n a b hn hab ω').d (gateLo (label p) θ σ K P ℓ H)
    (gateHi (label p) θ σ K P ℓ H) ≤ ℓ - g * H

/-- Eq. `goodlower` (l.534) for the outcome `ω'`. -/
def GoodLower (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ) (θ σ K P ℓ H B₂ : ℝ) (ω' : X.Ω) : Prop :=
  ∀ x ∈ gateBox (label p) θ σ K P ℓ H, ∀ y ∈ gateBox (label p) θ σ K P ℓ H,
    dist x y - B₂ * H ≤ (frameOf X hm hX n a b hn hab ω').d x y

/-- Eq. `conditional` (l.672–675) for one candidate rectangle: a fresh replacement of the noise in
`ℛ`, given the old field `ω` (the conditional kernel given the information outside `ℛ`), satisfies
`goodlow` and `goodlower` with probability at least `p₁^k/2`. -/
def FreshTest (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ) (θ σ K P ℓ H g B₂ p₁ : ℝ) (k : ℕ)
    (ω : X.Ω) : Prop :=
  p₁ ^ k / 2 ≤ (Infra.Resampling.sigmaKernel (X.info (gateRect (label p) θ σ K P ℓ H)ᶜ) X.P ω
    {ω' | GoodLow X hm hX n a b hn hab p θ σ K P ℓ H g ω' ∧
      GoodLower X hm hX n a b hn hab p θ σ K P ℓ H B₂ ω'}).toReal

/-- The selected records of l.664–668: records in `[h^100, h^4000]` (Corollary `many`) whose
lengths are pairwise separated by a factor two, so that `ℓ = ks` takes distinct dyadic indices. -/
def IsSelected (X : Setting.{u} 1) (h : ℝ) (I : Finset ℝ) : Prop :=
  (∀ s ∈ I, IsRecord X s ∧ h ^ (100 : ℝ) ≤ s ∧ s ≤ h ^ (4000 : ℝ)) ∧
    ∀ s ∈ I, ∀ s' ∈ I, s < s' → 2 * s ≤ s'

/-- The annular test of l.701–703 at radius `r` with accuracy `v` (the event `Z_j ≤ v/(kR(r_j/k))`
for `r = r_j`): free passage times between a point of the annulus `[r, 2r]` about `z` and any point
within `c₁ r` are within `v` of the Euclidean distance. -/
def AnnTest (X : Setting.{u} 1) (z : Pt 1) (r c₁ v : ℝ) (ω : X.Ω) : Prop :=
  ∀ x ∈ annulus z r (2 * r), ∀ y : Pt 1, dist x y ≤ c₁ * r →
    |X.passTime ω x y - dist x y| ≤ v

/-- Eq. `endwindow` (l.754–757): `p` is a contact at `h` and every contact at `h` arrives by
`D(p) + L`. -/
def IsEndWindow {m M : ℝ} (Fr : Frame m M) (h c L : ℝ) (p : ℤ × ℤ) : Prop :=
  Fr.IsContact h c p ∧ ∀ q : ℤ × ℤ, Fr.IsContact h c q → Fr.D c (label q) ≤ Fr.D c (label p) + L

/-- The contact mass `J(h)` with the label `p` counted only on the event `S p` (used to split
`J(h)` into boundary, good interior and erased parts, l.747–782). -/
noncomputable def contactMassOn (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ)
    (S : ℤ × ℤ → Set X.Ω) : ℝ≥0∞ :=
  ∫⁻ c, ∫⁻ ω, ∑' p : ℤ × ℤ,
    {q | (frameOf X hm hX n a b hn hab ω).IsContact h c q ∧ ω ∈ S q}.indicator
      (fun _ => (1 : ℝ≥0∞)) p ∂X.P

end FPPFluctuations.BoundJ
