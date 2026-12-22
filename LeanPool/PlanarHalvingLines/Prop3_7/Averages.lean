/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_7.Defs

/-! # Averaging over compatible shift histories -/

@[expose] public section

noncomputable section


namespace Halving
namespace HorizInfo

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
/-- The upd s data in the horiz info construction. -/
def updS (π : Proc N Φ C) (l : ℕ) (s : Fin π.nR) : Proc N Φ C :=
  { π with θ := fun l' h => ((π.θ l' h).1, (π.θ l' h).2.1, if l' = l then s else (π.θ l' h).2.2) }

open Classical in
/-- The same shift data used by `HorizInfo`, carrying `input`, `params`, `recs`, `shx`, `shy`. -/
structure SameShift (l : ℕ) (π₁ π₂ : Proc N Φ C) : Prop where
  input : π₁.toInput = π₂.toInput
  params : π₁.toParams = π₂.toParams
  recs : π₁.RecF l = π₂.RecF l
  shx : ∀ h, ((π₁.θ l h).1 : ℕ) = ((π₂.θ l h).1 : ℕ)
  shy : ∀ h, ((π₁.θ l h).2.1 : ℕ) = ((π₂.θ l h).2.1 : ℕ)
open Classical in
/-- The same up to data used by `HorizInfo`, carrying `sc`. -/
structure SameUpTo (l : ℕ) (π₁ π₂ : Proc N Φ C) : Prop extends SameShift l π₁ π₂ where
  sc : ∀ h, ((π₁.θ l h).2.2 : ℕ) = ((π₂.θ l h).2.2 : ℕ)

open Classical in
/-- The uniform condition `∀ π₁ π₂, SameUpTo l π₁ π₂ → G π₁ = G π₂`. -/
def SegInv (l : ℕ) (G : Proc N Φ C → ℝ) : Prop := ∀ π₁ π₂, SameUpTo l π₁ π₂ → G π₁ = G π₂
open Classical in
/-- The average data used by `HorizInfo`, carrying `nonneg`, `total`, `resample`. -/
structure Avg {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (Lmax : ℕ) : Prop where
  nonneg : ∀ θ, 0 ≤ pθ θ
  total : ∑ θ, pθ θ = 1
  resample : ∀ l < Lmax, ∀ G : Proc N Φ C → ℝ, SegInv l G →
    ∑ θ, pθ θ * G (π θ) =
      ∑ θ, pθ θ * ∑ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * G (updS (π θ) l s)

section Sums
variable {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (hH : ∀ θ, (π θ).Hyp)

open Classical in
/--
The sum over `θ` of `pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, ∑ j ∈ range Jmax, hw (hH θ) l
g j`.
-/
def Hsum (Lmax Jmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, ∑ j ∈ range Jmax, hw (hH θ) l g j

open Classical in
/-- The sum defining the hbad in the horiz info calculation. -/
def Hbad (Lmax Jmax : ℕ) (D : Θ → ℕ → Φ → ℕ → Prop) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, ∑ j ∈ range Jmax,
    if D θ l g j then hw (hH θ) l g j else 0

open Classical in
/--
The sum over `θ` of `pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, if (π θ).selected l g then (π
θ).Dsc l g else 0`.
-/
def EDsel (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
    if (π θ).selected l g then (π θ).Dsc l g else 0

open Classical in
/--
The sum over `θ` of `pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, if (π θ).selected l g then (1
: ℝ) else 0`.
-/
def ENsel (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, if (π θ).selected l g then (1 : ℝ) else 0

end Sums

open Classical in
/-- The numerical v info used in the horiz info estimate. -/
def vInfo (π : Proc N Φ C) (l : ℕ) (g : Φ) : ℝ :=
  -Real.logb 2
    ((∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
        π.vOf l g' = π.vOf l g), π.μ g') /
      ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g), π.μ g')

open Classical in
/-- The sum over `θ` of `pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, vInfo (π θ) l g`. -/
def Ev {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, vInfo (π θ) l g
end HorizInfo
end Halving
