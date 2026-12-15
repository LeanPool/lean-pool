/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.WindowProtocol.Fee
public import LeanPool.BealConjecture.Sensor.Read
public import LeanPool.BealConjecture.Gauss.LocalModel

/-! # Page in the Window Protocol development -/

@[expose] public section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : System e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

/-- A page of the window protocol at one zoom level. -/
structure Page : Prop where
  bounded (v : FinPlace K) (κ : ℝ) (δ : D → ℝ) :
    ∃ M : ℝ, ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M
  equal (v v' : FinPlace K) (δ : D → ℝ) :
    P.cost (Z.coldLab v) δ = P.cost (Z.coldLab v') δ
  dom (v₀ : FinPlace K) (hd : ∀ i, (P.win i).d = 1)
      {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ) :
    P.cost (Z.thermalLab hk z) δ ≤ P.cost (Z.coldLab v₀) δ
  pf (v₀ : FinPlace K) {V : Finset (FinPlace K)} (hc : P.Covered V) {κ : ℝ} (hk : 0 < κ) :
    ∑ v ∈ V, v.place.weight *
        (P.cost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0)) ≤
      P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ * P.fee
  hom (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    (P.scale g 1 one_pos).cost (Z.coldLab v) (g • δ) = g * P.cost (Z.coldLab v) δ
  cold_scale (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    P.cost ((Z.coldLab v).scale g hg) δ =
      g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost (Z.coldLab v) δ
  thermal_scale {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ)
      {g : ℝ} (hg : 0 < g) :
    P.cost ((Z.thermalLab hk z).scale g hg) δ =
      g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost (Z.thermalLab hk z) δ

/-- The window protocol predicate in the window protocol. -/
def WindowProtocol : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N),
      Page Z P

end OAI.NumberTheory.Beal.Gauss.Zoom
