/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Chime
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Lace
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Globe.Consequences
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Whirl
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Spool

/-! # Consequences of `Globe` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped Manifold

variable {p : Primes} {w v : V p} {f g : QG → Divs p}
variable {N k : ℕ} {x y : X} {F G : ℍ → ℂ}

namespace Flicker

lemma move (h : Flicker w f k x F) (δ : QG) :
    Flicker (δ • w) (fun γ => f (δ⁻¹ * γ * δ)) k (ratAct δ x)
      (fun τ => F (δ⁻¹ • τ)) where
  rep := by rw [← companion_rat]; exact h.rep.rat δ
  light := h.light.rat δ
  holo := h.holo.comp (mdiff_QG_smul _)
  root := by rw [h.light.face_rat,← h.root]; rfl
  dance := by
    filter_upwards [(tendsto_conj_congr δ⁻¹).eventually h.dance] with γ hγ τ
    simpa only [inv_inv,mul_smul,smul_inv_smul] using hγ (δ⁻¹ • τ)

end Flicker

namespace Loop

lemma shift (h : Loop w f) (γ : QG) :
    Loop (γ • w) (fun x => f (γ⁻¹ * x * γ)) := by
  obtain ⟨_,_,_,h⟩ := loop_iff.mp h
  exact (h.move γ).loop

end Loop
end OAI.NumberTheory.RankCircuits.XL.Analytic
