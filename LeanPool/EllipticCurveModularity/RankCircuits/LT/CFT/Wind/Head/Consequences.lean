/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Signal
import Mathlib.Topology.Algebra.Group.Units
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Wind.Head
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Wind.Base

/-! # Consequences of `Gust` -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology

variable {K : Type} [Field K] [NumberField K]

variable {S : Parcel}

open scoped Classical in
lemma adjust {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x)
    (x : Ide K) : ∃ a, P (x * Ade.diagU a) := by
  obtain ⟨u,hu,hu'⟩ := h
  let t := trunk S x
  have h : ∀ᶠ z in 𝓝 t⁻¹, t * z ∈ u :=
    tendsto_const_nhds.mul tendsto_id (by simpa)
  obtain ⟨_, h, a, rfl⟩ := mem_closure_iff_nhds.mp (Gust.dense S t⁻¹) _ h
  exact ⟨a, hu' (by simpa using h)⟩

open scoped Classical in
/-- Correct by principals. -/
lemma correct {A : Type*} [CommMonoid A] (f : Ide K →* A)
    (near : ∀ᶠ a in comap Ade.diagU (head S), f (Ade.diagU a) = 1) :
    ∃ θ : Ide K →* A,
      (∀ a, θ (Ade.diagU a) = 1) ∧
      (∀ᶠ x in head S, θ x = f x) ∧
      Set.range θ ⊆ Set.range f := by
  obtain ⟨u, hu, kill⟩ := near
  obtain ⟨w, hw, b, hb, h⟩ := mem_prod_iff.mp (tip_div tendsto_fst tendsto_snd hu)
  obtain ⟨c,hc,d,hd,g⟩ := mem_prod_iff.mp (tip_mul tendsto_fst tendsto_snd hw)
  choose a ha using adjust (eventually_mem_set.mpr (inter_mem hb (inter_mem hc hd)))
  let θ (x : Ide K) := f (x * Ade.diagU (a x))
  have eq (x : Ide K) (z : Kˣ) (hz : x * Ade.diagU z ∈ w) :
      θ x = f (x * Ade.diagU z) := by
    have j : (x * Ade.diagU z) / (x * Ade.diagU (a x)) ∈ u :=
      h (a:=(_, _)) ⟨hz,(ha x).1⟩
    rw [mul_div_mul_left_eq_div, ← map_div] at j
    have s : f (Ade.diagU (z / a x)) = 1 := kill j
    unfold θ
    rw [← mul_one (f _), ← s, ← map_mul, map_div, mul_assoc,
      mul_div_cancel]
  have prin (y) : θ (Ade.diagU y) = 1 := by
    rw [eq _ y⁻¹, map_inv, mul_inv_cancel, map_one]
    simpa only [map_inv, mul_inv_cancel] using mem_of_mem_nhds (nhds_head hw)
  have mul (x y) : θ (x*y) = θ x * θ y := by
    rw [eq _ (a x * a y), map_mul Ade.diagU, mul_mul_mul_comm]
    · exact map_mul ..
    · rw [map_mul, mul_mul_mul_comm]
      exact g (a:=(_,_)) ⟨(ha x).2.1,(ha y).2.2⟩
  refine ⟨⟨⟨θ, by simpa using prin 1⟩, mul⟩, prin, ?_, ?_⟩
  · filter_upwards [hw] with x hx
    simpa using eq x 1 (by simpa)
  · rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩

end OAI.NumberTheory.RankCircuits.LT.CFT
