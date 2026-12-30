/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Wind.Gale
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Wind.Base

/-! # Generation of the idele group by subgroups -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology

variable {K : Type} [Field K] [NumberField K]
    {S : Parcel}

open scoped Classical in
lemma gen (H : Subgroup (Ide K))
    (m : ∀ p ∉ S, ∀ v : Spot K (some p), v.P ∈ H)
    (c : ClearSky K S) {J} (j : Away (over K S) J) :
    ∃ y ∈ H, trunk S y = 1 ∧ bill y = J := by
  have h : J ∈ ((H ⊓ (trunk S).ker).toAddSubgroup.map tally) := by
    rw [← J.sum_single]
    refine sum_mem (all_v fun p v hv => ?_)
    have hp : p ∉ S := fun hp => Finsupp.mem_support_iff.mp hv (j _ (by simpa))
    rw [← D.atom_z]
    refine zsmul_mem ?_ _
    exact ⟨Additive.ofMul v.P, ⟨m p hp v, trunk_P hp v⟩, bill_P v (c p hp)⟩
  obtain ⟨y,h,e⟩ := h
  exact ⟨y.toMul,h.1,h.2,e⟩

open scoped Classical in
lemma trunk_lift (c : ClearSky K S) {J} (j : Away (over K S) J) :
    ∃ y, trunk S y = 1 ∧ bill y = J := by
  obtain ⟨y,_,h⟩ := gen ⊤ (by simp) c j
  exact ⟨y,h⟩

open scoped Classical in
lemma sweep_all (H : Subgroup (Ide K))
    (nh : ∀ᶠ x in 𝓝 1, x ∈ H)
    (prin : ∀ a, Ade.diagU a ∈ H)
    (m : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), v.P ∈ H)
    (x) : x ∈ H := by
  obtain ⟨S, n, c, q⟩ := ((gale nh).and ((late_clear K).and (dodge m))).exists
  obtain ⟨a,h,b⟩ := adjust ((tip_adj n).and calm) x
  obtain ⟨y,m,t,e⟩ := gen H q c b
  have hy := h y t (by rw [bill_div,e,sub_self])
  simpa using H.div_mem (H.mul_mem hy m) (prin a)

open scoped Classical in
/-- Determination by almost all primes, in triviality form. -/
lemma stop {A : Type*} [Monoid A] (θ : Ide K →* A)
    (nh : ∀ᶠ x in 𝓝 1, θ x = 1)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (m : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), θ v.P = 1)
    (x) : θ x = 1 := sweep_all θ.ker nh prin m x

open scoped Classical in
lemma cold {A : Type*} [Monoid A] [TopologicalSpace A] [T1Space A] (θ : Ide K →* A)
    (cont : Continuous θ) (fin : (Set.range θ).Finite) :
    ∀ᶠ x in 𝓝 1, θ x = 1 := by
  filter_upwards [(cont.tendsto 1).eventually (eventually_mem_set.mpr
    ((fin.sdiff (t:={1})).isClosed.isOpen_compl.mem_nhds (by simp)))] with x hx
  exact of_not_not (fun e => hx ⟨Set.mem_range_self _, e⟩)

end OAI.NumberTheory.RankCircuits.LT.CFT
