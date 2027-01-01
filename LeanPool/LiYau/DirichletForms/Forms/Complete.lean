/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Forms.EnergySpace

/-!
# Completeness of the energy space

The existing sequential closedness predicate is equivalent to mathlib's
`CompleteSpace` for the energy norm.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared distance in the new norm. -/
theorem energy_dist_sq (E : SymmetricForm H) (u v : E.EnergySpace) :
    dist u v ^ 2 = E.energyOne (E.toDomain u - E.toDomain v) := by
  rw [dist_eq_norm, E.energySpace_norm_sq, E.toDomain_sub]

/-- Cauchy sequences for the squared energy are metric Cauchy sequences. -/
theorem energyCauchy_iff (E : SymmetricForm H) (u : ℕ → E.EnergySpace) :
    E.IsEnergyCauchy (fun n => E.toDomain (u n)) ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε ^ 2) (pow_pos hε 2)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hlt := hN n m hn hm
    change E.energyOne (E.toDomain (u n) - E.toDomain (u m)) < ε ^ 2 at hlt
    rw [← E.energy_dist_sq] at hlt
    exact (sq_lt_sq₀ dist_nonneg hε.le).1 hlt
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun n m hn hm => ?_⟩
    change E.energyOne (E.toDomain (u n) - E.toDomain (u m)) < ε
    rw [← E.energy_dist_sq, ← Real.sq_sqrt hε.le]
    have hlt := hN n hn m hm
    exact (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg ε)).2 hlt

/-- Energy convergence is convergence in the new metric. -/
theorem energyLimit_iff (E : SymmetricForm H) (u : ℕ → E.EnergySpace)
    (v : E.EnergySpace) :
    E.IsEnergyLimit (fun n => E.toDomain (u n)) (E.toDomain v) ↔
      Tendsto u atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε ^ 2) (pow_pos hε 2)
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    change E.energyOne (E.toDomain (u n) - E.toDomain v) < ε ^ 2 at hlt
    rw [← E.energy_dist_sq] at hlt
    exact (sq_lt_sq₀ dist_nonneg hε.le).1 hlt
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun n hn => ?_⟩
    change E.energyOne (E.toDomain (u n) - E.toDomain v) < ε
    rw [← E.energy_dist_sq, ← Real.sq_sqrt hε.le]
    have hlt := hN n hn
    exact (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg ε)).2 hlt

/-- A closed symmetric form has a complete energy inner product space. -/
theorem completeEnergySpace (E : SymmetricForm H) (hc : E.IsClosed) :
    CompleteSpace E.EnergySpace := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨v, hv⟩ := hc (fun n => E.toDomain (u n)) ((E.energyCauchy_iff u).2 hu)
  refine ⟨E.ofDomain v, (E.energyLimit_iff u (E.ofDomain v)).1 ?_⟩
  simpa only [E.toDomain_ofDomain] using hv

/-- Conversely, a complete energy space gives a closed symmetric form. -/
theorem isClosed_of_completeEnergySpace (E : SymmetricForm H)
    (hc : CompleteSpace E.EnergySpace) : E.IsClosed := by
  let : CompleteSpace E.EnergySpace := hc
  intro u hu
  let w : ℕ → E.EnergySpace := fun n => E.ofDomain (u n)
  have hw : CauchySeq w := (E.energyCauchy_iff w).1 (by simpa [w] using hu)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hw
  refine ⟨E.toDomain v, ?_⟩
  simpa [w] using (E.energyLimit_iff w v).2 hv

/-- Closedness is precisely completeness of the energy inner product space. -/
theorem isClosed_iff_completeEnergySpace (E : SymmetricForm H) :
    E.IsClosed ↔ CompleteSpace E.EnergySpace :=
  ⟨E.completeEnergySpace, E.isClosed_of_completeEnergySpace⟩

end DirichletForms.SymmetricForm
