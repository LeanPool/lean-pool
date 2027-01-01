/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Damping
public import LeanPool.DuguePowerDomains.Dugue.Poisson
public import LeanPool.DuguePowerDomains.Dugue.Scalar
public import LeanPool.DuguePowerDomains.Dugue.TensorEvent
public import LeanPool.DuguePowerDomains.Dugue.RepairBlock

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-! # Dugué's problem and its joint and signed forms

All domains below are defined by actual Borel probability measures on ℝ.
The signed classification here assumes strictly positive real characteristic
functions. The orthant and positive scalar classifications also allow
arbitrary nowhere-vanishing characteristic functions.
-/

noncomputable section

open Set MeasureTheory MvPowerSeries

namespace Dugue

variable {d : ℕ}
local notation "E" => Fin d → ℝ

/-- The common algebraic and topological conditions on the full parameter set. -/
structure Admissible (S : Set E) : Prop where
  closed : IsClosed S
  add : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x+y ∈ S
  zero : 0 ∈ S
  basis : ∀ i : Fin d, Pi.single i 1 ∈ S

theorem LogFamily.signed_admissible (F : LogFamily d) : Admissible F.signedDomain :=
  ⟨F.signedDomain_closed, fun _ _ => F.signedDomain_add, F.signedDomain_zero, F.signedDomain_basis⟩

theorem LogFamily.orthant_admissible (F : LogFamily d) : Admissible F.orthantDomain :=
  ⟨F.orthantDomain_closed, fun _ _ => F.orthantDomain_add,
    F.orthantDomain_zero, F.orthantDomain_basis⟩

theorem local_step : LocalCorrection (@FinitePass d) := by
  intro P K U p τ ℓ M hk hm hP hK hp hu hpu hku hpt hs
  obtain ⟨σ, hσ, A, rfl⟩ := hu
  have ht : 1 < 1 - ℓ p / τ p := by
    linarith only [div_neg_of_neg_of_pos hp.2.2.1 hp.1]
  have h0 : 0 < 1 - ℓ p / τ p := zero_lt_one.trans ht
  have hc : 1 / (1 - ℓ p / τ p) < 1 := (div_lt_iff₀ h0).mpr (by rwa [one_mul])
  obtain ⟨ι, hi, B, L, ha, hL, hq⟩ := A.separating_event hk hku hpt hs hc
  have h' := (div_lt_iff₀ h0).mp hL
  rw [mul_comm] at h'
  obtain ⟨C, h1, h2, h3⟩ := repair_block B hk hm hP hK hp.1
    (hpu.trans ha) (hku.trans ha) (ha hpt) L hq h'
  exact ⟨C.pass, ⟨Option ι, inferInstance, C, rfl⟩, h1, h2, h3⟩

/-- Every compact subset of the complement can be rejected at once. -/
theorem finite_separation {S : Set E} (hs : Admissible S) (hl : lineality S ⊆ S)
    {K : Set E} (hk : IsCompact K) (hn : K ⊆ Sᶜ) :
    ∃ U, FinitePass U ∧ S ⊆ U ∧ Disjoint K U :=
  reject_forbidden_compact (finitePass_family Poisson.halfspace) local_step hs.closed
    hs.zero (fun {_ _} hx hy => hs.add hx hy) hl hk hn


/-- Realization can be made uniformly close to one on the entire frequency
axis in the stronger sense of arbitrarily small normalized logarithms. -/
theorem signed_realization {S : Set E} (hs : Admissible S) (hl : lineality S ⊆ S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ F : LogFamily d, F.Positive ∧ F.signedDomain = S ∧
      ∀ i u, ‖F.logCF i u‖ < ε := by
  obtain ⟨K, hk, hu, hc⟩ := compact_rejections (finitePass_family Poisson.halfspace)
    local_step hs.closed hs.zero (fun {_ _} hx hy => hs.add hx hy) hl
  have hb (n : ℕ) : Packing.SmallBlock S (K n) := by
    obtain ⟨U, hU, hsu, hd⟩ := hu n
    intro r hr
    obtain ⟨A, ha, hn, hx⟩ := small_block_of_finite hU (hk n) hd r hr
    exact ⟨A, ⟨ha.1, fun q hq => ha.2 q (hsu hq)⟩, hn, hx⟩
  obtain ⟨A, ha, hn, hx⟩ := Packing.pack hk hb hc ε he
  obtain ⟨F, hf, hs', hlog⟩ := Packing.to_laws hs.basis ha hx
  refine ⟨F, hf, hs', fun i u => ?_⟩
  rw [hlog, Complex.norm_real]
  exact ((A i).norm_coe_le_norm u).trans_lt ((norm_le_pi_norm A i).trans_lt hn)

/-- Signed powers of positive real characteristic functions. -/
theorem signed_iff (S : Set E) :
    (∃ F : LogFamily d, F.Positive ∧ F.signedDomain = S) ↔
      Admissible S ∧ lineality S ⊆ S := by
  constructor
  · rintro ⟨F, hf, rfl⟩
    exact ⟨F.signed_admissible, F.lineality_subset_signedDomain hf⟩
  rintro ⟨hs, hl⟩
  obtain ⟨F, hf, hd, _⟩ := signed_realization hs hl zero_lt_one
  exact ⟨F, hf, hd⟩

theorem joint_realization : DugueJoint d := by
  intro S hc ha hz hb ho
  obtain ⟨F, hf, hd⟩ := (signed_iff S).mpr
    ⟨⟨hc, ha, hz, hb⟩, lineality_subset_of_orthant hz ho⟩
  exact ⟨F, hf, by rw [LogFamily.orthantDomain, hd, inter_eq_self_of_subset_left ho]⟩

/-- Nonnegative joint powers, with no positivity assumption on the component
characteristic functions beyond nonvanishing. -/
theorem joint_iff (S : Set E) :
    (∃ F : LogFamily d, F.orthantDomain = S) ↔ Admissible S ∧ S ⊆ Ici 0 := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.orthant_admissible, inter_subset_right⟩
  rintro ⟨hs, ho⟩
  obtain ⟨F, _, he⟩ := joint_realization S
    hs.closed hs.add hs.zero hs.basis ho
  exact ⟨F, he⟩

/-- Dugué's scalar question, stated directly for probability laws. -/
theorem dugue (S : Set ℝ) :
    (∃ μ : ProbabilityMeasure ℝ, (∀ u, charFun (μ : Measure ℝ) u ≠ 0) ∧ lawPowers μ = S) ↔
      ScalarAdmissible S :=
  scalar_law_iff joint_realization S

/-- Even when the realizing characteristic function is required to be positive. -/
theorem dugue_positive (S : Set ℝ) :
    (∃ F : LogFamily 1, F.Positive ∧ scalarDomain F = S) ↔ ScalarAdmissible S :=
  scalar_iff joint_realization S

end Dugue
