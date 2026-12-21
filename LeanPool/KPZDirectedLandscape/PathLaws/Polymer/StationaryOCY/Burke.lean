/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeAux

/-! # Burke -/

@[expose] public section

/-!
# Model identities for the stationary O'Connell–Yor polymer

Z: `sec:model`, `eq:shifted-reference`, `eq:top`, `eq:vertical`, and
`eq:BLPP-value`. These providers retain the approved guarded definitions.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- Brownian environments lie on the finite positive integral domain on one
event for all spatial starts and levels; Z, `eq:Z`, and its cited finiteness
input R, Lemma A.2. This supplies the domain, rather than assuming an estimate. -/
theorem integral_domain_ae_provider (β : PositiveReal) (n : ℕ)
    (P : Measure (Environment n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun B => B i) P) :
    ∀ᵐ B ∂P, integral_domain β B := by
  -- R's common polynomial envelope controls every start and level.
  filter_upwards [ae_polynomial_bound n P hB] with B hB'
  obtain ⟨M, hM, hb⟩ := hB'
  exact integral_domain_of_polynomial β B M hM hb

/-- Restricting the input law to the actual partition-function domain is
unique and preserves the original environment law; Z, `eq:Z`. -/
theorem model_law_provider (β : PositiveReal) (n : ℕ)
    (P : Measure (Environment n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun B => B i) P) :
    ∃! ν : Measure (Model β n), IsProbabilityMeasure ν ∧ ν.map Subtype.val = P := by
  exact existsUnique_subtype_law P {B | integral_domain β B}
    (integral_domain_ae_provider β n P hB)

/-- The terminal level has no integral, and its quenched measure is a point
mass; Z, `eq:top`. The zero-dimensional tail represents gamma_n = 0. -/
theorem terminal_level_provider {β : PositiveReal} {n : ℕ} (M : Model β n) (x : ℝ) :
    Z M x (Fin.last n) = Real.exp (β.val * M.val (Fin.last n) x) ∧
      F M x (Fin.last n) = M.val (Fin.last n) x ∧
      Q M x (Fin.last n) = Measure.dirac (fun _ => 0) := by
  -- The zero-dimensional reference is the point mass at the empty tail.
  have hz : Z M x (Fin.last n) = Real.exp (β.val * M.val (Fin.last n) x) := by
    simp only [Z, normalization, Fin.val_last, Nat.sub_self, pow_zero, inv_one,
      reference, ↓reduceIte, integral_dirac, weight, H_terminal, one_mul]
  refine ⟨hz, ?_, ?_⟩
  · rw [F, hz, Real.log_exp]
    exact inv_mul_cancel_left₀ β.property.ne' _
  · -- At the only tail charged by the reference, the normalized density is one.
    simp only [Q, Fin.val_last, Nat.sub_self, reference, ↓reduceIte,
      dirac_withDensity, normalization, pow_zero, inv_one, weight, H_terminal,
      one_mul, hz, div_self (Real.exp_pos _).ne', ENNReal.ofReal_one, one_smul]

/-- The positive ratio, exponential increment, and guarded logarithmic
increment agree at every level; Z, `eq:vertical`. -/
theorem vertical_ratio_provider {β : PositiveReal} {n : ℕ} (M : Model β n) (x : ℝ) (i : Fin n) :
    0 < G M x i ∧ G M x i = Real.exp (β.val * V M x i) ∧
      V M x i = β.val⁻¹ * Real.log (G M x i) := by
  have hz (k : Fin (n + 1)) : 0 < Z M x k := (M.property x k).2
  have hg : 0 < G M x i := div_pos (hz i.succ) (hz i.castSucc)
  -- Subtract the two logarithms, using positivity supplied by the model domain.
  have hv : V M x i = β.val⁻¹ * Real.log (G M x i) := by
    unfold V F G
    rw [Real.log_div (hz i.succ).ne' (hz i.castSucc).ne', mul_sub]
  refine ⟨hg, ?_, hv⟩
  rw [hv, ← mul_assoc, mul_inv_cancel₀ β.property.ne', one_mul, Real.exp_log hg]

/-- The terminal Brownian LPP value is the terminal Brownian profile, with
no jumps or supremum optimization; Z, `eq:BLPP-value`. -/
theorem lpp_terminal_level_provider {n : ℕ} (M : LastPassageModel n) (u : ℝ) :
    L M u (Fin.last n) = M.val (Fin.last n) u := by
  -- All zero-dimensional admissible tails have the same terminal energy.
  have he (γ : closedSimplex (n - (Fin.last n).val)) :
      lastPassageEnergy M.val u (Fin.last n) γ = M.val (Fin.last n) u := by
    simp only [lastPassageEnergy, H_terminal, Fin.val_last, Nat.sub_self,
      jump, Fin.val_last, ↓reduceDIte, sub_zero]
  have hn : Nonempty (closedSimplex (n - (Fin.last n).val)) :=
    ⟨⟨fun _ => 0, by intro i j _; simp only [jump, dite_eq_ite, ite_self]; exact le_rfl⟩⟩
  simp only [L, show lastPassageEnergy M.val u (Fin.last n) =
    (fun _ => M.val (Fin.last n) u) from funext he, range_const, csSup_singleton]

/-- The closed-simplex variational formula is finite on one event for all
spatial starts and levels; Z, `eq:BLPP-value`. -/
theorem last_passage_domain_ae_provider (n : ℕ)
    (P : Measure (Environment n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun B => B i) P) :
    ∀ᵐ B ∂P, last_passage_domain B := by
  -- The sublinear Hamiltonian is dominated by the negative terminal jump.
  filter_upwards [ae_polynomial_bound n P hB] with B hB'
  obtain ⟨M, hM, hb⟩ := hB'
  exact last_passage_domain_of_polynomial B M hM hb

/-- The raw Brownian law has a unique realization on the finite LPP domain;
Z, `eq:BLPP-value`. No arbitrary off-domain supremum is used. -/
theorem last_passage_model_law_provider (n : ℕ)
    (P : Measure (Environment n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun B => B i) P) :
    ∃! ν : Measure (LastPassageModel n), IsProbabilityMeasure ν ∧ ν.map Subtype.val = P := by
  exact existsUnique_subtype_law P {B | last_passage_domain B}
    (last_passage_domain_ae_provider n P hB)

/-- The restricted-interval Brownian predicate on the full half-line agrees
with Mathlib's Brownian predicate; Z, `cor:Burke`, continuous-path conclusion. -/
theorem is_standard_brownian_on_univ_iff_provider {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    is_standard_brownian_on univ (fun t => X t.val) P ↔ IsBrownianReal X P := by
  constructor
  · rintro ⟨_, hlaw, hmesh, hcont⟩
    have hl (t : ℝ≥0) : HasLaw (X t) (gaussianReal 0 t) P := hlaw ⟨t, mem_univ t⟩
    have : IsProbabilityMeasure P := (hl 0).isProbabilityMeasure
    -- Repeated mesh points contribute deterministic zero increments.
    have hi : HasIndepIncrements X P := hasIndepIncrements_of_strict_mesh X P
      (fun m t ht => (hmesh m (fun j => ⟨t j, mem_univ _⟩) ht).1)
    refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw hl hi, ?_⟩
    filter_upwards [hcont] with ω hω
    exact hω.comp (continuous_id.subtype_mk fun t => mem_univ t)
  · intro hX
    refine ⟨mem_univ 0, fun t => hX.toIsPreBrownianReal.hasLaw_eval t.val, ?_, ?_⟩
    · intro m t ht
      have hm : Monotone (fun j => (t j).val) := ht.monotone
      refine ⟨hX.toIsPreBrownianReal.hasIndepIncrements m _ hm, fun j => ?_⟩
      -- On an ordered mesh the absolute time distance is the nonnegative difference.
      have hle := hm j.castSucc_le_succ
      have he : nndist ((t j.succ).val : ℝ) ((t j.castSucc).val : ℝ) =
          (t j.succ).val - (t j.castSucc).val := by
        apply NNReal.coe_injective
        rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hle,
          abs_of_nonneg (sub_nonneg.mpr (show ((t j.castSucc).val : ℝ) ≤ (t j.succ).val from hle))]
      rw [← he]
      exact hX.toIsPreBrownianReal.hasLaw_sub (t j.succ).val (t j.castSucc).val
    · filter_upwards [hX.cont] with ω hω
      exact hω.comp continuous_subtype_val

namespace R

/-- Multiplying the terminal profile by a fixed real strength preserves
the common polynomial bound; R, `B_poly`, `Z_gen`. -/
theorem terminalEnvironment_polynomial_bound {n : ℕ} (α : ℝ) (B : Environment n)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t,
      |terminalEnvironment α B i t| ≤ C * (1 + |t| ^ (3 / 4 : ℝ)) := by
  refine ⟨(|α| + 1) * M, by positivity, fun i t => ?_⟩
  have hp : 0 ≤ M * (1 + |t| ^ (3 / 4 : ℝ)) := by positivity
  unfold terminalEnvironment
  split
  · change |α * B i t| ≤ _
    rw [abs_mul]
    calc
      _ ≤ |α| * (M * (1 + |t| ^ (3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hb i t) (abs_nonneg α)
      _ ≤ (|α| + 1) * (M * (1 + |t| ^ (3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp
      _ = _ := by ring
  · calc
      _ ≤ M * (1 + |t| ^ (3 / 4 : ℝ)) := hb i t
      _ ≤ (|α| + 1) * (M * (1 + |t| ^ (3 / 4 : ℝ))) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ |α| + 1 from le_add_of_nonneg_left (abs_nonneg α)) hp
      _ = _ := by ring

/-- Brownian inputs belong to the common domain for every positive beta and
the zero-temperature value, on one event; R, `B_poly`, `Z_gen`, `not_zero`.
This supplies all formula guards without assuming them of a raw Brownian law. -/
theorem zero_temperature_domain_ae_provider (n : ℕ) (α : ℝ)
    (P : Measure (Environment n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun B => B i) P) :
    ∀ᵐ B ∂P, zero_temperature_domain α B := by
  -- The event is chosen before beta; no uncountable intersection of events is used.
  filter_upwards [ae_polynomial_bound n P hB] with B hB'
  obtain ⟨M, hM, hb⟩ := hB'
  obtain ⟨C, hC, hc⟩ := terminalEnvironment_polynomial_bound α B M hM hb
  exact ⟨fun β => integral_domain_of_polynomial β _ C hC hc,
    last_passage_domain_of_polynomial _ C hC hc⟩

/-- The common-domain realization of a Brownian law is unique and preserves
that law; R, `Z_gen`, `not_zero`, `FE_blpp`. No witness is selected by a definition. -/
theorem model_law_provider (n : ℕ) (α : ℝ)
    (P : Measure (Environment n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun B => B i) P) :
    ∃! ν : Measure (Model α n), IsProbabilityMeasure ν ∧ ν.map Subtype.val = P := by
  exact existsUnique_subtype_law P {B | zero_temperature_domain α B}
    (zero_temperature_domain_ae_provider n α P hB)

end R

end PathLaws.StationaryOCY
