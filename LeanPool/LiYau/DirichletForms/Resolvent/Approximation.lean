/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Resolvent.Identity
public import LeanPool.LiYau.DirichletForms.Forms.LowerSemicontinuity

/-! # Resolvent energy approximation and its limit
The diagonal approximation is defined on all real parameters by an infimum.
Only positive parameters are used in the resolvent identities and limits.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (E : SymmetricForm H)

/-- Diagonal approximation, with a parameter-independent signature. -/
noncomputable def approxEnergy (α : ℝ) (f : H) : ℝ :=
  sInf (Set.range (E.proximalObjective α f))

section PositiveShift

variable (α : ℝ) [Fact (0 < α)] (hc : E.IsClosed)

theorem approxEnergy_eq_min (f : H) :
    E.approxEnergy α f = E.proximalObjective α f (E.scaledResolvent α hc f) := by
  unfold approxEnergy
  have h := E.isLeast_range_proximalObjective α hc f
  rw [← E.proximalObjective_min_value α hc f] at h
  exact h.csInf_eq

/-- The bounded bilinear approximation. -/
noncomputable def approxBilinear (f g : H) : ℝ :=
  α * inner ℝ (f - E.scaledResolventMap α hc f) g

theorem approxEnergy_eq_inner (f : H) :
    E.approxEnergy α f = E.approxBilinear α hc f f := by
  rw [E.approxEnergy_eq_min α hc, E.proximalObjective_min_value α hc]
  simp only [approxBilinear, E.scaledResolventMap_apply]

-- The infimum itself does not require closedness, but the resolvent
-- representation used in these proofs does. Keep hc in their signatures.
include hc

theorem approxEnergy_nonneg (f : H) : 0 ≤ E.approxEnergy α f := by
  rw [E.approxEnergy_eq_min α hc]
  unfold proximalObjective
  exact add_nonneg (E.energy_nonneg _) (mul_nonneg (Fact.out : 0 < α).le (sq_nonneg _))

theorem approxEnergy_le_objective (f : H) (v : E.domain) :
    E.approxEnergy α f ≤ E.proximalObjective α f v := by
  rw [E.approxEnergy_eq_min α hc]
  exact E.proximalObjective_min α hc f v

theorem approxEnergy_le_energy (u : E.domain) : E.approxEnergy α (u : H) ≤ E.energy u := by
  have h := E.approxEnergy_le_objective α hc (u : H) u
  simpa only [proximalObjective, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero] using h

theorem energy_scaledResolvent_le (f : H) :
    E.energy (E.scaledResolvent α hc f) ≤ E.approxEnergy α f := by
  rw [E.approxEnergy_eq_min α hc]
  unfold proximalObjective
  exact le_add_of_nonneg_right (mul_nonneg (Fact.out : 0 < α).le (sq_nonneg _))

theorem alpha_mul_error_sq_le (f : H) :
    α * ‖(E.scaledResolvent α hc f : H) - f‖ ^ 2 ≤ E.approxEnergy α f := by
  rw [E.approxEnergy_eq_min α hc]
  unfold proximalObjective
  exact le_add_of_nonneg_left (E.energy_nonneg _)

theorem continuous_approxEnergy : Continuous (E.approxEnergy α) := by
  have hfun : E.approxEnergy α = fun f => E.approxBilinear α hc f f := by
    funext f
    exact E.approxEnergy_eq_inner α hc f
  rw [hfun]
  unfold approxBilinear
  exact continuous_const.mul
    ((continuous_id.sub (E.scaledResolventMap α hc).continuous).inner continuous_id)

variable (β : ℝ) [Fact (0 < β)]

theorem approxEnergy_mono (hαβ : α ≤ β) (f : H) :
    E.approxEnergy α f ≤ E.approxEnergy β f := by
  rw [E.approxEnergy_eq_min β hc]
  refine (E.approxEnergy_le_objective α hc f (E.scaledResolvent β hc f)).trans ?_
  unfold proximalObjective
  exact add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right hαβ (sq_nonneg _))

end PositiveShift

/-- Bounded approximating energies characterize the original energy sublevels. -/
theorem exists_domain_energy_le_of_approxEnergy_le (hc : E.IsClosed) (f : H) (C : ℝ)
    (h : ∀ α : ℝ, 0 < α → E.approxEnergy α f ≤ C) :
    ∃ u : E.domain, (u : H) = f ∧ E.energy u ≤ C := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hC : 0 ≤ C := (E.approxEnergy_nonneg 1 hc f).trans (h 1 (by norm_num))
  apply E.exists_energy_le_of_approximable hc f C
  intro ε hε
  let a := (C + 1) / ε ^ 2
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  let haFact : Fact (0 < a) := ⟨ha⟩
  let u := E.scaledResolvent a hc f
  have he := (E.alpha_mul_error_sq_le a hc f).trans (h a ha)
  have haε : a * ε ^ 2 = C + 1 := by
    dsimp [a]
    exact div_mul_cancel₀ _ (by positivity : ε ^ 2 ≠ 0)
  have hd : ‖(u : H) - f‖ < ε := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hε.le (norm_nonneg _)).2 hn) ha.le
    change a * ‖(u : H) - f‖ ^ 2 ≤ C at he
    rw [haε] at hh
    linarith
  exact ⟨u, hd, (E.energy_scaledResolvent_le a hc f).trans (h a ha)⟩

theorem approxEnergy_bounded_iff_mem_domain (hc : E.IsClosed) (f : H) :
    (∃ C : ℝ, ∀ α : ℝ, 0 < α → E.approxEnergy α f ≤ C) ↔ f ∈ E.domain := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨u, hu, _⟩ := E.exists_domain_energy_le_of_approxEnergy_le hc f C hC
    rw [← hu]
    exact u.property
  · intro hf
    let u : E.domain := ⟨f, hf⟩
    refine ⟨E.energy u, fun α hα => ?_⟩
    let hαFact : Fact (0 < α) := ⟨hα⟩
    exact E.approxEnergy_le_energy α hc u

/-- For each domain element the approximations increase to its energy. -/
theorem tendsto_approxEnergy (hc : E.IsClosed) (u : E.domain) :
    Tendsto (fun α : ℝ => E.approxEnergy α (u : H)) atTop (𝓝 (E.energy u)) := by
  apply tendsto_order.2
  constructor
  · intro C hC
    have hex : ∃ a : ℝ, 0 < a ∧ C < E.approxEnergy a (u : H) := by
      by_contra! hn
      obtain ⟨v, hv, he⟩ := E.exists_domain_energy_le_of_approxEnergy_le hc (u : H) C hn
      have hvu : v = u := Subtype.ext hv
      rw [hvu] at he
      exact (not_le_of_gt hC) he
    obtain ⟨a, ha, hCa⟩ := hex
    let haFact : Fact (0 < a) := ⟨ha⟩
    filter_upwards [eventually_ge_atTop a] with b hab
    let hbFact : Fact (0 < b) := ⟨ha.trans_le hab⟩
    exact hCa.trans_le (E.approxEnergy_mono a hc b hab _)
  · intro C hC
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    let haFact : Fact (0 < a) := ⟨lt_of_lt_of_le (by norm_num) ha⟩
    exact (E.approxEnergy_le_energy a hc u).trans_lt hC

/-- Outside the form domain the positive approximations diverge to infinity. -/
theorem tendsto_approxEnergy_atTop_of_not_mem (hc : E.IsClosed) (f : H)
    (hf : f ∉ E.domain) : Tendsto (fun α : ℝ => E.approxEnergy α f) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  have hex : ∃ a : ℝ, 0 < a ∧ C < E.approxEnergy a f := by
    by_contra! hn
    exact hf ((E.approxEnergy_bounded_iff_mem_domain hc f).1 ⟨C, hn⟩)
  obtain ⟨a, ha, hCa⟩ := hex
  let haFact : Fact (0 < a) := ⟨ha⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  let hbFact : Fact (0 < b) := ⟨ha.trans_le hab⟩
  exact hCa.le.trans (E.approxEnergy_mono a hc b hab f)

end DirichletForms.SymmetricForm
