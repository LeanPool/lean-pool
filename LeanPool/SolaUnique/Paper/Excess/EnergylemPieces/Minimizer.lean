/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.EnergylemPieces.Functional

import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive

/-! # Energylem Pieces: Minimizer -/

public section

open MeasureTheory Set TopologicalSpace

namespace PLaplace.Paper.energylem_pieces

local notation "W[" n "," p "]" => SobolevSpace (⊤ : Opens (Fin n → ℝ)) p

private theorem exists_real_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {K : Set E} {J : E → ℝ} (hne : K.Nonempty) (hK : IsClosed K) (hcK : Convex ℝ K)
    (hconv : ConvexOn ℝ K J) (hlsc : LowerSemicontinuousOn J K)
    (hco : ∀ A : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ K, R ≤ ‖v‖ → A < J v) :
    ∃ v ∈ K, IsMinOn J K v := by
  let J' : K → WithTop ℝ := fun v => (J v : WithTop ℝ)
  have hc' : Convex ℝ {z : E × ℝ | ∃ h : z.1 ∈ K, J' ⟨z.1, h⟩ ≤ (z.2 : WithTop ℝ)} := by
    have heq : {z : E × ℝ | ∃ h : z.1 ∈ K, J' ⟨z.1, h⟩ ≤ (z.2 : WithTop ℝ)} =
        {z : E × ℝ | z.1 ∈ K ∧ J z.1 ≤ z.2} := by
      ext z
      simp [J']
    rw [heq]
    exact hconv.convex_epigraph
  have hlsc' : LowerSemicontinuous J' := by
    have h := lowerSemicontinuous_restrict_iff.2 hlsc
    rw [lowerSemicontinuous_iff_isClosed_preimage] at h ⊢
    intro t
    induction t using WithTop.recTopCoe with
    | top => simp
    | coe r =>
      have heq : J' ⁻¹' Iic (r : WithTop ℝ) = K.domRestrict J ⁻¹' Iic r := by
        ext z
        simp [J', Set.domRestrict]
      rw [heq]
      exact h r
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, _, hmin'⟩ := exists_finite_min_of_reflexive hE K ⟨u, hu⟩ hK hcK J' hc' hlsc'
    ⟨⟨u, hu⟩, WithTop.coe_lt_top _⟩ (fun A => by
      obtain ⟨R, hR, h⟩ := hco A
      exact ⟨R, hR, fun v hv => WithTop.coe_lt_coe.mpr (h v v.property hv)⟩)
  exact ⟨v, v.property, isMinOn_iff.mpr fun w hw => WithTop.coe_le_coe.mp (hmin' ⟨w, hw⟩)⟩

private theorem coercive_of_rpow_le {E : Type*} [NormedAddCommGroup E]
    {K : Set E} {J : E → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hlow : ∀ v ∈ K, ‖v‖ ^ p / p ≤ J v) :
    ∀ A : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ K, R ≤ ‖v‖ → A < J v := by
  intro A
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  refine ⟨max 1 (p * A + 1), zero_le_one.trans (le_max_left _ _), ?_⟩
  intro v hv hR
  have h₁ : 1 ≤ ‖v‖ := (le_max_left _ _).trans hR
  have h₂ : p * A + 1 ≤ ‖v‖ := (le_max_right _ _).trans hR
  refine lt_of_lt_of_le ((lt_div_iff₀ hp₀).2 ?_) (hlow v hv)
  rw [mul_comm A p]
  exact (lt_add_of_pos_right _ zero_lt_one).trans_le
    (h₂.trans (Real.self_le_rpow_of_one_le h₁ hp))

private theorem exists_min_with_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {K : Set E} {J : E → ℝ} {p B : ℝ} (hp : 0 < p)
    (hzero : 0 ∈ K) (hK : IsClosed K) (hcK : Convex ℝ K)
    (hconv : ConvexOn ℝ K J) (hlsc : LowerSemicontinuousOn J K)
    (hco : ∀ A : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ K, R ≤ ‖v‖ → A < J v)
    (hlow : ∀ v ∈ K, ‖v‖ ^ p / p ≤ J v) (hJ0 : J 0 = B) :
    ∃ v ∈ K, IsMinOn J K v ∧ ‖v‖ ^ p ≤ p * B := by
  obtain ⟨v, hv, hmin⟩ := exists_real_min hE ⟨0, hzero⟩ hK hcK hconv hlsc hco
  have hb := (hlow v hv).trans (isMinOn_iff.mp hmin 0 hzero)
  rw [hJ0] at hb
  exact ⟨v, hv, hmin, by simpa only [mul_comm B p] using (div_le_iff₀ hp).mp hb⟩

/-- `energylem-pieces#minimizer`: the finite convex energy on the
nonnegative cone is weakly lower semicontinuous and coercive, and attains a minimum with
the bound `(eq:en-pieces-a)`. -/
theorem minimizer {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ϖ : Measure (Fin n → ℝ)) [IsFiniteMeasure ϖ]
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    (s : ℝ) (hs : 0 < s) :
    let K := positiveCone n p
    let J := penalizedEnergy hp hpn ϖ s
    (∀ v ∈ K, ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p v f →
      Integrable (fun x => max (1 - f x) 0) ϖ ∧
        J v = ‖v‖ ^ p / p + s * (∫ x, max (1 - f x) 0 ∂ϖ) ∧
        s * (∫ x, max (1 - f x) 0 ∂ϖ) ≤ s * ϖ.real univ) ∧
    ConvexOn ℝ K J ∧
    LowerSemicontinuousOn (J ∘ (toWeakSpace ℝ W[n, p]).symm)
      ((toWeakSpace ℝ W[n, p]).symm ⁻¹' K) ∧
    (∀ A : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ K, R ≤ ‖v‖ → A < J v) ∧
    ∃ v ∈ K, IsMinOn J K v ∧ ‖v‖ ^ p ≤ p * s * ϖ.real univ := by
  dsimp only
  obtain ⟨_, hK, hcK, hdata, hconv, hlsc, hweak, hlow, hzero, hJ0⟩ :=
    functional p hp hpn ϖ hϖ s hs
  have hp₁ : 1 < p := lt_trans one_lt_two hp
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hco := coercive_of_rpow_le hp₁.le hlow
  have hE := reflexive_w1p (⊤ : Opens (Fin n → ℝ)) p hp₁
  obtain ⟨v, hv, hmin, hb⟩ := exists_min_with_bound hE hp₀ hzero hK hcK hconv hlsc hco hlow hJ0
  exact ⟨hdata, hconv, hweak, hco, v, hv, hmin, by rwa [mul_assoc]⟩

end PLaplace.Paper.energylem_pieces

end
