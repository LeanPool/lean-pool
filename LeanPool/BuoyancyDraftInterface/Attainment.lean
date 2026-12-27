/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.BuoyancyDraftInterface.Basic
public import LeanPool.BuoyancyDraftInterface.Evolution

/-! # Buoyancy draft: attainment and equilibrium

The algebraic inverse and unboundedness results allow unrestricted rational
widths. The admissible draft inverse requires a width between zero and the
specimen height and a draft inside that same depth range.

For a linearly widening cross-section, the real displaced-mass law gives
exactly one equilibrium depth for every load from zero through the
full-submersion mass, and no admissible equilibrium outside this interval.
-/

namespace LeanPool.BuoyancyDraftInterface

public section
theorem draft_above_any {a c f H : Rat} (_hf : 0 < f)
    (_hca : a < c) (t : Rat) :
    ∃ sigma : Rat, t < draft a c f H sigma := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((f * t - a * H) / (c - a))
  refine ⟨(n : Rat), ?_⟩
  unfold draft massPerArea
  rw [Rat.lt_div_iff _hf]
  have hc : (0:Rat) < c - a := by grind
  have hmul := (Rat.div_lt_iff hc).mp hn
  grind

theorem reserve_below_any {a c f H : Rat} (_hca : a < c)
    (t : Rat) :
    ∃ sigma : Rat, reserve a c f H sigma < -t := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((f * H - a * H + t) / (c - a))
  refine ⟨(n : Rat), ?_⟩
  unfold reserve massPerArea
  have hc : (0:Rat) < c - a := by grind
  have hmul := (Rat.div_lt_iff hc).mp hn
  grind

theorem freeboard_above_any {a c f H : Rat} (_hf : 0 < f)
    (_hca : a < c) (t : Rat) :
    ∃ sigma : Rat, t < freeboard a c f H sigma := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((a * H - f * (H - t)) / (c - a))
  refine ⟨-((n : Rat)), ?_⟩
  unfold freeboard draft massPerArea
  have hc : (0:Rat) < c - a := by grind
  have hmul := (Rat.div_lt_iff hc).mp hn
  have hdiv : (a * (H - -(n : Rat)) + c * -(n : Rat)) / f
      < H - t := by
    rw [Rat.div_lt_iff _hf]
    have hprod : (c - a) * (n : Rat)
        > a * H - f * (H - t) := by grind
    grind
  grind

theorem draft_near_sharp {a c f H eps : Rat}
    (_hf : 0 < f) (_hca : a < c) (_heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma ∧
      draft a c f H sigma < draft a c f H 0 + eps := by
  refine ⟨eps * f / (2 * (c - a)), ?_, ?_⟩
  · have hc : (0:Rat) < c - a := by grind
    have h1 : 0 < eps * f := mul_pos_rat _heps _hf
    have h2 : (0:Rat) < 2 * (c - a) := by
      have := mul_pos_rat (show (0:Rat) < 2 by grind) hc
      grind
    exact div_pos_of_pos h1 h2
  · unfold draft massPerArea
    have hc : (0:Rat) < c - a := by grind
    have heq : (a * (H - eps * f / (2 * (c - a)))
        + c * (eps * f / (2 * (c - a)))) / f
        = a * H / f + eps / 2 := by grind
    rw [heq]
    have h0 : (a * (H - 0) + c * 0) / f = a * H / f := by
      grind
    rw [h0]; grind

theorem arrival_iff {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) :
    ((∀ n : Nat, 1 ≤ n →
        draftAt a c f H sigma lam d0 n
          = draft a c f H sigma)
      ↔ (lam = 1 ∨ d0 = draft a c f H sigma)) := by
  constructor
  · intro h
    have h1 := h 1 (by omega)
    have hdev := deviation_closed (a := a) (c := c) (f := f)
      (H := H) (sigma := sigma) (lam := lam) (d0 := d0)
      _hf 1
    rw [h1] at hdev
    by_cases hlam : lam = 1
    · exact Or.inl hlam
    · right
      by_cases hne : d0 = draft a c f H sigma
      · exact hne
      · exfalso
        have hprod : (1 - lam) ^ 1
          * (d0 - draft a c f H sigma) ≠ 0 := by
          intro e
          by_cases hr : (1 - lam) ^ 1 = 0
          · grind
          · have : d0 - draft a c f H sigma = 0 := by
              by_cases hd : d0 - draft a c f H sigma = 0
              · exact hd
              · exfalso
                have h1' : ((1 - lam) ^ 1)⁻¹ *
                    ((1 - lam) ^ 1
                      * (d0 - draft a c f H sigma))
                    = d0 - draft a c f H sigma := by grind
                rw [e] at h1'; grind
            grind
        exact hprod (by grind)
  · intro h n hn
    cases h with
    | inl hlam => rw [hlam]; exact draftAt_one_lam _hf hn
    | inr hd0 => rw [hd0]; exact draftAt_fixed _hf n

theorem never_arrives {a c f H sigma lam d0 : Rat}
    (_hf : f ≠ 0) (_hlam : lam ≠ 1)
    (_hd0 : d0 ≠ draft a c f H sigma) (n : Nat) :
    draftAt a c f H sigma lam d0 n
      ≠ draft a c f H sigma := by
  intro h
  have hdev := deviation_closed (a := a) (c := c) (f := f)
    (H := H) (sigma := sigma) (lam := lam) (d0 := d0) _hf n
  rw [h] at hdev
  have hr : (1 - lam) ^ n ≠ 0 :=
    pow_ne_zero_rat (by grind) n
  have hd : d0 - draft a c f H sigma ≠ 0 := by grind
  have hprod : (1 - lam) ^ n
      * (d0 - draft a c f H sigma) ≠ 0 := by
    intro e
    have h1' : ((1 - lam) ^ n)⁻¹ *
        ((1 - lam) ^ n * (d0 - draft a c f H sigma))
        = d0 - draft a c f H sigma := by grind
    rw [e] at h1'; grind
  grind

theorem draft_target {a c f H : Rat} (_hf : f ≠ 0)
    (_hca : c ≠ a) (t : Rat) :
    ∃ sigma : Rat, draft a c f H sigma = t ∧
      ∀ y : Rat, draft a c f H y = t → y = sigma :=
  ⟨widthOfDraft a c f H t, draft_widthOfDraft _hf _hca,
    fun y hy => draft_injective _hf _hca
      (by rw [hy, draft_widthOfDraft _hf _hca])⟩

theorem mass_target {a c H : Rat} (_hca : c ≠ a)
    (t : Rat) :
    ∃ sigma : Rat, massPerArea a c H sigma = t ∧
      ∀ y : Rat, massPerArea a c H y = t → y = sigma :=
  ⟨widthOfMass a c H t, mass_widthOfMass _hca,
    fun y hy => mass_injective _hca
      (by rw [hy, mass_widthOfMass _hca])⟩

theorem reserve_target {a c f H : Rat} (_hca : c ≠ a)
    (t : Rat) :
    ∃ sigma : Rat, reserve a c f H sigma = t ∧
      ∀ y : Rat, reserve a c f H y = t → y = sigma := by
  refine ⟨widthOfMass a c H (f * H - t), ?_, ?_⟩
  · unfold reserve; rw [mass_widthOfMass _hca]; grind
  · intro y hy
    exact reserve_injective _hca (by
      rw [hy]
      unfold reserve; rw [mass_widthOfMass _hca]; grind)

theorem freeboard_target {a c f H : Rat} (_hf : f ≠ 0)
    (_hca : c ≠ a) (t : Rat) :
    ∃ sigma : Rat, freeboard a c f H sigma = t ∧
      ∀ y : Rat, freeboard a c f H y = t → y = sigma := by
  refine ⟨widthOfDraft a c f H (H - t), ?_, ?_⟩
  · unfold freeboard
    rw [draft_widthOfDraft _hf _hca]; grind
  · intro y hy
    exact freeboard_injective _hf _hca (by
      rw [hy]
      unfold freeboard
      rw [draft_widthOfDraft _hf _hca]; grind)

theorem draft_below_any {a c f H : Rat} (_hf : 0 < f)
    (_hca : a < c) (t : Rat) :
    ∃ sigma : Rat, draft a c f H sigma < t := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((a * H - f * t) / (c - a))
  refine ⟨-((n : Rat)), ?_⟩
  unfold draft massPerArea
  rw [Rat.div_lt_iff _hf]
  have hc : (0:Rat) < c - a := by grind
  have hmul := (Rat.div_lt_iff hc).mp hn
  grind

theorem reserve_above_any {a c f H : Rat} (_hca : a < c)
    (t : Rat) :
    ∃ sigma : Rat, t < reserve a c f H sigma := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((t - f * H + a * H) / (c - a))
  refine ⟨-((n : Rat)), ?_⟩
  unfold reserve massPerArea
  have hc : (0:Rat) < c - a := by grind
  have hmul := (Rat.div_lt_iff hc).mp hn
  grind

/-! ## Main declarations -/

/-- Algebraic tolerance bounds on unrestricted widths. -/
theorem tolerance_attainment {a c f H eps : Rat} (_hf : 0 < f) (_hca : a < c) (_heps : 0 < eps) :
    (∃ sigma : Rat, eps < draft a c f H sigma) ∧ (∃ sigma : Rat, reserve a c f H sigma < -eps) ∧
      (∃ sigma : Rat, 0 < sigma ∧ draft a c f H sigma < draft a c f H 0 + eps) ∧ (∃ sigma : Rat,
      eps < freeboard a c f H sigma) := by
  exact ⟨draft_above_any _hf _hca eps, reserve_below_any _hca eps, draft_near_sharp _hf _hca
    _heps, freeboard_above_any _hf _hca eps⟩

theorem finite_arrival_obstruction {a c f H sigma lam d0 : Rat} (_hf : f ≠ 0) :
    ((∀ n : Nat, 1 ≤ n → draftAt a c f H sigma lam d0 n = draft a c f H sigma) ↔ (lam = 1 ∨ d0 =
      draft a c f H sigma)) ∧ draftAt a c f H sigma lam d0 0 = d0 ∧ (lam ≠ 1 → d0 ≠ draft a c f H
      sigma → ∀ n : Nat, draftAt a c f H sigma lam d0 n ≠ draft a c f H sigma) := by
  exact ⟨arrival_iff _hf, draftAt_zero a c f H sigma lam d0, fun h1 h2 n => never_arrives _hf h1
    h2 n⟩

/-- Algebraic inversion of readouts with unrestricted rational width. -/
theorem driven_attainment {a c f H t : Rat} (_hf : f ≠ 0) (_hca : c ≠ a) :
    (∃ sigma : Rat, draft a c f H sigma = t ∧ ∀ y : Rat, draft a c f H y = t → y = sigma) ∧ (∃
      sigma : Rat, massPerArea a c H sigma = t ∧ ∀ y : Rat, massPerArea a c H y = t → y = sigma) ∧
      (∃ sigma : Rat, reserve a c f H sigma = t ∧ ∀ y : Rat, reserve a c f H y = t → y = sigma) ∧
      (∃ sigma : Rat, freeboard a c f H sigma = t ∧ ∀ y : Rat, freeboard a c f H y = t → y =
      sigma) := by
  exact ⟨draft_target _hf _hca t, mass_target _hca t, reserve_target _hca t, freeboard_target _hf
    _hca t⟩

/-- The exact physically admissible range of a driven constant-cross-section draft
for a denser interface layer. The loaded draft must also lie within the specimen. -/
theorem physical_draft_target_iff {a c f H target : Rat}
    (fluidPositive : 0 < f) (denserLayer : a < c) :
    (∃! sigma : Rat, 0 ≤ sigma ∧ sigma ≤ H ∧
      0 ≤ draft a c f H sigma ∧ draft a c f H sigma ≤ H ∧
      draft a c f H sigma = target) ↔
    0 ≤ target ∧ target ≤ H ∧ draft a c f H 0 ≤ target ∧ target ≤ draft a c f H H := by
  constructor
  · rintro ⟨sigma, ⟨widthNonnegative, widthBound, lower, upper, reading⟩, _⟩
    subst target
    exact ⟨lower, upper, draft_mono fluidPositive denserLayer widthNonnegative,
      draft_mono fluidPositive denserLayer widthBound⟩
  · rintro ⟨nonnegative, atMostHeight, lower, upper⟩
    have densityNonzero := ne_zero_of_pos fluidPositive
    have distinct : c ≠ a := by grind
    let width := widthOfDraft a c f H target
    have reading : draft a c f H width = target := draft_widthOfDraft densityNonzero distinct
    have widthNonnegative : 0 ≤ width := by
      by_contra failed
      have tooSmall := draft_strict_mono (a := a) (c := c) (f := f) (H := H)
        fluidPositive denserLayer (show width < 0 by grind)
      grind
    have widthBound : width ≤ H := by
      by_contra failed
      have tooLarge := draft_strict_mono (a := a) (c := c) (f := f) (H := H)
        fluidPositive denserLayer (show H < width by grind)
      grind
    refine ⟨width, ⟨widthNonnegative, widthBound, ?_, ?_, reading⟩, ?_⟩
    · rwa [reading]
    · rwa [reading]
    · rintro other ⟨_, _, _, _, otherReading⟩
      exact draft_injective densityNonzero distinct (otherReading.trans reading.symm)

/-- Fluid mass displaced up to depth `d` for cross-sectional area `area + gradient * d`. -/
@[expose] noncomputable def displacedMass (area gradient fluid d : ℝ) : ℝ :=
  fluid * (area * d + gradient * d ^ 2 / 2)

private theorem displacedMass_strictMono {area gradient fluid : ℝ}
    (areaPositive : 0 < area) (gradientPositive : 0 < gradient) (fluidPositive : 0 < fluid) :
    StrictMonoOn (displacedMass area gradient fluid) (Set.Ici 0) := by
  intro x xNonnegative y yNonnegative ordered
  have shape : 0 < area + gradient * (y + x) / 2 := by
    have sumNonnegative : 0 ≤ y + x := add_nonneg yNonnegative xNonnegative
    have contribution := div_nonneg (mul_nonneg gradientPositive.le sumNonnegative)
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  apply sub_pos.mp
  rw [show displacedMass area gradient fluid y - displacedMass area gradient fluid x =
      fluid * ((y - x) * (area + gradient * (y + x) / 2)) by unfold displacedMass; ring]
  exact mul_pos fluidPositive (mul_pos (sub_pos.mpr ordered) shape)

/-- A linearly widening specimen has a unique admissible equilibrium draft precisely
when its mass is between zero and the fluid mass displaced at full submersion. -/
theorem tapered_equilibrium_iff {area gradient fluid height load : ℝ}
    (areaPositive : 0 < area) (gradientPositive : 0 < gradient)
    (fluidPositive : 0 < fluid) (heightNonnegative : 0 ≤ height) :
    (∃! depth : ℝ, depth ∈ Set.Icc 0 height ∧ displacedMass area gradient fluid depth = load) ↔
      0 ≤ load ∧ load ≤ displacedMass area gradient fluid height := by
  let mass := displacedMass area gradient fluid
  have monotone : StrictMonoOn mass (Set.Icc 0 height) :=
    (displacedMass_strictMono areaPositive gradientPositive fluidPositive).mono (fun _ h => h.1)
  have zeroMass : mass 0 = 0 := by simp [mass, displacedMass]
  constructor
  · rintro ⟨depth, ⟨inRange, balance⟩, _⟩
    change mass depth = load at balance
    have lower := monotone.monotoneOn (Set.left_mem_Icc.mpr heightNonnegative) inRange inRange.1
    have upper := monotone.monotoneOn inRange (Set.right_mem_Icc.mpr heightNonnegative) inRange.2
    simpa only [zeroMass, balance] using And.intro lower upper
  · rintro ⟨lower, upper⟩
    have continuous : Continuous mass := by unfold mass displacedMass; fun_prop
    have massInRange : load ∈ Set.Icc (mass 0) (mass height) := by
      rw [zeroMass]
      exact ⟨lower, upper⟩
    obtain ⟨depth, inRange, balance⟩ :=
      intermediate_value_Icc heightNonnegative continuous.continuousOn massInRange
    refine ⟨depth, ⟨inRange, balance⟩, ?_⟩
    rintro other ⟨otherInRange, otherBalance⟩
    exact monotone.injOn otherInRange inRange (otherBalance.trans balance.symm)

end

end BuoyancyDraftInterface

end LeanPool
