/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Maps.Proper.Basic

/-! Compact two-layer events and a stationary uniform small-cost estimate. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace FPPLattice

private abbrev PairWitness := ℝ × ℝ × ℝ × ℝ × ℝ

/-- The closed unit cell with integer label `a`. -/
@[expose] def intFixedCell (a : ℤ) : Set ℝ := Icc (a : ℝ) (a + 1 : ℝ)

private def pairBox (a b c : ℤ) (δ : ℝ) : Set PairWitness :=
  intFixedCell a ×ˢ (intFixedCell b ×ˢ (intFixedCell c ×ˢ (Icc 0 δ ×ˢ Icc 0 δ)))

private theorem isCompact_pairBox (a b c : ℤ) (δ : ℝ) :
    IsCompact (pairBox a b c δ) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

private def pairIncidence (γ : ℝ) (E : intEpiSpace × intEpiSpace) (w : PairWitness) : Prop :=
  intEpiReach E.1 w.1 w.2.1 (w.2.2.2.1 + γ * (w.2.1 - w.1)) ∧
  intEpiReach E.2 w.2.1 w.2.2.1 (w.2.2.2.2 + γ * (w.2.2.1 - w.2.1))

private theorem isClosed_pairIncidence (γ : ℝ) :
    IsClosed {p : (intEpiSpace × intEpiSpace) × PairWitness | pairIncidence γ p.1 p.2} := by
  let T := (intEpiSpace × intEpiSpace) × PairWitness
  let left (p : T) : intEpiSpace × OnePoint (ℝ × ℝ × ℝ) :=
    (p.1.1, ↑((p.2.1, p.2.2.1, p.2.2.2.2.1 + γ * (p.2.2.1 - p.2.1)) : ℝ × ℝ × ℝ))
  let right (p : T) : intEpiSpace × OnePoint (ℝ × ℝ × ℝ) :=
    (p.1.2, ↑((p.2.2.1, p.2.2.2.1, p.2.2.2.2.2 + γ * (p.2.2.2.1 - p.2.2.1)) :
      ℝ × ℝ × ℝ))
  have hl : Continuous left := (continuous_fst.comp continuous_fst).prodMk
    (OnePoint.continuous_coe.comp (by fun_prop))
  have hr : Continuous right := (continuous_snd.comp continuous_fst).prodMk
    (OnePoint.continuous_coe.comp (by fun_prop))
  exact (int_isClosed_epiIncidence.preimage hl).inter (int_isClosed_epiIncidence.preimage hr)

/-- Two adjacent layers have a matching endpoint in the indicated cells, with both tilted
levels in `[0, δ]`. -/
@[expose] def intFixedPairEvent (a b c : ℤ) (γ δ : ℝ) : Set (intEpiSpace × intEpiSpace) :=
  {E | ∃ x ∈ intFixedCell a, ∃ y ∈ intFixedCell b, ∃ z ∈ intFixedCell c,
    ∃ r ∈ Icc 0 δ, ∃ s ∈ Icc 0 δ,
      intEpiReach E.1 x y (r + γ * (y - x)) ∧
      intEpiReach E.2 y z (s + γ * (z - y))}

private theorem mem_pairEvent_iff (a b c : ℤ) (γ δ : ℝ)
    (E : intEpiSpace × intEpiSpace) :
    E ∈ intFixedPairEvent a b c γ δ ↔ ∃ w ∈ pairBox a b c δ, pairIncidence γ E w := by
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, r, hr, s, hs, h⟩
    exact ⟨⟨x, y, z, r, s⟩, ⟨hx, hy, hz, hr, hs⟩, h⟩
  · rintro ⟨⟨x, y, z, r, s⟩, ⟨hx, hy, hz, hr, hs⟩, h⟩
    exact ⟨x, hx, y, hy, z, hz, r, hr, s, hs, h⟩

theorem int_isClosed_fixedPairEvent (a b c : ℤ) (γ δ : ℝ) :
    IsClosed (intFixedPairEvent a b c γ δ) := by
  let W := pairBox a b c δ
  let : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_pairBox a b c δ)
  let C : Set ((intEpiSpace × intEpiSpace) × W) := {p | pairIncidence γ p.1 p.2.val}
  have hC : IsClosed C := (isClosed_pairIncidence γ).preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have heq : intFixedPairEvent a b c γ δ = Prod.fst '' C := by
    ext E
    rw [mem_pairEvent_iff]
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨(E, ⟨w, hw⟩), h, rfl⟩
    · rintro ⟨⟨_, w⟩, h, rfl⟩
      exact ⟨w.val, w.property, h⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace C hC

private theorem pairBox_mono (a b c : ℤ) {δ ε : ℝ} (h : δ ≤ ε) :
    pairBox a b c δ ⊆ pairBox a b c ε := by
  rintro w ⟨hx, hy, hz, hr, hs⟩
  exact ⟨hx, hy, hz, ⟨hr.1, hr.2.trans h⟩, ⟨hs.1, hs.2.trans h⟩⟩

private theorem pairEvent_mono (a b c : ℤ) (γ : ℝ) {δ ε : ℝ} (h : δ ≤ ε) :
    intFixedPairEvent a b c γ δ ⊆ intFixedPairEvent a b c γ ε := by
  intro E hE
  obtain ⟨w, hw, hreach⟩ := (mem_pairEvent_iff a b c γ δ E).mp hE
  exact (mem_pairEvent_iff a b c γ ε E).mpr ⟨w, pairBox_mono a b c h hw, hreach⟩

private noncomputable def pairTolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem pairTolerance_pos (n : ℕ) : 0 < pairTolerance n := by
  unfold pairTolerance
  positivity

private theorem pairTolerance_anti : Antitone pairTolerance := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr hij) 1

private theorem pairTolerance_tendsto : Tendsto pairTolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem mem_zero_pairEvent_of_forall (a b c : ℤ) (γ : ℝ)
    (E : intEpiSpace × intEpiSpace) (hE : ∀ n, E ∈ intFixedPairEvent a b c γ (pairTolerance n)) :
    E ∈ intFixedPairEvent a b c γ 0 := by
  let C (n : ℕ) := pairBox a b c (pairTolerance n) ∩ {w | pairIncidence γ E w}
  have hclosed : IsClosed {w | pairIncidence γ E w} :=
    (isClosed_pairIncidence γ).preimage (continuous_const.prodMk continuous_id)
  have hc (n : ℕ) : (C n).Nonempty := (mem_pairEvent_iff a b c γ _ E).mp (hE n)
  have hant : Antitone C := fun _ _ hij =>
    inter_subset_inter_left _ (pairBox_mono a b c (pairTolerance_anti hij))
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => hant (Nat.le_succ n)) hc
    ((isCompact_pairBox a b c _).inter_right hclosed)
    (fun n => (isCompact_pairBox a b c _).isClosed.inter hclosed)
  have hall := mem_iInter.mp hw
  obtain ⟨⟨hx, hy, hz, hr, hs⟩, hreach⟩ := hall 0
  have hr₀ : w.2.2.2.1 ≤ 0 := ge_of_tendsto pairTolerance_tendsto
    (Eventually.of_forall fun n => (hall n).1.2.2.2.1.2)
  have hs₀ : w.2.2.2.2 ≤ 0 := ge_of_tendsto pairTolerance_tendsto
    (Eventually.of_forall fun n => (hall n).1.2.2.2.2.2)
  exact (mem_pairEvent_iff a b c γ 0 E).mpr
    ⟨w, ⟨hx, hy, hz, ⟨hr.1, hr₀⟩, ⟨hs.1, hs₀⟩⟩, hreach⟩

private theorem tendsto_measure_pairEvent (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    (γ : ℝ)
    (hno : ∀ᵐ E ∂(P.prod P), ∀ x y z : ℝ, ¬ (intEpiReach E.1 x y (γ * (y - x)) ∧
      intEpiReach E.2 y z (γ * (z - y)))) (a b c : ℤ) :
    Tendsto (fun n => P.prod P (intFixedPairEvent a b c γ (pairTolerance n))) atTop (𝓝 0) := by
  let S n := intFixedPairEvent a b c γ (pairTolerance n)
  have hnull : P.prod P (intFixedPairEvent a b c γ 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hno] with E hE
    rintro ⟨x, _, y, _, z, _, r, hr, s, hs, hreach⟩
    have hr₀ : r = 0 := le_antisymm hr.2 hr.1
    have hs₀ : s = 0 := le_antisymm hs.2 hs.1
    exact hE x y z (by simpa only [hr₀, hs₀, zero_add] using hreach)
  have hS : P.prod P (⋂ n, S n) = 0 :=
    measure_mono_null (fun E hE => mem_zero_pairEvent_of_forall a b c γ E (mem_iInter.mp hE)) hnull
  rw [← hS]
  exact tendsto_measure_iInter_atTop
    (fun n => (int_isClosed_fixedPairEvent a b c γ _).measurableSet.nullMeasurableSet)
    (fun _ _ hij => pairEvent_mono a b c γ (pairTolerance_anti hij))
    ⟨0, measure_ne_top _ _⟩

theorem int_fixed_translate_reach (E : intEpiSpace) (x y z d : ℝ)
    (h : intEpiReach E x y z) :
    intEpiReach (intTranslateEpi d E) (x + d) (y + d) z := by
  rw [intEpiReach, int_translateEpi_carrier]
  exact ⟨↑((x, y, z) : ℝ × ℝ × ℝ), h, rfl⟩

private theorem add_mem_fixedCell {x : ℝ} {a : ℤ} (d : ℤ) (hx : x ∈ intFixedCell a) :
    x + (d : ℝ) ∈ intFixedCell (a + d) := by
  obtain ⟨hl, hu⟩ := hx
  constructor
  · rw [Int.cast_add]
    exact add_le_add_left hl _
  · rw [Int.cast_add]
    linarith only [hu]

private theorem pairEvent_measure_le_shift (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    (hstat : ∀ d : ℝ, P.map (intTranslateEpi d) = P)
    (a b c d : ℤ) (γ δ : ℝ) :
    P.prod P (intFixedPairEvent a b c γ δ) ≤
      P.prod P (intFixedPairEvent (a + d) (b + d) (c + d) γ δ) := by
  let f := intTranslateEpi (d : ℝ)
  let S := intFixedPairEvent (a + d) (b + d) (c + d) γ δ
  have hf : Measurable f := (int_continuous_translateEpi _).measurable
  have hmap : (P.prod P).map (Prod.map f f) = P.prod P := by
    rw [← Measure.map_prod_map P P hf hf]
    dsimp [f]
    rw [hstat]
  have hS : MeasurableSet S := (int_isClosed_fixedPairEvent _ _ _ _ _).measurableSet
  change _ ≤ P.prod P S
  have hpre := Measure.map_apply (μ := P.prod P) (hf.prodMap hf) hS
  rw [hmap] at hpre
  rw [hpre]
  apply measure_mono
  rintro E ⟨x, hx, y, hy, z, hz, r, hr, s, hs, hleft, hright⟩
  have h₁ : y + (d : ℝ) - (x + (d : ℝ)) = y - x := by ring
  have h₂ : z + (d : ℝ) - (y + (d : ℝ)) = z - y := by ring
  exact ⟨x + d, add_mem_fixedCell d hx, y + d, add_mem_fixedCell d hy,
    z + d, add_mem_fixedCell d hz, r, hr, s, hs,
    by simpa only [Prod.map_fst, f, h₁] using int_fixed_translate_reach E.1 x y _ d hleft,
    by simpa only [Prod.map_snd, f, h₂] using int_fixed_translate_reach E.2 y z _ d hright⟩

/-- Once zero matches are null, bounded relative cell positions share a positive tolerance
whose two-layer event has probability at most the prescribed positive threshold. -/
theorem int_fixed_pairEvent_uniform (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    (γ : ℝ) (hstat : ∀ d : ℝ, P.map (intTranslateEpi d) = P)
    (hno : ∀ᵐ E ∂(P.prod P), ∀ x y z : ℝ, ¬ (intEpiReach E.1 x y (γ * (y - x)) ∧
      intEpiReach E.2 y z (γ * (z - y))))
    (B : ℕ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ a b c : ℤ, (b - a).natAbs ≤ B → (c - b).natAbs ≤ B →
      P.prod P (intFixedPairEvent a b c γ δ) ≤ η := by
  let I := Icc (-(B : ℤ)) B
  have hfin : I.Finite := finite_Icc _ _
  let : Finite I := hfin.to_subtype
  have hevent : ∀ᶠ n in atTop, ∀ (u v : I),
      P.prod P (intFixedPairEvent 0 u (u.val + v.val) γ (pairTolerance n)) ≤ η := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    exact ((tendsto_measure_pairEvent P γ hno 0 u (u.val + v.val)).eventually_lt_const hη).mono
      (fun _ h => h.le)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hevent
  refine ⟨pairTolerance n, pairTolerance_pos n, fun a b c hb hc => ?_⟩
  have hmem {j : ℤ} (hj : j.natAbs ≤ B) : j ∈ I := by
    have h : |j| ≤ (B : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hj
    exact abs_le.mp h
  have hshift := pairEvent_measure_le_shift P hstat a b c (-a) γ (pairTolerance n)
  have heq : c + -a = b - a + (c - b) := by ring
  rw [add_neg_cancel, ← sub_eq_add_neg b a, heq] at hshift
  exact hshift.trans (hn n le_rfl ⟨b - a, hmem hb⟩ ⟨c - b, hmem hc⟩)

end FPPLattice
