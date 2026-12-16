/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import Mathlib.Data.Fin.Tuple.Finset
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import Mathlib.Order.Fin.Basic

/-! The first moment of passing chains of tests on nested holes (pl:4228–4229). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open Classical in
private noncomputable def manyChains {ι α : Type*} (S : α → Set ι) (lev : ℕ → Finset α) (m : ℕ) :
    Finset (Fin (m + 1) → α) :=
  (Fintype.piFinset fun l : Fin (m + 1) => lev l).filter fun ch =>
    ∀ l : Fin m, S (ch l.succ) ⊆ S (ch l.castSucc)

private def manyChainEvent {ι α : Type*} (d₀ : α → Set (ι → ℝ≥0))
    (d : α → α → Set (ι → ℝ≥0)) {m : ℕ} (ch : Fin (m + 1) → α) :
    Set (ι → ℝ≥0) :=
  d₀ (ch 0) ∩ ⋂ l : Fin m, d (ch l.castSucc) (ch l.succ)

private theorem manyChainEvent_measurable {ι α : Type*}
    {d₀ : α → Set (ι → ℝ≥0)} {d : α → α → Set (ι → ℝ≥0)}
    (hd₀ : ∀ z, MeasurableSet (d₀ z)) (hd : ∀ z w, MeasurableSet (d z w))
    {m : ℕ} (ch : Fin (m + 1) → α) :
    MeasurableSet (manyChainEvent d₀ d ch) :=
  (hd₀ _).inter (MeasurableSet.iInter fun _ => hd _ _)

private theorem manyChainEvent_snoc {ι α : Type*} (d₀ : α → Set (ι → ℝ≥0))
    (d : α → α → Set (ι → ℝ≥0)) {m : ℕ} (ch : Fin (m + 1) → α) (w : α) :
    manyChainEvent d₀ d (Fin.snoc ch w) =
      d (ch (Fin.last m)) w ∩ manyChainEvent d₀ d ch := by
  ext x
  simp only [manyChainEvent, mem_inter_iff, mem_iInter, Fin.forall_fin_succ',
    Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, ← Fin.castSucc_succ]
  tauto

open Classical in
private theorem manyChainEvent_determined {ι α : Type*} {S : α → Set ι} {lev : ℕ → Finset α}
    {d₀ : α → Set (ι → ℝ≥0)} {d : α → α → Set (ι → ℝ≥0)}
    (hdet₀ : ∀ z, IsDeterminedOutside (S z) (d₀ z))
    (hdet : ∀ z w, IsDeterminedOutside (S w) (d z w))
    {m : ℕ} {ch : Fin (m + 1) → α} (hch : ch ∈ manyChains S lev m) :
    IsDeterminedOutside (S (ch (Fin.last m))) (manyChainEvent d₀ d ch) := by
  have hn := (Finset.mem_filter.mp hch).2
  have ha : Antitone (S ∘ ch) := Fin.antitone_iff_succ_le.mpr hn
  intro x y heq
  simp only [manyChainEvent, mem_inter_iff, mem_iInter]
  exact and_congr (hdet₀ _ _ _ (fun i hi => heq i (fun h => hi (ha (Fin.le_last _) h))))
    (forall_congr' fun l => hdet _ _ _ _ (fun i hi => heq i (fun h => hi (ha (Fin.le_last _) h))))

open Classical in
private theorem manyChains_snoc_mem {ι α : Type*} (S : α → Set ι) (lev : ℕ → Finset α)
    {m : ℕ} (ch : Fin (m + 1) → α) (w : α) :
    Fin.snoc ch w ∈ manyChains S lev (m + 1) ↔
      ch ∈ manyChains S lev m ∧ w ∈ (lev (m + 1)).filter (fun w => S w ⊆ S (ch (Fin.last m))) := by
  simp only [manyChains, Finset.mem_filter,
    Fin.snoc_last, Fintype.mem_piFinset, Fin.forall_fin_succ', Fin.succ_last, Fin.snoc_castSucc,
    ← Fin.castSucc_succ, Fin.val_castSucc, Fin.val_last]
  tauto

open Classical in
private theorem manyChains_sum_le {ι α : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)] (S : α → Set ι) (d₀ : α → Set (ι → ℝ≥0))
    (d : α → α → Set (ι → ℝ≥0)) (lev : ℕ → Finset α) (m : ℕ) (c₀ c : ℝ≥0∞)
    (hd₀ : ∀ z, MeasurableSet (d₀ z)) (hd : ∀ z w, MeasurableSet (d z w))
    (hdet₀ : ∀ z, IsDeterminedOutside (S z) (d₀ z))
    (hdet : ∀ z w, IsDeterminedOutside (S w) (d z w))
    (h₀ : ∑ z ∈ lev 0, Measure.infinitePi ν (d₀ z) ≤ c₀)
    (h₁ : ∀ l < m, ∀ z ∈ lev l, ∀ᵐ x ∂Measure.infinitePi ν,
      ∑ w ∈ (lev (l + 1)).filter (fun w => S w ⊆ S z), condOutside ν (S z) (d z w) x ≤ c) :
    ∑ ch ∈ manyChains S lev m, Measure.infinitePi ν (manyChainEvent d₀ d ch) ≤ c₀ * c ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    refine le_trans (le_of_eq ?_) h₀
    apply Finset.sum_equiv (Equiv.funUnique (Fin 1) α)
    · intro ch
      change _ ↔ ch 0 ∈ lev 0
      simp only [manyChains, Finset.mem_filter, Fintype.mem_piFinset,
        Fin.forall_fin_zero, and_true]
      exact ⟨fun h => h 0, fun h a => Subsingleton.elim (0 : Fin 1) a ▸ h⟩
    · intro ch _
      simp [manyChainEvent, Equiv.funUnique]
  | succ m ih =>
    let P := Measure.infinitePi ν
    let T := manyChains S lev m
    let W (ch : Fin (m + 1) → α) := (lev (m + 1)).filter (fun w => S w ⊆ S (ch (Fin.last m)))
    have hsplit :
        ∑ ch ∈ manyChains S lev (m + 1), P (manyChainEvent d₀ d ch) =
          ∑ ch ∈ T, ∑ w ∈ W ch, P (d (ch (Fin.last m)) w ∩ manyChainEvent d₀ d ch) := by
      rw [Finset.sum_sigma' T W (fun ch w => P (d (ch (Fin.last m)) w ∩ manyChainEvent d₀ d ch))]
      refine Finset.sum_bij (fun ch _ => ⟨Fin.init ch, ch (Fin.last (m + 1))⟩) ?_ ?_ ?_ ?_
      · intro ch hch
        rw [Finset.mem_sigma]
        apply (manyChains_snoc_mem S lev _ _).mp
        simpa only [Fin.snoc_init_self] using hch
      · intro ch₁ _ ch₂ _ he
        have he' := congrArg (fun p : (Σ _ : Fin (m + 1) → α, α) => Fin.snoc (α := fun _ : Fin (m +
          2) => α) p.1 p.2) he
        simpa only [Fin.snoc_init_self] using he'
      · rintro ⟨ch, w⟩ hcw
        exact ⟨Fin.snoc ch w, (manyChains_snoc_mem S lev _ _).mpr (Finset.mem_sigma.mp hcw),
          by simp⟩
      · intro ch _
        simpa only [Fin.snoc_init_self] using
          congrArg P (manyChainEvent_snoc d₀ d (Fin.init ch) (ch (Fin.last (m + 1))))
    rw [hsplit, pow_succ, ← mul_assoc]
    calc
      _ ≤ ∑ ch ∈ T, P (manyChainEvent d₀ d ch) * c := by
        apply Finset.sum_le_sum
        intro ch hch
        let z := ch (Fin.last m)
        let B := manyChainEvent d₀ d ch
        have hB : MeasurableSet B := manyChainEvent_measurable hd₀ hd ch
        have hBS : IsDeterminedOutside (S z) B := manyChainEvent_determined hdet₀ hdet hch
        have hz : z ∈ lev m := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hch).1) (Fin.last m)
        change (∑ w ∈ W ch, P (d z w ∩ B)) ≤ P B * c
        have hcond (w : α) : P (d z w ∩ B) = ∫⁻ x in B, condOutside ν (S z) (d z w) x ∂P :=
          (setLIntegral_condOutside ν (S z) (hd z w) hB hBS).symm
        simp_rw [hcond]
        rw [← lintegral_finsetSum (W ch) (fun w _ => measurable_condOutside ν (S z) (hd z w))]
        have hle : ∀ᵐ x ∂P.restrict B, (∑ w ∈ W ch, condOutside ν (S z) (d z w) x) ≤ c :=
          ae_restrict_of_ae (h₁ m (Nat.lt_succ_self m) z hz)
        calc
          _ ≤ ∫⁻ _ in B, c ∂P := lintegral_mono_ae hle
          _ = P B * c := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ = (∑ ch ∈ T, P (manyChainEvent d₀ d ch)) * c := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_left (ih fun l hl => h₁ l (Nat.lt_succ_of_lt hl)) c

open Classical in
/-- (o:seq) (pl:4228–4229), abstract form: nested chains of tests along decreasing hole sets. If
the first tests have total probability at most `c₀`, the step tests `d z w` are determined outside
`S w ⊆ S z`, and at every level the conditional sums `∑_w P(d z w | outside S z)` are at most `c`
almost surely, then the expected number of nested chains `z₀ ⊃ … ⊃ z_m` passing all tests is at
most `c₀ c^m`. -/
theorem lintegral_card_nestedChains_le {ι α : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)] (S : α → Set ι) (d₀ : α → Set (ι → ℝ≥0))
    (d : α → α → Set (ι → ℝ≥0)) (lev : ℕ → Finset α) (m : ℕ) (c₀ c : ℝ≥0∞)
    (hd₀ : ∀ z, MeasurableSet (d₀ z)) (hd : ∀ z w, MeasurableSet (d z w))
    (hdet₀ : ∀ z, IsDeterminedOutside (S z) (d₀ z))
    (hdet : ∀ z w, IsDeterminedOutside (S w) (d z w))
    (h₀ : ∑ z ∈ lev 0, Measure.infinitePi ν (d₀ z) ≤ c₀)
    (h₁ : ∀ l < m, ∀ z ∈ lev l, ∀ᵐ x ∂Measure.infinitePi ν,
      ∑ w ∈ (lev (l + 1)).filter (fun w => S w ⊆ S z), condOutside ν (S z) (d z w) x ≤ c) :
    ∫⁻ x, (((Fintype.piFinset fun l : Fin (m + 1) => lev l).filter fun ch =>
        (∀ l : Fin m, S (ch l.succ) ⊆ S (ch l.castSucc)) ∧ x ∈ d₀ (ch 0) ∧
        ∀ l : Fin m, x ∈ d (ch l.castSucc) (ch l.succ)).card : ℝ≥0∞) ∂Measure.infinitePi ν ≤
      c₀ * c ^ m := by
  have hcard (x : ι → ℝ≥0) :
      (((Fintype.piFinset fun l : Fin (m + 1) => lev l).filter fun ch =>
        (∀ l : Fin m, S (ch l.succ) ⊆ S (ch l.castSucc)) ∧ x ∈ d₀ (ch 0) ∧
        ∀ l : Fin m, x ∈ d (ch l.castSucc) (ch l.succ)).card : ℝ≥0∞) =
      ∑ ch ∈ manyChains S lev m, (manyChainEvent d₀ d ch).indicator 1 x := by
    simp only [Finset.card_filter, Nat.cast_sum, manyChains, Finset.sum_filter, manyChainEvent]
    apply Finset.sum_congr rfl
    intro ch _
    simp only [Set.indicator, Pi.one_apply]
    split_ifs <;> simp_all
  simp_rw [hcard]
  have hm (ch : Fin (m + 1) → α) : Measurable ((manyChainEvent d₀ d ch).indicator (1 : (ι → ℝ≥0) →
  ℝ≥0∞)) :=
    measurable_const.indicator (manyChainEvent_measurable hd₀ hd ch)
  rw [lintegral_finsetSum _ (fun ch _ => hm ch)]
  simp_rw [lintegral_indicator_one (manyChainEvent_measurable hd₀ hd _)]
  exact manyChains_sum_le ν S d₀ d lev m c₀ c hd₀ hd hdet₀ hdet h₀ h₁

end FPPCurvature
