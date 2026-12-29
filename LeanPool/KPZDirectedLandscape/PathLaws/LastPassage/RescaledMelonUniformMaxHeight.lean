/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonFirstUpcrossingHeightBound

/-! The uniform maximum estimate in Corwin–Hammond Lemma 5.1. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PathLaws.DL

/-- The left endpoint clock is eventually strictly positive, using the guard
one unit to its left. Source: `rescaledMelonTime_guard_on_window`. -/
theorem rescaledMelonTime_eventually_pos_at (A : ℝ) :
    ∀ᶠ m : ℕ in Filter.atTop,
      0 < rescaledMelonTime ⟨m + 1, by omega⟩ A := by
  -- The nonnegative guard holds at A - 1.
  filter_upwards [rescaledMelonTime_guard_on_window |A - 1|] with m hm
  have hguard := hm (A - 1) le_rfl
  have hpow : 0 < ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  -- Strict monotonicity of the affine clock supplies the margin.
  dsimp [rescaledMelonTime] at hguard ⊢
  push_cast at hguard ⊢
  push_cast at hpow
  nlinarith

/-- The unit-cell estimate (27) follows from the good-event estimate (26),
with the two deterministic endpoint tails under the actual normalized melon law.
Source: Corwin–Hammond Lemma 5.1, (26)–(27). -/
theorem rescaledMelon_unitCell_max_height_bound {N : ℕ} {A B j x M : ℝ}
    (hN : 0 < N) (hA : A < j) (hB : j + 2 < B) (hxy : -M ≤ x)
    (hclock : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A) :
    let P : Measure (Fin (N + 1) → C(Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    P.real {X | x < sSup (X 0 '' {t : Icc A B | t.val ∈ Icc j (j + 1)})} ≤
      2 * P.real {X | (x - M) / 2 < X 0 ⟨j + 1, by linarith, by linarith⟩} +
      P.real {X | X 0 ⟨j + 2, by linarith, hB.le⟩ < -M} := by
  intro P
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
  let E := {X : Fin (N + 1) → C(Icc A B, ℝ) |
    x < sSup (X 0 '' {t : Icc A B | t.val ∈ Icc j (j + 1)})}
  let V := {X : Fin (N + 1) → C(Icc A B, ℝ) |
    -M ≤ X 0 ⟨j + 2, by linarith, hB.le⟩}
  -- Split the maximum event according to the lower endpoint test.
  have hsplit : P.real E ≤ P.real (E ∩ V) + P.real Vᶜ := by
    have hcover : E ⊆ (E ∩ V) ∪ Vᶜ := by
      intro X hX
      by_cases h : X ∈ V
      · exact Or.inl ⟨hX, h⟩
      · exact Or.inr h
    exact (measureReal_mono hcover).trans (measureReal_union_le _ _)
  -- Apply the first-upcrossing estimate to the good part.
  have hgood := rescaledMelon_firstUpcrossing_height_bound hN hA hB hxy hclock
  dsimp only at hgood
  change (1 / 2 : ℝ) * P.real (E ∩ V) ≤ _ at hgood
  have hbad : Vᶜ = {X : Fin (N + 1) → C(Icc A B, ℝ) |
      X 0 ⟨j + 2, by linarith, hB.le⟩ < -M} := by
    ext X
    simp [V, not_le]
  rw [hbad] at hsplit
  linarith

/-- Fixed-time H2′ tails imply the normalized top-row maximum bound on a
compact interval. The enlarged window supplies both boundary cells.
Source: Corwin–Hammond Lemma 5.1, (24) and (27). -/
theorem rescaledMelon_uniform_max_height (T : ℝ) (hT : 0 < T)
    (L : ℕ) (hL : T ≤ L)
    (h2 : ∀ (t : Icc (-(L : ℝ) - 1) ((L : ℝ) + 3)) (δ : ℝ), 0 < δ →
      ∃ K : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
        let P : Measure (Fin (m + 2) → C(Icc (-(L : ℝ) - 1) ((L : ℝ) + 3), ℝ)) :=
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
            (rescaledMelonNormalizedWindow (-(L : ℝ) - 1) ((L : ℝ) + 3))
        P.real {X | K < X 0 t} < δ ∧ P.real {X | X 0 t < -K} < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ x : ℝ,
      ∀ᶠ m : ℕ in Filter.atTop,
        let A : ℝ := -(L : ℝ) - 1
        let B : ℝ := (L : ℝ) + 3
        let P : Measure (Fin (m + 2) → C(Icc A B, ℝ)) :=
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
            (rescaledMelonNormalizedWindow A B)
        P.real {X | x < sSup (X 0 '' {t : Icc A B | t.val ∈ Icc (-T) T})} < ε := by
  classical
  intro ε hε
  -- The finite family includes the cell beginning at L.
  let A : ℝ := -(L : ℝ) - 1
  let B : ℝ := (L : ℝ) + 3
  let cells : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let J := {j : ℤ // j ∈ cells}
  let : Fintype J := Fintype.ofFinite J
  have hcell (j : J) : -(L : ℝ) ≤ (j.val : ℝ) ∧ (j.val : ℝ) ≤ L := by
    have hj := Finset.mem_Icc.mp j.property
    constructor
    · exact_mod_cast hj.1
    · exact_mod_cast hj.2
  let t1 (j : J) : Icc A B := ⟨(j.val : ℝ) + 1, by dsimp [A]; linarith [(hcell j).1],
    by dsimp [B]; linarith [(hcell j).2]⟩
  let t2 (j : J) : Icc A B := ⟨(j.val : ℝ) + 2, by dsimp [A]; linarith [(hcell j).1],
    by dsimp [B]; linarith [(hcell j).2]⟩
  -- Choose one positive error budget and common endpoint thresholds.
  let δ : ℝ := ε / (4 * ((Fintype.card J : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose K hK using fun j : J => h2 (t1 j) δ hδ
  choose R hR using fun j : J => h2 (t2 j) δ hδ
  let M : ℝ := ∑ j : J, (|K j| + |R j|) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hKR (j : J) : K j ≤ M ∧ R j ≤ M := by
    have hs : |K j| + |R j| ≤ ∑ i : J, (|K i| + |R i|) :=
      Finset.single_le_sum (f := fun i : J => |K i| + |R i|) (fun i _ => add_nonneg (abs_nonneg _)
        (abs_nonneg _)) (Finset.mem_univ j)
    constructor <;> dsimp [M] <;> linarith [le_abs_self (K j), le_abs_self (R j), abs_nonneg (K j),
      abs_nonneg (R j)]
  refine ⟨3 * M, ?_⟩
  -- The finite endpoint bounds and strict clock hold simultaneously eventually.
  have hallK : ∀ᶠ m in Filter.atTop, ∀ j : J, _ := Filter.eventually_all.mpr hK
  have hallR : ∀ᶠ m in Filter.atTop, ∀ j : J, _ := Filter.eventually_all.mpr hR
  filter_upwards [hallK, hallR, ((Filter.tendsto_add_atTop_nat 1).eventually
    (rescaledMelonTime_eventually_pos_at A))] with m hmK hmR hc
  let P : Measure (Fin (m + 2) → C(Icc A B, ℝ)) :=
    (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  let E (j : J) := {X : Fin (m + 2) → C(Icc A B, ℝ) |
    3 * M < sSup (X 0 '' {t : Icc A B | t.val ∈ Icc (j.val : ℝ) ((j.val : ℝ) + 1)})}
  -- Apply (27) on each cell with the two fixed-time tails.
  have he (j : J) : P.real (E j) ≤ 3 * δ := by
    have ha : A < (j.val : ℝ) := by dsimp [A]; linarith [(hcell j).1]
    have hb : (j.val : ℝ) + 2 < B := by dsimp [B]; linarith [(hcell j).2]
    have hu : P.real {X : Fin (m + 2) → C(Icc A B, ℝ) | M < X 0 (t1 j)} < δ :=
      (measureReal_mono (μ := P) (show {X : Fin (m + 2) → C(Icc A B, ℝ) | M < X 0 (t1 j)} ⊆ {X : Fin
        (m + 2) → C(Icc A B, ℝ) | K j < X 0 (t1 j)} from
        fun _ h => lt_of_le_of_lt (hKR j).1 h)).trans_lt (hmK j).1
    have hl : P.real {X : Fin (m + 2) → C(Icc A B, ℝ) | X 0 (t2 j) < -M} < δ :=
      (measureReal_mono (μ := P) (show {X : Fin (m + 2) → C(Icc A B, ℝ) | X 0 (t2 j) < -M} ⊆ {X :
        Fin (m + 2) → C(Icc A B, ℝ) | X 0 (t2 j) < -R j} from
        fun _ h => lt_of_lt_of_le h (neg_le_neg (hKR j).2))).trans_lt (hmR j).2
    have hbnd := rescaledMelon_unitCell_max_height_bound (N := m + 1) (A := A) (B := B)
      (j := (j.val : ℝ)) (x := 3 * M) (M := M) (by omega) ha hb (by linarith) hc
    dsimp only at hbnd
    change P.real (E j) ≤ _ at hbnd
    have hcalc : (3 * M - M) / 2 = M := by ring
    rw [hcalc] at hbnd
    exact le_trans hbnd (by dsimp [t1, t2] at hu hl; linarith)
  -- A supremum above the threshold yields a point in its floor cell.
  have hcover : {X : Fin (m + 2) → C(Icc A B, ℝ) |
      3 * M < sSup (X 0 '' {t : Icc A B | t.val ∈ Icc (-T) T})} ⊆ ⋃ j : J, E j := by
    intro X hX
    have hne : (X 0 '' {t : Icc A B | t.val ∈ Icc (-T) T}).Nonempty := by
      have h0 : (0 : ℝ) ∈ Icc A B := by
        dsimp [A, B]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) L]
      exact ⟨X 0 ⟨0, h0⟩, ⟨⟨0, h0⟩, ⟨by linarith, by linarith⟩, rfl⟩⟩
    have hex : ∃ t : Icc A B, t.val ∈ Icc (-T) T ∧ 3 * M < X 0 t := by
      by_contra hn
      push Not at hn
      exact (not_le_of_gt hX) (csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hn t ht))
    obtain ⟨t, ht, htX⟩ := hex
    let j : ℤ := ⌊t.val⌋
    have hjlow : -(L : ℤ) ≤ j := by
      apply Int.le_floor.mpr
      push_cast
      linarith [ht.1]
    have hjhi : j ≤ (L : ℤ) := by
      have hh := Int.floor_le t.val
      exact_mod_cast (show (j : ℝ) ≤ (L : ℝ) by linarith [ht.2])
    let k : J := ⟨j, Finset.mem_Icc.mpr ⟨hjlow, hjhi⟩⟩
    apply mem_iUnion.mpr
    refine ⟨k, ?_⟩
    have hbdd : BddAbove (Set.range (X 0)) := (isCompact_range (X 0).continuous).bddAbove
    have hsub : X 0 '' {s : Icc A B | s.val ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1)} ⊆ Set.range
        (X 0) := by
      rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
    apply htX.trans_le
    apply le_csSup (hbdd.mono hsub)
    refine ⟨t, ⟨Int.floor_le _, ?_⟩, rfl⟩
    exact le_of_lt (Int.lt_floor_add_one _)
  -- Sum the cell probabilities and use the positive error budget.
  calc
    P.real _ ≤ P.real (⋃ j : J, E j) := measureReal_mono hcover
    _ ≤ ∑ j : J, P.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : J, 3 * δ := Finset.sum_le_sum (fun j _ => he j)
    _ < ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [δ]
      have hc : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
      have hd : 0 < 4 * ((Fintype.card J : ℝ) + 1) := by positivity
      field_simp
      nlinarith

end PathLaws.DL
