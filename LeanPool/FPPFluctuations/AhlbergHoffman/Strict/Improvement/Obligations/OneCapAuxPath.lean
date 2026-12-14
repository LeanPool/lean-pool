/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxProb

/-!
# The pathwise inequality for `oneCap`

Source: Part V, Section 8.4 and (8.20). On a world in the extraction event with all links finite,
the cap sum over the
columns of the regular retained pieces is at most `ε_n N + T |𝓘|` plus the tail sum of the field
`J_z` over the retained
cells (8.20), and the discrepancy of the cap sum from `mBar |𝓛|` is bounded by the row discrepancy
(8.12). Everything here is deterministic.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.Improvement.OneCapAux

/-- The tail sum over the retained cells, as a finset sum over the retained pieces. -/
theorem tailSum_eq (Jz : ℤ × ℤ → ℝ≥0∞) (T : ℝ) (m' : ℕ) (R : Finset ℕ) (z : ℕ → ℤ × ℤ) :
    tailSum Jz T (((List.range m').filter (fun i => decide (i ∉ R))).map z) =
      ∑ i ∈ Finset.range m' \ R, (if ENNReal.ofReal T < Jz (z i) then Jz (z i) else 0) := by
  classical
  unfold tailSum
  rw [List.map_map]
  have := list_filter_range_map_sum (fun i => i ∉ R)
    ((fun w => if ENNReal.ofReal T < Jz w then Jz w else 0) ∘ z) m'
  rw [this, Finset.sdiff_eq_filter]
  rfl

/-- The cap sum over the columns of the regular retained pieces ((8.20), Part V, (8.20)). -/
theorem pathwise (Q T : ℝ) (J q : ℕ) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hQ : (q : ℝ) + 1 ≤ Q) (β : ℝ) (hβ :
  0 < β)
    (lk : ℤ → ℤ → EReal) (hfin : ∀ c r, lk c r ≠ ⊤ ∧ lk c r ≠ ⊥)
    (m' : ℕ) (R I : Finset ℕ) (hI : I ⊆ Finset.range m' \ R)
    (v qq : ℕ → ℕ) (kk : ℕ → ℤ) (z : ℕ → ℤ × ℤ) (cost : ℕ → ℝ) (Jz : ℤ × ℤ → ℝ≥0∞) (ε₁ cardI : ℝ)
    (hcost : ∑ i ∈ Finset.range m' \ R, cost i ≤ ε₁) (hcard : (I.card : ℝ) ≤ cardI)
    (hq : ∀ i ∈ Finset.range m' \ (R ∪ I), qq i ≤ q ∧
      (∑ ν ∈ Finset.range (qq i), lk ((v i + ν : ℕ) : ℤ) (kk i)) ≤ ((β * cost i : ℝ) : EReal))
    (hJz : ∀ i ∈ Finset.range m' \ R, ENNReal.ofReal (max (-cost i) 0) ≤ Jz (z i))
    (hHfin : tailSum Jz T (((List.range m').filter (fun i => decide (i ∉ R))).map z) ≠ ⊤) :
    ∑ i ∈ Finset.range m' \ (R ∪ I), ∑ ν ∈ Finset.range (qq i),
        capWeight Q T J ((lk ((v i + ν : ℕ) : ℤ) (kk i)).toReal / β) ≤
      ε₁ + T * cardI +
        (tailSum Jz T (((List.range m').filter (fun i => decide (i ∉ R))).map z)).toReal := by
  classical
  rw [tailSum_eq] at hHfin ⊢
  have hterm : ∀ i ∈ Finset.range m' \ R, (if ENNReal.ofReal T < Jz (z i) then Jz (z i) else 0) ≠ ⊤
    :=
    ENNReal.sum_ne_top.1 hHfin
  have hJfin : ∀ i ∈ Finset.range m' \ R, Jz (z i) ≠ ⊤ := by
    intro i hi hJt
    have := hterm i hi
    rw [hJt] at this
    simp at this
  have htoReal : (∑ i ∈ Finset.range m' \ R, (if ENNReal.ofReal T < Jz (z i) then Jz (z i) else
    0)).toReal =
      ∑ i ∈ Finset.range m' \ R, (if T < (Jz (z i)).toReal then (Jz (z i)).toReal else 0) := by
    rw [ENNReal.toReal_sum hterm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := ENNReal.ofReal_lt_iff_lt_toReal hT (hJfin i hi)
    by_cases h : ENNReal.ofReal T < Jz (z i)
    · simp [h, this.1 h]
    · have h' : ¬ T < (Jz (z i)).toReal := fun h' => h (this.2 h')
      simp [h, h']
  rw [htoReal]
  have hsub : Finset.range m' \ (R ∪ I) = (Finset.range m' \ R) \ I := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_range]; tauto
  rw [hsub]
  have hbound := cap_sum_bound Q T J q hJ hT hQ (Finset.range m' \ R) I hI qq v kk
    (fun c r => (lk c r).toReal / β) cost (fun i => (Jz (z i)).toReal)
    (fun i hi => (hq i (by rw [hsub]; exact hi)).1)
    (fun i hi => by
      have h := (hq i (by rw [hsub]; exact hi)).2
      have h2 := ereal_sum_toReal_le _ _ (fun ν _ => hfin _ _) _ h
      rw [← Finset.sum_div, div_le_iff₀ hβ]
      linarith)
    (fun i hi => ⟨ENNReal.toReal_nonneg, by
      have := (ENNReal.ofReal_le_iff_le_toReal (hJfin i hi)).1 (hJz i hi)
      have h2 := le_max_left (-cost i) 0
      linarith⟩)
  have hI' : T * (I.card : ℝ) ≤ T * cardI := mul_le_mul_of_nonneg_left hcard hT
  linarith


/-- The pointwise inequality `mBar c N ≤ ε N + T |𝓘| + H + D` (Part V, Section 8.4), with
`H` the tail supremum and `D`
the row-discrepancy sup, both in `[0, ∞]`. -/
theorem pointwise (Q T : ℝ) (J q : ℕ) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hQ : (q : ℝ) + 1 ≤ Q) (β : ℝ) (hβ :
0 < β)
    (lk : ℤ → ℤ → EReal) (hfin : ∀ c r, lk c r ≠ ⊤ ∧ lk c r ≠ ⊥)
    (Wf : ℤ → ℤ → ℝ) (hW : ∀ c r, Wf c r = capWeight Q T J ((lk c r).toReal / β))
    (m' jn : ℕ) (R I : Finset ℕ) (hI : I ⊆ Finset.range m' \ R)
    (v qq : ℕ → ℕ) (kk rows : ℕ → ℤ) (z : ℕ → ℤ × ℤ) (cost : ℕ → ℝ) (Jz : ℤ × ℤ → ℝ≥0∞) (ε₁ cardI :
    ℝ)
    (hε₁ : 0 ≤ ε₁) (hcardI : 0 ≤ cardI)
    (hcost : ∑ i ∈ Finset.range m' \ R, cost i ≤ ε₁) (hcard : (I.card : ℝ) ≤ cardI)
    (hq : ∀ i ∈ Finset.range m' \ (R ∪ I), qq i ≤ q ∧
      (∑ ν ∈ Finset.range (qq i), lk ((v i + ν : ℕ) : ℤ) (kk i)) ≤ ((β * cost i : ℝ) : EReal) ∧
      ∀ ν < qq i, v i + ν < jn ∧ rows (v i + ν) = kk i)
    (hdisj : ∀ i ∈ Finset.range m' \ (R ∪ I), ∀ i' ∈ Finset.range m' \ (R ∪ I), i < i' → v i + qq i
    ≤ v i')
    (hJz : ∀ i ∈ Finset.range m' \ R, ENNReal.ofReal (max (-cost i) 0) ≤ Jz (z i))
    (mbar cN : ℝ) (hmbar : 0 < mbar)
    (hSq : cN ≤ ((∑ i ∈ Finset.range m' \ (R ∪ I), qq i : ℕ) : ℝ))
    (Hx Dx : ℝ≥0∞)
    (hH : tailSum Jz T (((List.range m').filter (fun i => decide (i ∉ R))).map z) ≤ Hx)
    (hD : ENNReal.ofReal |∑ c ∈ Finset.range jn \ (Finset.range jn \
        (Finset.range m' \ (R ∪ I)).biUnion (fun i => Finset.Ico (v i) (v i + qq i))),
          (Wf (c : ℤ) (rows c) - mbar)| ≤ Dx) :
    ENNReal.ofReal (mbar * cN) ≤ ENNReal.ofReal (ε₁ + T * cardI) + Hx + Dx := by
  by_cases hHx : Hx = ⊤
  · simp [hHx]
  by_cases hDx : Dx = ⊤
  · simp [hDx]
  have hHfin : tailSum Jz T (((List.range m').filter (fun i => decide (i ∉ R))).map z) ≠ ⊤ :=
    ne_top_of_le_ne_top hHx hH
  have hpath := pathwise Q T J q hJ hT hQ β hβ lk hfin m' R I hI v qq kk z cost Jz ε₁ cardI
    hcost hcard
    (fun i hi => ⟨(hq i hi).1, (hq i hi).2.1⟩) hJz hHfin
  have hcol := column_sum jn (Finset.range m' \ (R ∪ I)) v qq rows kk Wf mbar
    (fun i hi => (hq i hi).2.2) hdisj
  have hWeq : ∑ i ∈ Finset.range m' \ (R ∪ I), ∑ ν ∈ Finset.range (qq i), Wf ((v i + ν : ℕ) : ℤ) (kk
  i) =
      ∑ i ∈ Finset.range m' \ (R ∪ I), ∑ ν ∈ Finset.range (qq i),
        capWeight Q T J ((lk ((v i + ν : ℕ) : ℤ) (kk i)).toReal / β) := by
    simp only [hW]
  have hHreal : (tailSum Jz T (((List.range m').filter (fun i => decide (i ∉ R))).map z)).toReal ≤
  Hx.toReal :=
    ENNReal.toReal_mono hHx hH
  have hDreal : |∑ c ∈ Finset.range jn \ (Finset.range jn \
        (Finset.range m' \ (R ∪ I)).biUnion (fun i => Finset.Ico (v i) (v i + qq i))),
          (Wf (c : ℤ) (rows c) - mbar)| ≤ Dx.toReal := by
    have := ENNReal.toReal_mono hDx hD
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at this
  rw [hcol, hWeq] at hDreal
  have hmain : mbar * cN ≤ ε₁ + T * cardI + Hx.toReal + Dx.toReal := by
    have h1 : mbar * cN ≤ mbar * ((∑ i ∈ Finset.range m' \ (R ∪ I), qq i : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hSq hmbar.le
    have h2 := neg_abs_le (∑ i ∈ Finset.range m' \ (R ∪ I), ∑ ν ∈ Finset.range (qq i),
        capWeight Q T J ((lk ((v i + ν : ℕ) : ℤ) (kk i)).toReal / β) -
          mbar * ((∑ i ∈ Finset.range m' \ (R ∪ I), qq i : ℕ) : ℝ))
    linarith
  have hnn : 0 ≤ ε₁ + T * cardI := by positivity
  calc ENNReal.ofReal (mbar * cN) ≤ ENNReal.ofReal (ε₁ + T * cardI + Hx.toReal + Dx.toReal) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal (ε₁ + T * cardI) + Hx + Dx := by
        rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
          ENNReal.ofReal_add hnn ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hHx,
          ENNReal.ofReal_toReal hDx]

end AhlbergHoffman.Strict.Improvement.OneCapAux
