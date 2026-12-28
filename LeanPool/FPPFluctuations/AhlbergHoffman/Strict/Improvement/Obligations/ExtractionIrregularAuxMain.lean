/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionIrregularAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.IntervalsMeetFew

/-!
# Assembly of `extraction_irregular`

* `firstIdx`, `kf_const`: the first fine interval reaching a vertex, and the constancy of the kept
row along fine intervals
  meeting a piece that are not row changes.
* `irrSet`, `irrSet_card_le`: the irregular pieces (those meeting a row change or a bad fine
interval, or incident to a failed
  terminal test) and their count.
* `extraction_irregular_core`: the statement of `extraction_irregular`, proved here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionIrregularAux

open Classical in
/-- The first fine interval index `a ≤ rf` whose right end `ι (a + 1)` is at least `p`. -/
noncomputable def firstIdx (ι : ℕ → ℕ) (rf p : ℕ) : ℕ :=
  if h : ∃ a, a ≤ rf ∧ p ≤ ι (a + 1) then Nat.find h else 0

theorem firstIdx_spec {ι : ℕ → ℕ} {rf p : ℕ} (h : ∃ a, a ≤ rf ∧ p ≤ ι (a + 1)) :
    firstIdx ι rf p ≤ rf ∧ p ≤ ι (firstIdx ι rf p + 1) := by
  classical
  simp only [firstIdx, h, ↓reduceDIte]
  exact Nat.find_spec h

theorem firstIdx_min {ι : ℕ → ℕ} {rf p : ℕ} (h : ∃ a, a ≤ rf ∧ p ≤ ι (a + 1)) {a : ℕ} (ha : a ≤ rf)
    (hp : p ≤ ι (a + 1)) : firstIdx ι rf p ≤ a := by
  classical
  simp only [firstIdx, h, ↓reduceDIte]
  exact Nat.find_min' h ⟨ha, hp⟩

theorem firstIdx_mono {ι : ℕ → ℕ} {rf p p' : ℕ} (h : ∃ a, a ≤ rf ∧ p ≤ ι (a + 1))
    (h' : ∃ a, a ≤ rf ∧ p' ≤ ι (a + 1)) (hpp : p ≤ p') : firstIdx ι rf p ≤ firstIdx ι rf p' := by
  obtain ⟨h1, h2⟩ := firstIdx_spec h'
  exact firstIdx_min h h1 (hpp.trans h2)

/-- Along the fine intervals reaching the piece `[p, q]` that are not row changes, the kept row is
constant.
-/
theorem kf_const {ι : ℕ → ℕ} {rf p q : ℕ} {kf : ℕ → ℤ} (hι : ∀ a, ι a ≤ ι (a + 1))
    (hex : ∃ a, a ≤ rf ∧ p ≤ ι (a + 1))
    (hmeet : ∀ a, a ≤ rf → ι a ≤ q → p ≤ ι (a + 1) → kf (a + 1) = kf a)
    {a : ℕ} (h1 : firstIdx ι rf p ≤ a) (h2 : a ≤ rf + 1)
    (h3 : ∀ a'', firstIdx ι rf p ≤ a'' → a'' < a → ι a'' ≤ q) :
    kf a = kf (firstIdx ι rf p) := by
  have hmono : Monotone ι := monotone_nat_of_le_succ hι
  induction a, h1 using Nat.le_induction with
  | base => rfl
  | succ a ha ih =>
    have e1 : kf a = kf (firstIdx ι rf p) := ih (by omega) (fun a'' h h' => h3 a'' h (by omega))
    have e2 : kf (a + 1) = kf a := by
      refine hmeet a (by omega) (h3 a ha (by omega)) ?_
      exact (firstIdx_spec hex).2.trans (hmono (by omega))
    rw [e2, e1]

open Classical in
/-- The irregular pieces: those whose closed time interval meets a fine interval of `T` (row changes
and bad intervals) or which
are incident to a failed terminal test (`Fl`). -/
noncomputable def irrSet (m' : ℕ) (c : ℕ → ℕ) (ι : ℕ → ℕ) (T Fl : Finset ℕ) : Finset ℕ :=
  (Finset.range m').filter fun i => (∃ a ∈ T, ι a ≤ c (i + 1) ∧ c i ≤ ι (a + 1)) ∨ i ∈ Fl ∨ i + 1 ∈
  Fl

theorem mem_irrSet {m' : ℕ} {c : ℕ → ℕ} {ι : ℕ → ℕ} {T Fl : Finset ℕ} {i : ℕ} :
    i ∈ irrSet m' c ι T Fl ↔
      i < m' ∧ ((∃ a ∈ T, ι a ≤ c (i + 1) ∧ c i ≤ ι (a + 1)) ∨ i ∈ Fl ∨ i + 1 ∈ Fl) := by
  classical
  simp [irrSet]

theorem irrSet_card_le (m' : ℕ) (c ι : ℕ → ℕ) (T Fl : Finset ℕ)
    (hT : ((Finset.range m').filter fun i => ∃ a ∈ T, ι a ≤ c (i + 1) ∧ c i ≤ ι (a + 1)).card ≤ 2 *
    T.card) :
    (irrSet m' c ι T Fl).card ≤ 2 * T.card + 2 * Fl.card := by
  classical
  have hB : ((Finset.range m').filter fun i => i ∈ Fl).card ≤ Fl.card :=
    Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2
  have hC : ((Finset.range m').filter fun i => i + 1 ∈ Fl).card ≤ Fl.card :=
    Finset.card_le_card_of_injOn (fun i => i + 1) (fun i hi => (Finset.mem_filter.1 hi).2)
      (fun x _ y _ h => by simpa using h)
  have hsub : irrSet m' c ι T Fl ⊆
      (((Finset.range m').filter fun i => ∃ a ∈ T, ι a ≤ c (i + 1) ∧ c i ≤ ι (a + 1)) ∪
        ((Finset.range m').filter fun i => i ∈ Fl)) ∪ ((Finset.range m').filter fun i => i + 1 ∈ Fl)
        := by
    intro i hi
    obtain ⟨him, h⟩ := mem_irrSet.1 hi
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases h with h | h | h
    · exact Or.inl (Or.inl ⟨Finset.mem_range.2 him, h⟩)
    · exact Or.inl (Or.inr ⟨Finset.mem_range.2 him, h⟩)
    · exact Or.inr ⟨Finset.mem_range.2 him, h⟩
  calc (irrSet m' c ι T Fl).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * T.card + 2 * Fl.card := by omega

theorem arith_irr {C A b σ η ε Nn Chg Bf Irr V : ℝ} (hb : 0 < b) (hσb : σ = b / 160)
    (hη : 0 < η) (hε : 0 ≤ ε) (hNn : 0 ≤ Nn) (hV : V ≤ C * ε * Nn + η * σ * Nn)
    (hChg : Chg ≤ 5 / b * V) (hBf : Bf ≤ ε * Nn) (hIrr : Irr ≤ 2 * Chg + 6 * Bf)
    (hA : 10 * C / b + 6 ≤ A) : Irr ≤ (η / 8 + A * ε) * Nn := by
  have h1 : Chg ≤ 5 / b * (C * ε * Nn + η * σ * Nn) :=
    hChg.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  have e1 : 5 / b * (C * ε * Nn + η * σ * Nn) = (5 * C / b) * (ε * Nn) + η / 32 * Nn := by
    rw [hσb]
    field_simp
    ring
  have h2 : (10 * C / b + 6) * (ε * Nn) ≤ A * (ε * Nn) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have e2 : (10 * C / b + 6) * (ε * Nn) = 2 * ((5 * C / b) * (ε * Nn)) + 6 * (ε * Nn) := by ring
  have h3 : 0 ≤ η * Nn := by positivity
  nlinarith

theorem arith_var {A σ η ε Nn V Var : ℝ} {C : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hε : 0 ≤ ε)
    (hNn : 0 ≤ Nn) (hV : V ≤ C * ε * Nn + η * σ * Nn) (hvar : Var ≤ 5 / (2 * σ) * V)
    (hA : 5 * C / (2 * σ) ≤ A) : Var ≤ (3 * η + A * ε) * Nn := by
  have h1 : 5 / (2 * σ) * V ≤ 5 / (2 * σ) * (C * ε * Nn + η * σ * Nn) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  have e1 : 5 / (2 * σ) * (C * ε * Nn + η * σ * Nn) = (5 * C / (2 * σ)) * (ε * Nn) + 5 / 2 * η * Nn
  := by
    field_simp
  have h2 : (5 * C / (2 * σ)) * (ε * Nn) ≤ A * (ε * Nn) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have h3 : 0 ≤ η * Nn := by positivity
  nlinarith

private theorem uyCoord_le_norm_multiple {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, |uyCoord g x 1| ≤ C * μ.val x := by
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  obtain ⟨Lc, hLc0, hLc⟩ := FineIncrementsAux.exists_abCoord_le_mu μ g
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (1 + (g.s : ℝ)) * Lc := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  refine ⟨C, hC0, fun x => ?_⟩
  have h0 : |abCoord g x 0| ≤ ‖abCoord g x‖ := by simpa using norm_le_pi_norm (abCoord g x) 0
  have h1 : |abCoord g x 1| ≤ ‖abCoord g x‖ := by simpa using norm_le_pi_norm (abCoord g x) 1
  have h2 := hLc x
  have e : uyCoord g x 1 = abCoord g x 1 + (g.s : ℝ) * abCoord g x 0 := by simp [uyCoord]
  rw [e, hCdef]
  calc |abCoord g x 1 + (g.s : ℝ) * abCoord g x 0|
      ≤ |abCoord g x 1| + |(g.s : ℝ) * abCoord g x 0| := abs_add_le _ _
    _ = |abCoord g x 1| + (g.s : ℝ) * |abCoord g x 0| := by rw [abs_mul, abs_of_pos hs]
    _ ≤ ‖abCoord g x‖ + (g.s : ℝ) * ‖abCoord g x‖ := by gcongr
    _ = (1 + (g.s : ℝ)) * ‖abCoord g x‖ := by ring
    _ ≤ (1 + (g.s : ℝ)) * (Lc * μ.val x) := by gcongr
    _ = (1 + (g.s : ℝ)) * Lc * μ.val x := by ring

private theorem coarse_mark_geometry {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K Hw m' : ℕ} {t c ea : ℕ → ℕ}
    (hHpos : 0 < (Hw : ℝ))
    (hmk : ∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i))
    (hea : ∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i))
    (hcut : ∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i)
    (hord : ∀ i, i < m' → t i < ea (i + 1)) :
    (∀ i, i < m' → (K : ℝ) ≤ abDist g n (γ.support.getD (t i) 0)
      (γ.support.getD (t (i + 1)) 0)) ∧
    (∀ i, i ≤ m' → c i ≤ t i) ∧ (∀ i, i ≤ m' → c i ≤ γ.length) ∧
    (∀ i, i ≤ m' → t i ≤ γ.length) ∧
    (∀ i, i < m' → c i ≤ c (i + 1)) ∧ (∀ i i', i ≤ i' → i' ≤ m' → c i ≤ c i') ∧
    (∀ i, i ≤ m' → abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) ≤
      (Hw : ℝ) + MarksOnPathAux.stepConst g / (n : ℝ)) ∧
    (∀ i, i ≤ m' → (Hw : ℝ) ≤ abDist g n (γ.support.getD (ea i) 0) (γ.support.getD (t i) 0)) := by
  have ht_len : ∀ i, i ≤ m' → t i < γ.support.length := by
    intro i hi
    obtain ⟨t', -, -, h2, -⟩ := exitMark_succ_spec g n (K : ℝ) γ (hmk i hi)
    exact h2
  have hKdist : ∀ i, i < m' →
      (K : ℝ) ≤ abDist g n (γ.support.getD (t i) 0) (γ.support.getD (t (i + 1)) 0) := by
    intro i hi
    obtain ⟨t', ht', -, -, h3, -⟩ := exitMark_succ_spec g n (K : ℝ) γ (hmk (i + 1) hi)
    rw [hmk i hi.le] at ht'
    obtain rfl := Option.some.inj ht'
    exact h3
  have hct : ∀ i, i ≤ m' → c i ≤ t i := fun i hi => (hcut i hi).2
  have hcL : ∀ i, i ≤ m' → c i ≤ γ.length := fun i hi => by
    have := ht_len i hi
    rw [SimpleGraph.Walk.length_support] at this
    have := hct i hi
    omega
  have htL : ∀ i, i ≤ m' → t i ≤ γ.length := fun i hi => by
    have := ht_len i hi
    rw [SimpleGraph.Walk.length_support] at this
    omega
  have hc_mono : ∀ i, i < m' → c i ≤ c (i + 1) := fun i hi =>
    ((hct i hi.le).trans (hord i hi).le).trans (hcut (i + 1) hi).1
  have hc_mono' : ∀ i i', i ≤ i' → i' ≤ m' → c i ≤ c i' := by
    intro i i' hii' hi'
    induction i', hii' using Nat.le_induction with
    | base => exact le_rfl
    | succ i' hii' ih => exact (ih (by omega)).trans (hc_mono i' (by omega))
  have hArc : ∀ i, i ≤ m' → abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) ≤
      (Hw : ℝ) + MarksOnPathAux.stepConst g / (n : ℝ) := fun i hi =>
    abDist_arc_le g n γ hHpos.le (hea i hi) (hcut i hi).1 (hct i hi) (ht_len i hi)
  have hFaceDist : ∀ i, i ≤ m' →
      (Hw : ℝ) ≤ abDist g n (γ.support.getD (ea i) 0) (γ.support.getD (t i) 0) :=
    fun i hi => (terminalArcStart_spec g n (Hw : ℝ) γ (hea i hi)).2.1
  exact ⟨hKdist, hct, hcL, htL, hc_mono, hc_mono', hArc, hFaceDist⟩

private theorem fine_row_variation {rf : ℕ} {Bf : Finset ℕ} {C ε η σ Nn : ℝ}
    (changeInRow cost : ℕ → ℝ) (hC0 : 0 ≤ C) (hη : 0 < η) (hσ : 0 < σ)
    (hcost : ∀ a, 0 ≤ cost a) (hBsub : Bf ⊆ Finset.range (rf + 1))
    (hBsum : ∑ a ∈ Bf, cost a ≤ ε * Nn)
    (htot : ∑ a ∈ Finset.range (rf + 1), cost a ≤ 2 * Nn)
    (hbad : ∀ a ∈ Bf, changeInRow a ≤ C * cost a)
    (hgood : ∀ a ∈ Finset.range (rf + 1), a ∉ Bf → changeInRow a ≤ (1 / 2) * η * σ * cost a) :
    ∑ a ∈ Finset.range (rf + 1), changeInRow a ≤ C * ε * Nn + η * σ * Nn := by
  have hVB : ∑ a ∈ Bf, changeInRow a ≤ C * ε * Nn := by
    calc ∑ a ∈ Bf, changeInRow a ≤ ∑ a ∈ Bf, C * cost a := by
          refine Finset.sum_le_sum fun a ha => ?_
          exact hbad a ha
      _ = C * ∑ a ∈ Bf, cost a := by rw [Finset.mul_sum]
      _ ≤ C * (ε * Nn) := mul_le_mul_of_nonneg_left hBsum hC0
      _ = C * ε * Nn := by ring
  have hVG : ∑ a ∈ Finset.range (rf + 1) \ Bf, changeInRow a ≤ η * σ * Nn := by
    calc ∑ a ∈ Finset.range (rf + 1) \ Bf, changeInRow a
        ≤ ∑ a ∈ Finset.range (rf + 1) \ Bf, (1 / 2) * η * σ * cost a := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
          exact hgood a ha1 ha2
      _ ≤ ∑ a ∈ Finset.range (rf + 1), (1 / 2) * η * σ * cost a :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ =>
            mul_nonneg (by positivity) (hcost _)
      _ = (1 / 2) * η * σ * ∑ a ∈ Finset.range (rf + 1), cost a := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 2) * η * σ * (2 * Nn) := by gcongr
      _ = η * σ * Nn := by ring
  have he := Finset.sum_sdiff hBsub (f := changeInRow)
  linarith only [he, hVB, hVG]

private theorem properties_of_regular_pieces {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    {rf m' K Hw : ℕ} {ϱ κ δ : ℝ} {t c ea ι : ℕ → ℕ} {y : ℕ → ℝ} {kf : ℕ → ℤ}
    {Bf Chg T Fl : Finset ℕ}
    (hT : T = Chg ∪ Bf)
    (hChg : Chg = (Finset.range (rf + 1)).filter (fun a => kf (a + 1) ≠ kf a))
    (hFl : Fl = (Finset.range (m' + 1)).filter
      (fun j => markFace g n (Hw : ℝ) γ (t j) ≠ some Face.plusXi₁))
    (I_top : ι (rf + 1) = γ.length) (I_mono : ∀ a, ι a ≤ ι (a + 1))
    (hcL : ∀ i, i ≤ m' → c i ≤ γ.length)
    (hct : ∀ i, i ≤ m' → c i ≤ t i)
    (hcut : ∀ i, i ≤ m' → ea i ≤ c i)
    (hord : ∀ i, i < m' → t i < ea (i + 1))
    (hc_mono : ∀ i, i < m' → c i ≤ c (i + 1))
    (hc_mono' : ∀ i i', i ≤ i' → i' ≤ m' → c i ≤ c i')
    (hdist : ∀ i, i < m' → (K : ℝ) / 2 ≤ abDist g n (γ.support.getD (c i) 0)
      (γ.support.getD (c (i + 1)) 0))
    (hKdist : ∀ i, i < m' → (K : ℝ) ≤ abDist g n (γ.support.getD (t i) 0)
      (γ.support.getD (t (i + 1)) 0))
    (hArc : ∀ i, i ≤ m' → abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) ≤
      (Hw : ℝ) + δ)
    (hy : ∀ a, y a = xi g n γ (ι a) 1 + (g.s : ℝ) * xi g n γ (ι a) 0)
    (hkb : ∀ a ≤ rf + 1, |y a - (kf a : ℝ) * rowSpacing g| ≤ bandWidth g / 4)
    (hgood_xi : ∀ a, a ≤ rf → a ∉ Bf →
      0 ≤ xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0 ∧
      |xi g n γ (ι (a + 1)) 1 - xi g n γ (ι a) 1| ≤
        κ * (xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0))
    (I_PM : ∀ (Y : ℝ) (p r q : ℕ), p ≤ r → r ≤ q → q ≤ γ.length →
      (∀ a, a ≤ rf → p ≤ ι (a + 1) → ι a ≤ q →
        0 ≤ xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0 ∧
        |xi g n γ (ι (a + 1)) 1 - xi g n γ (ι a) 1| ≤
          κ * (xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0) ∧
        |(xi g n γ (ι a) 1 + (g.s : ℝ) * xi g n γ (ι a) 0) - Y| ≤
          bandWidth g / 4 ∧
        |(xi g n γ (ι (a + 1)) 1 + (g.s : ℝ) * xi g n γ (ι (a + 1)) 0) - Y| ≤
          bandWidth g / 4) →
      (K : ℝ) / 2 ≤ ‖xi g n γ q - xi g n γ p‖ →
      (K : ℝ) - ((Hw : ℝ) + δ) ≤ ‖xi g n γ q - xi g n γ r‖ →
      (∀ k, p ≤ k → k ≤ q → |(xi g n γ k 1 + (g.s : ℝ) * xi g n γ k 0) - Y| ≤ bandWidth g / 2) ∧
      (∀ k k', p ≤ k → k ≤ k' → k' ≤ q → xi g n γ k 0 - 4 * ϱ ≤ xi g n γ k' 0) ∧
      (K : ℝ) - 2 * (Hw : ℝ) ≤ xi g n γ q 0 - xi g n γ p 0) :
    let Irr := irrSet m' c ι T Fl
    let aa i := firstIdx ι rf (c i)
    let kk i := kf (aa i)
    (∀ i, i < m' → i ∉ Irr →
      markFace g n (Hw : ℝ) γ (t i) = some Face.plusXi₁ ∧
      markFace g n (Hw : ℝ) γ (t (i + 1)) = some Face.plusXi₁ ∧
      aa i ≤ rf + 1 ∧ kk i = kf (aa i) ∧
      (∀ k, c i ≤ k → k ≤ c (i + 1) →
        |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 -
          rowHeight g (kk i)| ≤ bandWidth g / 2) ∧
      (∀ k k', c i ≤ k → k ≤ k' → k' ≤ c (i + 1) →
        abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) ∧
      (K : ℝ) - 2 * (Hw : ℝ) ≤
        abPos g n (γ.support.getD (c (i + 1)) 0) 0 - abPos g n (γ.support.getD (c i) 0) 0) ∧
    (∀ i i', i < i' → i' < m' → i ∉ Irr → i' ∉ Irr → aa i ≤ aa i') ∧
    (∀ i, i + 1 < m' → i ∉ Irr → i + 1 ∉ Irr → kk (i + 1) = kk i) := by
  intro Irr aa kk
  have hex : ∀ i, i ≤ m' → ∃ a, a ≤ rf ∧ c i ≤ ι (a + 1) := fun i hi =>
    ⟨rf, le_rfl, by rw [I_top]; exact hcL i hi⟩
  have hιmono : Monotone ι := monotone_nat_of_le_succ I_mono
  have hnoT_of : ∀ i, i < m' → i ∉ irrSet m' c ι T Fl →
      (∀ a ∈ T, ι a ≤ c (i + 1) → c i ≤ ι (a + 1) → False) ∧ i ∉ Fl ∧ i + 1 ∉ Fl := by
    intro i hi hiIrr
    exact ⟨fun a ha h1 h2 => hiIrr (mem_irrSet.2 ⟨hi, Or.inl ⟨a, ha, h1, h2⟩⟩),
      fun h => hiIrr (mem_irrSet.2 ⟨hi, Or.inr (Or.inl h)⟩),
      fun h => hiIrr (mem_irrSet.2 ⟨hi, Or.inr (Or.inr h)⟩)⟩
  have hmeet : ∀ i, i < m' → i ∉ irrSet m' c ι T Fl → ∀ a, a ≤ rf → ι a ≤ c (i + 1) →
      c i ≤ ι (a + 1) → a ∉ Bf ∧ kf (a + 1) = kf a := by
    intro i hi hiIrr a ha h1 h2
    have hnoT := (hnoT_of i hi hiIrr).1
    refine ⟨fun hB => hnoT a (by rw [hT]; exact Finset.mem_union_right _ hB) h1 h2, ?_⟩
    by_contra hne
    exact hnoT a (by
      rw [hT, hChg]
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hne⟩)) h1
      h2
  have hconst : ∀ i, i < m' → i ∉ irrSet m' c ι T Fl → ∀ a, firstIdx ι rf (c i) ≤ a → a ≤ rf + 1 →
      (∀ a'', firstIdx ι rf (c i) ≤ a'' → a'' < a → ι a'' ≤ c (i + 1)) →
      kf a = kf (firstIdx ι rf (c i)) :=
    fun i hi hiIrr a h1 h2 h3 =>
      kf_const I_mono (hex i hi.le) (fun a ha h1 h2 => (hmeet i hi hiIrr a ha h1 h2).2) h1 h2 h3
  have hface : ∀ j, j ≤ m' → j ∉ Fl → markFace g n (Hw : ℝ) γ (t j) = some Face.plusXi₁ := by
    intro j hj hjF
    by_contra hne
    exact hjF (by
      rw [hFl]
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hne⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hiIrr
    obtain ⟨-, hnoF0, hnoF1⟩ := hnoT_of i hi hiIrr
    have hi1 : i + 1 ≤ m' := hi
    have hex_i := hex i hi.le
    have hspec := firstIdx_spec hex_i
    have hgoodPM : ∀ a, a ≤ rf → c i ≤ ι (a + 1) → ι a ≤ c (i + 1) →
        0 ≤ xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0 ∧
        |xi g n γ (ι (a + 1)) 1 - xi g n γ (ι a) 1| ≤
          κ * (xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0) ∧
        |(xi g n γ (ι a) 1 + (g.s : ℝ) * xi g n γ (ι a) 0) -
            (kf (firstIdx ι rf (c i)) : ℝ) * rowSpacing g| ≤ bandWidth g / 4 ∧
        |(xi g n γ (ι (a + 1)) 1 + (g.s : ℝ) * xi g n γ (ι (a + 1)) 0) -
            (kf (firstIdx ι rf (c i)) : ℝ) * rowSpacing g| ≤ bandWidth g / 4 := by
      intro a ha h1 h2
      obtain ⟨haB, hrow⟩ := hmeet i hi hiIrr a ha h2 h1
      have hge : firstIdx ι rf (c i) ≤ a := firstIdx_min hex_i ha h1
      have hka : kf a = kf (firstIdx ι rf (c i)) :=
        hconst i hi hiIrr a hge (by omega) (fun a'' _ h' => (hιmono h'.le).trans h2)
      obtain ⟨g0, g1⟩ := hgood_xi a ha haB
      have r0 := hkb a (by omega)
      have r1 := hkb (a + 1) (by omega)
      rw [hy, hka] at r0
      rw [hy, hrow, hka] at r1
      exact ⟨g0, g1, r0, r1⟩
    have hrq : t i ≤ c (i + 1) := (hord i hi).le.trans (hcut (i + 1) hi1)
    have hd0 : (K : ℝ) / 2 ≤ ‖xi g n γ (c (i + 1)) - xi g n γ (c i)‖ := hdist i hi
    have hdr : (K : ℝ) - ((Hw : ℝ) + δ) ≤ ‖xi g n γ (c (i + 1)) - xi g n γ (t i)‖ := by
      have hK1 := hKdist i hi
      have harc := hArc (i + 1) hi1
      have htri := MarksOnPathAux.abDist_triangle g n
        (γ.support.getD (t i) 0) (γ.support.getD (c (i + 1)) 0) (γ.support.getD (t (i + 1)) 0)
      have : (K : ℝ) - ((Hw : ℝ) + δ) ≤ abDist g n (γ.support.getD (t i) 0)
          (γ.support.getD (c (i + 1)) 0) := by linarith
      exact this
    obtain ⟨hband, hdd, hprog⟩ := I_PM ((kf (firstIdx ι rf (c i)) : ℝ) * rowSpacing g) (c i) (t i)
      (c (i + 1)) (hct i hi.le) hrq (hcL (i + 1) hi1) hgoodPM hd0 hdr
    refine ⟨hface i hi.le hnoF0, hface (i + 1) hi1 hnoF1, hspec.1.trans (Nat.le_succ rf), rfl,
      fun k h1 h2 => ?_, fun k k' h1 h2 h3 => hdd k k' h1 h2 h3, hprog⟩
    have hu : uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 =
        xi g n γ k 1 + (g.s : ℝ) * xi g n γ k 0 := by
      simp [uyCoord, xi, abPos]
    rw [hu]
    exact hband k h1 h2
  · intro i i' hii' hi' _ _
    exact firstIdx_mono (hex i (by omega)) (hex i' hi'.le) (hc_mono' i i' hii'.le hi'.le)
  · intro i hi hiIrr _
    have hi0 : i < m' := by omega
    have hmono : firstIdx ι rf (c i) ≤ firstIdx ι rf (c (i + 1)) :=
      firstIdx_mono (hex i hi0.le) (hex (i + 1) hi.le) (hc_mono i hi0)
    have hspec1 := firstIdx_spec (hex (i + 1) hi.le)
    change kf (firstIdx ι rf (c (i + 1))) = kf (firstIdx ι rf (c i))
    refine hconst i hi0 hiIrr _ hmono (by omega) ?_
    intro a'' h1 h2
    by_contra hcon
    have h3 : c (i + 1) ≤ ι (a'' + 1) := by
      have := I_mono a''
      omega
    have h4 := firstIdx_min (hex (i + 1) hi.le) (by omega : a'' ≤ rf) h3
    omega

private theorem coordinate_variation_le {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} {z : ℤ × ℤ} (γ : grid.Walk 0 z) {rf : ℕ}
    {ι : ℕ → ℕ} {Bf : Finset ℕ} {incr : ℕ → Plane} {y : ℕ → ℝ} {C ε η Nn : ℝ}
    (hy : ∀ t, y t = xi g n γ (ι t) 1 + (g.s : ℝ) * xi g n γ (ι t) 0)
    (I_incr : ∀ a, a ≤ rf → ∀ j : Fin 2, abCoord g (incr a) j =
      xi g n γ (ι (a + 1)) j - xi g n γ (ι a) j)
    (hC0 : 0 ≤ C) (hCb : ∀ x : Plane, |uyCoord g x 1| ≤ C * μ.val x)
    (hη : 0 < η) (hσpos : 0 < rowSpacing g) (hNn0 : 0 ≤ Nn)
    (hBsub : Bf ⊆ Finset.range (rf + 1)) (hBsum : ∑ a ∈ Bf, μ.val (incr a) ≤ ε * Nn)
    (htot : ∑ a ∈ Finset.range (rf + 1), μ.val (incr a) ≤ 2 * Nn)
    (hgood : ∀ a, a ≤ rf → a ∉ Bf →
      |uyCoord g (incr a) 1| ≤ (1 / 2) * η * rowSpacing g * μ.val (incr a)) :
    ∑ a ∈ Finset.range (rf + 1), |y (a + 1) - y a| ≤
      C * |ε| * Nn + η * rowSpacing g * Nn := by
  have huy : ∀ a, a ≤ rf → y (a + 1) - y a = uyCoord g (incr a) 1 := by
    intro a ha
    have e : uyCoord g (incr a) 1 = abCoord g (incr a) 1 + (g.s : ℝ) * abCoord g (incr a) 0 := by
      simp [uyCoord]
    rw [e, I_incr a ha 0, I_incr a ha 1, hy, hy]
    ring
  have hBsub' : ∀ a ∈ Bf, a ≤ rf :=
    fun a ha => Nat.le_of_lt_succ (Finset.mem_range.mp (hBsub ha))
  refine fine_row_variation (fun a => |y (a + 1) - y a|) (fun a => μ.val (incr a))
    hC0 hη hσpos (fun _ => apply_nonneg _ _) hBsub
    (hBsum.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hNn0)) htot ?_ ?_
  · intro a ha
    rw [huy a (hBsub' a ha)]
    exact hCb _
  · intro a ha haB
    have har : a ≤ rf := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    rw [huy a har]
    exact hgood a har haB

private theorem card_meeting_short_intervals {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} {z : ℤ × ℤ} (γ : grid.Walk 0 z) {m : ℕ}
    (lower upper fine : ℕ → ℕ) (intervals : Finset ℕ) {diameter gap : ℝ}
    (horder : ∀ j, j < m → lower j ≤ upper j)
    (hnext : ∀ j, j + 1 < m → upper j ≤ lower (j + 1))
    (hfine : ∀ a, fine a ≤ fine (a + 1))
    (hdiam : ∀ a ∈ intervals, ∀ k k', fine a ≤ k → k ≤ fine (a + 1) →
      fine a ≤ k' → k' ≤ fine (a + 1) → ‖xi g n γ k - xi g n γ k'‖ ≤ diameter)
    (hgap : ∀ j, j < m → gap ≤ ‖xi g n γ (upper j) - xi g n γ (lower j)‖)
    (hsmall : diameter < gap) :
    ((Finset.range m).filter fun j => ∃ a ∈ intervals, fine a ≤ upper j ∧
      lower j ≤ fine (a + 1)).card ≤ 2 * intervals.card := by
  refine intervalsMeetFew m lower upper horder hnext intervals fine (fun a => fine (a + 1))
    (fun a _ => hfine a) ?_
  intro a ha j hj hjn
  have hj' := horder j hj
  have hd := hdiam a ha (upper j) (lower j) (hjn.1.trans hj') hjn.2 hjn.1 (hj'.trans hjn.2)
  exact (hgap j hj).not_gt (hd.trans_lt hsmall)

private theorem card_failed_terminal_faces {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    {m' rf Hw : ℕ} {t ea ι : ℕ → ℕ} {Bf Fl : Finset ℕ} {diameter κ : ℝ}
    (hFl : Fl = (Finset.range (m' + 1)).filter
      (fun j => markFace g n (Hw : ℝ) γ (t j) ≠ some Face.plusXi₁))
    (heat : ∀ j, j ≤ m' → ea j ≤ t j) (hord : ∀ j, j < m' → t j < ea (j + 1))
    (I_mono : ∀ a, ι a ≤ ι (a + 1))
    (I_diam : ∀ a ∈ Bf, ∀ k k', ι a ≤ k → k ≤ ι (a + 1) →
      ι a ≤ k' → k' ≤ ι (a + 1) → ‖xi g n γ k - xi g n γ k'‖ ≤ diameter)
    (hsmall : diameter < (Hw : ℝ))
    (hFaceDist : ∀ j, j ≤ m' → (Hw : ℝ) ≤ ‖xi g n γ (t j) - xi g n γ (ea j)‖)
    (hgood_xi : ∀ a, a ≤ rf → a ∉ Bf →
      0 ≤ xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0 ∧
      |xi g n γ (ι (a + 1)) 1 - xi g n γ (ι a) 1| ≤
        κ * (xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0))
    (htL : ∀ j, j ≤ m' → t j ≤ γ.length)
    (I_HA : ∀ e m, e ≤ m → m ≤ γ.length →
      (∀ a, a ≤ rf → e ≤ ι (a + 1) → ι a ≤ m →
        0 ≤ xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0 ∧
        |xi g n γ (ι (a + 1)) 1 - xi g n γ (ι a) 1| ≤
          κ * (xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0)) →
      (Hw : ℝ) ≤ ‖xi g n γ m - xi g n γ e‖ →
      xi g n γ m 0 - xi g n γ e 0 = ‖xi g n γ m - xi g n γ e‖)
    (hea : ∀ j, j ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t j) = some (ea j)) :
    Fl.card ≤ 2 * Bf.card := by
  have hmeet := card_meeting_short_intervals (g := g) (n := n) (m := m' + 1) γ ea t ι Bf
    (fun j hj => heat j (by omega)) (fun j hj => (hord j (by omega)).le)
    I_mono I_diam (fun j hj => hFaceDist j (by omega)) hsmall
  refine le_trans (Finset.card_le_card ?_) hmeet
  intro j hj
  rw [hFl, Finset.mem_filter] at hj
  obtain ⟨hjr, hjne⟩ := hj
  have hjm : j ≤ m' := by
    have := Finset.mem_range.1 hjr
    omega
  refine Finset.mem_filter.2 ⟨hjr, ?_⟩
  by_contra hcon
  apply hjne
  have hgood : ∀ a, a ≤ rf → ea j ≤ ι (a + 1) → ι a ≤ t j →
      0 ≤ xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0 ∧
      |xi g n γ (ι (a + 1)) 1 - xi g n γ (ι a) 1| ≤
        κ * (xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0) := by
    intro a ha h1 h2
    exact hgood_xi a ha fun hB => hcon ⟨a, hB, h2, h1⟩
  have hmax : (Hw : ℝ) ≤ ‖xi g n γ (t j) - xi g n γ (ea j)‖ := hFaceDist j hjm
  have hlt := I_HA (ea j) (t j) (heat j hjm) (htL j hjm) hgood hmax
  exact markFace_eq_plus γ (hea j hjm) (by rw [hlt]; exact hmax)

theorem extraction_irregular_core (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (K Hw : ℕ)
(ϱ η : ℝ)
    (hϱ : 0 < ϱ) (hη : 0 < η) (hH : 12 * ϱ < (Hw : ℝ)) (hK : 20 * Hw < K)
    (hϱσ : ϱ < rowSpacing g / 100) (hϱb : 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10)
    (_hϱback : 2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g) :
    ∀ ε₁ : ℕ+ → ℝ, Tendsto ε₁ atTop (𝓝 0) →
      ∃ ε₂ : ℕ+ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n → ∀ Nn : ℕ, (n : ℕ) ^ 2 ≤
      Nn →
        ∀ (z : ℤ × ℤ) (γ : grid.Walk 0 z) (m' : ℕ) (t c ea : ℕ → ℕ) (rf : ℕ) (mf : ℕ → ℕ) (Bf :
        Finset ℕ)
          (κ : ℝ) (incr : ℕ → Plane),
          (∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i)) →
          exitMark g n (K : ℝ) γ (m' + 2) = none →
          (∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i)) →
          (∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i ∧ abDist g n (γ.support.getD (c i) 0)
          (γ.support.getD (t i) 0) < (Hw : ℝ) + 1) →
          (∀ i, i < m' → t i < ea (i + 1)) →
          (∀ i, i < m' → (K : ℝ) / 2 ≤ abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i +
          1)) 0) ∧
        abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤ 2 * (K : ℝ) ∧
        ∀ k, c i ≤ k → k ≤ c (i + 1) → abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤ 3
        * (K : ℝ)) →
          ((∀ k, k ≤ c 0 → abDist g n (γ.support.getD 0 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
        ∀ k, c m' ≤ k → k < γ.support.length → abDist g n (γ.support.getD (c m') 0) (γ.support.getD
        k 0) ≤ 3 * (K : ℝ)) →
          (∀ i, i ≤ rf → exitMark g n ϱ γ i = some (mf i)) →
          exitMark g n ϱ γ (rf + 1) = none →
          (∀ i, incr i = (1 / (n : ℝ)) • (toPlane (if i < rf then γ.support.getD (mf (i + 1)) 0 else
          z) -
        toPlane (γ.support.getD (mf i) 0))) →
          (Bf ⊆ Finset.range (rf + 1) ∧ (Bf.card : ℝ) ≤ ε₁ n * Nn ∧
          ∑ i ∈ Bf, μ.val (incr i) ≤ ε₁ n *
          Nn ∧
        ∑ i ∈ Finset.range (rf + 1), μ.val (incr i) ≤ 2 * Nn ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ∧
        ∀ i, i ≤ rf → i ∉ Bf → 0 ≤ abCoord g (incr i) 0 ∧ |abCoord g (incr i) 1| ≤ κ * abCoord g
        (incr i) 0 ∧
          |uyCoord g (incr i) 1| ≤ (1 / 2) * η * rowSpacing g * μ.val (incr i)) →
          ∃ (Irr : Finset ℕ) (kf kk : ℕ → ℤ) (aa : ℕ → ℕ),
            Irr ⊆ Finset.range m' ∧
            (Irr.card : ℝ) ≤ (η / 8 + ε₂ n) * Nn ∧
            (((|kf 0| + ∑ i ∈ Finset.range (rf + 1), |kf (i + 1) - kf i| : ℤ)) : ℝ) ≤ (3 * η + ε₂ n)
            * Nn ∧
            (∀ i, i < m' → i ∉ Irr →
          markFace g n (Hw : ℝ) γ (t i) = some Face.plusXi₁ ∧ markFace g n (Hw : ℝ) γ (t (i + 1)) =
          some Face.plusXi₁ ∧
          aa i ≤ rf + 1 ∧ kk i = kf (aa i) ∧
          (∀ k, c i ≤ k → k ≤ c (i + 1) → |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0))
          1 - rowHeight g (kk i)| ≤ bandWidth g / 2) ∧
          (∀ k k', c i ≤ k → k ≤ k' → k' ≤ c (i + 1) →
            abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) ∧
          (K : ℝ) - 2 * (Hw : ℝ) ≤ abPos g n (γ.support.getD (c (i + 1)) 0) 0 - abPos g n
          (γ.support.getD (c i) 0) 0) ∧
            (∀ i i', i < i' → i' < m' → i ∉ Irr → i' ∉ Irr → aa i ≤ aa i') ∧
            (∀ i, i + 1 < m' → i ∉ Irr → i + 1 ∉ Irr → kk (i + 1) = kk i) := by
  intro ε₁ hε₁
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hs4 : (g.s : ℝ) < 1 / 4 := MarksOnPathAux.s_lt' g
  have hσ : rowSpacing g = (g.s : ℝ) / 8000 := rfl
  have hb : bandWidth g = (g.s : ℝ) / 50 := rfl
  have hσpos : 0 < rowSpacing g := by rw [hσ]; positivity
  have hbpos : 0 < bandWidth g := by rw [hb]; positivity
  have h10 : 10 * rowSpacing g ≤ bandWidth g := by rw [hσ, hb]; linarith
  have hσb : rowSpacing g = bandWidth g / 160 := by rw [hσ, hb]; ring
  obtain ⟨C, hC0, hCb⟩ := uyCoord_le_norm_multiple g
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 10 * C / bandWidth g + 6 + 5 * C / (2 * rowSpacing g) := ⟨_, rfl⟩
  have hA1 : 10 * C / bandWidth g + 6 ≤ A := by
    rw [hAdef]
    linarith [show 0 ≤ 5 * C / (2 * rowSpacing g) by positivity]
  have hA2 : 5 * C / (2 * rowSpacing g) ≤ A := by
    rw [hAdef]
    linarith [show 0 ≤ 10 * C / bandWidth g by positivity]
  have hHpos : 0 < (Hw : ℝ) := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_N0 (MarksOnPathAux.stepConst g)
    (min (((Hw : ℝ) - 12 * ϱ) / 24) (bandWidth g / 25)) (lt_min (by linarith) (by linarith))
  refine ⟨fun n => A * |ε₁ n|, ?_, N₀, ?_⟩
  · simpa using (hε₁.abs).const_mul A
  intro n hn Nn hNn z γ m' t c ea rf mf Bf κ incr hmk hmkend hea hcut hord hdist hends hmf
    hmfnone hincr hbad
  obtain ⟨hBsub, hBcard, hBsum, htot, hκ0, hκ, hgoodf⟩ := hbad
  have hδ := hN₀ n hn
  have hδ1 : 12 * (MarksOnPathAux.stepConst g / (n : ℝ)) < (Hw : ℝ) - 12 * ϱ := by
    have := (lt_min_iff.1 hδ).1
    linarith
  have hδ2 : MarksOnPathAux.stepConst g / (n : ℝ) ≤ bandWidth g / 25 := (lt_min_iff.1 hδ).2.le
  have hNn0 : (0 : ℝ) ≤ Nn := Nat.cast_nonneg _
  have hfd : FineData g n ϱ γ rf mf := FineData.of_exit γ hmf hmfnone
  obtain ⟨hKdist, hct, hcL, htL, hc_mono, hc_mono', hArc, hFaceDist⟩ :=
    coarse_mark_geometry g n γ hHpos hmk hea (fun i hi => ⟨(hcut i hi).1, (hcut i hi).2.1⟩) hord
  -- interface facts on the fine marks
  have I_mono : ∀ a, fineIdx γ rf mf a ≤ fineIdx γ rf mf (a + 1) :=
    fun a => hfd.fineIdx_mono (Nat.le_succ a)
  have I_top : fineIdx γ rf mf (rf + 1) = γ.length := fineIdx_of_gt γ mf (Nat.lt_succ_self rf)
  have I_zero : fineIdx γ rf mf 0 = 0 := hfd.fineIdx_zero
  have I_diam : ∀ a, a ≤ rf → ∀ k k', fineIdx γ rf mf a ≤ k → k ≤ fineIdx γ rf mf (a + 1) →
      fineIdx γ rf mf a ≤ k' → k' ≤ fineIdx γ rf mf (a + 1) →
      ‖xi g n γ k - xi g n γ k'‖ ≤ 2 * (ϱ + MarksOnPathAux.stepConst g / (n : ℝ)) :=
    fun a ha k k' h1 h2 h3 h4 => hfd.diam_le hϱ ha h1 h2 h3 h4
  have I_incr : ∀ a, a ≤ rf → ∀ j : Fin 2, abCoord g (incr a) j =
      xi g n γ (fineIdx γ rf mf (a + 1)) j - xi g n γ (fineIdx γ rf mf a) j :=
    fun a ha j => abCoord_incr γ incr hincr ha j
  have I_HA : ∀ e m, e ≤ m → m ≤ γ.length →
      (∀ a, a ≤ rf → e ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ m →
        0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0 ∧
        |xi g n γ (fineIdx γ rf mf (a + 1)) 1 - xi g n γ (fineIdx γ rf mf a) 1| ≤
          κ * (xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0)) →
      (Hw : ℝ) ≤ ‖xi g n γ m - xi g n γ e‖ →
      xi g n γ m 0 - xi g n γ e 0 = ‖xi g n γ m - xi g n γ e‖ :=
    fun e m hem hm hgood hmax =>
      (horizontal_apply hϱ hfd hκ0 hκ (by linarith) hem hm hgood hmax).1
  have I_PM : ∀ (Y : ℝ) (p r q : ℕ), p ≤ r → r ≤ q → q ≤ γ.length →
      (∀ a, a ≤ rf → p ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ q →
        0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0 ∧
        |xi g n γ (fineIdx γ rf mf (a + 1)) 1 - xi g n γ (fineIdx γ rf mf a) 1| ≤
          κ * (xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0) ∧
        |(xi g n γ (fineIdx γ rf mf a) 1 + (g.s : ℝ) * xi g n γ (fineIdx γ rf mf a) 0) - Y| ≤
          bandWidth g / 4 ∧
        |(xi g n γ (fineIdx γ rf mf (a + 1)) 1 + (g.s : ℝ) * xi g n γ (fineIdx γ rf mf (a + 1)) 0) -
        Y| ≤
          bandWidth g / 4) →
      (K : ℝ) / 2 ≤ ‖xi g n γ q - xi g n γ p‖ →
      (K : ℝ) - ((Hw : ℝ) + MarksOnPathAux.stepConst g / (n : ℝ)) ≤ ‖xi g n γ q - xi g n γ r‖ →
      (∀ k, p ≤ k → k ≤ q → |(xi g n γ k 1 + (g.s : ℝ) * xi g n γ k 0) - Y| ≤ bandWidth g / 2) ∧
      (∀ k k', p ≤ k → k ≤ k' → k' ≤ q → xi g n γ k 0 - 4 * ϱ ≤ xi g n γ k' 0) ∧
      (K : ℝ) - 2 * (Hw : ℝ) ≤ xi g n γ q 0 - xi g n γ p 0 :=
    fun Y p r q hpr hrq hq hgood hd0 hdr =>
      piece_main hϱ hfd hκ0 hκ hK hδ1 hϱb hδ2 hpr hrq hq hgood hd0 hdr
  generalize fineIdx γ rf mf = ι at I_mono I_top I_zero I_diam I_incr I_HA I_PM
  generalize MarksOnPathAux.stepConst g / (n : ℝ) = δ at I_diam I_PM hδ1 hδ2 hArc
  clear hfd hδ hN₀
  -- rows of the fine polygon
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ t, y t = xi g n γ (ι t) 1 + (g.s : ℝ) * xi g n γ (ι t) 0 :=
    ⟨fun t => xi g n γ (ι t) 1 + (g.s : ℝ) * xi g n γ (ι t) 0, fun t => rfl⟩
  have hy0 : y 0 = 0 := by
    rw [hy, I_zero, xi_zero]
    simp
  obtain ⟨kf, hk0, hkb, -, -, hkcard, hkvar⟩ :=
    row_tracking (rowSpacing g) (bandWidth g) hσpos h10 (rf + 1) y hy0
  have hBsub' : ∀ a ∈ Bf, a ≤ rf :=
    fun a ha => Nat.le_of_lt_succ (Finset.mem_range.mp (hBsub ha))
  have hV := coordinate_variation_le γ hy I_incr hC0 hCb hη hσpos hNn0 hBsub hBsum htot
    (fun a ha haB => (hgoodf a ha haB).2.2)
  -- the sets of bad intervals and row changes
  obtain ⟨Chg, hChg⟩ : ∃ Chg : Finset ℕ,
      Chg = (Finset.range (rf + 1)).filter (fun a => kf (a + 1) ≠ kf a) := ⟨_, rfl⟩
  have hChgsub : ∀ a ∈ Chg, a ≤ rf := fun a ha => by
    rw [hChg, Finset.mem_filter, Finset.mem_range] at ha
    omega
  have hChgcard : (Chg.card : ℝ) ≤ 5 / bandWidth g * ∑ a ∈ Finset.range (rf + 1), |y (a + 1) - y a|
  := by
    rw [hChg]
    exact hkcard
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = Chg ∪ Bf := ⟨_, rfl⟩
  have hTsub : ∀ a ∈ T, a ≤ rf := fun a ha => by
    rw [hT, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact hChgsub a ha
    · exact hBsub' a ha
  obtain ⟨Fl, hFl⟩ : ∃ Fl : Finset ℕ, Fl = (Finset.range (m' + 1)).filter
      (fun j => markFace g n (Hw : ℝ) γ (t j) ≠ some Face.plusXi₁) := ⟨_, rfl⟩
  have hgood_xi : ∀ a, a ≤ rf → a ∉ Bf →
      0 ≤ xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0 ∧
      |xi g n γ (ι (a + 1)) 1 - xi g n γ (ι a) 1| ≤
        κ * (xi g n γ (ι (a + 1)) 0 - xi g n γ (ι a) 0) := by
    intro a ha haB
    obtain ⟨g0, g1, -⟩ := hgoodf a ha haB
    rw [I_incr a ha 0] at g0 g1
    rw [I_incr a ha 1] at g1
    exact ⟨g0, g1⟩
  have hdiam_lt : 2 * (ϱ + δ) < (Hw : ℝ) := by linarith only [hδ1, hHpos]
  have hKr : 20 * (Hw : ℝ) < K := by exact_mod_cast hK
  have hcoarse_gap : 2 * (ϱ + δ) < (K : ℝ) / 2 := by
    linarith only [hdiam_lt, hKr, hHpos]
  have hmeet1 := card_meeting_short_intervals (g := g) (n := n) γ c (fun j => c (j + 1)) ι T
    hc_mono (fun _ _ => le_rfl) I_mono (fun a ha => I_diam a (hTsub a ha))
    (fun j hj => (hdist j hj).1) hcoarse_gap
  have hFlcard := card_failed_terminal_faces γ hFl (fun j hj => (hcut j hj).1.trans (hct j hj))
    hord I_mono (fun a ha => I_diam a (hBsub' a ha)) hdiam_lt
    (fun j hj => hFaceDist j hj) hgood_xi htL I_HA hea
  -- the count of the irregular pieces
  have hIrr := irrSet_card_le m' c ι T Fl hmeet1
  have hTcard : T.card ≤ Chg.card + Bf.card := by
    rw [hT]
    exact Finset.card_union_le _ _
  have hIrrN : (irrSet m' c ι T Fl).card ≤ 2 * Chg.card + 6 * Bf.card := by omega
  have hIrrR : ((irrSet m' c ι T Fl).card : ℝ) ≤ 2 * (Chg.card : ℝ) + 6 * (Bf.card : ℝ) := by
    exact_mod_cast hIrrN
  have hBfX : (Bf.card : ℝ) ≤ |ε₁ n| * Nn :=
    hBcard.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hNn0)
  have hcardfinal : ((irrSet m' c ι T Fl).card : ℝ) ≤ (η / 8 + A * |ε₁ n|) * Nn :=
    arith_irr hbpos hσb hη (abs_nonneg _) hNn0 hV hChgcard hBfX hIrrR hA1
  have hvarR : (((|kf 0| + ∑ i ∈ Finset.range (rf + 1), |kf (i + 1) - kf i| : ℤ)) : ℝ) ≤
      (3 * η + A * |ε₁ n|) * Nn := by
    have e0 : (|kf 0| + ∑ i ∈ Finset.range (rf + 1), |kf (i + 1) - kf i| : ℤ) =
        ∑ i ∈ Finset.range (rf + 1), |kf (i + 1) - kf i| := by
      rw [hk0]
      simp
    rw [e0]
    exact arith_var hσpos hη (abs_nonneg _) hNn0 hV hkvar hA2
  refine ⟨irrSet m' c ι T Fl, kf, fun i => kf (firstIdx ι rf (c i)), fun i => firstIdx ι rf (c i),
    fun i hi => Finset.mem_range.2 (mem_irrSet.1 hi).1, hcardfinal, hvarR, ?_⟩
  exact properties_of_regular_pieces g n γ hT hChg hFl I_top I_mono hcL hct
    (fun i hi => (hcut i hi).1) hord hc_mono hc_mono' (fun i hi => (hdist i hi).1)
    hKdist hArc hy hkb hgood_xi I_PM

end AhlbergHoffman.Strict.Improvement.ExtractionIrregularAux
