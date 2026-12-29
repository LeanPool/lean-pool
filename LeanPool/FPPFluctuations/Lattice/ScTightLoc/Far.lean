/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Bounds
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Geometry
import LeanPool.FPPFluctuations.Lattice.ScPen.Gap
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Classical large-deviation control for a cut far from the reference ray. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem far_geometry {a b k i t n H d : ℝ} (hH : 0 < H)
    (hd : 0 < d) (ht : |t| ≤ 2) (ha : 0 ≤ a) (haH : a ≤ H * n)
    (hki : |k| ≤ |b| + |i|) (hi : |i| ≤ (2 * H + 1) * n)
    (he : d * n / 2 ≤ |b - t * a|) :
    (1 / (1 + 6 * H / d)) * (|a| + |b|) ≤ |b - t * a| ∧
    (n + |k|) ≤ (1 + (2 * H + 2) * (8 / d)) * (|a| + |b|) := by
  let S := |a| + |b|
  let e := |b - t * a|
  have hta : |t * a| ≤ 2 * a := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right ht ha
  have hb : |b| ≤ e + |t * a| := by
    simpa only [sub_add_cancel] using abs_add_le (b - t * a) (t * a)
  have heS : e ≤ 2 * S := by
    have hh := abs_sub b (t * a)
    dsimp only [e, S]
    rw [abs_of_nonneg ha]
    linarith only [hh, hta, abs_nonneg b]
  have hnS : n ≤ (8 / d) * S := by
    have hh : d * n ≤ 8 * S := by
      linarith only [he, heS, show e = |b - t * a| from rfl, abs_nonneg a, abs_nonneg b]
    have hn' : n ≤ (8 * S) / d := (le_div_iff₀ hd).2 (by simpa only [mul_comm] using hh)
    simpa only [div_mul_eq_mul_div] using hn'
  constructor
  · have hs : S ≤ e + 3 * (H * n) := by
      dsimp only [S]
      rw [abs_of_nonneg ha]
      linarith only [hb, hta, haH]
    have hne : n ≤ (2 / d) * e := by
      have hh : n ≤ (2 * e) / d :=
        (le_div_iff₀ hd).2 (by dsimp only [e]; linarith only [he, mul_comm n d])
      simpa only [div_mul_eq_mul_div] using hh
    have hh : S ≤ (1 + 6 * H / d) * e := calc
      _ ≤ _ := hs
      _ ≤ e + 3 * (H * ((2 / d) * e)) := by gcongr
      _ = _ := by ring
    change (1 / (1 + 6 * H / d)) * S ≤ e
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity : 0 < 1 + 6 * H / d)).2 (by simpa only [mul_comm e] using hh)
  · calc
      n + |k| ≤ S + (2 * H + 2) * n := by dsimp only [S]; linarith only [hki, hi, abs_nonneg a]
      _ ≤ S + (2 * H + 2) * ((8 / d) * S) := by gcongr
      _ = _ := by ring

private theorem far_width_bounds {n w u₀ B d κ c₀ D Q : ℝ}
    (hnpos : 0 < n) (hB : 0 < B) (hc₀ : 0 < c₀) (hD : 0 < D)
    (hw : w ≤ min u₀ (min (1 / B) (min (d / (2 * B)) (κ * d * c₀ / (16 * D)))) * n)
    (hQw : c₀ * Q ≤ w) : w / n ≤ u₀ ∧ B * w ≤ n ∧ B * w ≤ d * n / 2 ∧ D * Q ≤ κ * d * n / 16 := by
  have hu : w / n ≤ u₀ := (div_le_iff₀ hnpos).2
    (hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le))
  have hBw₁ : B * w ≤ n := by
    have hle : w ≤ (1 / B) * n :=
      hw.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hnpos.le)
    calc
      _ ≤ B * ((1 / B) * n) := mul_le_mul_of_nonneg_left hle hB.le
      _ = _ := by field_simp
  have hBw₂ : B * w ≤ d * n / 2 := by
    have hle : w ≤ (d / (2 * B)) * n :=
      hw.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hnpos.le)
    calc
      _ ≤ B * ((d / (2 * B)) * n) := mul_le_mul_of_nonneg_left hle hB.le
      _ = _ := by field_simp
  have hDQ : D * Q ≤ κ * d * n / 16 := by
    have hw' : w ≤ (κ * d * c₀ / (16 * D)) * n :=
      hw.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hnpos.le)
    have hQ' : Q ≤ w / c₀ :=
      (le_div_iff₀ hc₀).2 (by simpa only [mul_comm] using hQw)
    calc
      _ ≤ D * (w / c₀) := mul_le_mul_of_nonneg_left hQ' hD.le
      _ ≤ D * (((κ * d * c₀ / (16 * D)) * n) / c₀) := by gcongr
      _ = _ := by field_simp
  exact ⟨hu, hBw₁, hBw₂, hDQ⟩

private theorem far_pair_sum_bound (M n : ℕ) (hn₁ : (1 : ℝ) ≤ n) {δ J η : ℝ}
    (g : ℤ → ℝ) (hG : 0 ≤ ∑' k, g k)
    (hsmall : ((2 * M + 1 : ℝ) ^ 2 * ∑' k, g k) *
      ((n : ℝ) ^ (2 : ℝ) * Real.exp (-(δ / J) * n)) ≤ η) :
    let I := Finset.Icc (-(M * n : ℤ)) (M * n : ℤ)
    ((I ×ˢ I).card : ℝ) * (∑' k, Real.exp (-(δ / J) * n) * g k) ≤ η := by
  intro I
  let G := ∑' k, g k
  have hcard : ((I ×ˢ I).card : ℝ) = (2 * (M : ℝ) * n + 1) ^ 2 := by
    have heq : I.card = 2 * (M * n) + 1 := by
      rw [Int.card_Icc]
      change (((M * n : ℕ) : ℤ) + 1 - -((M * n : ℕ) : ℤ)).toNat =
        2 * (M * n) + 1
      omega
    rw [Finset.card_product, heq, pow_two]
    push_cast
    simp only [mul_assoc]
  have hcard' : ((I ×ˢ I).card : ℝ) ≤ (2 * M + 1 : ℝ) ^ 2 * n ^ (2 : ℝ) := by
    rw [hcard, Real.rpow_two, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hn₁, show (2 * (M : ℝ) + 1) * n = 2 * M * n + n by ring]
  rw [tsum_mul_left]
  calc
    _ ≤ ((2 * M + 1 : ℝ) ^ 2 * n ^ (2 : ℝ)) * (Real.exp (-(δ / J) * n) * G) :=
      mul_le_mul_of_nonneg_right hcard' (mul_nonneg (Real.exp_nonneg _) hG)
    _ = ((2 * M + 1 : ℝ) ^ 2 * G) * (n ^ (2 : ℝ) * Real.exp (-(δ / J) * n)) := by ring
    _ ≤ η := hsmall

/-- The conclusion of `sc_tight_loc_far`. -/
private abbrev ScTightLocFarConclusion (P : Measure (Config 1)) (μ : PtNorm 1)
    (d H B D η c₀ : ℝ) : Prop :=
    ∃ (e₀ : ℝ) (n₀ : ℕ), 0 < e₀ ∧ ∀ (c : ScStripFrame),
      n₀ ≤ c.n → |c.t| ≤ 2 → c₀ * c.Q ≤ c.width μ → c.width μ ≤ e₀ * c.n →
      ∀ (o : Vertex 1) (a : ℤ), 0 ≤ a → (a : ℝ) ≤ H * c.n → ∀ rev : Bool,
      P {ω | ∃ i l k : ℤ, 0 ≤ l ∧ (l : ℝ) ≤ H * c.n ∧
        (if rev then l ≤ a else a ≤ l) ∧
        |scCoordY c.t (c.width μ) (vtx a i)| ≤ B ∧
        d * c.n < |(k : ℝ) - c.t * l| ∧
        (if rev then c.reduced μ (o + vtx l k) (o + vtx a i)
          (passageTime ω (o + vtx l k) (o + vtx a i) : ℝ)
        else c.reduced μ (o + vtx a i) (o + vtx l k)
          (passageTime ω (o + vtx a i) (o + vtx l k) : ℝ)) ≤ D} ≤ ENNReal.ofReal η

private theorem sc_tight_loc_far_core_hE (F : Measure ℝ≥0)
    (hexp : ∃ (b : ℝ), 0 < b ∧ Integrable (fun (x : ℝ≥0) ↦ Real.exp (b * (↑x : ℝ))) F)
    (_hatom : (F : Set ℝ≥0 → ℝ≥0∞) {minWeight F} < 1 / 2) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (d H B D : ℝ) (hd : 0 < d) (hH : 0 < H) (C : ℝ)
    (hconc : ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F → ∀ (x y :
        Vertex 1), x ≠ y → ∀ (v : ℝ), 1 ≤ v → (P : Set (Config 1) → ℝ≥0∞) {ω : Config 1 | C *
        (√(‖point y - point x‖ * v) + v) < |(↑(passageTime ω x y) : ℝ) - ∫ (ω' : Config 1),
        (↑(passageTime ω' x y) : ℝ) ∂P|} ≤ ENNReal.ofReal (Real.exp (-v))) (aux2 : ℝ)
    (hmean : ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F → ∀ (μ : PtNorm
        1), IsTimeConstant P μ → ∀ (x y : Vertex 1), x ≠ y → ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ)
        (point y - point x) ≤ ∫ (ω : Config 1), (↑(passageTime ω x y) : ℝ) ∂P ∧ ∫ (ω : Config 1),
        (↑(passageTime ω x y) : ℝ) ∂P ≤ ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (point y - point x)
        + aux2 * √‖point y - point x‖ * Real.log (2 + ‖point y - point x‖)) :
    let e : ℝ := 1 / (1 + 6 * H / d)
    ∀ (κ : ℝ) (u₀ : ℝ) (_hκ : 0 < κ)
      (_hgap : ∀ (t u a b : ℝ), |t| ≤ 2 → 0 < u → u ≤ u₀ → 0 ≤ a → e * (|a| + |b|) ≤ |b - t * a| →
          a * slopeCost μ t + symmSecant μ t u * (b - t * a) + κ * (|a| + |b|) ≤ ((↑μ : Seminorm ℝ
          (Pt 1)) : Pt 1 → ℝ) (pt2 a b)),
    let J : ℝ := 1 + (2 * H + 2) * (8 / d)
    ∀ (_hJ : 0 < J) (δ : ℝ) (_hδ : 0 < δ)
      (_hscale : ∀ {R r : ℝ}, 0 ≤ r → r ≤ R → C * (√(r * (δ * R)) + δ * R) ≤ κ / 2 * R),
    let g : ℤ → ℝ := fun (k : ℤ) ↦ Real.exp (-(δ / J) * |(↑k : ℝ)|)
    ∀ (T : ℝ) (n₀ : ℕ) (_hn₀ : max T (J / δ) ≤ (↑n₀ : ℝ)) (c : ScStripFrame) (_hn : n₀ ≤ c.n)
      (_ht : |c.t| ≤ 2) (o : Vertex 1) (a : ℤ) (_ha : 0 ≤ a) (_haH : (↑a : ℝ) ≤ H * (↑c.n : ℝ))
      (rev : Bool),
    let n : ℝ := (↑c.n : ℝ)
    let w : ℝ := c.width μ
    ∀ (_hn₁ : 1 ≤ n) (_hnpos : 0 < n) (_hwpos : 0 < w) (_hu : c.width μ / n ≤ u₀)
      (_hBw₁ : B * c.width μ ≤ n) (_hBw₂ : B * c.width μ ≤ d * n / 2)
      (_hDQ : D * c.Q ≤ κ * d * n / 16) (_hnn : (↑n₀ : ℝ) ≤ n) (_hnJ : J / δ ≤ n),
    let E : ℤ × ℤ → ℤ → Set (Config 1) := fun (il : ℤ × ℤ) (k : ℤ) ↦ {ω : Config 1 |
        let i := il.1;
        let l := il.2;
        let p := o + vtx a i;
        let q := o + vtx l k;
        let u := if rev = true then q else p;
        let v := if rev = true then p else q;
        0 ≤ l ∧ (↑l : ℝ) ≤ H * n ∧ (if rev = true then l ≤ a else a ≤ l) ∧ |scCoordY c.t w (vtx a
        i)| ≤ B ∧ d * n < |(↑k : ℝ) - c.t * (↑l : ℝ)| ∧ c.reduced μ u v (↑(passageTime ω u v) : ℝ)
        ≤ D}
    let f : ℤ → ℝ := fun (k : ℤ) ↦ Real.exp (-(δ / J) * n) * g k
    ∀ (il : ℤ × ℤ) (k : ℤ),
    (P : Set (Config 1) → ℝ≥0∞) (E il k) ≤ ENNReal.ofReal (f k) := by
  intro e κ u₀ hκ hgap J hJ δ hδ hscale g T n₀ hn₀ c hn ht o a ha haH rev n w hn₁ hnpos hwpos hu
    hBw₁ hBw₂ hDQ hnn hnJ E f il k
  obtain ⟨i, l⟩ := il
  let p := o + vtx a i
  let q := o + vtx l k
  let u := if rev then q else p
  let v := if rev then p else q
  let z := v - u
  let A : ℝ := z.1
  let b : ℝ := z.2 0
  let S := |A| + |b|
  by_cases h : 0 ≤ l ∧ (l : ℝ) ≤ H * n ∧ (if rev then l ≤ a else a ≤ l) ∧
      |scCoordY c.t w (vtx a i)| ≤ B ∧ d * n < |(k : ℝ) - c.t * l|
  · obtain ⟨hl, hlH, ho, hi, hk⟩ := h
    have ha₀ : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hl₀ : (0 : ℝ) ≤ l := by exact_mod_cast hl
    have hab : (A = (l : ℝ) - a ∧ b = (k : ℝ) - i) ∨
        (A = (a : ℝ) - l ∧ b = (i : ℝ) - k) := by
      cases rev <;> simp [A, b, z, u, v, p, q, vtx, Int.cast_sub]
    have hA : 0 ≤ A ∧ A ≤ H * n := by
      cases rev
      · change a ≤ l at ho
        have ho' : (a : ℝ) ≤ l := by exact_mod_cast ho
        simp only [A, z, u, v, Bool.false_eq_true, ite_false, p, q, Prod.fst_sub, Prod.fst_add,
          vtx, Int.cast_sub, Int.cast_add]
        constructor <;> linarith only [ho', hlH, ha₀]
      · change l ≤ a at ho
        have ho' : (l : ℝ) ≤ a := by exact_mod_cast ho
        simp only [A, z, u, v, ite_true, p, q, Prod.fst_sub, Prod.fst_add, vtx, Int.cast_sub,
          Int.cast_add]
        constructor <;> linarith only [ho', haH, hl₀]
    have hir : |(i : ℝ) - c.t * a| ≤ B * w := by
      exact (div_le_iff₀ hwpos).1 (by simpa only [scCoordY, vtx, abs_div, abs_of_pos hwpos] using
        hi :
          |(i : ℝ) - c.t * a| / w ≤ B)
    have hi' : |(i : ℝ)| ≤ (2 * H + 1) * n := calc
      _ ≤ |(i : ℝ) - c.t * a| + |c.t * a| := by
        simpa only [sub_add_cancel] using abs_add_le ((i : ℝ) - c.t * a) (c.t * a)
      _ ≤ (2 * H + 1) * n := by
        rw [abs_mul, abs_of_nonneg ha₀]
        have hm := mul_le_mul ht haH ha₀ (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [hm, hir, hBw₁, show (2 * H + 1) * n = 2 * (H * n) + n by ring]
    have hki : |(k : ℝ)| ≤ |b| + |(i : ℝ)| := by
      rcases hab with ⟨_, hb⟩ | ⟨_, hb⟩
      · rw [hb]
        simpa only [sub_add_cancel] using abs_add_le ((k : ℝ) - i) (i : ℝ)
      · rw [hb, abs_sub_comm (i : ℝ)]
        simpa only [sub_add_cancel] using abs_add_le ((k : ℝ) - i) (i : ℝ)
    have hres : |b - c.t * A| = |((k : ℝ) - c.t * l) - ((i : ℝ) - c.t * a)| := by
      rcases hab with ⟨ha', hb⟩ | ⟨ha', hb⟩
      · rw [ha', hb]; congr 1; ring
      · rw [ha', hb, abs_sub_comm ((k : ℝ) - c.t * l)]
        congr 1; ring
    have hres' : d * n / 2 ≤ |b - c.t * A| := by
      rw [hres]
      have hh := abs_sub_abs_le_abs_sub ((k : ℝ) - c.t * l) ((i : ℝ) - c.t * a)
      linarith only [hh, hk, hir, hBw₂]
    obtain ⟨hcone, hSJ⟩ := far_geometry hH hd ht hA.1 hA.2 hki hi' hres'
    have hS : d * n / 4 ≤ S := by
      have hh := abs_sub b (c.t * A)
      rw [abs_mul, abs_of_nonneg hA.1] at hh
      have hm := mul_le_mul_of_nonneg_right ht hA.1
      dsimp only [S]
      rw [abs_of_nonneg hA.1]
      linarith only [hres', hh, hm, abs_nonneg b]
    have hz : u ≠ v := by
      intro heq
      have hzero : z = 0 := sub_eq_zero.mpr heq.symm
      have hzero' : S = 0 := by simp [S, A, b, hzero]
      exact (ne_of_gt ((by positivity : 0 < d * n / 4).trans_le hS)) hzero'
    have hshape := hgap c.t (w / n) A b ht (div_pos hwpos hnpos) hu hA.1 hcone
    have hnorm : ‖point v - point u‖ ≤ S := by
      rw [← point_sub]
      exact sc_tight_loc_norm_le z
    have hsh : scLinear μ c.t (c.secant μ) (v - u) + κ * S ≤ μ.val (point v - point u) := by
      rw [← point_sub, sc_tight_loc_point_coords]
      exact hshape
    have hv : 1 ≤ δ * S := by
      have hj := (div_le_iff₀ hδ).1 hnJ
      have hsn : n ≤ J * S := by
        change n + |(k : ℝ)| ≤ J * S at hSJ
        linarith only [hSJ, abs_nonneg (k : ℝ)]
      have hh : J ≤ δ * (J * S) := hj.trans (by rw [mul_comm n δ]; gcongr)
      have h' : J * 1 ≤ J * (δ * S) := by
        have hreorder : δ * (J * S) = J * (δ * S) := by ring
        linarith only [hh, hreorder]
      exact le_of_mul_le_mul_left h' hJ
    have hsum : D * c.Q ≤ κ * S / 4 :=
      hDQ.trans (by
        have hh := mul_le_mul_of_nonneg_left hS hκ.le
        linarith only [hh, show κ * (d * n / 4) = 4 * (κ * d * n / 16) by ring])
    refine ((measure_mono ?_).trans (hconc P hP u v hz (δ * S) hv)).trans ?_
    · intro ω hω
      have hlow := (hmean P hP μ hμ u v hz).1
      have hcost : (passageTime ω u v : ℝ) - scLinear μ c.t (c.secant μ) (v - u) ≤ D * c.Q :=
        (div_le_iff₀ c.hQ).1 hω.2.2.2.2.2
      have hdev : κ / 2 * S < (∫ ω', (passageTime ω' u v : ℝ) ∂P) -
          (passageTime ω u v : ℝ) := by
        have hpos : 0 < κ * S := mul_pos hκ ((by positivity : 0 < d * n / 4).trans_le hS)
        linarith only [hlow, hsh, hcost, hsum, hpos]
      exact (hscale (norm_nonneg _) hnorm).trans_lt (hdev.trans_le (by
        rw [abs_sub_comm]
        exact le_abs_self _))
    · apply ENNReal.ofReal_le_ofReal
      dsimp only [f, g]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh : (n + |(k : ℝ)|) / J ≤ S := (div_le_iff₀ hJ).2
        (by simpa only [mul_comm S J] using hSJ)
      have hh' := mul_le_mul_of_nonneg_left hh hδ.le
      linarith only [hh', show δ * ((n + |(k : ℝ)|) / J) =
        δ / J * n + δ / J * |(k : ℝ)| by ring]
  · have hEmpty : E (i, l) k = ∅ := by
      ext ω
      change (_ ∧ _) ↔ False
      tauto
    rw [hEmpty, measure_empty]
    exact zero_le

/-- The proof of `sc_tight_loc_far`, stated with names for its long hypotheses and its conclusion.
-/
private theorem sc_tight_loc_far_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (d H B D η c₀ : ℝ)
    (hd : 0 < d) (hH : 0 < H) (hB : 0 < B) (hD : 0 < D) (hη : 0 < η) (hc₀ : 0 < c₀) :
    ScTightLocFarConclusion P μ d H B D η c₀ := by
  unfold ScTightLocFarConclusion
  let hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨C, hC, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let e := 1 / (1 + 6 * H / d)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨κ, u₀, hκ, hu₀, hgap⟩ := sc_exists_shape_gap μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ) e he
  let J := 1 + (2 * H + 2) * (8 / d)
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨δ, hδ, hscale⟩ := sc_tight_loc_concentration_scale hC (half_pos hκ)
  let e₀ := min u₀ (min (1 / B) (min (d / (2 * B)) (κ * d * c₀ / (16 * D))))
  have he₀ : 0 < e₀ := by dsimp [e₀]; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * H + 1)
  let g (k : ℤ) := Real.exp (-(δ / J) * |(k : ℝ)|)
  have hg (k : ℤ) : 0 ≤ g k := Real.exp_nonneg _
  have hgS : Summable g := sc_tight_loc_summable_exp_int (div_pos hδ hJ)
  let G := ∑' k, g k
  have hG : 0 ≤ G := tsum_nonneg hg
  have hdecay : Tendsto (fun n : ℝ => ((2 * M + 1 : ℝ) ^ 2 * G) *
      (n ^ (2 : ℝ) * Real.exp (-(δ / J) * n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (δ / J) (div_pos hδ hJ)).const_mul
        ((2 * M + 1 : ℝ) ^ 2 * G)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hdecay.eventually (gt_mem_nhds hη))
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max T (J / δ))
  refine ⟨e₀, n₀, he₀, ?_⟩
  intro c hn ht hQw hw o a ha haH rev
  let n : ℝ := c.n
  let w := c.width μ
  have hn₁ : 1 ≤ n := by dsimp only [n]; exact_mod_cast c.hn
  have hnpos := zero_lt_one.trans_le hn₁
  have hwpos : 0 < w := (scWidth_spec μ hnpos c.hQ c.t).1
  obtain ⟨hu, hBw₁, hBw₂, hDQ⟩ := far_width_bounds hnpos hB hc₀ hD hw hQw
  have hnn : (n₀ : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hnT : T ≤ n := (le_max_left _ _).trans (hn₀.trans hnn)
  have hnJ : J / δ ≤ n := (le_max_right _ _).trans (hn₀.trans hnn)
  let I := Finset.Icc (-(M * c.n : ℤ)) (M * c.n : ℤ)
  let E (il : ℤ × ℤ) (k : ℤ) := {ω |
    let i := il.1
    let l := il.2
    let p := o + vtx a i
    let q := o + vtx l k
    let u := if rev then q else p
    let v := if rev then p else q
    0 ≤ l ∧ (l : ℝ) ≤ H * n ∧ (if rev then l ≤ a else a ≤ l) ∧
      |scCoordY c.t w (vtx a i)| ≤ B ∧ d * n < |(k : ℝ) - c.t * l| ∧
      c.reduced μ u v (passageTime ω u v : ℝ) ≤ D}
  let f (k : ℤ) := Real.exp (-(δ / J) * n) * g k
  have hE (il : ℤ × ℤ) (k : ℤ) : P (E il k) ≤ ENNReal.ofReal (f k) := by
    exact sc_tight_loc_far_core_hE F hexp hatom P hP μ hμ d H B D hd hH C hconc _ hmean κ u₀ hκ
      hgap hJ δ hδ hscale T n₀ hn₀ c hn ht o a ha haH rev hn₁ hnpos hwpos hu hBw₁ hBw₂ hDQ hnn hnJ
      il k
  refine (measure_mono ?_).trans ((sc_tight_loc_measure_finset_iUnion P (I ×ˢ I) E f
    (fun k => mul_nonneg (Real.exp_nonneg _) (hg k)) (hgS.mul_left _) (fun il _ k =>
      hE il k)).trans ?_)
  · rintro ω ⟨i, l, k, hl, hlH, ho, hi, hk, hcost⟩
    have hal : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have ht' : |c.t * (a : ℝ)| ≤ 2 * (H * n) := by
      rw [abs_mul, abs_of_nonneg hal]
      exact mul_le_mul ht haH hal (by norm_num)
    change |scCoordY c.t w (vtx a i)| ≤ B at hi
    have hi' : |(i : ℝ) - c.t * a| ≤ B * w := (div_le_iff₀ hwpos).1
      (by simpa only [scCoordY, vtx, abs_div, abs_of_pos hwpos] using hi)
    have hiM : |(i : ℝ)| ≤ (M : ℝ) * n := calc
      _ ≤ |(i : ℝ) - c.t * a| + |c.t * a| := by
        simpa only [sub_add_cancel] using abs_add_le ((i : ℝ) - c.t * a) (c.t * a)
      _ ≤ (2 * H + 1) * n := by linarith only [hi', ht', hBw₁,
        show (2 * H + 1) * n = 2 * (H * n) + n by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hM hnpos.le
    have hlM : |(l : ℝ)| ≤ (M : ℝ) * n := by
      have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
      rw [abs_of_nonneg hl']
      exact hlH.trans (mul_le_mul_of_nonneg_right (by linarith only [hM, hH]) hnpos.le)
    have mem {z : ℤ} (hz : |(z : ℝ)| ≤ (M : ℝ) * n) : z ∈ I := by
      rw [Finset.mem_Icc]
      obtain ⟨h₁, h₂⟩ := abs_le.mp hz
      dsimp only [n] at h₁ h₂
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    refine Set.mem_iUnion.2 ⟨(i, l), Set.mem_iUnion.2
      ⟨Finset.mem_product.2 ⟨mem hiM, mem hlM⟩, Set.mem_iUnion.2 ⟨k, ?_⟩⟩⟩
    refine ⟨hl, hlH, ho, hi, hk, ?_⟩
    cases rev <;> exact hcost
  · exact ENNReal.ofReal_le_ofReal (far_pair_sum_bound M c.n hn₁ g hG (hT n hnT).le)

/-- Each cut outside a physical cone forces a linear-size downward deviation. -/
theorem sc_tight_loc_far (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (d H B D η c₀ : ℝ) (hd : 0 < d) (hH : 0 < H) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (hc₀ : 0 < c₀) :
    ∃ (e₀ : ℝ) (n₀ : ℕ), 0 < e₀ ∧ ∀ (c : ScStripFrame),
      n₀ ≤ c.n → |c.t| ≤ 2 → c₀ * c.Q ≤ c.width μ → c.width μ ≤ e₀ * c.n →
      ∀ (o : Vertex 1) (a : ℤ), 0 ≤ a → (a : ℝ) ≤ H * c.n → ∀ rev : Bool,
      P {ω | ∃ i l k : ℤ, 0 ≤ l ∧ (l : ℝ) ≤ H * c.n ∧
        (if rev then l ≤ a else a ≤ l) ∧
        |scCoordY c.t (c.width μ) (vtx a i)| ≤ B ∧
        d * c.n < |(k : ℝ) - c.t * l| ∧
        (if rev then c.reduced μ (o + vtx l k) (o + vtx a i)
          (passageTime ω (o + vtx l k) (o + vtx a i) : ℝ)
        else c.reduced μ (o + vtx a i) (o + vtx l k)
          (passageTime ω (o + vtx a i) (o + vtx l k) : ℝ)) ≤ D} ≤ ENNReal.ofReal η :=
  sc_tight_loc_far_core F hexp hatom P hP μ hμ d H B D η c₀ hd hH hB hD hη hc₀

end FPPLattice
