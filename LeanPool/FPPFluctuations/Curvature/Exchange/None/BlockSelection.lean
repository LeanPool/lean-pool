/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Exchange.Count.Availability
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Selection
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Counting failed block picks and bounding the discounted moment (pl:5132–5142). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem none_average_le {Ω : Type*} [MeasurableSpace Ω] {B J : ℕ} [NeZero B]
    (m : Measure Ω) (g : (Fin J → Fin B) → Ω → ℝ≥0∞)
    (hg : ∀ s, Measurable (g s)) {M : ℝ≥0∞} (hM : ∀ s, ∫⁻ x, g s x ∂m ≤ M) :
    (∫⁻ x, (∑ s, g s x) / (B : ℝ≥0∞) ^ J ∂m) ≤ M := by
  let N := (B : ℝ≥0∞) ^ J
  have hN0 : N ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne B)
  have hNtop : N ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top B)
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun s _ => hg s), lintegral_finsetSum _ (fun s
    _ => hg s)]
  change N⁻¹ * (∑ s, ∫⁻ x, g s x ∂m) ≤ M
  rw [← ENNReal.div_eq_inv_mul]
  apply (ENNReal.div_le_iff' hN0 hNtop).2
  calc
    _ ≤ ∑ _s : Fin J → Fin B, M := Finset.sum_le_sum fun s _ => hM s
    _ = N * M := by simp [N, nsmul_eq_mul]

open scoped Classical in
theorem none_count_measurable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Countable ι]
    (A : Finset ι) (L : ι → Set Ω) (hL : ∀ i, MeasurableSet (L i)) :
    Measurable (fun z => (A.filter fun i => z ∈ L i).card) := by
  have hf : Measurable (fun z => A.filter fun i => z ∈ L i) := by
    refine measurable_finset_iff.mpr fun i => ?_
    have he : {z | i ∈ A.filter fun j => z ∈ L j} = (if i ∈ A then L i else ∅) := by
      by_cases hi : i ∈ A <;> ext z <;> simp [hi]
    rw [← measurableSet_setOfPred, he]
    split_ifs
    · exact hL i
    · exact MeasurableSet.empty
  exact (measurable_of_countable (Finset.card : Finset ι → ℕ)).comp hf

theorem none_firstSuccess_moment_measurable {Ω : Type*} [MeasurableSpace Ω] {J : ℕ}
    (G L : ℕ → Set Ω) (hG : ∀ j < J, MeasurableSet (G j)) (hL : ∀ j, MeasurableSet (L j))
    (w : ℝ≥0∞) : Measurable (fun z => w ^ availBeforeSuccess J G L z) := by
  have hfirst : Measurable (firstSuccess J G) :=
    measurable_to_countable' fun j => measurableSet_firstSuccess_eq hG j
  have hcount : Measurable (availBeforeSuccess J G L) :=
    (measurable_from_prod_countable_right (f := fun q : ℕ × Ω => availCount L q.1 q.2)
      (fun j => measurable_availCount hL j)).comp
      (hfirst.prodMk measurable_id)
  exact (measurable_of_countable (fun n : ℕ => w ^ n)).comp hcount

private theorem none_discount_ge_one {w : ℝ} (hw : 1 < w) {J a : ℕ} (ha : (J : ℝ) / 2 ≤ a) :
    1 ≤ ENNReal.ofReal (w ^ (-(J : ℝ) / 2)) * ENNReal.ofReal w ^ a := by
  have hw0 : 0 < w := zero_lt_one.trans hw
  rw [← ENNReal.ofReal_pow hw0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hw0.le _),
    ← Real.rpow_natCast, ← Real.rpow_add hw0]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hw.le (by linarith))

private theorem none_idxOf_pick (h₀ : ℝ) (k B : ℕ) (s : Fin (listLength h₀ k B) → Fin B)
    (j : Fin (listLength h₀ k B)) :
    (sortedRadii h₀ k).idxOf (pickedRadius h₀ k B s j) = blockPick B s j := by
  have hc : 2 * B * listLength h₀ k B ≤ (markRadii h₀ k).card := by
    rw [listLength, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hi : blockPick B s j < (sortedRadii h₀ k).length :=
    (blockPick_lt B s j).trans_le (by simpa only [sortedRadii, Finset.length_sort] using hc)
  rw [pickedRadius, dite_eq_left j.isLt, ← List.getElem_eq_getD 0 (h := hi)]
  exact (Finset.sort_nodup (markRadii h₀ k) (r := fun a b : ℕ => b ≤ a)).idxOf_getElem _ hi

private theorem none_mem_indexed_failure {D : Finset ℕ} (a : List ℕ)
    (hm : ∀ r, r ∈ a ↔ r ∈ D) (A : Finset ℕ) (hA : A ⊆ D) {r : ℕ} (hr : r ∈ D) :
    a.idxOf r ∈ A.image a.idxOf ↔ r ∈ A := by
  refine ⟨?_, fun h => Finset.mem_image_of_mem _ h⟩
  rintro h
  obtain ⟨q, hq, he⟩ := Finset.mem_image.mp h
  have hqa := List.idxOf_lt_length_iff.mpr ((hm q).2 (hA hq))
  have hra := List.idxOf_lt_length_iff.mpr ((hm r).2 hr)
  have heq : q = r := by
    rw [← List.getElem_idxOf hqa, ← List.getElem_idxOf hra]
    congr
  exact heq ▸ hq

open scoped Classical in
private theorem none_available_partition {Ω : Type*} (J : ℕ) (L : ℕ → Set Ω) (z : Ω) :
    availCount L J z +
      (Finset.univ.filter fun j : Fin J => z ∉ L j).card = J := by
  have hc : availCount L J z = (Finset.univ.filter fun j : Fin J => z ∈ L j).card := by
    unfold availCount
    refine Finset.card_bij' (fun i hi => (⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ :
      Fin J))
      (fun (j : Fin J) _ => (j : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩
    · intro i hi
      rfl
    · intro j hj
      exact Fin.eta _ _
  rw [hc, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

open scoped Classical in
theorem none_select {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (h₀ : ℝ) (k B : ℕ) [NeZero B] (U : Set Ω) (G L : ℕ → Set Ω)
    (hG : ∀ r, MeasurableSet (G r)) (hL : ∀ r, MeasurableSet (L r))
    (hgood : ∀ z ∈ U, (9 / 10 : ℝ) * (markRadii h₀ k).card ≤
      (((markRadii h₀ k).filter (fun r => z ∈ L r)).card : ℝ))
    {c A : ℝ}
    (hselect : ∀ Fail : Ω → Finset ℕ, (∀ i, MeasurableSet {z | i ∈ Fail z}) →
      (∀ z ∈ U, ((Fail z).card : ℝ) ≤ (B : ℝ) * (listLength h₀ k B + 1) / 5) →
      ∀ g : (Fin (listLength h₀ k B) → Fin B) → Ω → ℝ≥0∞, (∀ s, Measurable (g s)) →
      ∃ s, m {z | (listLength h₀ k B : ℝ) / 2 ≤
        ((Finset.univ.filter fun j => blockPick B s j ∈ Fail z).card : ℝ)} + (∫⁻ z, g s z ∂m) ≤
        m Uᶜ + ENNReal.ofReal (A * Real.exp (-c * listLength h₀ k B)) * m univ +
          ∫⁻ z, (∑ s', g s' z) / (B : ℝ≥0∞) ^ listLength h₀ k B ∂m)
    {w : ℝ} (hw : 1 < w) {M : ℝ≥0∞}
    (hMoment : ∀ s : Fin (listLength h₀ k B) → Fin B,
      (∫⁻ z, ENNReal.ofReal w ^ availBeforeSuccess (listLength h₀ k B)
        (fun j => G (pickedRadius h₀ k B s j)) (fun j => L (pickedRadius h₀ k B s j)) z ∂m) ≤ M) :
    ∃ s : Fin (listLength h₀ k B) → Fin B,
      m {z | firstSuccess (listLength h₀ k B) (fun j => G (pickedRadius h₀ k B s j)) z =
        listLength h₀ k B} ≤ m Uᶜ + ENNReal.ofReal (A * Real.exp (-c * listLength h₀ k B)) * m univ
          +
          ENNReal.ofReal (w ^ (-(listLength h₀ k B : ℝ) / 2)) * M := by
  let J := listLength h₀ k B
  let D := markRadii h₀ k
  let a := sortedRadii h₀ k
  let R := pickedRadius h₀ k B
  let S z := D.filter (fun r => z ∉ L r)
  let Fail z := (S z).image a.idxOf
  let g (s : Fin J → Fin B) z := ENNReal.ofReal (w ^ (-(J : ℝ) / 2)) *
    ENNReal.ofReal w ^ availBeforeSuccess J (fun j => G (R s j)) (fun j => L (R s j)) z
  have hFail (i : ℕ) : MeasurableSet {z | i ∈ Fail z} := by
    have he : {z | i ∈ Fail z} = ⋃ r : ℕ, if r ∈ D ∧ a.idxOf r = i then (L r)ᶜ else ∅ := by
      ext z
      simp only [Fail, S, Finset.mem_image, Finset.mem_filter, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨r, ⟨hr, hz⟩, he⟩
        refine ⟨r, ?_⟩
        rw [ite_eq_left (show r ∈ D ∧ a.idxOf r = i from ⟨hr, he⟩)]
        exact hz
      · rintro ⟨r, hr⟩
        split at hr
        · rename_i h
          exact ⟨r, ⟨h.1, hr⟩, h.2⟩
        · exact False.elim hr
    rw [he]
    apply MeasurableSet.iUnion
    intro r
    split_ifs
    · exact (hL r).compl
    · exact MeasurableSet.empty
  have hsparse z (hz : z ∈ U) : ((Fail z).card : ℝ) ≤ (B : ℝ) * (J + 1) / 5 := by
    have hf : (Fail z).card ≤ (S z).card := Finset.card_image_le
    have hp := Finset.card_filter_add_card_filter_not (s := D) (p := fun r => z ∈ L r)
    have hcard : D.card < 2 * B * (J + 1) :=
      (Nat.div_lt_iff_lt_mul (by have := NeZero.pos B; omega)).mp (Nat.lt_succ_self J) |>.trans_eq
        (Nat.mul_comm _ _)
    have hp' : ((D.filter (fun r => z ∈ L r)).card : ℝ) + (S z).card = D.card := by
      exact_mod_cast hp
    have hc' : (D.card : ℝ) ≤ 2 * (B : ℝ) * (J + 1) := by exact_mod_cast hcard.le
    have hf' : ((Fail z).card : ℝ) ≤ (S z).card := by exact_mod_cast hf
    linarith only [hgood z hz, hp', hc', hf']
  have hg (s : Fin J → Fin B) : Measurable (g s) :=
    measurable_const.mul (none_firstSuccess_moment_measurable _ _
      (fun j _ => hG (R s j)) (fun j => hL (R s j)) _)
  obtain ⟨s, hs⟩ := hselect Fail hFail hsparse g hg
  let Bad : Set Ω := {z | (J : ℝ) / 2 ≤
    ((Finset.univ.filter fun j => blockPick B s j ∈ Fail z).card : ℝ)}
  have hBad : MeasurableSet Bad := by
    have hm := none_count_measurable Finset.univ
      (fun j : Fin J => {z | blockPick B s j ∈ Fail z}) (fun j => hFail (blockPick B s j))
    have hm' : Measurable (fun z => (Finset.univ.filter fun j => blockPick B s j ∈ Fail z).card) :=
      by
      convert hm using 1
      funext z
      congr 1
      ext j
      simp only [Finset.mem_filter, mem_ofPred_eq]
    exact measurableSet_le measurable_const ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      hm')
  let No : Set Ω := {z | firstSuccess J (fun j => G (R s j)) z = J}
  have hNo : MeasurableSet No := measurableSet_firstSuccess_eq (fun j _ => hG (R s j)) J
  have hpoint z : No.indicator (1 : Ω → ℝ≥0∞) z ≤ Bad.indicator 1 z + g s z := by
    by_cases hz : z ∈ No
    · rw [indicator_of_mem hz, Pi.one_apply]
      by_cases hbad : z ∈ Bad
      · rw [indicator_of_mem hbad, Pi.one_apply]
        exact le_self_add
      · have he (j : Fin J) : blockPick B s j ∈ Fail z ↔ z ∉ L (R s j) := by
          rw [← none_idxOf_pick h₀ k B s j]
          rw [none_mem_indexed_failure a (fun _ => Finset.mem_sort _) (S z) (Finset.filter_subset _
            _)
            ((pickedRadius_spec h₀ k B s).1 j j.isLt)]
          simp only [S, D, Finset.mem_filter, (pickedRadius_spec h₀ k B s).1 j j.isLt, true_and]
          rfl
        have hcast : (J : ℝ) / 2 ≤ availCount (fun j => L (R s j)) J z := by
          have hpart := none_available_partition J (fun j => L (R s j)) z
          have hpart' : (availCount (fun j => L (R s j)) J z : ℝ) +
              (Finset.univ.filter fun j : Fin J => z ∉ L (R s j)).card = J := by
            exact_mod_cast hpart
          have hsmall : ((Finset.univ.filter fun j : Fin J => z ∉ L (R s j)).card : ℝ) <
              (J : ℝ) / 2 := by
            apply lt_of_not_ge
            intro hh
            apply hbad
            change (J : ℝ) / 2 ≤ ((Finset.univ.filter fun j => blockPick B s j ∈ Fail z).card : ℝ)
            rw [Finset.filter_congr (fun j _ => he j)]
            exact hh
          linarith only [hsmall, hpart']
        rw [indicator_of_notMem hbad, zero_add]
        change firstSuccess J (fun j => G (R s j)) z = J at hz
        exact none_discount_ge_one hw (by simpa only [availBeforeSuccess, hz] using hcast)
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine ⟨s, ?_⟩
  have hμ : m No ≤ m Bad + ∫⁻ z, g s z ∂m := by
    rw [← lintegral_indicator_one hNo, ← lintegral_indicator_one hBad]
    have hb : Measurable (Bad.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hBad
    rw [← lintegral_add_left hb]
    exact lintegral_mono hpoint
  apply hμ.trans (hs.trans _)
  refine add_le_add_right (none_average_le m g hg ?_) _
  intro s
  rw [show (∫⁻ z, g s z ∂m) = ENNReal.ofReal (w ^ (-(J : ℝ) / 2)) *
      ∫⁻ z, ENNReal.ofReal w ^ availBeforeSuccess J (fun j => G (R s j))
        (fun j => L (R s j)) z ∂m from
      lintegral_const_mul _ (none_firstSuccess_moment_measurable _ _
        (fun j _ => hG (R s j)) (fun j => hL (R s j)) _)]
  exact mul_le_mul_of_nonneg_left (hMoment s) zero_le

theorem none_list_log_bounds (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (B : ℕ) [NeZero B] :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      l * Real.log ((k : ℝ) ^ 20) ≤ listLength h₀ k B ∧
        (listLength h₀ k B : ℝ) ≤ u * Real.log ((k : ℝ) ^ 20) := by
  obtain ⟨a, ha, ka, hka⟩ := markRadii_card_ge h₀ hh₀ hh₀'
  obtain ⟨A, hA, hupper⟩ := markRadii_card_le
  obtain ⟨k', hk'⟩ := exists_nat_ge (Real.exp (4 * B / a))
  have hB : 0 < (B : ℝ) := by exact_mod_cast NeZero.pos B
  refine ⟨a / (80 * B), A / 20, by positivity, by positivity, max 2 (max ka k'),
    le_max_left _ _, ?_⟩
  intro k hk
  simp only [max_le_iff] at hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlarge : 4 * (B : ℝ) ≤ a * Real.log k := by
    have hh := (Real.le_log_iff_exp_le hkpos).2 (hk'.trans (by exact_mod_cast hk.2.2))
    rw [div_le_iff₀ ha] at hh
    simpa only [mul_comm (Real.log _)] using hh
  let J := listLength h₀ k B
  let d := (markRadii h₀ k).card
  have hJ : d < (J + 1) * (2 * B) := (Nat.div_lt_iff_lt_mul (by have := NeZero.pos B; omega)).mp
    (Nat.lt_succ_self J)
  have hJ' : (d : ℝ) ≤ ((J : ℝ) + 1) * (2 * B) := by exact_mod_cast hJ.le
  have hD : a * Real.log k ≤ (d : ℝ) := hka k hk.2.1
  have hsmall : (J : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d (2 * B)
  rw [← Real.rpow_natCast, Real.log_rpow hkpos]
  norm_num
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 80 * (B : ℝ))]
    linarith only [hlarge, hJ', hD]
  · have hdu := hupper h₀ hh₀ hh₀' k hk.1
    calc
      _ ≤ A * Real.log k := hsmall.trans hdu
      _ = _ := by ring

theorem none_power_budget {n l u c A a cU CU CM : ℝ} {J : ℕ}
    (hn : 1 ≤ n) (hl : 0 < l) (hc : 0 < c) (hA : 0 < A) (ha : 0 < a) (hcU : 0 < cU)
    (hCU : 0 < CU) (hCM : 0 < CM) (hau : a * u ≤ cU / 2)
    (hJlo : l * Real.log n ≤ J) (hJhi : (J : ℝ) ≤ u * Real.log n) :
    let p := min c (a / 2) * l
    let d := min (cU / 2) (p / 2)
    let e := p / 4
    let q := ENNReal.ofReal (Real.exp a ^ (-(J : ℝ) / 2))
    let δ := ENNReal.ofReal (CU * n ^ (-cU))
    let M := ENNReal.ofReal ((CM * n ^ e) * (CM * n ^ e))
    δ + ENNReal.ofReal (A * Real.exp (-c * J)) * M +
      q * (2 * M + 2 * ENNReal.ofReal (Real.exp a) ^ J * δ) ≤
        ENNReal.ofReal ((3 * CU + (A + 2) * CM ^ 2) * n ^ (-d)) := by
  dsimp only
  let p := min c (a / 2) * l
  let d := min (cU / 2) (p / 2)
  let e := p / 4
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hlog := Real.log_nonneg hn
  have hp : 0 < p := mul_pos (lt_min hc (by positivity)) hl
  have hdc : d ≤ cU / 2 := min_le_left _ _
  have hdp : d ≤ p / 2 := min_le_right _ _
  have htail (v : ℝ) (hv : 0 ≤ v) (hpv : p ≤ v * l) :
      Real.exp (-v * J) * ((CM * n ^ e) * (CM * n ^ e)) ≤ CM ^ 2 * n ^ (-d) := by
    have h₁ := mul_le_mul_of_nonneg_left hJlo hv
    have h₂ := mul_le_mul_of_nonneg_right hpv hlog
    have hle : Real.exp (-v * J) ≤ n ^ (-p) := by
      rw [Real.rpow_def_of_pos hn', Real.exp_le_exp]
      linarith only [h₁, h₂]
    calc
      _ ≤ n ^ (-p) * ((CM * n ^ e) * (CM * n ^ e)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      _ = CM ^ 2 * n ^ (-p + e + e) := by
        have hprod : n ^ (-p) * ((CM * n ^ e) * (CM * n ^ e)) =
            CM ^ 2 * (n ^ (-p) * n ^ e * n ^ e) := by ring
        rw [hprod, ← Real.rpow_add hn', ← Real.rpow_add hn']
      _ ≤ CM ^ 2 * n ^ (-d) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg CM)
        apply Real.rpow_le_rpow_of_exponent_le hn
        dsimp only [e]
        linarith only [hdp]
  have hpow : Real.exp a ^ J * (CU * n ^ (-cU)) ≤ CU * n ^ (-d) := by
    rw [← Real.rpow_natCast, ← Real.exp_mul]
    have h₁ := mul_le_mul_of_nonneg_left hJhi ha.le
    have h₂ := mul_le_mul_of_nonneg_right hau hlog
    have hle : Real.exp (a * J) ≤ n ^ (cU / 2) := by
      rw [Real.rpow_def_of_pos hn', Real.exp_le_exp]
      linarith only [h₁, h₂]
    calc
      _ ≤ n ^ (cU / 2) * (CU * n ^ (-cU)) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = CU * n ^ (cU / 2 + -cU) := by rw [Real.rpow_add hn']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
        (by linarith only [hdc])) hCU.le
  have hq : Real.exp a ^ (-(J : ℝ) / 2) = Real.exp (-(a / 2) * J) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hq1 : Real.exp a ^ (-(J : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simpa using ha.le) (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg J)) (by norm_num))
  have hδ : CU * n ^ (-cU) ≤ CU * n ^ (-d) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hcU, hdc]))
      hCU.le
  rw [← ENNReal.ofReal_pow (Real.exp_pos a).le, ← ENNReal.ofReal_ofNat (n := 2)]
  simp_rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ))]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A * Real.exp (-c * J)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp a ^ J)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp a ^ (-(J : ℝ) / 2)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let M := (CM * n ^ e) * (CM * n ^ e)
  have ht := htail c hc.le (mul_le_mul_of_nonneg_right (min_le_left _ _) hl.le)
  have hqM : Real.exp a ^ (-(J : ℝ) / 2) * M ≤ CM ^ 2 * n ^ (-d) := by
    rw [hq]
    exact htail (a / 2) (by positivity) (mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le)
  have hqδ : Real.exp a ^ (-(J : ℝ) / 2) * (Real.exp a ^ J * (CU * n ^ (-cU))) ≤ CU * n ^ (-d) :=
    (mul_le_of_le_one_left (by positivity) hq1).trans hpow
  have ht' := mul_le_mul_of_nonneg_left ht hA.le
  change CU * n ^ (-cU) + A * Real.exp (-c * J) * M +
    Real.exp a ^ (-(J : ℝ) / 2) * (2 * M + (2 * Real.exp a ^ J) * (CU * n ^ (-cU))) ≤ _
  linarith only [hδ, ht', hqM, hqδ]

end FPPCurvature
