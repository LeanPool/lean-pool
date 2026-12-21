/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.RobertsonWebb
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-
Upstream: https://github.com/lollococce/lean-envy-free-cake-cutting
Commit: fa71822dfe0b6d3df6096e31ae36388138dd1975
Originally released under MIT.

MIT License

Copyright (c) 2026 Lorenzo Coacci

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Procaccia's Ω(n²) lower bound for envy-free cake cutting (Robertson–Webb model)

Reference: A. D. Procaccia, *Thou Shalt Covet Thy Neighbor's Cake*, IJCAI 2009, Theorem 3.1.

The adversary answers every query as if every agent's valuation were uniform (length).
Fix an agent i whom the protocol queried t_i times. Those queries mention at most 2 t_i points,
so some open interval J ⊆ [0,1] of length 1/(2 t_i + 1) contains none of them. The protocol
cannot tell whether i's value on J is spread uniformly or concentrated on a part of J held by
another agent j. If i's piece were shorter than J, the adversary moves all of J's value onto
J ∩ (piece of j) \ (piece of i). This is consistent with every answer given, and i envies j.
So envy-freeness forces length(X_i) ≥ 1/(2 t_i + 1) for every i. Since the lengths add up
to 1, the AM–HM inequality gives Σ (2 t_i + 1) ≥ n², i.e. the number of queries q satisfies
n² ≤ 2q + n.

This is Procaccia's argument, made slightly sharper: his light/heavy counting gives
about n²/8, and the AM–HM step gives n(n-1)/2.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cake

/-! ### Two elementary lemmas -/

/-- **Gap lemma (pigeonhole).** At most m points leave an open sub-interval of [0,1] of length
1/(m+1) that contains none of them. -/
lemma exists_gap (S : Finset ℝ) (m : ℕ) (hS : S.card ≤ m) :
    ∃ p : ℝ, 0 ≤ p ∧ p + 1 / ((m : ℝ) + 1) ≤ 1 ∧ ∀ s ∈ S, s ∉ Ioo p (p + 1 / ((m : ℝ) + 1)) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨k, hk, hkS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S.image (fun s : ℝ => ⌊s * ((m : ℝ) + 1)⌋₊)) (t := Finset.range (m + 1))
    (by rw [Finset.card_range]; exact (Finset.card_image_le.trans hS).trans_lt (Nat.lt_succ_self m))
  rw [Finset.mem_range] at hk
  refine ⟨k / ((m : ℝ) + 1), by positivity, ?_, ?_⟩
  · rw [← add_div, div_le_one hm]
    exact_mod_cast hk
  · intro s hs hmem
    apply hkS
    rw [Finset.mem_image]
    refine ⟨s, hs, ?_⟩
    obtain ⟨h1, h2⟩ := hmem
    rw [← add_div] at h2
    have h1' : (k : ℝ) < s * ((m : ℝ) + 1) := (div_lt_iff₀ hm).1 h1
    have h2' : s * ((m : ℝ) + 1) < k + 1 := (lt_div_iff₀ hm).1 h2
    rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    exact ⟨h1'.le, h2'⟩

/-- **AM–HM.** If positive reals a_i satisfy Σ 1/a_i ≤ 1 then Σ a_i ≥ n². -/
lemma sq_le_sum_of_sum_inv_le_one {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∑ i, 1 / a i ≤ 1) : (n : ℝ) ^ 2 ≤ ∑ i, a i := by
  have key : ∀ i, 2 * n - (n : ℝ) ^ 2 * (1 / a i) ≤ a i := by
    intro i
    have h1 : (2 * n - a i) * a i ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (a i - n)]
    have h2 : 2 * n - a i ≤ (n : ℝ) ^ 2 / a i := (le_div_iff₀ (ha i)).2 h1
    rw [mul_one_div]; linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  calc (n : ℝ) ^ 2 = ∑ _i : Fin n, (2 * (n : ℝ)) - (n : ℝ) ^ 2 * 1 := by simp; ring
    _ ≤ ∑ _i : Fin n, (2 * (n : ℝ)) - (n : ℝ) ^ 2 * ∑ i, 1 / a i := by gcongr
    _ = ∑ i, (2 * (n : ℝ) - (n : ℝ) ^ 2 * (1 / a i)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => key i

/-! ### Executions with transcripts -/

variable {n : ℕ}

/-- **Indistinguishability.** If the profile w gives the same values as v on every interval
in the transcript, then the very same run is also a legal run against w, with the same output.
This is where determinism is used: the protocol only sees answers. -/
lemma ExecT.transfer {v w : Fin n → Valuation} {P : Protocol n} {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT v P A tr)
    (hw : ∀ e ∈ tr, (w e.1).μ (Icc e.2.1 e.2.2) = (v e.1).μ (Icc e.2.1 e.2.2)) :
    ExecT w P A tr := by
  induction h with
  | done A => exact .done A
  | eval i a b k A tr _ ih =>
    have hi := hw _ List.mem_cons_self
    refine .eval i a b k A tr ?_
    rw [hi]
    exact ih fun e he => hw e (List.mem_cons_of_mem _ he)
  | cut i a α k y A tr hy hay hv _ ih =>
    have hi := hw _ List.mem_cons_self
    exact .cut i a α k y A tr hy hay (by simpa [hi] using hv)
      (ih fun e he => hw e (List.mem_cons_of_mem _ he))

/-- The points of the transcript belonging to queries addressed to agent i. -/
def pts (i : Fin n) : List (Fin n × ℝ × ℝ) → List ℝ
  | [] => []
  | e :: tr => if e.1 = i then e.2.1 :: e.2.2 :: pts i tr else pts i tr

/-- The number of queries addressed to agent i. -/
def cnt (i : Fin n) : List (Fin n × ℝ × ℝ) → ℕ
  | [] => 0
  | e :: tr => (if e.1 = i then 1 else 0) + cnt i tr

lemma length_pts (i : Fin n) (tr : List (Fin n × ℝ × ℝ)) : (pts i tr).length = 2 * cnt i tr := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    by_cases he : e.1 = i <;> simp [pts, cnt, he, ih, Nat.mul_add, ← Nat.add_assoc, Nat.add_comm]

lemma sum_cnt (tr : List (Fin n × ℝ × ℝ)) : ∑ i, cnt i tr = tr.length := by
  induction tr with
  | nil => simp [cnt]
  | cons e tr ih =>
    simp only [cnt, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      List.length_cons]
    ring

lemma mem_pts {i : Fin n} {tr : List (Fin n × ℝ × ℝ)} {e : Fin n × ℝ × ℝ} (he : e ∈ tr)
    (hi : e.1 = i) : e.2.1 ∈ pts i tr ∧ e.2.2 ∈ pts i tr := by
  induction tr with
  | nil => simp at he
  | cons f tr ih =>
    simp only [pts]
    rcases List.mem_cons.1 he with rfl | he
    · simp [hi]
    · have := ih he
      split_ifs <;> simp [this]

/-! ### The adversary's alternative valuation -/

/-- Keep length outside the region `J` and distribute `amount` uniformly over `E`. -/
noncomputable def redistributeMass (J E : Set ℝ) (amount : ℝ≥0∞) : Measure ℝ :=
  volume.restrict (cake \ J) + (amount / volume E) • volume.restrict E

private lemma redistributeMass_apply (J E : Set ℝ) (amount : ℝ≥0∞) (hJ : MeasurableSet J)
    (hE : MeasurableSet E) (s : Set ℝ) : redistributeMass J E amount s =
      volume (s ∩ (cake \ J)) + amount / volume E * volume (s ∩ E) := by
  simp only [redistributeMass, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_cake.diff hJ), Measure.restrict_apply' hE]

/-- Move the amount `g` onto `E ⊆ J`, keeping length outside `J`. -/
noncomputable def moveValue (J E : Set ℝ) (g : ℝ) : Measure ℝ :=
  redistributeMass J E (ENNReal.ofReal g)

lemma moveValue_apply (J E : Set ℝ) (g : ℝ) (hJ : MeasurableSet J) (hE : MeasurableSet E)
    (s : Set ℝ) : moveValue J E g s =
      volume (s ∩ (cake \ J)) + ENNReal.ofReal g / volume E * volume (s ∩ E) :=
  redistributeMass_apply J E _ hJ hE s

/-- Move all the length of a region `J ⊆ cake` onto `E ⊆ J`, keeping length elsewhere. -/
noncomputable def moveMass (J E : Set ℝ) : Measure ℝ :=
  redistributeMass J E (volume J)

lemma moveMass_apply (J E : Set ℝ) (hJ : MeasurableSet J) (hE : MeasurableSet E) (s : Set ℝ) :
    moveMass J E s = volume (s ∩ (cake \ J)) + volume J / volume E * volume (s ∩ E) :=
  redistributeMass_apply J E _ hJ hE s

lemma uniform_apply (s : Set ℝ) : uniform.μ s = volume (s ∩ cake) := by
  simp only [uniform, Measure.restrict_apply' measurableSet_cake]

lemma volume_cake : volume cake = 1 := by simp [cake]

lemma volume_ne_top_of_subset_cake {s : Set ℝ} (hs : s ⊆ cake) : volume s ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [cake]) (measure_mono hs)

lemma sdiff_add_of_subset_cake {J : Set ℝ} (hJ : MeasurableSet J) (hJc : J ⊆ cake) :
    volume (cake \ J) + volume J = 1 := by
  rw [← measure_union disjoint_sdiff_left hJ, sdiff_union_of_subset hJc, volume_cake]

/-- The adversary valuation: all value of the region J is moved onto E ⊆ J. -/
noncomputable def massMover (J E : Set ℝ) (hJ : MeasurableSet J) (hJc : J ⊆ cake)
    (hE : MeasurableSet E) (hEJ : E ⊆ J) (hE0 : volume E ≠ 0) : Valuation where
  μ := moveMass J E
  isProb := by
    constructor
    rw [moveMass_apply _ _ hJ hE, univ_inter, univ_inter,
      ENNReal.div_mul_cancel hE0 (volume_ne_top_of_subset_cake (hEJ.trans hJc)),
      sdiff_add_of_subset_cake hJ hJc]
  noAtoms := ⟨fun x => by
    rw [moveMass_apply _ _ hJ hE,
      measure_mono_null inter_subset_left (Real.volume_singleton),
      measure_mono_null inter_subset_left (Real.volume_singleton), mul_zero, add_zero]⟩
  cake_eq_one := by
    rw [moveMass_apply _ _ hJ hE, inter_eq_right.2 sdiff_subset,
      inter_eq_right.2 (hEJ.trans hJc),
      ENNReal.div_mul_cancel hE0 (volume_ne_top_of_subset_cake (hEJ.trans hJc)),
      sdiff_add_of_subset_cake hJ hJc]

/-- The mass mover agrees with the uniform valuation on every measurable set that contains J
or misses J. -/
lemma massMover_agree (J E : Set ℝ) (hJ : MeasurableSet J) (hJc : J ⊆ cake)
    (hE : MeasurableSet E) (hEJ : E ⊆ J) (hE0 : volume E ≠ 0) (S : Set ℝ)
    (hS : J ⊆ S ∨ Disjoint J S) :
    (massMover J E hJ hJc hE hEJ hE0).μ S = uniform.μ S := by
  change moveMass J E S = _
  rw [moveMass_apply _ _ hJ hE, uniform_apply]
  have hET := volume_ne_top_of_subset_cake (hEJ.trans hJc)
  rcases hS with hS | hS
  · rw [inter_eq_right.2 (hEJ.trans hS), ENNReal.div_mul_cancel hE0 hET]
    have hJS : J ⊆ S ∩ cake := subset_inter hS hJc
    rw [← inter_sdiff_assoc, ← measure_union disjoint_sdiff_left hJ, sdiff_union_of_subset hJS]
  · have h1 : S ∩ E = ∅ := eq_empty_of_forall_notMem fun x hx =>
      Set.disjoint_left.1 hS (hEJ hx.2) hx.1
    have h2 : S ∩ (cake \ J) = S ∩ cake := by
      ext x; constructor
      · rintro ⟨h, hc, -⟩; exact ⟨h, hc⟩
      · rintro ⟨h, hc⟩; exact ⟨h, hc, fun hxJ => Set.disjoint_left.1 hS hxJ h⟩
    rw [h1, h2, measure_empty, mul_zero, add_zero]

lemma open_gap_subset_cake {p g : ℝ} (hp : 0 ≤ p) (hpg : p + g ≤ 1) :
    Ioo p (p + g) ⊆ cake :=
  fun _ hx => ⟨hp.trans hx.1.le, hx.2.le.trans hpg⟩

lemma volume_open_gap (p g : ℝ) : volume (Ioo p (p + g)) = ENNReal.ofReal g := by
  rw [Real.volume_Ioo, add_sub_cancel_left]

/-- The open gap lies inside a query interval or misses it if neither endpoint is in the gap. -/
lemma open_gap_query_region {p g a b : ℝ} (ha : a ∉ Ioo p (p + g)) (hb : b ∉ Ioo p (p + g)) :
    Ioo p (p + g) ⊆ Icc a b ∨ Disjoint (Ioo p (p + g)) (Icc a b) := by
  simp only [mem_Ioo, not_and_or, not_lt] at ha hb
  by_cases hin : a ≤ p ∧ p + g ≤ b
  · exact Or.inl fun _ hx => ⟨hin.1.trans hx.1.le, hx.2.le.trans hin.2⟩
  · refine Or.inr (Set.disjoint_left.2 fun x hxJ hx => ?_)
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · linarith [hx.2, hxJ.1]
    · exact hin ⟨ha, hb⟩
    · linarith [hx.1, hxJ.2]
    · linarith [hx.1, hxJ.2]

/-- The adversary valuation for an open interval is the restricted-volume mass mover. -/
noncomputable def adversaryVal (p g : ℝ) (E : Set ℝ) (hp : 0 ≤ p) (hpg : p + g ≤ 1)
    (hE : MeasurableSet E) (hEJ : E ⊆ Ioo p (p + g)) (hE0 : volume E ≠ 0) : Valuation :=
  massMover _ _ measurableSet_Ioo (open_gap_subset_cake hp hpg) hE hEJ hE0

/-- If neither query endpoint lies in the gap, the adversary gives the uniform answer. -/
lemma adversaryVal_agree (p g : ℝ) (E : Set ℝ) (hp : 0 ≤ p) (hpg : p + g ≤ 1)
    (hE : MeasurableSet E) (hEJ : E ⊆ Ioo p (p + g)) (hE0 : volume E ≠ 0) (a b : ℝ)
    (ha : a ∉ Ioo p (p + g)) (hb : b ∉ Ioo p (p + g)) :
    (adversaryVal p g E hp hpg hE hEJ hE0).μ (Icc a b) = uniform.μ (Icc a b) :=
  massMover_agree _ _ measurableSet_Ioo (open_gap_subset_cake hp hpg) hE hEJ hE0 _
    (open_gap_query_region ha hb)

/-! ### The lower bound -/

/-- A protocol is **correct** (for envy-freeness) if every run, against every valuation
profile and with every legal answer to Cut queries, ends with an envy-free allocation of the
whole cake. -/
def CorrectEF (P : Protocol n) : Prop :=
  ∀ v A q, Exec v P A q → ∃ alloc : Allocation n, alloc.piece = A ∧ EnvyFree v alloc

/-- Cut-and-choose is correct, so `CorrectEF` is satisfiable and the lower bound is not
vacuous. -/
theorem cutAndChooseRW_correctEF : CorrectEF cutAndChooseRW :=
  fun v A q h => (cutAndChooseRW_correct v A q h).2

/-- Replacing one valuation while keeping its transcript answers preserves that agent's
envy inequalities for the output. -/
lemma CorrectEF.noEnvy_of_agrees {P : Protocol n} (hP : CorrectEF P)
    {v : Fin n → Valuation} {A : Fin n → Set ℝ} {tr : List (Fin n × ℝ × ℝ)}
    (h : ExecT v P A tr) (i j : Fin n) (w : Valuation)
    (hw : ∀ e ∈ tr, e.1 = i → w.μ (Icc e.2.1 e.2.2) = (v i).μ (Icc e.2.1 e.2.2)) :
    w.μ (A j) ≤ w.μ (A i) := by
  let updated := Function.update v i w
  have hrun : ExecT updated P A tr := by
    refine h.transfer fun e he => ?_
    by_cases hi : e.1 = i
    · simpa [updated, hi] using hw e he hi
    · simp [updated, hi]
  obtain ⟨alloc, halloc, hEF⟩ := hP updated A _ hrun.toExec
  simpa [updated, halloc] using hEF i j

/-- Moving the mass of a region into a different piece forces the indicated comparison between
the remaining masses. -/
lemma massMover_noEnvy {P : Protocol n} (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr) (i j : Fin n)
    {J E : Set ℝ} (hJ : MeasurableSet J) (hJc : J ⊆ cake) (hE : MeasurableSet E)
    (hEJ : E ⊆ J) (hE0 : volume E ≠ 0) (hEj : E ⊆ A j) (hEi : Disjoint (A i) E)
    (hquery : ∀ e ∈ tr, e.1 = i → J ⊆ Icc e.2.1 e.2.2 ∨ Disjoint J (Icc e.2.1 e.2.2)) :
    volume (A j ∩ (cake \ J)) + volume J ≤ volume (A i ∩ (cake \ J)) := by
  have hen := hP.noEnvy_of_agrees h i j (massMover J E hJ hJc hE hEJ hE0)
    (fun e he hi => massMover_agree _ _ hJ hJc hE hEJ hE0 _ (hquery e he hi))
  change moveMass J E (A j) ≤ moveMass J E (A i) at hen
  rw [moveMass_apply _ _ hJ hE, moveMass_apply _ _ hJ hE,
    inter_eq_right.2 hEj, ENNReal.div_mul_cancel hE0 (volume_ne_top_of_subset_cake (hEJ.trans hJc)),
    Set.disjoint_iff_inter_eq_empty.1 hEi, measure_empty, mul_zero, add_zero] at hen
  exact hen

/-- A region larger than agent `i`'s piece has a positive part in some piece outside that
of `i`. -/
private lemma exists_pos_volume_outside {A : Fin n → Set ℝ} (hA : IsPartition cake A) (i : Fin n)
    {J : Set ℝ} (hJc : J ⊆ cake) (hlarge : volume (A i) < volume J) :
    ∃ j, 0 < volume ((J \ A i) ∩ A j) := by
  have hD : 0 < volume (J \ A i) := by
    by_contra hzero
    have hle : volume J ≤ volume (J \ A i) + volume (A i) :=
      (measure_mono fun x hx => by
        by_cases hxi : x ∈ A i
        · exact Or.inr hxi
        · exact Or.inl ⟨hx, hxi⟩).trans (measure_union_le _ _)
    rw [nonpos_iff_eq_zero.1 (not_lt.1 hzero), zero_add] at hle
    exact hlarge.not_ge hle
  by_contra hnone
  push Not at hnone
  have hzero : volume (⋃ j, (J \ A i) ∩ A j) = 0 :=
    measure_iUnion_null fun j => nonpos_iff_eq_zero.1 (hnone j)
  have hsub : J \ A i ⊆ ⋃ j, (J \ A i) ∩ A j := by
    intro y hy
    have hyc := hJc hy.1
    rw [← hA.2.2] at hyc
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyc
    exact mem_iUnion.2 ⟨j, hy, hj⟩
  exact hD.ne' (measure_mono_null hsub hzero)

/-- Any region whose mass can be moved without disturbing agent `i`'s answers cannot be
larger than her allocated piece. -/
lemma volume_region_le_piece {P : Protocol n} (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr)
    (hA : IsPartition cake A) (i : Fin n) {J : Set ℝ} (hJ : MeasurableSet J) (hJc : J ⊆ cake)
    (hquery : ∀ e ∈ tr, e.1 = i → J ⊆ Icc e.2.1 e.2.2 ∨ Disjoint J (Icc e.2.1 e.2.2)) :
    volume J ≤ volume (A i) := by
  by_contra hlarge
  obtain ⟨j, hj⟩ := exists_pos_volume_outside hA i hJc (lt_of_not_ge hlarge)
  let E := (J \ A i) ∩ A j
  have hEm : MeasurableSet E := (hJ.diff (hA.1 i)).inter (hA.1 j)
  have hEi : Disjoint (A i) E := Set.disjoint_left.2 fun _ hx hy => hy.1.2 hx
  have hen := massMover_noEnvy hP h i j hJ hJc hEm
    (fun _ hx => hx.1.1) hj.ne' inter_subset_right hEi hquery
  exact hlarge (le_add_self.trans (hen.trans (measure_mono inter_subset_left)))

/-- **Per-agent bound (Coacci, Lemma 13).** In a correct protocol's run against uniform answers,
agent i's piece has length at least `1/(m+1)`, where `m` is the number of distinct points in the
queries addressed to i. The redistribution argument uses the critical-piece idea of
Procaccia (2009), Lemma 3.4. -/
lemma agent_bound (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr)
    (hA : IsPartition cake A) (i : Fin n) :
    ENNReal.ofReal (1 / (((pts i tr).toFinset.card : ℝ) + 1)) ≤ uniform.μ (A i) := by
  obtain ⟨p, hp, hpg, hgap⟩ := exists_gap (pts i tr).toFinset _ le_rfl
  rw [uniform_apply, inter_eq_left.2 (hA.subset i), ← volume_open_gap p]
  refine volume_region_le_piece hP h hA i measurableSet_Ioo (open_gap_subset_cake hp hpg) ?_
  intro e he hei
  obtain ⟨ha, hb⟩ := mem_pts he hei
  exact open_gap_query_region (hgap _ (List.mem_toFinset.2 ha)) (hgap _ (List.mem_toFinset.2 hb))

/-- **Theorem (Procaccia 2009, Ω(n²) lower bound for envy-free cake cutting).**
If P is a correct envy-free Robertson–Webb protocol for n agents, then every run of P against
agents with uniform valuations uses q queries with n² ≤ 2q + n, that is, q ≥ n(n-1)/2. -/
theorem procaccia_lower_bound (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ} {q : ℕ}
    (h : Exec (fun _ => uniform) P A q) : n * n ≤ 2 * q + n := by
  obtain ⟨tr, htr, rfl⟩ := h.exists_trace
  obtain ⟨alloc, halloc, -⟩ := hP _ A _ h
  have hA : IsPartition cake A := halloc ▸ alloc.isPartition
  have hb : ∀ i, 1 / (2 * (cnt i tr : ℝ) + 1) ≤ (uniform.μ (A i)).toReal := by
    intro i
    have h1 := agent_bound P hP htr hA i
    have hcard : ((pts i tr).toFinset.card : ℝ) ≤ 2 * cnt i tr := by
      have := List.toFinset_card_le (pts i tr)
      rw [length_pts] at this
      exact_mod_cast this
    calc 1 / (2 * (cnt i tr : ℝ) + 1) ≤ 1 / (((pts i tr).toFinset.card : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ (uniform.μ (A i)).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1
  have hsum : ∑ i, (uniform.μ (A i)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    have := sum_piece_eq_one uniform alloc
    rw [halloc] at this
    rw [this, ENNReal.toReal_one]
  have hAMHM := sq_le_sum_of_sum_inv_le_one (fun i => 2 * (cnt i tr : ℝ) + 1)
    (fun i => by positivity) ((Finset.sum_le_sum fun i _ => hb i).trans hsum.le)
  have hs : ∑ i, (2 * (cnt i tr : ℝ) + 1) = 2 * tr.length + n := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_cnt tr]
    push_cast
    simp
  rw [hs] at hAMHM
  have : ((n * n : ℕ) : ℝ) ≤ ((2 * tr.length + n : ℕ) : ℝ) := by push_cast; nlinarith
  exact_mod_cast this

/-- The same bound in the form q ≥ n(n-1)/2. -/
theorem procaccia_lower_bound' (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ} {q : ℕ}
    (h : Exec (fun _ => uniform) P A q) : n * (n - 1) ≤ 2 * q := by
  have := procaccia_lower_bound P hP h
  rw [Nat.mul_sub_one]
  omega

/-- **Existence form.** If, in addition, P always terminates (every profile has a run), then
some valuation profile has a run that needs at least n(n-1)/2 queries. -/
theorem procaccia_lower_bound_exists (P : Protocol n) (hP : CorrectEF P)
    (hT : ∀ v, ∃ A q, Exec v P A q) :
    ∃ (v : Fin n → Valuation) (A : Fin n → Set ℝ) (q : ℕ), Exec v P A q ∧ n * (n - 1) ≤ 2 * q := by
  obtain ⟨A, q, h⟩ := hT fun _ => uniform
  exact ⟨_, A, q, h, procaccia_lower_bound' P hP h⟩

end Cake
