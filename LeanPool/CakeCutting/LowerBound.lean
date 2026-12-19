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

/-- Like `Exec`, but records the transcript: for each query, the agent asked and the two
endpoints of the interval involved: [a,b] for Eval(i,a,b), or [a,y] for Cut(i,a,α) answered
with y. -/
inductive ExecT {n : ℕ} (v : Fin n → Valuation) :
    Protocol n → (Fin n → Set ℝ) → List (Fin n × ℝ × ℝ) → Prop
  | done (A : Fin n → Set ℝ) : ExecT v (.done A) A []
  | eval (i : Fin n) (a b : ℝ) (k : ℝ≥0∞ → Protocol n) (A : Fin n → Set ℝ)
      (tr : List (Fin n × ℝ × ℝ)) :
      ExecT v (k ((v i).μ (Icc a b))) A tr → ExecT v (.eval i a b k) A ((i, a, b) :: tr)
  | cut (i : Fin n) (a : ℝ) (α : ℝ≥0∞) (k : ℝ → Protocol n) (y : ℝ) (A : Fin n → Set ℝ)
      (tr : List (Fin n × ℝ × ℝ)) : y ∈ cake → a ≤ y → (v i).μ (Icc a y) = α →
      ExecT v (k y) A tr → ExecT v (.cut i a α k) A ((i, a, y) :: tr)

variable {n : ℕ}

lemma Exec.exists_trace {v : Fin n → Valuation} {P : Protocol n} {A : Fin n → Set ℝ} {q : ℕ}
    (h : Exec v P A q) : ∃ tr, ExecT v P A tr ∧ tr.length = q := by
  induction h with
  | done A => exact ⟨[], .done A, rfl⟩
  | eval i a b k A q _ ih =>
    obtain ⟨tr, h, hl⟩ := ih
    exact ⟨_, .eval i a b k A tr h, by simp [hl]⟩
  | cut i a α k y A q hy hay hv _ ih =>
    obtain ⟨tr, h, hl⟩ := ih
    exact ⟨_, .cut i a α k y A tr hy hay hv h, by simp [hl]⟩

lemma ExecT.toExec {v : Fin n → Valuation} {P : Protocol n} {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT v P A tr) : Exec v P A tr.length := by
  induction h with
  | done A => exact .done A
  | eval i a b k A tr _ ih => exact .eval i a b k A _ ih
  | cut i a α k y A tr hy hay hv _ ih => exact .cut i a α k y A _ hy hay hv ih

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

/-- The adversary's valuation: length outside J, and on J the whole value length(J) = g is
moved onto the set E ⊆ J. -/
noncomputable def moveValue (J E : Set ℝ) (g : ℝ) : Measure ℝ :=
  volume.restrict (cake \ J) + (ENNReal.ofReal g / volume E) • volume.restrict E

lemma moveValue_apply (J E : Set ℝ) (g : ℝ) (hJ : MeasurableSet J) (hE : MeasurableSet E)
    (s : Set ℝ) : moveValue J E g s =
      volume (s ∩ (cake \ J)) + ENNReal.ofReal g / volume E * volume (s ∩ E) := by
  simp only [moveValue, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_cake.diff hJ), Measure.restrict_apply' hE]

/-- The adversary's valuation is a legitimate valuation, provided J = (p, p+g) ⊆ [0,1] and
E ⊆ J has positive length. -/
noncomputable def adversaryVal (p g : ℝ) (E : Set ℝ) (hp : 0 ≤ p) (_hg : 0 ≤ g) (hpg : p + g ≤ 1)
    (hE : MeasurableSet E) (hEJ : E ⊆ Ioo p (p + g)) (hE0 : volume E ≠ 0) : Valuation where
  μ := moveValue (Ioo p (p + g)) E g
  isProb := by
    have hJc : Ioo p (p + g) ⊆ cake := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hET : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hEJ)
    constructor
    rw [moveValue_apply _ _ _ measurableSet_Ioo hE, univ_inter, univ_inter,
      ENNReal.div_mul_cancel hE0 hET]
    have h1 : volume (cake \ Ioo p (p + g)) + volume (Ioo p (p + g)) = volume cake := by
      rw [← measure_union disjoint_sdiff_left measurableSet_Ioo, sdiff_union_of_subset hJc]
    rw [Real.volume_Ioo, add_sub_cancel_left] at h1
    rw [h1]; simp [cake]
  noAtoms := ⟨fun x => by
    rw [moveValue_apply _ _ _ measurableSet_Ioo hE,
      measure_mono_null inter_subset_left (Real.volume_singleton),
      measure_mono_null inter_subset_left (Real.volume_singleton), mul_zero, add_zero]⟩
  cake_eq_one := by
    have hJc : Ioo p (p + g) ⊆ cake := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hET : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hEJ)
    rw [moveValue_apply _ _ _ measurableSet_Ioo hE, inter_eq_right.2 sdiff_subset,
      inter_eq_right.2 (hEJ.trans hJc), ENNReal.div_mul_cancel hE0 hET]
    have h1 : volume (cake \ Ioo p (p + g)) + volume (Ioo p (p + g)) = volume cake := by
      rw [← measure_union disjoint_sdiff_left measurableSet_Ioo, sdiff_union_of_subset hJc]
    rw [Real.volume_Ioo, add_sub_cancel_left] at h1
    rw [h1]; simp [cake]

lemma uniform_apply (s : Set ℝ) : uniform.μ s = volume (s ∩ cake) := by
  simp only [uniform, Measure.restrict_apply' measurableSet_cake]

/-- **Consistency.** On every interval [a,b] whose endpoints avoid the open gap J, the
adversary's valuation agrees with the uniform one. So it is consistent with every answer
given to agent i. -/
lemma adversaryVal_agree (p g : ℝ) (E : Set ℝ) (hp : 0 ≤ p) (hg : 0 ≤ g) (hpg : p + g ≤ 1)
    (hE : MeasurableSet E) (hEJ : E ⊆ Ioo p (p + g)) (hE0 : volume E ≠ 0) (a b : ℝ)
    (ha : a ∉ Ioo p (p + g)) (hb : b ∉ Ioo p (p + g)) :
    (adversaryVal p g E hp hg hpg hE hEJ hE0).μ (Icc a b) = uniform.μ (Icc a b) := by
  have hJc : Ioo p (p + g) ⊆ cake := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hET : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hEJ)
  change moveValue _ _ _ _ = _
  rw [moveValue_apply _ _ _ measurableSet_Ioo hE, uniform_apply]
  simp only [mem_Ioo, not_and_or, not_lt] at ha hb
  by_cases hin : a ≤ p ∧ p + g ≤ b
  · -- the gap lies inside [a,b]
    have hJab : Ioo p (p + g) ⊆ Icc a b ∩ cake :=
      fun x hx => ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hJc hx⟩
    rw [inter_eq_right.2 (hEJ.trans fun x hx => (hJab hx).1), ENNReal.div_mul_cancel hE0 hET,
      ← inter_sdiff_assoc]
    have hv : volume (Ioo p (p + g)) = ENNReal.ofReal g := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
    rw [← hv, ← measure_union disjoint_sdiff_left measurableSet_Ioo, sdiff_union_of_subset hJab]
  · -- the gap is disjoint from [a,b]
    have hdisj : ∀ x ∈ Icc a b, x ∉ Ioo p (p + g) := by
      intro x hx hxJ
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · linarith [hx.2, hxJ.1]
      · exact hin ⟨ha, hb⟩
      · linarith [hx.1, hxJ.2]
      · linarith [hx.1, hxJ.2]
    have h1 : Icc a b ∩ E = ∅ := eq_empty_of_forall_notMem fun x hx => hdisj x hx.1 (hEJ hx.2)
    have h2 : Icc a b ∩ (cake \ Ioo p (p + g)) = Icc a b ∩ cake := by
      ext x; constructor
      · rintro ⟨h, hc, -⟩; exact ⟨h, hc⟩
      · rintro ⟨h, hc⟩; exact ⟨h, hc, hdisj x h⟩
    rw [h1, h2, measure_empty, mul_zero, add_zero]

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

/-- **Per-agent bound (Lemma 3.4 in Procaccia's paper, specialised to the uniform adversary).**
In a correct protocol's run against uniform answers, agent i's piece has length at least
1/(m+1), where m is the number of distinct points in the queries addressed to i. -/
lemma agent_bound (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr)
    (hA : IsPartition cake A) (i : Fin n) :
    ENNReal.ofReal (1 / (((pts i tr).toFinset.card : ℝ) + 1)) ≤ uniform.μ (A i) := by
  obtain ⟨p, hp, hpg, hgap⟩ := exists_gap (pts i tr).toFinset _ le_rfl
  set g : ℝ := 1 / (((pts i tr).toFinset.card : ℝ) + 1) with hgdef
  have hg : 0 ≤ g := by positivity
  by_contra hlt
  push Not at hlt
  have hJc : Ioo p (p + g) ⊆ cake := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hvJ : volume (Ioo p (p + g)) = ENNReal.ofReal g := by
    rw [Real.volume_Ioo, add_sub_cancel_left]
  have hAi : uniform.μ (A i) = volume (A i) := by
    rw [uniform_apply, inter_eq_left.2 (hA.subset i)]
  rw [hAi] at hlt
  -- the part of the gap not owned by i has positive length
  have hD : 0 < volume (Ioo p (p + g) \ A i) := by
    by_contra h0
    push Not at h0
    have hle : volume (Ioo p (p + g)) ≤ volume (Ioo p (p + g) \ A i) + volume (A i) :=
      (measure_mono fun x hx => by
        by_cases hxi : x ∈ A i
        · exact Or.inr hxi
        · exact Or.inl ⟨hx, hxi⟩).trans (measure_union_le _ _)
    rw [hvJ, le_antisymm h0 bot_le, zero_add] at hle
    exact absurd hle (not_le.2 hlt)
  -- some other agent j owns a positive-length part E of it
  obtain ⟨j, hj⟩ : ∃ j, 0 < volume ((Ioo p (p + g) \ A i) ∩ A j) := by
    by_contra hall
    push Not at hall
    have h0 : volume (⋃ j, (Ioo p (p + g) \ A i) ∩ A j) = 0 :=
      measure_iUnion_null fun j => le_antisymm (hall j) bot_le
    have hsub : Ioo p (p + g) \ A i ⊆ ⋃ j, (Ioo p (p + g) \ A i) ∩ A j := by
      intro x hx
      have hxc := hJc hx.1
      rw [← hA.2.2] at hxc
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxc
      exact mem_iUnion.2 ⟨j, hx, hj⟩
    exact absurd (measure_mono_null hsub h0) hD.ne'
  set E := (Ioo p (p + g) \ A i) ∩ A j with hEdef
  have hEm : MeasurableSet E := (measurableSet_Ioo.diff (hA.1 i)).inter (hA.1 j)
  have hEJ : E ⊆ Ioo p (p + g) := fun x hx => hx.1.1
  have hE0 : volume E ≠ 0 := hj.ne'
  have hET : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hEJ)
  have hEi : A i ∩ E = ∅ := eq_empty_of_forall_notMem fun x hx => hx.2.1.2 hx.1
  -- the adversary's alternative valuation for agent i
  let w := adversaryVal p g E hp hg hpg hEm hEJ hE0
  let v' : Fin n → Valuation := Function.update (fun _ => uniform) i w
  have hrun : ExecT v' P A tr := by
    refine h.transfer fun e he => ?_
    by_cases hei : e.1 = i
    · obtain ⟨h1, h2⟩ := mem_pts he hei
      have : v' e.1 = w := by rw [hei]; simp [v']
      rw [this]
      exact adversaryVal_agree p g E hp hg hpg hEm hEJ hE0 _ _
        (hgap _ (List.mem_toFinset.2 h1)) (hgap _ (List.mem_toFinset.2 h2))
    · have : v' e.1 = uniform := by simp [v', hei]
      rw [this]
  obtain ⟨alloc, halloc, hEF⟩ := hP v' A _ hrun.toExec
  have henvy := hEF i j
  rw [halloc] at henvy
  have henvy' : w.μ (A j) ≤ w.μ (A i) := by simpa [v'] using henvy
  have hwj : ENNReal.ofReal g ≤ w.μ (A j) := by
    change _ ≤ moveValue _ _ _ _
    rw [moveValue_apply _ _ _ measurableSet_Ioo hEm, inter_eq_right.2 inter_subset_right,
      ENNReal.div_mul_cancel hE0 hET]
    exact le_add_self
  have hwi : w.μ (A i) ≤ volume (A i) := by
    change moveValue _ _ _ _ ≤ _
    rw [moveValue_apply _ _ _ measurableSet_Ioo hEm, hEi, measure_empty, mul_zero, add_zero]
    exact measure_mono inter_subset_left
  exact absurd (hwj.trans (henvy'.trans hwi)) (not_le.2 hlt)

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
