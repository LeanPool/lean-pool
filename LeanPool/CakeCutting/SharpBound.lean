/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.LowerBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
# A sharper quadratic lower bound: every agent must be queried at least ⌊n/2⌋ times

Against uniform answers, envy-freeness forces the following (this is the "boundary" form of
Procaccia's argument; cf. the overview of Aziz et al., *Tight Deterministic Bounds for Exact
Envy-Free Cake Cutting*, 2026, §1 and Lemma 4.2):

1. All pieces have the same length, since the uniform profile is itself a legal input.
2. If an open interval J contains none of agent i's query points, then at most one piece meets J
   in positive length. Otherwise the adversary moves the value of J onto another agent's
   part of J, and i envies that agent.
3. So agent i's query points cut (0,1) into at least n cells, so she has at least n-1 distinct
   interior query points, and each query contributes at most 2 points. Hence she was asked at
   least ⌈(n-1)/2⌉ = ⌊n/2⌋ queries, and the run has at least n·⌊n/2⌋ queries in total.

For n = 2 this gives 2, which cut-and-choose attains, so the exact RW query complexity of
envy-free cake cutting for two agents is 2.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cake

variable {n : ℕ}

/-- Envy-freeness under the uniform profile forces pieces of equal length. -/
lemma equal_lengths (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr) (j k : Fin n) :
    volume (A j) = volume (A k) := by
  obtain ⟨alloc, halloc, hEF⟩ := hP _ A _ h.toExec
  have hsub : ∀ l, A l ⊆ cake := fun l => halloc ▸ alloc.subset l
  have hu : ∀ l, uniform.μ (A l) = volume (A l) := fun l => by
    rw [uniform_apply, inter_eq_left.2 (hsub l)]
  have h1 := hEF j k
  have h2 := hEF k j
  rw [halloc, hu, hu] at h1 h2
  exact le_antisymm h2 h1

/-- **Key lemma.** If J = (p, p+g) ⊆ [0,1] contains no query point of agent i, and some other
agent k ≠ i owns a positive-length part of J, then k owns at least length(J) + length(J ∩ A i)
of J. In particular she owns J entirely, up to a null set. -/
lemma gap_owned (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr)
    (hA : IsPartition cake A) (i k : Fin n) (hki : k ≠ i) (p g : ℝ) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hpg : p + g ≤ 1) (hgap : ∀ x ∈ pts i tr, x ∉ Ioo p (p + g))
    (hpos : 0 < volume (Ioo p (p + g) ∩ A k)) :
    ENNReal.ofReal g + volume (Ioo p (p + g) ∩ A i) ≤ volume (Ioo p (p + g) ∩ A k) := by
  set J := Ioo p (p + g) with hJdef
  set E := J ∩ A k with hEdef
  have hEm : MeasurableSet E := measurableSet_Ioo.inter (hA.1 k)
  have hEJ : E ⊆ J := inter_subset_left
  have hE0 : volume E ≠ 0 := hpos.ne'
  have hET : volume E ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [hJdef, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hEJ)
  have hEi : A i ∩ E = ∅ := eq_empty_of_forall_notMem fun x hx =>
    Set.disjoint_left.1 (hA.2.1 hki) hx.2.2 hx.1
  let w := adversaryVal p g E hp hg hpg hEm hEJ hE0
  let v' : Fin n → Valuation := Function.update (fun _ => uniform) i w
  have hrun : ExecT v' P A tr := by
    refine h.transfer fun e he => ?_
    by_cases hei : e.1 = i
    · obtain ⟨h1, h2⟩ := mem_pts he hei
      have : v' e.1 = w := by rw [hei]; simp [v']
      rw [this]
      exact adversaryVal_agree p g E hp hg hpg hEm hEJ hE0 _ _ (hgap _ h1) (hgap _ h2)
    · have : v' e.1 = uniform := by simp [v', hei]
      rw [this]
  obtain ⟨alloc, halloc, hEF⟩ := hP v' A _ hrun.toExec
  have henvy := hEF i k
  rw [halloc] at henvy
  have henvy' : w.μ (A k) ≤ w.μ (A i) := by simpa [v'] using henvy
  have hwk : w.μ (A k) = volume (A k ∩ (cake \ J)) + ENNReal.ofReal g := by
    change moveValue _ _ _ _ = _
    rw [moveValue_apply _ _ _ measurableSet_Ioo hEm, inter_eq_right.2 inter_subset_right,
      ENNReal.div_mul_cancel hE0 hET]
  have hwi : w.μ (A i) = volume (A i ∩ (cake \ J)) := by
    change moveValue _ _ _ _ = _
    rw [moveValue_apply _ _ _ measurableSet_Ioo hEm, hEi, measure_empty, mul_zero, add_zero]
  rw [hwk, hwi] at henvy'
  -- split each piece into its parts outside and inside J
  have hsplit : ∀ l, volume (A l ∩ (cake \ J)) + volume (J ∩ A l) = volume (A l) := by
    intro l
    have hsub : A l ⊆ cake := hA.subset l
    have : A l ∩ (cake \ J) = A l \ J := by
      ext x; constructor
      · rintro ⟨hx, -, hxJ⟩; exact ⟨hx, hxJ⟩
      · rintro ⟨hx, hxJ⟩; exact ⟨hx, hsub hx, hxJ⟩
    rw [this, inter_comm, measure_sdiff_add_inter _ measurableSet_Ioo]
  have heq := equal_lengths P hP h k i
  have hkT : volume (A k) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [cake]) (measure_mono (hA.subset k))
  apply (ENNReal.add_le_add_iff_left hkT).1
  calc volume (A k) + (ENNReal.ofReal g + volume (J ∩ A i))
      = (volume (A k ∩ (cake \ J)) + ENNReal.ofReal g) + (volume (J ∩ A k) + volume (J ∩ A i)) := by
        rw [← hsplit k]; ring
    _ ≤ volume (A i ∩ (cake \ J)) + (volume (J ∩ A k) + volume (J ∩ A i)) := by gcongr
    _ = volume (A i) + volume (J ∩ A k) := by rw [← hsplit i]; ring
    _ = volume (A k) + volume (J ∩ A k) := by rw [heq]

/-- **One owner per gap.** An open interval free of agent i's query points meets at most one
piece in positive length. -/
lemma gap_one_owner (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr)
    (hA : IsPartition cake A) (i : Fin n) (p g : ℝ) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hpg : p + g ≤ 1) (hgap : ∀ x ∈ pts i tr, x ∉ Ioo p (p + g)) (j k : Fin n) (hjk : j ≠ k)
    (hj : 0 < volume (Ioo p (p + g) ∩ A j)) (hk : 0 < volume (Ioo p (p + g) ∩ A k)) : False := by
  -- one of j, k differs from i; call it k' and the other one j'
  obtain ⟨j', k', hj', hk', hjk', hki⟩ : ∃ j' k', 0 < volume (Ioo p (p + g) ∩ A j') ∧
      0 < volume (Ioo p (p + g) ∩ A k') ∧ j' ≠ k' ∧ k' ≠ i := by
    by_cases hki : k = i
    · exact ⟨k, j, hk, hj, hjk.symm, fun h => hjk (h.trans hki.symm)⟩
    · exact ⟨j, k, hj, hk, hjk, hki⟩
  have hown := gap_owned P hP h hA i k' hki p g hp hg hpg hgap hk'
  have hvJ : volume (Ioo p (p + g)) = ENNReal.ofReal g := by
    rw [Real.volume_Ioo, add_sub_cancel_left]
  have hdisj : volume (Ioo p (p + g) ∩ A j') + volume (Ioo p (p + g) ∩ A k') ≤
      volume (Ioo p (p + g)) := by
    rw [← measure_union _ (measurableSet_Ioo.inter (hA.1 k'))]
    · exact measure_mono (union_subset inter_subset_left inter_subset_left)
    · exact (hA.2.1 hjk').mono inter_subset_right inter_subset_right
  have hfin : ENNReal.ofReal g ≠ ⊤ := ENNReal.ofReal_ne_top
  have : volume (Ioo p (p + g) ∩ A j') + ENNReal.ofReal g ≤ 0 + ENNReal.ofReal g := by
    calc volume (Ioo p (p + g) ∩ A j') + ENNReal.ofReal g
        ≤ volume (Ioo p (p + g) ∩ A j') + volume (Ioo p (p + g) ∩ A k') := by
          gcongr; exact le_add_right le_rfl |>.trans hown
      _ ≤ ENNReal.ofReal g := hvJ ▸ hdisj
      _ = 0 + ENNReal.ofReal g := (zero_add _).symm
  have := (ENNReal.add_le_add_iff_right hfin).1 this
  exact absurd (le_antisymm this bot_le) hj'.ne'

/-- **Counting cells.** Suppose the pieces of a partition of the cake all have positive length,
and every open interval avoiding the finite set S meets at most one piece in positive length.
Then S cuts (0,1) into at least n cells, so S has at least n - 1 points. -/
lemma cells_count (S : Finset ℝ) (A : Fin n → Set ℝ) (hA : IsPartition cake A)
    (hpos : ∀ j, 0 < volume (A j))
    (hone : ∀ p g : ℝ, 0 ≤ p → 0 ≤ g → p + g ≤ 1 → (∀ x ∈ S, x ∉ Ioo p (p + g)) →
      ∀ j k, j ≠ k → 0 < volume (Ioo p (p + g) ∩ A j) → 0 < volume (Ioo p (p + g) ∩ A k) →
        False) :
    n ≤ S.card + 1 := by
  classical
  set T := insert (1 : ℝ) (S.filter fun x => 0 < x ∧ x < 1) with hTdef
  have hTcard : T.card ≤ S.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_filter_le _ _) 1)
  have hT : ∀ s ∈ T, 0 < s ∧ s ≤ 1 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · norm_num
    · have := (Finset.mem_filter.1 hs).2; exact ⟨this.1, this.2.le⟩
  have hne : ∀ j, (T.filter fun s => 0 < volume (A j ∩ Iio s)).Nonempty := by
    intro j
    refine ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, ?_⟩⟩
    have hsub : A j ⊆ (A j ∩ Iio 1) ∪ {1} := by
      intro x hx
      rcases (hA.subset j hx).2.lt_or_eq with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    have := (measure_mono hsub).trans (measure_union_le (μ := volume) (A j ∩ Iio 1) {1})
    rw [Real.volume_singleton, add_zero] at this
    exact (hpos j).trans_le this
  let u : Fin n → ℝ := fun j => (T.filter fun s => 0 < volume (A j ∩ Iio s)).min' (hne j)
  have hu_mem : ∀ j, u j ∈ T ∧ 0 < volume (A j ∩ Iio (u j)) := fun j =>
    Finset.mem_filter.1 (Finset.min'_mem _ (hne j))
  have hu_min : ∀ j t, t ∈ T → 0 < volume (A j ∩ Iio t) → u j ≤ t := fun j t ht hpos =>
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ht, hpos⟩)
  have hinj : Set.InjOn u (Finset.univ : Finset (Fin n)) := by
    intro j _ k _ hjk
    by_contra hne'
    set s := u j with hsdef
    have hs0 := hT s (hu_mem j).1
    set Pf := (insert (0 : ℝ) T).filter (· < s) with hPf
    have hPne : Pf.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hs0.1⟩⟩
    set p := Pf.max' hPne with hpdef
    have hpmem := Finset.mem_filter.1 (Finset.max'_mem Pf hPne)
    rw [← hpdef] at hpmem
    have hps : p < s := hpmem.2
    have hp0 : 0 ≤ p := by
      rcases Finset.mem_insert.1 hpmem.1 with h | h
      · rw [h]
      · exact (hT p h).1.le
    -- every piece whose first threshold is s owns a positive part of (p, s)
    have hpart : ∀ l, u l = s → 0 < volume (A l ∩ Ioo p s) := by
      intro l hl
      have hlow : volume (A l ∩ Iio p) = 0 := by
        by_contra hlow
        rcases Finset.mem_insert.1 hpmem.1 with h | h
        · apply hlow
          rw [h]
          apply measure_mono_null _ measure_empty
          intro x hx
          exact absurd (hA.subset l hx.1).1 (not_le.2 hx.2)
        · have := hu_min l p h (pos_iff_ne_zero.2 hlow)
          rw [hl] at this
          exact absurd hps (not_lt.2 this)
      have hsub : A l ∩ Iio s ⊆ (A l ∩ Iio p) ∪ ({p} ∪ (A l ∩ Ioo p s)) := by
        intro x ⟨hx, hxs⟩
        rcases lt_trichotomy x p with h | h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hx, h, hxs⟩)
      have : volume (A l ∩ Iio s) ≤
          volume (A l ∩ Iio p) + (volume ({p} : Set ℝ) + volume (A l ∩ Ioo p s)) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (by gcongr; exact measure_union_le _ _))
      rw [hlow, Real.volume_singleton, zero_add, zero_add] at this
      have h2 := (hu_mem l).2
      rw [hl] at h2
      exact h2.trans_le this
    have hps' : p + (s - p) = s := by ring
    apply hone p (s - p) hp0 (by linarith) (by rw [hps']; exact hs0.2) _ j k hne'
    · rw [hps', inter_comm]; exact hpart j rfl
    · rw [hps', inter_comm]; exact hpart k hjk.symm
    · intro x hx hxI
      rw [hps'] at hxI
      have hxT : x ∈ T := Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨hx, by linarith [hxI.1], by linarith [hxI.2, hs0.2]⟩)
      have hxP : x ∈ Pf := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hxT, hxI.2⟩
      exact absurd (Finset.le_max' Pf x hxP) (not_le.2 hxI.1)
  have := Finset.card_le_card_of_injOn u (fun j _ => (hu_mem j).1) hinj
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **Per-agent bound.** In every run of a correct envy-free protocol against uniform answers,
every agent is asked at least ⌊n/2⌋ queries (she needs n - 1 distinct boundary points, and
each query yields at most 2). -/
theorem each_agent_queried (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ}
    {tr : List (Fin n × ℝ × ℝ)} (h : ExecT (fun _ => uniform) P A tr) (i : Fin n) :
    n ≤ 2 * cnt i tr + 1 := by
  obtain ⟨alloc, halloc, -⟩ := hP _ A _ h.toExec
  have hA : IsPartition cake A := halloc ▸ alloc.isPartition
  have hu : ∀ l, uniform.μ (A l) = volume (A l) := fun l => by
    rw [uniform_apply, inter_eq_left.2 (hA.subset l)]
  have hpos : ∀ j, 0 < volume (A j) := by
    intro j
    by_contra h0
    have h0' : volume (A j) = 0 := le_antisymm (not_lt.1 h0) bot_le
    have hsum := sum_piece_eq_one uniform alloc
    rw [halloc] at hsum
    simp only [hu, equal_lengths P hP h _ j, h0', Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  have hcells := cells_count (pts i tr).toFinset A hA hpos
    (fun p g hp hg hpg hgap j k hjk hj hk =>
      gap_one_owner P hP h hA i p g hp hg hpg
        (fun x hx => hgap x (List.mem_toFinset.2 hx)) j k hjk hj hk)
  have := List.toFinset_card_le (pts i tr)
  rw [length_pts] at this
  omega

/-- **Theorem (sharp quadratic lower bound).** Every run of a correct envy-free RW protocol
against agents with uniform valuations uses at least n·⌊n/2⌋ queries. -/
theorem sharp_lower_bound (P : Protocol n) (hP : CorrectEF P) {A : Fin n → Set ℝ} {q : ℕ}
    (h : Exec (fun _ => uniform) P A q) : n * (n / 2) ≤ q := by
  obtain ⟨tr, htr, rfl⟩ := h.exists_trace
  have hi : ∀ i, n / 2 ≤ cnt i tr := fun i => by
    have := each_agent_queried P hP htr i; omega
  calc n * (n / 2) = ∑ _i : Fin n, n / 2 := by simp
    _ ≤ ∑ i, cnt i tr := Finset.sum_le_sum fun i _ => hi i
    _ = tr.length := sum_cnt tr

/-- Existence form: a correct protocol that always terminates needs n·⌊n/2⌋ queries on some
input. -/
theorem sharp_lower_bound_exists (P : Protocol n) (hP : CorrectEF P)
    (hT : ∀ v, ∃ A q, Exec v P A q) :
    ∃ (v : Fin n → Valuation) (A : Fin n → Set ℝ) (q : ℕ), Exec v P A q ∧ n * (n / 2) ≤ q := by
  obtain ⟨A, q, h⟩ := hT fun _ => uniform
  exact ⟨_, A, q, h, sharp_lower_bound P hP h⟩

/-- **Exact query complexity for two agents is 2.** Every correct envy-free RW protocol for two
agents uses at least 2 queries on uniform agents. Cut-and-choose is correct, always runs, and
every run uses exactly 2 queries. -/
theorem two_agents_exact :
    (∀ P : Protocol 2, CorrectEF P → ∀ A q, Exec (fun _ => uniform) P A q → 2 ≤ q) ∧
    CorrectEF cutAndChooseRW ∧ (∀ v, ∃ A q, Exec v cutAndChooseRW A q) ∧
    (∀ v A q, Exec v cutAndChooseRW A q → q = 2) :=
  ⟨fun P hP A q h => by simpa using sharp_lower_bound P hP h, cutAndChooseRW_correctEF,
    cutAndChooseRW_runs, fun v A q h => (cutAndChooseRW_correct v A q h).1⟩

end Cake
