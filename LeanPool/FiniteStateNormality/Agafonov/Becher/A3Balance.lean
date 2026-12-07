/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Weights
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineProbeScores
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SelectionRanks

/-!
# Local balance and convergence of state frequencies

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, J. Comput. System Sci. 103 (2019), Lemma 7.

State counts and letter-edge counts are on physical transition time.
Local balance identifies every empirical cluster law with a stationary
probability. A positive coordinate forces the run to visit a closed
class, and thereafter the unique law of that class is the only cluster
law.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators Matrix

namespace CompleteDriver

variable {a b : ℕ} {Q : Type}

open Classical in
private def observation (M : CompleteDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) (t : ℕ) : Q × (Fin a ⊕ Fin b) :=
  ((M.run x y t).state, M.readLabel x y (M.run x y t))

open Classical in
private theorem state_as_frequency (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (t : ℕ) :
    M.stateFrequency x y p t =
      Algthermo.frequency (fun i => (M.run x y i).state = p) t := rfl

open Classical in
private theorem edge_as_frequency (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (c : Fin a ⊕ Fin b) (t : ℕ) :
    M.edgeFrequency x y p c t =
      Algthermo.frequency (fun i => observation M x y i = (p,c)) t := by
  classical
  unfold edgeFrequency Algthermo.frequency
  apply congrArg (fun n : ℕ => (n : ℝ) / (t : ℝ))
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, observation, Prod.mk.injEq]

open Classical in
/-- The state count is the marginal of the letter-edge count. -/
theorem stateFrequency_eq_sum_edges (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (t : ℕ) :
    (∑ c : Fin a ⊕ Fin b, M.edgeFrequency x y p c t) =
      M.stateFrequency x y p t := by
  classical
  simp_rw [edge_as_frequency, state_as_frequency,
    Algthermo.event_frequency_eq_sum, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  apply congrArg (fun r : ℝ => r * (t : ℝ)⁻¹)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : (M.run x y i).state = p
  · simp [observation, hs]
  · simp [observation, hs]

open Classical in
private theorem readLabel_allowed (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (s : Cursors Q) :
    M.allowed s.state (M.readLabel x y s) := by
  cases h : M.table s.state <;> simp [allowed, readLabel, h]

open Classical in
private theorem target_allowed (M : CompleteDriver a b Q) (p q : Q)
    (c : Fin a ⊕ Fin b) (h : M.target p c = some q) : M.allowed p c := by
  cases ht : M.table p <;> cases c <;> simp_all [allowed, target]

open Classical in
private theorem run_target (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    M.target (M.run x y t).state (M.readLabel x y (M.run x y t)) =
      some (M.run x y (t+1)).state := by
  change M.target (M.run x y t).state (M.readLabel x y (M.run x y t)) =
    some (M.next x y (M.run x y t)).state
  cases h : M.table (M.run x y t).state <;> simp [target, readLabel, next, h]

open Classical in
private theorem edge_illegal_zero (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (c : Fin a ⊕ Fin b)
    (hc : ¬ M.allowed p c) (t : ℕ) :
    M.edgeFrequency x y p c t = 0 := by
  rw [edge_as_frequency, Algthermo.event_frequency_eq_sum]
  have hz : (∑ i ∈ Finset.range t,
      @ite ℝ (observation M x y i = (p,c)) (Classical.propDecidable _) 1 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    intro h
    have h' : (M.run x y i).state = p ∧
        M.readLabel x y (M.run x y i) = c := by
      simpa only [observation, Prod.mk.injEq] using h
    apply hc
    rw [← h'.1, ← h'.2]
    exact M.readLabel_allowed x y (M.run x y i)
  rw [hz, zero_div]

open Classical in
/-- Edge fairness implies local balance, including zero occupation
of states whose legal outgoing edges all have limit zero. -/
theorem edgeFair_localBalanced (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (he : M.EdgeFair x y) : M.LocalBalanced x y := by
  classical
  intro p c hc
  obtain ⟨L, hL⟩ := he p
  have ht (z : Fin a ⊕ Fin b) :
      Tendsto (M.edgeFrequency x y p z) atTop
        (𝓝 (if M.allowed p z then L else 0)) := by
    by_cases hz : M.allowed p z
    · rw [ite_eq_left hz]
      exact hL z hz
    · rw [ite_eq_right hz]
      exact tendsto_const_nhds.congr (fun n => (edge_illegal_zero M x y p z hz n).symm)
  have hsum := tendsto_finsetSum Finset.univ (fun z _ => ht z)
  have hlim : (∑ z : Fin a ⊕ Fin b, if M.allowed p z then L else 0) =
      (M.degree p : ℝ) * L := by
    cases h : M.table p <;> simp [allowed, degree, h, nsmul_eq_mul]
  rw [hlim] at hsum
  have hstate : Tendsto (M.stateFrequency x y p) atTop
      (𝓝 ((M.degree p : ℝ) * L)) :=
    hsum.congr (fun n => M.stateFrequency_eq_sum_edges x y p n)
  have hd : (M.degree p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (M.degree_pos ha hb p))
  have h := (hL c hc).sub (hstate.div_const (M.degree p : ℝ))
  have hval : L - ((M.degree p : ℝ) * L) / (M.degree p : ℝ) = 0 := by
    rw [mul_comm (M.degree p : ℝ) L, mul_div_assoc, div_self hd, mul_one, sub_self]
  rw [hval] at h
  exact h

open Classical in
/-- Frequency at which a read leaves the driver in the given state. -/
noncomputable def successorFrequency (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (q : Q) (t : ℕ) : ℝ :=
  Algthermo.frequency (fun i => (M.run x y (i+1)).state = q) t

open Classical in
/-- Incoming letter-edge mass counts the post-read state, including
the terminal boundary observation. -/
theorem incoming_eq_successor [Fintype Q] (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (q : Q) (t : ℕ) :
    (∑ p : Q, ∑ c : Fin a ⊕ Fin b,
      if M.target p c = some q then M.edgeFrequency x y p c t else 0) =
        successorFrequency M x y q t := by
  classical
  let score : Q × (Fin a ⊕ Fin b) → ℝ :=
    fun z => if M.target z.1 z.2 = some q then 1 else 0
  symm
  calc
    successorFrequency M x y q t =
        (∑ i ∈ Finset.range t, score (observation M x y i)) / (t : ℝ) := by
      unfold successorFrequency
      rw [Algthermo.event_frequency_eq_sum]
      apply congrArg (fun v : ℝ => v / (t : ℝ))
      apply Finset.sum_congr rfl
      intro i _
      simp [score, observation, run_target]
    _ = ∑ z : Q × (Fin a ⊕ Fin b),
          Algthermo.frequency (fun i => observation M x y i = z) t * score z :=
      Algthermo.affineEmpiricalScore_eq (observation M x y) score t
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro c _
      rw [← edge_as_frequency M x y p c t]
      by_cases h : M.target p c = some q <;> simp [score, h]

open Classical in
/-- The difference between incoming and outgoing state mass is
a boundary term tending to zero. -/
theorem successor_sub_state_tendsto (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (q : Q) :
    Tendsto (fun t => successorFrequency M x y q t - M.stateFrequency x y q t)
      atTop (𝓝 0) := by
  classical
  let I : ℕ → ℝ := fun i => if (M.run x y i).state = q then 1 else 0
  have hend (t : ℕ) :
      (∑ i ∈ Finset.range t, I (i+1)) + I 0 =
        (∑ i ∈ Finset.range t, I i) + I t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have he (t : ℕ) :
      successorFrequency M x y q t - M.stateFrequency x y q t =
        (I t - I 0) / (t : ℝ) := by
    unfold successorFrequency
    rw [state_as_frequency, Algthermo.event_frequency_eq_sum,
      Algthermo.event_frequency_eq_sum, ← sub_div]
    apply congrArg (fun r : ℝ => r / (t : ℝ))
    change (∑ i ∈ Finset.range t, I (i+1)) - (∑ i ∈ Finset.range t, I i) =
      I t - I 0
    linarith [hend t]
  apply squeeze_zero_norm' (Eventually.of_forall fun t => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have ht_abs : |(t : ℝ)| = (t : ℝ) := abs_of_nonneg (Nat.cast_nonneg t)
  rw [he, Real.norm_eq_abs, abs_div, ht_abs]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg t)
  have hI (i : ℕ) : 0 ≤ I i ∧ I i ≤ 1 := by
    by_cases h : (M.run x y i).state = q <;> simp [I, h]
  exact abs_le.mpr ⟨by linarith [(hI t).1, (hI 0).2],
    by linarith [(hI t).2, (hI 0).1]⟩

open Classical in
private theorem state_simplex [Fintype Q] (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) (ht : 0 < t) :
    (fun p => M.stateFrequency x y p t) ∈
      Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex Q := by
  classical
  constructor
  · intro p
    change 0 ≤ M.stateFrequency x y p t
    rw [state_as_frequency]
    exact (Algthermo.frequency_mem_unitInterval _ _).1
  · change (∑ p : Q, M.stateFrequency x y p t) = 1
    simp_rw [state_as_frequency, Algthermo.event_frequency_eq_sum, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_comm]
    simp [Nat.ne_of_gt ht]

open Classical in
/-- Every cofinal convergent subsequence of state frequencies under
local balance has a stationary probability as its limit. -/
theorem stationary_of_localBalanced_limit [Fintype Q] (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hB : M.LocalBalanced x y)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {π : Q → ℝ}
    (hπ : Tendsto (fun n p => M.stateFrequency x y p (f n)) atTop (𝓝 π)) :
    FiniteMarkov.IsStationary M.kernel π := by
  classical
  have hsimplex : π ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex Q := by
    apply (Agafonov.MatrixNormality.ClassifierMachine.isClosed_probabilitySimplex
      Q).mem_of_tendsto hπ
    filter_upwards [hf.eventually (eventually_ge_atTop (1 : ℕ))] with n hn
    exact state_simplex M x y (f n) (by omega)
  refine ⟨hsimplex, ?_⟩
  funext q
  let L : Q → (Fin a ⊕ Fin b) → ℝ := fun p c =>
    if M.allowed p c then π p / (M.degree p : ℝ) else 0
  have hL (p : Q) (c : Fin a ⊕ Fin b) :
      Tendsto (fun n => M.edgeFrequency x y p c (f n)) atTop (𝓝 (L p c)) := by
    by_cases hc : M.allowed p c
    · change Tendsto (fun n => M.edgeFrequency x y p c (f n)) atTop
        (𝓝 (if M.allowed p c then π p / (M.degree p : ℝ) else 0))
      rw [ite_eq_left hc]
      have h := ((hB p c hc).comp hf).add ((hπ.apply_nhds p).div_const (M.degree p : ℝ))
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using h
    · change Tendsto (fun n => M.edgeFrequency x y p c (f n)) atTop
        (𝓝 (if M.allowed p c then π p / (M.degree p : ℝ) else 0))
      rw [ite_eq_right hc]
      exact tendsto_const_nhds.congr (fun n => (edge_illegal_zero M x y p c hc (f n)).symm)
  have hterm (p : Q) (c : Fin a ⊕ Fin b) :
      Tendsto (fun n => if M.target p c = some q then M.edgeFrequency x y p c (f n) else 0)
        atTop (𝓝 (if M.target p c = some q then L p c else 0)) := by
    by_cases h : M.target p c = some q
    · simpa only [ite_eq_left h] using hL p c
    · simp only [ite_eq_right h]
      exact tendsto_const_nhds
  have hsum := tendsto_finsetSum Finset.univ (fun p _ =>
    tendsto_finsetSum Finset.univ (fun c _ => hterm p c))
  have he : (∑ p : Q, ∑ c : Fin a ⊕ Fin b,
      if M.target p c = some q then L p c else 0) = (π ᵥ* M.kernel) q := by
    change (∑ p : Q, ∑ c : Fin a ⊕ Fin b,
      if M.target p c = some q then L p c else 0) =
      ∑ p : Q, π p * M.kernel p q
    apply Finset.sum_congr rfl
    intro p _
    rw [kernel_letter_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : M.target p c = some q
    · simp [h, L, target_allowed M p q c h, div_eq_mul_inv]
    · simp [h]
  rw [he] at hsum
  have hnext : Tendsto (fun n => successorFrequency M x y q (f n))
      atTop (𝓝 ((π ᵥ* M.kernel) q)) :=
    hsum.congr (fun n => incoming_eq_successor M x y q (f n))
  have hdiff := hnext.sub (hπ.apply_nhds q)
  have hz := (M.successor_sub_state_tendsto x y q).comp hf
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hz)

open Classical in
private theorem run_stays_in_class (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) {C : Set Q} (hC : M.ClosedClass C)
    (T : ℕ) (hT : (M.run x y T).state ∈ C) :
    ∀ t ≥ T, (M.run x y t).state ∈ C := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => exact hT
  | succ d ih =>
    have hadj : M.Adj (M.run x y (T+d)).state (M.run x y ((T+d)+1)).state :=
      ⟨M.readLabel x y (M.run x y (T+d)), run_target M x y (T+d)⟩
    exact hC.2.2 _ ih _ hadj

open Classical in
private theorem positive_limit_visited (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (f : ℕ → ℕ) (l : ℝ)
    (hl : 0 < l)
    (h : Tendsto (fun n => M.stateFrequency x y p (f n)) atTop (𝓝 l)) :
    ∃ t, (M.run x y t).state = p := by
  by_contra hn
  have hz (t : ℕ) : M.stateFrequency x y p t = 0 := by
    unfold stateFrequency
    have hset : (Finset.range t).filter (fun i => (M.run x y i).state = p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hn ⟨i, (Finset.mem_filter.mp hi).2⟩
    simp [hset]
  have hzero : Tendsto (fun n => M.stateFrequency x y p (f n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (hz (f n)).symm)
  have he := tendsto_nhds_unique h hzero
  exact (ne_of_gt hl) he

open Classical in
private theorem state_outside_tendsto_zero (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (C : Set Q) (T : ℕ)
    (hT : ∀ t ≥ T, (M.run x y t).state ∈ C)
    (p : Q) (hp : p ∉ C) :
    Tendsto (M.stateFrequency x y p) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (Eventually.of_forall fun t => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ))
  unfold stateFrequency
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg t)
  have hsub : (Finset.range t).filter (fun i => (M.run x y i).state = p) ⊆
      Finset.range T := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra h
    have hmem := hT i (Nat.le_of_not_gt h)
    rw [(Finset.mem_filter.mp hi).2] at hmem
    exact hp hmem
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  exact_mod_cast hc

open Classical in
private theorem stationary_has_positive [Fintype Q] {P : Matrix Q Q ℝ}
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary P π) : ∃ p, 0 < π p := by
  have hs : 0 < ∑ p, π p := by rw [hπ.1.2]; norm_num
  obtain ⟨p, _, hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun p _ => hπ.1.1 p)).mp hs
  exact ⟨p, hp⟩

open Classical in
/-- Some closed class is visited and then retained forever. -/
theorem localBalanced_enters_class [Finite Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : M.LocalBalanced x y) :
    ∃ C : Set Q, M.ClosedClass C ∧ ∃ T, ∀ t ≥ T, (M.run x y t).state ∈ C := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨π, _, f, hf, hπ⟩ :=
    (Agafonov.MatrixNormality.ClassifierMachine.isCompact_probabilitySimplex Q).tendsto_subseq
    (fun n => state_simplex M x y (n+1) (Nat.succ_pos n))
  let g : ℕ → ℕ := fun n => f n + 1
  have hg : Tendsto g atTop atTop := (tendsto_add_atTop_nat 1).comp hf.tendsto_atTop
  have hlim : Tendsto (fun n p => M.stateFrequency x y p (g n)) atTop (𝓝 π) := hπ
  have hs := M.stationary_of_localBalanced_limit x y hB hg hlim
  obtain ⟨p, hp⟩ := stationary_has_positive hs
  obtain ⟨C, hC, r, hr, hpr⟩ := M.exists_reachable_closedClass p
  have hpos := M.stationary_pos_of_reaches ha hb π hs.1.1 hs.2 hp hpr
  obtain ⟨T, hT⟩ := positive_limit_visited M x y r g (π r) hpos (hlim.apply_nhds r)
  exact ⟨C, hC, T, run_stays_in_class M x y hC T (by rw [hT]; exact hr)⟩

open Classical in
private theorem cluster_componentLaw [Fintype Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : M.LocalBalanced x y) (C : Set Q) (hC : M.ClosedClass C)
    (T : ℕ) (hT : ∀ t ≥ T, (M.run x y t).state ∈ C)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {π : Q → ℝ}
    (hπ : Tendsto (fun n p => M.stateFrequency x y p (f n)) atTop (𝓝 π)) :
    M.ComponentLaw C π := by
  have hs := M.stationary_of_localBalanced_limit x y hB hf hπ
  have hout (p : Q) (hp : p ∉ C) : π p = 0 :=
    tendsto_nhds_unique (hπ.apply_nhds p)
      ((state_outside_tendsto_zero M x y C T hT p hp).comp hf)
  obtain ⟨p, hp⟩ := stationary_has_positive hs
  have hpC : p ∈ C := by
    by_contra hn
    rw [hout p hn] at hp
    exact lt_irrefl _ hp
  exact ⟨hs, fun q hq => M.stationary_pos_of_reaches ha hb π hs.1.1 hs.2 hp
    (hC.2.1 p hpC q hq), hout⟩

open Classical in
/-- Once the closed class is entered, compactness and uniqueness
give convergence at all cutoffs, not merely a chosen subsequence. -/
theorem localBalanced_class_tendsto [Fintype Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : M.LocalBalanced x y) (C : Set Q) (hC : M.ClosedClass C)
    (T : ℕ) (hT : ∀ t ≥ T, (M.run x y t).state ∈ C)
    (π : Q → ℝ) (hπ : M.ComponentLaw C π) :
    Tendsto (fun n p => M.stateFrequency x y p n) atTop (𝓝 π) := by
  classical
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, _, ms, hms, hρ⟩ :=
    (Agafonov.MatrixNormality.ClassifierMachine.isCompact_probabilitySimplex Q).tendsto_subseq
    (fun n => state_simplex M x y (ns n+1) (Nat.succ_pos (ns n)))
  let f : ℕ → ℕ := fun n => ns (ms n) + 1
  have hf : Tendsto f atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (hns.comp hms.tendsto_atTop)
  have hl : Tendsto (fun n p => M.stateFrequency x y p (f n)) atTop (𝓝 ρ) := hρ
  have hρlaw := cluster_componentLaw M ha hb x y hB C hC T hT hf hl
  have he := M.componentLaw_unique ha hb C hC ρ π hρlaw hπ
  exact ⟨ms, he ▸ hρ⟩

open Classical in
/-- Local balance supplies both notions of fairness on the reached
class. A previously visited state outside it cannot belong to
another closed class. -/
theorem localBalanced_fair [Fintype Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hB : M.LocalBalanced x y) :
    ∃ C : Set Q, M.ClosedClass C ∧
      (∃ T, ∀ t ≥ T, (M.run x y t).state ∈ C) ∧
      M.StateFair x y ∧ M.EdgeFair x y := by
  classical
  obtain ⟨C, hC, T, hT⟩ := M.localBalanced_enters_class ha hb x y hB
  obtain ⟨π, hπ⟩ := M.exists_componentWeight ha hb
  let ρ : Q → ℝ := fun p => if p ∈ C then π p else 0
  have hρ : M.ComponentLaw C ρ := hπ.1 C hC
  have hlim := M.localBalanced_class_tendsto ha hb x y hB C hC T hT ρ hρ
  refine ⟨C, hC, ⟨T, hT⟩, ?_, ?_⟩
  · refine ⟨π, hπ, ?_⟩
    intro p hp
    have he : ρ p = π p := by
      by_cases hmem : p ∈ C
      · exact ite_eq_left hmem
      · have hn : ¬ ∃ D, M.ClosedClass D ∧ p ∈ D := by
          rintro ⟨D, hD, hpD⟩
          obtain ⟨s, hs⟩ := hp
          have hstay := run_stays_in_class M x y hD s (by rw [hs]; exact hpD)
          have hiC := hT (max s T) (le_max_right _ _)
          have hiD := hstay (max s T) (le_max_left _ _)
          exact hmem (M.closedClass_eq_of_mem hD hC hiD hiC ▸ hpD)
        change (if p ∈ C then π p else 0) = π p
        rw [ite_eq_right hmem, hπ.2 p hn]
    have h := hlim.apply_nhds p
    rw [he] at h
    exact h
  · intro p
    refine ⟨ρ p / (M.degree p : ℝ), ?_⟩
    intro c hc
    have h := (hB p c hc).add ((hlim.apply_nhds p).div_const (M.degree p : ℝ))
    simpa only [sub_add_cancel, zero_add] using h

end CompleteDriver

open Classical in
/-- Lemma 7, with local balance as the discrepancy hypothesis. -/
theorem balancedClosedClassStatement_holds : balancedClosedClassStatement := by
  intro a b ha hb q M x y
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  constructor
  · constructor
    · exact M.edgeFair_localBalanced ha' hb' x y
    · intro h
      obtain ⟨_, _, _, _, he⟩ := M.localBalanced_fair ha' hb' x y h
      exact he
  · intro h
    obtain ⟨C, hC, hT, hs, _⟩ := M.localBalanced_fair ha' hb' x y h
    exact ⟨C, hC, hT, hs⟩

open Classical in
/-- The universal edge-fair and discrepancy formulations in
Proposition 8 are equivalent. -/
theorem universalEdgeFair_iff_localBalance {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) :
    UniversalEdgeFair x y ↔ UniversalLocalBalance x y := by
  constructor
  · intro h q M
    exact ((balancedClosedClassStatement_holds a b ha hb q M x y).1).mp (h q M)
  · intro h q M
    exact ((balancedClosedClassStatement_holds a b ha hb q M x y).1).mpr (h q M)

open Classical in
/-- Universal edge fairness implies universal state fairness,
without any normality assumption on the streams. -/
theorem universalStateFair_of_edgeFair {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (h : UniversalEdgeFair x y) :
    UniversalStateFair x y := by
  intro q M
  have hB := (universalEdgeFair_iff_localBalance ha hb x y).mp h q M
  obtain ⟨_, _, _, hs⟩ := (balancedClosedClassStatement_holds a b ha hb q M x y).2 hB
  exact hs

end Agafonov.Becher.A3
