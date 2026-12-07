/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch53OracleShift
public import LeanPool.FiniteStateNormality.Agafonov.NivenCounts
public import Mathlib.Data.Finset.Max

/-!
# Uniform oracle use on accepting transducer prefixes

Becher, Carton and Heiber, *Finite-state independence*, Theory Comput.
Syst. 62 (2018), Lemmas 5.2 and 5.3.

The first-hit times of aligned oracle-block boundaries partition an accepting
prefix into disjoint transition intervals. If one such interval had no
primary read, nonempty transition masks would force it to consume exactly
the corresponding oracle word. The maximal-forward-word lemma excludes that
possibility. Counting the resulting distinct primary reads gives the
uniform oracle-use estimate.
-/

@[expose] public section



namespace Agafonov.Becher

private def configAt {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (_hacc : C.Accepts x) (s : ℕ) : Config C :=
  (C.config x s).getD C.init

private theorem configAt_spec {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x) (s : ℕ) :
    C.config x s = some (configAt C x hacc s) := by
  unfold configAt
  cases h : C.config x s with
  | none =>
      have hs := hacc.1 s
      rw [h] at hs
      simp at hs
  | some c => rfl

private theorem configAt_next {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x) (s : ℕ) :
    C.next x (configAt C x hacc s) =
      some (configAt C x hacc (s + 1)) := by
  have hs := configAt_spec C x hacc s
  have hs' := configAt_spec C x hacc (s + 1)
  change (C.config x s).bind (C.next x) =
    some (configAt C x hacc (s + 1)) at hs'
  rw [hs] at hs'
  exact hs'

private theorem next_pos {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (c d : Config C)
    (hnext : C.next x c = some d) (j : Fin 2) :
    d.pos j =
      if j ∈ C.mask c.state then c.pos j + 1 else c.pos j := by
  unfold Transducer.next at hnext
  cases hs : C.step c.state (fun i => x i.1 (c.pos i.1)) with
  | none =>
      simp [hs] at hnext
  | some r =>
      have heq :
          (⟨r.1,
            fun k => if k ∈ C.mask c.state then c.pos k + 1 else c.pos k,
            c.out ++ r.2⟩ : Config C) = d := by
        apply Option.some.inj
        simpa [hs] using hnext
      exact (congrArg (fun e : Config C => e.pos j) heq).symm

private theorem configAt_pos_step_le {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x) (s : ℕ) (j : Fin 2) :
    (configAt C x hacc (s + 1)).pos j ≤
      (configAt C x hacc s).pos j + 1 := by
  have hp := next_pos C x (configAt C x hacc s)
    (configAt C x hacc (s + 1)) (configAt_next C x hacc s) j
  rw [hp]
  split <;> omega

private theorem configAt_pos_step_ge {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x) (s : ℕ) (j : Fin 2) :
    (configAt C x hacc s).pos j ≤
      (configAt C x hacc (s + 1)).pos j := by
  have hp := next_pos C x (configAt C x hacc s)
    (configAt C x hacc (s + 1)) (configAt_next C x hacc s) j
  rw [hp]
  split <;> omega

private theorem configAt_pos_mono {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x)
    {s u : ℕ} (hsu : s ≤ u) (j : Fin 2) :
    (configAt C x hacc s).pos j ≤ (configAt C x hacc u).pos j := by
  induction u generalizing s with
  | zero =>
      have hs : s = 0 := by omega
      subst s
      exact le_rfl
  | succ u ih =>
      by_cases hs : s ≤ u
      · exact (ih hs).trans (configAt_pos_step_ge C x hacc u j)
      · have heq : s = u + 1 := by omega
        subst s
        exact le_rfl

private theorem mask_one_of_no_primary {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (c d : Config C)
    (hnext : C.next x c = some d)
    (hzero : (0 : Fin 2) ∉ C.mask c.state) :
    (1 : Fin 2) ∈ C.mask c.state := by
  have hstep :
      (C.step c.state (fun i => x i.1 (c.pos i.1))).isSome := by
    cases hs : C.step c.state (fun i => x i.1 (c.pos i.1)) with
    | none =>
        simp [Transducer.next, hs] at hnext
    | some r =>
        simp
  obtain ⟨j, hj⟩ :=
    C.mask_nonempty c.state (fun i => x i.1 (c.pos i.1)) hstep
  have hjzero : j.val ≠ 0 := by
    intro hz
    apply hzero
    have heq : j = (0 : Fin 2) := Fin.ext hz
    simpa [heq] using hj
  have hjone : j = (1 : Fin 2) := by
    apply Fin.ext
    have hlt := j.isLt
    omega
  simpa [hjone] using hj

private theorem primary_pos_eq_of_no_primary {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x)
    (s n : ℕ)
    (hNo : ∀ q, s ≤ q → q < s + n →
      (0 : Fin 2) ∉ C.mask (configAt C x hacc q).state) :
    (configAt C x hacc (s + n)).pos 0 =
      (configAt C x hacc s).pos 0 := by
  induction n generalizing s with
  | zero =>
      simp
  | succ n ih =>
      have hNoStart : (0 : Fin 2) ∉ C.mask (configAt C x hacc s).state :=
        hNo s le_rfl (by omega)
      have hnext := configAt_next C x hacc s
      have hstep := next_pos C x (configAt C x hacc s)
        (configAt C x hacc (s + 1)) hnext (0 : Fin 2)
      rw [ite_eq_right hNoStart] at hstep
      have hNoTail : ∀ q, s + 1 ≤ q → q < (s + 1) + n →
          (0 : Fin 2) ∉ C.mask (configAt C x hacc q).state := by
        intro q hq₁ hq₂
        exact hNo q (by omega) (by omega)
      have htail := ih (s + 1) hNoTail
      have hindex : s + (n + 1) = (s + 1) + n := by omega
      rw [hindex, htail, hstep]

private theorem oracle_pos_add_of_no_primary {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x)
    (s n : ℕ)
    (hNo : ∀ q, s ≤ q → q < s + n →
      (0 : Fin 2) ∉ C.mask (configAt C x hacc q).state) :
    (configAt C x hacc (s + n)).pos 1 =
      (configAt C x hacc s).pos 1 + n := by
  induction n generalizing s with
  | zero =>
      simp
  | succ n ih =>
      have hNoStart : (0 : Fin 2) ∉ C.mask (configAt C x hacc s).state :=
        hNo s le_rfl (by omega)
      have hnext := configAt_next C x hacc s
      have hmask := mask_one_of_no_primary C x
        (configAt C x hacc s) (configAt C x hacc (s + 1)) hnext hNoStart
      have hstep := next_pos C x (configAt C x hacc s)
        (configAt C x hacc (s + 1)) hnext (1 : Fin 2)
      rw [ite_eq_left hmask] at hstep
      have hNoTail : ∀ q, s + 1 ≤ q → q < (s + 1) + n →
          (0 : Fin 2) ∉ C.mask (configAt C x hacc q).state := by
        intro q hq₁ hq₂
        exact hNo q (by omega) (by omega)
      have htail := ih (s + 1) hNoTail
      have hindex : s + (n + 1) = (s + 1) + n := by omega
      rw [hindex, htail, hstep]
      omega

private theorem exists_primary_read_between {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x)
    (s n : ℕ)
    (hinc : (configAt C x hacc s).pos 0 <
      (configAt C x hacc (s + n)).pos 0) :
    ∃ q, s ≤ q ∧ q < s + n ∧
      (0 : Fin 2) ∈ C.mask (configAt C x hacc q).state := by
  induction n generalizing s with
  | zero =>
      simp at hinc
  | succ n ih =>
      by_cases hread :
          (0 : Fin 2) ∈ C.mask (configAt C x hacc s).state
      · exact ⟨s, le_rfl, by omega, hread⟩
      · have hnext := configAt_next C x hacc s
        have hstep := next_pos C x (configAt C x hacc s)
          (configAt C x hacc (s + 1)) hnext (0 : Fin 2)
        rw [ite_eq_right hread] at hstep
        have hindex : s + (n + 1) = (s + 1) + n := by omega
        have hinc' :
            (configAt C x hacc (s + 1)).pos 0 <
              (configAt C x hacc ((s + 1) + n)).pos 0 := by
          rw [hstep]
          rw [← hindex]
          exact hinc
        obtain ⟨q, hq₁, hq₂, hq₃⟩ := ih (s + 1) hinc'
        refine ⟨q, by omega, ?_, hq₃⟩
        rw [← hindex] at hq₂
        exact hq₂

private theorem configAt_runFrom {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x)
    (s n : ℕ) :
    runFrom C x (configAt C x hacc s) n =
      some (configAt C x hacc (s + n)) := by
  induction n with
  | zero =>
      simp [runFrom]
  | succ n ih =>
      change (runFrom C x (configAt C x hacc s) n).bind (C.next x) =
        some (configAt C x hacc (s + (n + 1)))
      rw [ih]
      have hnext := configAt_next C x hacc (s + n)
      simpa [Nat.add_assoc] using hnext

private noncomputable def firstTime (t : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∃ s, s ≤ t ∧ P s) : ℕ :=
  ((Finset.range (t + 1)).filter P).min' (by
    rcases hP with ⟨s, hs, hPs⟩
    exact ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hPs⟩⟩)

private theorem firstTime_mem (t : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∃ s, s ≤ t ∧ P s) :
    firstTime t P hP ∈ (Finset.range (t + 1)).filter P := by
  unfold firstTime
  exact Finset.min'_mem _ _

private theorem firstTime_bound (t : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∃ s, s ≤ t ∧ P s) :
    firstTime t P hP ≤ t := by
  have hm := firstTime_mem t P hP
  have hrange := (Finset.mem_filter.mp hm).1
  have hlt := Finset.mem_range.mp hrange
  omega

private theorem firstTime_min (t : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∃ s, s ≤ t ∧ P s)
    (s : ℕ) (hs : s ≤ t) (hPs : P s) :
    firstTime t P hP ≤ s := by
  unfold firstTime
  exact Finset.min'_le _ s
    (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hPs⟩)

private theorem configAt_prefix_run {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x)
    (s u : ℕ) (hsu : s ≤ u) :
    runFrom C x (configAt C x hacc s) (u - s) =
      some (configAt C x hacc u) := by
  have hindex : s + (u - s) = u := by omega
  have h := configAt_runFrom C x hacc s (u - s)
  rw [hindex] at h
  exact h

/-- A block with no primary read contradicts maximality of the repaired
forward set. The nonempty transition masks force an oracle-only interval
to have exactly the word length, and acceptance supplies a later first
primary read from the same starting configuration. -/
private theorem maximality_forces_primary_read {b : ℕ}
    (C : Transducer b 2) (y : ℕ → Fin b) (a₀ : Fin b)
    (v : List (Fin b)) (hv : v ≠ [])
    (hmax : ∀ v', forwardCard C a₀ v' ≤ forwardCard C a₀ v)
    (x : ℕ → Fin b) (hacc : C.Accepts (input2 x y))
    (s u P O : ℕ) (hsu : s ≤ u)
    (hstart0 : (configAt C (input2 x y) hacc s).pos 0 = P)
    (hstart1 : (configAt C (input2 x y) hacc s).pos 1 = O)
    (hend1 : (configAt C (input2 x y) hacc u).pos 1 = O + v.length)
    (hword : Agafonov.prefixList (fun i => y (O + i)) v.length = v) :
    ∃ q, s ≤ q ∧ q < u ∧
      (0 : Fin 2) ∈ C.mask (configAt C (input2 x y) hacc q).state := by
  classical
  let input : Fin 2 → ℕ → Fin b := input2 x y
  let cfg : ℕ → Config C := fun q => configAt C input hacc q
  by_contra hExists
  have hNo : ∀ q, s ≤ q → q < u →
      (0 : Fin 2) ∉ C.mask (cfg q).state := by
    intro q hsq hqu hread
    exact hExists ⟨q, hsq, hqu, hread⟩
  have hNo' : ∀ q, s ≤ q → q < s + (u - s) →
      (0 : Fin 2) ∉ C.mask (cfg q).state := by
    intro q hsq hqu
    apply hNo q hsq
    omega
  have hindex : s + (u - s) = u := by omega
  have hcursor := oracle_pos_add_of_no_primary C input hacc s (u - s) hNo'
  rw [hindex, hstart1, hend1] at hcursor
  have hdelta : u - s = v.length := by omega
  have hend0 : (cfg u).pos 0 = P := by
    have h := primary_pos_eq_of_no_primary C input hacc s (u - s) hNo'
    rw [hindex, hstart0] at h
    exact h
  have hsegment : runFrom C input (cfg s) v.length = some (cfg u) := by
    have hrun := configAt_prefix_run C input hacc s u hsu
    rw [hdelta] at hrun
    exact hrun
  rcases hacc.2.1 (0 : Fin 2) (P + 1) with
    ⟨t₁, c₁, hc₁, hcpos⟩
  have hcfg₁ : cfg t₁ = c₁ := by
    have h := configAt_spec C input hacc t₁
    rw [hc₁] at h
    exact (Option.some.inj h).symm
  have hut₁ : u ≤ t₁ := by
    by_contra hnot
    have hmono : (cfg t₁).pos 0 ≤ (cfg u).pos 0 := by
      simpa [cfg] using
        (configAt_pos_mono C input hacc (show t₁ ≤ u by omega) (0 : Fin 2))
    rw [hcfg₁, hend0] at hmono
    omega
  have hinc : (cfg u).pos 0 < (cfg t₁).pos 0 := by
    rw [hend0, hcfg₁]
    omega
  have htimeIndex : u + (t₁ - u) = t₁ := by omega
  have hinc' : (cfg u).pos 0 <
      (cfg (u + (t₁ - u))).pos 0 := by
    rw [htimeIndex]
    exact hinc
  obtain ⟨q₀, hq₀u, hq₀t, hq₀read⟩ :=
    exists_primary_read_between C input hacc u (t₁ - u) hinc'
  have hq₀t' : q₀ < t₁ := by
    rw [← htimeIndex]
    exact hq₀t
  have hQ : ∃ q, q ≤ t₁ ∧
      u ≤ q ∧ (0 : Fin 2) ∈ C.mask (cfg q).state :=
    ⟨q₀, by omega, hq₀u, hq₀read⟩
  let Q : ℕ → Prop := fun q =>
    u ≤ q ∧ (0 : Fin 2) ∈ C.mask (cfg q).state
  let q := firstTime t₁ Q hQ
  have hQmem := firstTime_mem t₁ Q hQ
  have hQspec : u ≤ q ∧ (0 : Fin 2) ∈ C.mask (cfg q).state := by
    change Q (firstTime t₁ Q hQ)
    exact (Finset.mem_filter.mp hQmem).2
  have hqbound : q ≤ t₁ := by
    have hrange := (Finset.mem_filter.mp hQmem).1
    have hlt := Finset.mem_range.mp hrange
    omega
  have hNoFuture : ∀ z, u ≤ z → z < q →
      (0 : Fin 2) ∉ C.mask (cfg z).state := by
    intro z hzu hz hread
    have hmin := firstTime_min t₁ Q hQ z (by omega) ⟨hzu, hread⟩
    omega
  have hqindex : u + (q - u) = q := by omega
  have hNoFuture' : ∀ z, u ≤ z → z < u + (q - u) →
      (0 : Fin 2) ∉ C.mask (configAt C input hacc z).state := by
    intro z hzu hz
    have hzq : z < q := by omega
    exact hNoFuture z hzu hzq
  have hpos0q : (cfg q).pos 0 = P := by
    have h := primary_pos_eq_of_no_primary C input hacc u (q - u) hNoFuture'
    rw [hqindex, hend0] at h
    exact h
  have hmono := configAt_pos_mono C input hacc hQspec.1 (1 : Fin 2)
  rw [hend1] at hmono
  have hrunq : runFrom C input (cfg s) (q - s) = some (cfg q) :=
    configAt_prefix_run C input hacc s q (le_trans hsu hQspec.1)
  have hlen : q - s = v.length + (q - u) := by omega
  rw [hlen] at hrunq
  have hnextq := configAt_next C input hacc q
  have hnextSome : (C.next input (cfg q)).isSome := by
    rw [hnextq]
    simp
  have hfuture :
      ∃ k w, runFrom C input (cfg s) (v.length + k) = some w ∧
        w.pos 0 = P ∧ O + v.length ≤ w.pos 1 ∧
        (0 : Fin 2) ∈ C.mask w.state ∧ (C.next input w).isSome := by
    refine ⟨q - u, cfg q, hrunq, hpos0q, hmono, hQspec.2, hnextSome⟩
  exact maximality_excludes_oracle_only_block C y a₀ v hv hmax x P O
    (cfg s) hstart0 hstart1 hword ⟨cfg u, hsegment, hend0, hend1⟩ hfuture

private theorem blockIndicator_eq_one_iff {b : ℕ}
    (y : ℕ → Fin b) (v : List (Fin b)) (p : ℕ) :
    Agafonov.blockIndicator y v p = 1 ↔
      Agafonov.prefixList (fun i => y (p + i)) v.length = v := by
  simp [Agafonov.blockIndicator, beq_iff_eq]

private theorem card_filter_eq_sum {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ a ∈ s, if P a then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp

private theorem stepBlockCount_eq_card {b : ℕ}
    (y : ℕ → Fin b) (v : List (Fin b)) (r n : ℕ) :
    Agafonov.stepBlockCount y v r 0 n =
      ((Finset.range n).filter
        (fun j => Agafonov.blockIndicator y v (j * r) = 1)).card := by
  classical
  unfold Agafonov.stepBlockCount
  simp only [Nat.zero_add]
  have hsum :
      (∑ j ∈ Finset.range n, Agafonov.blockIndicator y v (j * r)) =
        ∑ j ∈ Finset.range n,
          if Agafonov.blockIndicator y v (j * r) = 1 then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : Agafonov.prefixList (fun i => y (j * r + i)) v.length == v
    · simp [Agafonov.blockIndicator, h]
    · simp [Agafonov.blockIndicator, h]
  rw [hsum, ← card_filter_eq_sum]

/-- Lemma 5.2 in block form: for a nonempty word of maximal forward
cardinality, every aligned occurrence in an accepting oracle prefix is
charged to a distinct primary read (Becher, Carton and Heiber, 2018,
Lemma 5.2). -/
private theorem oracle_block_bound_of_maximal_aux {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (a₀ : Fin b) (v : List (Fin b))
    (hv : v ≠ [])
    (hmax : ∀ v', forwardCard C a₀ v' ≤ forwardCard C a₀ v) :
    OracleBlockBound C y v := by
  classical
  intro x t c hacc hc
  let input : Fin 2 → ℕ → Fin b := input2 x y
  let cfg : ℕ → Config C := fun s => configAt C input hacc s
  let r : ℕ := v.length
  let m : ℕ := c.pos 1
  let n : ℕ := m / r
  have hr : 0 < r := by
    cases v with
    | nil => contradiction
    | cons a rest => simp [r]
  have hcfg : cfg t = c := by
    have h := configAt_spec C input hacc t
    rw [hc] at h
    exact (Option.some.inj h).symm
  let pos : ℕ → ℕ := fun s => (cfg s).pos 1
  have hfinal : pos t = m := congrArg (fun z : Config C => z.pos 1) hcfg
  have hReach (j : ℕ) :
      ∃ s, s ≤ t ∧ min (j * r) m ≤ pos s := by
    refine ⟨t, le_rfl, ?_⟩
    rw [hfinal]
    exact min_le_right _ _
  let hit : ℕ → ℕ := fun j =>
    firstTime t (fun s => min (j * r) m ≤ pos s) (hReach j)
  have hitMem (j : ℕ) :
      hit j ∈ (Finset.range (t + 1)).filter
        (fun s => min (j * r) m ≤ pos s) := by
    change firstTime t (fun s => min (j * r) m ≤ pos s) (hReach j) ∈ _
    exact firstTime_mem t _ (hReach j)
  have hitSpec (j : ℕ) : min (j * r) m ≤ pos (hit j) :=
    (Finset.mem_filter.mp (hitMem j)).2
  have hitLe (j : ℕ) : hit j ≤ t := by
    have hrange := (Finset.mem_filter.mp (hitMem j)).1
    have hlt := Finset.mem_range.mp hrange
    omega
  have hitMin (j s : ℕ) (hs : s ≤ t)
      (hp : min (j * r) m ≤ pos s) : hit j ≤ s :=
    firstTime_min t (fun z => min (j * r) m ≤ pos z)
      (hReach j) s hs hp
  have targetLe (j : ℕ) (hj : j ≤ n) : j * r ≤ m := by
    have hmul : j * r ≤ n * r := Nat.mul_le_mul_right r hj
    have hdiv : n * r ≤ m := by
      dsimp [n, m, r]
      exact Nat.div_mul_le_self (c.pos 1) v.length
    exact hmul.trans hdiv
  have hitExact (j : ℕ) (hj : j ≤ n) : pos (hit j) = j * r := by
    have htarget := targetLe j hj
    have hge : j * r ≤ pos (hit j) := by
      have h := hitSpec j
      rw [Nat.min_eq_left htarget] at h
      exact h
    by_cases hz : hit j = 0
    · have hzero : pos (hit j) = 0 := by
        rw [hz]
        change (configAt C input hacc 0).pos 1 = 0
        simp [configAt, Transducer.config, Transducer.init]
      omega
    · have hpos : 0 < hit j := Nat.pos_of_ne_zero hz
      have hprevBound : hit j - 1 ≤ t :=
        (Nat.sub_le _ _).trans (hitLe j)
      have hprev : pos (hit j - 1) < j * r := by
        by_contra hnot
        have hpred : min (j * r) m ≤ pos (hit j - 1) := by
          calc
            min (j * r) m ≤ j * r := min_le_left _ _
            _ ≤ pos (hit j - 1) := by omega
        have hmin := hitMin j (hit j - 1) hprevBound hpred
        omega
      have hstepRaw := configAt_pos_step_le C input hacc (hit j - 1) (1 : Fin 2)
      have hstep : pos ((hit j - 1) + 1) ≤ pos (hit j - 1) + 1 := by
        simpa [pos, cfg] using hstepRaw
      have hindex : hit j - 1 + 1 = hit j := by omega
      rw [hindex] at hstep
      omega
  have hitOrder {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
      hit j ≤ hit k := by
    have hp : min (j * r) m ≤ pos (hit k) := by
      calc
        min (j * r) m ≤ j * r := min_le_left _ _
        _ ≤ k * r := Nat.mul_le_mul_right r hjk
        _ = pos (hit k) := (hitExact k hk).symm
    exact hitMin j (hit k) (hitLe k) hp
  have hitSuccLt (j : ℕ) (hj : j < n) : hit j < hit (j + 1) := by
    have hle : hit j ≤ hit (j + 1) :=
      hitOrder (by omega) (by omega)
    have hne : hit j ≠ hit (j + 1) := by
      intro heq
      have hleft := hitExact j (by omega)
      have hright := hitExact (j + 1) (by omega)
      rw [← heq] at hright
      have hmul : (j + 1) * r = j * r + r := by
        calc
          (j + 1) * r = j * r + 1 * r := by rw [Nat.add_mul]
          _ = j * r + r := by simp
      rw [hmul] at hright
      omega
    exact lt_of_le_of_ne hle hne
  have hblock (j : ℕ) (hj : j < n)
      (hbj : Agafonov.blockIndicator y v (j * r) = 1) :
      ∃ q, hit j ≤ q ∧ q < hit (j + 1) ∧
        (0 : Fin 2) ∈ C.mask (cfg q).state := by
    have hj₁ : j + 1 ≤ n := by omega
    have hword := (blockIndicator_eq_one_iff y v (j * r)).mp hbj
    have hstart1 : (cfg (hit j)).pos 1 = j * r := by
      simpa [pos] using hitExact j (by omega)
    have hend1 : (cfg (hit (j + 1))).pos 1 = (j + 1) * r := by
      simpa [pos] using hitExact (j + 1) hj₁
    have hstart1' :
        (configAt C (input2 x y) hacc (hit j)).pos 1 = j * r := by
      simpa [cfg, input] using hstart1
    have hend1' :
        (configAt C (input2 x y) hacc (hit (j + 1))).pos 1 =
          j * r + v.length := by
      calc
        _ = (j + 1) * r := by simpa [cfg, input] using hend1
        _ = j * r + r := by
          rw [Nat.add_mul]
          simp
        _ = j * r + v.length := by rfl
    have hinterval := maximality_forces_primary_read C y a₀ v hv hmax
      x hacc (hit j) (hit (j + 1)) ((cfg (hit j)).pos 0) (j * r)
      (le_of_lt (hitSuccLt j hj)) rfl hstart1' hend1' hword
    exact hinterval
  let S : Finset ℕ :=
    (Finset.range n).filter
      (fun j => Agafonov.blockIndicator y v (j * r) = 1)
  have hcard : stepBlockCount y v r 0 n = S.card := by
    dsimp [S]
    exact stepBlockCount_eq_card y v r n
  let charge : ℕ → ℕ := fun j =>
    if hj : j < n then
      if hbj : Agafonov.blockIndicator y v (j * r) = 1 then
        Classical.choose (hblock j hj hbj)
      else 0
    else 0
  have chargeSpec (j : ℕ) (hj : j < n)
      (hbj : Agafonov.blockIndicator y v (j * r) = 1) :
      hit j ≤ charge j ∧ charge j < hit (j + 1) ∧
        (0 : Fin 2) ∈ C.mask (cfg (charge j)).state := by
    simp [charge, hj, hbj, Classical.choose_spec (hblock j hj hbj)]
  have hinj : ∀ j ∈ S, ∀ k ∈ S, charge j = charge k → j = k := by
    intro j hjS k hkS heq
    have hjmem := Finset.mem_filter.mp hjS
    have hkmem := Finset.mem_filter.mp hkS
    have hjlt : j < n := Finset.mem_range.mp hjmem.1
    have hklt : k < n := Finset.mem_range.mp hkmem.1
    have hjspec := chargeSpec j hjlt hjmem.2
    have hkspec := chargeSpec k hklt hkmem.2
    rcases lt_trichotomy j k with hlt | heqjk | hgt
    · have horder : hit (j + 1) ≤ hit k :=
        hitOrder (by omega) (by omega)
      omega
    · exact heqjk
    · have horder : hit (k + 1) ≤ hit j :=
        hitOrder (by omega) (by omega)
      omega
  have hbelow : ∀ j ∈ S, charge j < t := by
    intro j hjS
    have hjmem := Finset.mem_filter.mp hjS
    have hjlt : j < n := Finset.mem_range.mp hjmem.1
    have hspec := chargeSpec j hjlt hjmem.2
    exact lt_of_lt_of_le hspec.2.1 (hitLe (j + 1))
  have hread : ∀ j ∈ S,
      (0 : Fin 2) ∈ C.mask (cfg (charge j)).state := by
    intro j hjS
    have hjmem := Finset.mem_filter.mp hjS
    have hjlt : j < n := Finset.mem_range.mp hjmem.1
    exact (chargeSpec j hjlt hjmem.2).2.2
  have hcharges := count_primary_read_charges C input hacc t c hc
    S charge hinj hbelow hread
  change Agafonov.stepBlockCount y v r 0 n ≤ c.pos 0
  calc
    Agafonov.stepBlockCount y v r 0 n = S.card := hcard
    _ ≤ c.pos 0 := hcharges

/-- Lemma 5.2 in block form: for a nonempty word of maximal forward
cardinality, every aligned occurrence in an accepting oracle prefix is
charged to a distinct primary read (Becher, Carton and Heiber, 2018,
Lemma 5.2). -/
theorem oracle_block_bound_of_maximal {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (a₀ : Fin b) (v : List (Fin b))
    (hv : v ≠ [])
    (hmax : ∀ v', forwardCard C a₀ v' ≤ forwardCard C a₀ v) :
    OracleBlockBound C y v := by
  exact oracle_block_bound_of_maximal_aux C y a₀ v hv hmax

/-- Lemma 5.3: the normal-oracle estimate is uniform in the primary stream
and in every accepting prefix (Becher, Carton and Heiber, 2018, Lemma 5.3). -/
theorem oracle_use_rate {b : ℕ} (hb : 2 ≤ b)
    (C : Transducer b 2) (y : ℕ → Fin b) (hy : IsNormal y) :
    ∃ K M : ℕ, 1 ≤ K ∧
      ∀ (x : ℕ → Fin b) (t : ℕ) (c : Config C),
        C.Accepts (input2 x y) →
        C.config (input2 x y) t = some c →
        M ≤ c.pos 0 → c.pos 1 ≤ K * c.pos 0 := by
  let a₀ : Fin b := ⟨0, by omega⟩
  exact oracle_use_rate_of_maximal_forward_word hb C y hy a₀
    (fun v hv hmax =>
      oracle_block_bound_of_maximal C y a₀ v hv hmax)

end Agafonov.Becher
