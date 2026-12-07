/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorWindowCount
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Limits of finite selector-window counts

Finite selector-window observables converge under a joint product profile.  Their
selector mass is squeezed between the one-density and that density minus the
finite packing error.  This is the truncation step in Kamae (1973), Lemma 4.1,
p. 141.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The mass of selector words that begin with `true` and contain at least `q`
selected positions.  This is the finite-window success mass in Kamae (1973),
Lemma 4.1, p. 141. -/
noncomputable def eligibleMass (μ : BlockFamily Bool) (q L : ℕ) : ℝ :=
  ∑ y : Fin L → Bool,
    (if windowSelectorEligible q L y then 1 else 0) * μ.law L y

private theorem finiteObservable_tendsto {D : Type*} [Fintype D]
    {f : ℕ → D → ℝ} {g : D → ℝ}
    (h : ∀ d, Tendsto (fun k => f k d) atTop (𝓝 (g d)))
    (c : D → ℝ) :
    Tendsto (fun k => ∑ d, c d * f k d) atTop
      (𝓝 (∑ d, c d * g d)) := by
  have hs := tendsto_finsetSum (Finset.univ : Finset D)
    (fun d _ => Filter.Tendsto.const_mul (c d) (h d))
  simpa using hs

/-- The normalized finite selector-window count converges to its product-profile
value.  This is the finite-observable limit in Kamae (1973), Lemma 4.1,
p. 141. -/
theorem windowCount_ratio_tendsto {b : ℕ}
    (P : LetterDistribution b) (x : ℕ → Fin b)
    (τ ψ : ℕ → ℕ) (_hτ : StrictMono τ) (_hψ : StrictMono ψ)
    (μ : BlockFamily Bool) (ν : BlockFamily (Fin b × Bool))
    (hjoint : ∀ n z,
      Tendsto (fun k =>
        empiricalLaw (fun i => (x i, rangeIndicator τ i))
          (τ (ψ k)) n z) atTop (𝓝 (ν.law n z)))
    (hproduct : ∀ n, ν.law n = BlockFamily.prod P μ n)
    (w : List (Fin b)) (L : ℕ) (hL : 0 < L) :
    Tendsto
      (fun k =>
        (windowCount x (rangeIndicator τ) w L (τ (ψ k)) : ℝ) /
          (τ (ψ k) : ℝ))
      atTop (𝓝 (P.wordMass w * eligibleMass μ w.length L)) := by
  let coefficient : (Fin L → Fin b × Bool) → ℝ := fun z =>
    if windowPatternHit w L z then 1 else 0
  have hsum :
      Tendsto
        (fun k => ∑ z : Fin L → Fin b × Bool,
          coefficient z *
            empiricalLaw (fun i => (x i, rangeIndicator τ i))
              (τ (ψ k)) L z)
        atTop
        (𝓝 (∑ z : Fin L → Fin b × Bool,
          coefficient z * ν.law L z)) :=
    finiteObservable_tendsto (fun z => hjoint L z) coefficient
  have hlimit :
      (∑ z : Fin L → Fin b × Bool,
        coefficient z * ν.law L z) =
        P.wordMass w * eligibleMass μ w.length L := by
    rw [hproduct L]
    unfold coefficient eligibleMass BlockFamily.prod
    exact windowPattern_product_sum w L hL (μ.law L) P
  rw [← hlimit]
  apply hsum.congr'
  filter_upwards [] with k
  unfold coefficient empiricalLaw
  rw [windowCount_eq_sum]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

private def finSnocEquiv (A : Type*) (n : ℕ) :
    ((Fin n → A) × A) ≃ (Fin (n + 1) → A) :=
  (Equiv.prodComm (Fin n → A) A).trans
    (Fin.snocEquiv (fun _ : Fin (n + 1) => A))

private theorem finSnocEquiv_apply {A : Type*} {n : ℕ}
    (f : Fin n → A) (a : A) :
    finSnocEquiv A n (f, a) = Fin.snoc f a := by
  rfl

private theorem firstTrueExtensionMass (μ : BlockFamily Bool) (n : ℕ) :
    (∑ tail : Fin n → Bool,
      μ.law (n + 1) (Fin.cons true tail)) =
      μ.law 1 (fun _ => true) := by
  induction n with
  | zero =>
      rw [Fintype.sum_unique]
      apply congrArg (μ.law 1)
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact Fin.elim0 j
  | succ n ih =>
      let e := finSnocEquiv Bool n
      calc
        (∑ tail : Fin (n + 1) → Bool,
            μ.law (n + 2) (Fin.cons true tail)) =
          ∑ p : (Fin n → Bool) × Bool,
            μ.law (n + 2) (Fin.cons true (e p)) := by
              exact (e.sum_comp
                (fun tail : Fin (n + 1) → Bool =>
                  μ.law (n + 2) (Fin.cons true tail))).symm
        _ = ∑ v : Fin n → Bool, ∑ c : Bool,
            μ.law (n + 2) (Fin.snoc (Fin.cons true v) c) := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro v _
              apply Finset.sum_congr rfl
              intro c _
              rw [finSnocEquiv_apply, Fin.cons_snoc_eq_snoc_cons]
        _ = ∑ v : Fin n → Bool,
            μ.law (n + 1) (Fin.cons true v) := by
              apply Finset.sum_congr rfl
              intro v _
              exact μ.prefix_consistent (n + 1) (Fin.cons true v)
        _ = μ.law 1 (fun _ => true) := ih

private noncomputable def headTrueMass
    (μ : BlockFamily Bool) (L : ℕ) : ℝ :=
  ∑ y : Fin L → Bool,
    (if (List.ofFn y).head? = some true then 1 else 0) * μ.law L y

private theorem headTrueMass_eq_density
    (μ : BlockFamily Bool) (L : ℕ) (hL : 0 < L) :
    headTrueMass μ L = μ.law 1 (fun _ => true) := by
  cases L with
  | zero => omega
  | succ n =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
      calc
        headTrueMass μ (n + 1) =
          ∑ p : Bool × (Fin n → Bool),
            (if (List.ofFn (e p)).head? = some true then 1 else 0) *
              μ.law (n + 1) (e p) := by
                unfold headTrueMass
                exact (e.sum_comp
                  (fun y : Fin (n + 1) → Bool =>
                    (if (List.ofFn y).head? = some true then 1 else 0) *
                      μ.law (n + 1) y)).symm
        _ = ∑ head : Bool, ∑ tail : Fin n → Bool,
            (if (List.ofFn (Fin.cons head tail)).head? = some true
             then 1 else 0) *
              μ.law (n + 1) (Fin.cons head tail) := by
                rw [Fintype.sum_prod_type]
                apply Finset.sum_congr rfl
                intro head _
                apply Finset.sum_congr rfl
                intro tail _
                rfl
        _ = ∑ tail : Fin n → Bool,
            μ.law (n + 1) (Fin.cons true tail) := by
                rw [Fintype.sum_bool]
                simp [List.ofFn_succ]
        _ = μ.law 1 (fun _ => true) := firstTrueExtensionMass μ n

/-- Eligible mass is bounded above by the selector one-density, since every
eligible window begins with `true`.  This is the upper truncation estimate in
Kamae (1973), Lemma 4.1, p. 141. -/
theorem eligibleMass_le_density
    (μ : BlockFamily Bool) (q L : ℕ) (hL : 0 < L) :
    eligibleMass μ q L ≤ μ.law 1 (fun _ => true) := by
  cases L with
  | zero => omega
  | succ n =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
      calc
        eligibleMass μ q (n + 1) =
          ∑ p : Bool × (Fin n → Bool),
            (if windowSelectorEligible q (n + 1) (e p) then 1 else 0) *
              μ.law (n + 1) (e p) := by
                unfold eligibleMass
                exact (e.sum_comp
                  (fun y : Fin (n + 1) → Bool =>
                    (if windowSelectorEligible q (n + 1) y then 1 else 0) *
                      μ.law (n + 1) y)).symm
        _ = ∑ head : Bool, ∑ tail : Fin n → Bool,
            (if windowSelectorEligible q (n + 1) (Fin.cons head tail)
             then 1 else 0) *
              μ.law (n + 1) (Fin.cons head tail) := by
                rw [Fintype.sum_prod_type]
                apply Finset.sum_congr rfl
                intro head _
                apply Finset.sum_congr rfl
                intro tail _
                rfl
        _ ≤ ∑ tail : Fin n → Bool,
            μ.law (n + 1) (Fin.cons true tail) := by
                rw [Fintype.sum_bool]
                have hfalse :
                    (∑ tail : Fin n → Bool,
                      (if windowSelectorEligible q (n + 1)
                          (Fin.cons false tail) then 1 else 0) *
                        μ.law (n + 1) (Fin.cons false tail)) = 0 := by
                  apply Finset.sum_eq_zero
                  intro tail _
                  simp [windowSelectorEligible, List.ofFn_succ]
                rw [hfalse, add_zero]
                apply Finset.sum_le_sum
                intro tail _
                by_cases helig :
                    windowSelectorEligible q (n + 1) (Fin.cons true tail)
                · simp [helig]
                · simp [helig, μ.nonneg]
        _ = μ.law 1 (fun _ => true) := firstTrueExtensionMass μ n

private def badWindowBlock (q L : ℕ) (y : Fin L → Bool) : Bool :=
  decide ((List.ofFn y).head? = some true ∧
    (List.ofFn y).count true < q)

private noncomputable def badWindowMass
    (μ : BlockFamily Bool) (q L : ℕ) : ℝ :=
  ∑ y : Fin L → Bool,
    (if badWindowBlock q L y then 1 else 0) * μ.law L y

private theorem headIndicator_eq_eligible_add_bad
    (q L : ℕ) (y : Fin L → Bool) :
    (if (List.ofFn y).head? = some true then (1 : ℝ) else 0) =
      (if windowSelectorEligible q L y then 1 else 0) +
        (if badWindowBlock q L y then 1 else 0) := by
  by_cases hhead : (List.ofFn y).head? = some true
  · simp only [windowSelectorEligible, badWindowBlock, hhead, true_and,
      decide_eq_true_eq, ite_true]
    by_cases hq : q ≤ (List.ofFn y).count true
    · rw [ite_eq_left hq, ite_eq_right (Nat.not_lt.mpr hq), add_zero]
    · rw [ite_eq_right hq, ite_eq_left (Nat.lt_of_not_ge hq), zero_add]
  · simp [windowSelectorEligible, badWindowBlock, hhead]

private theorem density_le_eligible_add_bad
    (μ : BlockFamily Bool) (q L : ℕ) (hL : 0 < L) :
    μ.law 1 (fun _ => true) ≤
      eligibleMass μ q L + badWindowMass μ q L := by
  rw [← headTrueMass_eq_density μ L hL]
  unfold headTrueMass eligibleMass badWindowMass
  rw [← Finset.sum_add_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro y _
  rw [headIndicator_eq_eligible_add_bad]
  ring

private theorem eventCard_filter_range_eq_countP
    (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert,
          List.range_succ, ih, hp]

private theorem eventWordCount_ofFn_eq_filter
    {C : Type*} [DecidableEq C]
    (s : ℕ → C) (L N : ℕ) (z : Fin L → C) :
    wordCount s (List.ofFn z) N =
      ((Finset.range N).filter fun i =>
        z = fun k : Fin L => s (i + k)).card := by
  classical
  unfold wordCount
  rw [← eventCard_filter_range_eq_countP]
  apply congrArg Finset.card
  ext i
  simp [prefixList, eq_comm]

private theorem eventCast_wordCount_ofFn_eq_sum
    {C : Type*} [Finite C] [DecidableEq C]
    (s : ℕ → C) (L N : ℕ) (z : Fin L → C) :
    (wordCount s (List.ofFn z) N : ℝ) =
      ∑ i ∈ Finset.range N,
        if z = (fun k : Fin L => s (i + k)) then 1 else 0 := by
  classical
  let := Fintype.ofFinite C
  rw [eventWordCount_ofFn_eq_filter]
  calc
    ((((Finset.range N).filter fun i =>
        z = fun k : Fin L => s (i + k)).card : ℕ) : ℝ) =
      ∑ i ∈ ((Finset.range N).filter fun i =>
        z = fun k : Fin L => s (i + k)), (1 : ℝ) := by
          simp
    _ = ∑ i ∈ Finset.range N,
        if z = (fun k : Fin L => s (i + k)) then 1 else 0 := by
          rw [Finset.sum_filter]

private theorem eventCount_eq_sum
    {C : Type*} [Fintype C] [DecidableEq C] {L : ℕ}
    (s : ℕ → C) (event : (Fin L → C) → Bool) (N : ℕ) :
    ((((Finset.range N).filter fun i =>
      event (fun k : Fin L => s (i + k)) = true).card : ℕ) : ℝ) =
      ∑ z : Fin L → C,
        (if event z then 1 else 0) *
          (wordCount s (List.ofFn z) N : ℝ) := by
  classical
  let localWord : ℕ → (Fin L → C) := fun i k => s (i + k)
  calc
    ((((Finset.range N).filter fun i =>
        event (localWord i) = true).card : ℕ) : ℝ) =
      ∑ i ∈ Finset.range N,
        if event (localWord i) then 1 else 0 := by
          calc
            ((((Finset.range N).filter fun i =>
                event (localWord i) = true).card : ℕ) : ℝ) =
              ∑ i ∈ ((Finset.range N).filter fun i =>
                event (localWord i) = true), (1 : ℝ) := by
                  simp
            _ = ∑ i ∈ Finset.range N,
                if event (localWord i) then 1 else 0 := by
                  rw [Finset.sum_filter]
    _ = ∑ i ∈ Finset.range N, ∑ z : Fin L → C,
        (if event z then 1 else 0) *
          (if z = localWord i then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          simp
    _ = ∑ z : Fin L → C,
        (if event z then 1 else 0) *
          ∑ i ∈ Finset.range N,
            if z = localWord i then 1 else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum]
    _ = ∑ z : Fin L → C,
        (if event z then 1 else 0) *
          (wordCount s (List.ofFn z) N : ℝ) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [eventCast_wordCount_ofFn_eq_sum]

private theorem eventEmpiricalMass_eq_card
    {C : Type*} [Fintype C] [DecidableEq C] {L : ℕ}
    (s : ℕ → C) (event : (Fin L → C) → Bool) (N : ℕ) :
    (∑ z : Fin L → C,
      (if event z then 1 else 0) * empiricalLaw s N L z) =
      ((((Finset.range N).filter fun i =>
        event (fun k : Fin L => s (i + k)) = true).card : ℕ) : ℝ) /
        (N : ℝ) := by
  classical
  rw [eventCount_eq_sum s event N]
  unfold empiricalLaw
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

private theorem localBoolWord_succ
    (t : ℕ → Bool) (i L : ℕ) :
    List.ofFn (fun k : Fin (L + 1) => t (i + k)) =
      t i :: List.ofFn (fun k : Fin L => t (i + 1 + k)) := by
  rw [List.ofFn_succ]
  apply List.cons_eq_cons.mpr
  constructor
  · simp
  · apply congrArg List.ofFn
    funext k
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem trueCountInWindow_succ_local
    (t : ℕ → Bool) (i L : ℕ) :
    trueCountInWindow t i (L + 1) =
      (if t i = true then 1 else 0) + trueCountInWindow t (i + 1) L := by
  classical
  have hset :
      Finset.Ico i (i + (L + 1)) =
        insert i (Finset.Ico (i + 1) (i + 1 + L)) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  unfold trueCountInWindow
  rw [hset, Finset.filter_insert]
  by_cases hi : t i = true
  · simp [hi, Nat.add_comm]
  · simp [hi]

private theorem localBoolCount_eq
    (t : ℕ → Bool) (i L : ℕ) :
    (List.ofFn (fun k : Fin L => t (i + k))).count true =
      trueCountInWindow t i L := by
  induction L generalizing i with
  | zero => simp [trueCountInWindow]
  | succ L ih =>
      rw [localBoolWord_succ, List.count_cons,
        trueCountInWindow_succ_local, ih]
      cases hi : t i <;> simp [Nat.add_comm]

private theorem badWindowBlock_local_iff
    (t : ℕ → Bool) (q L i : ℕ) (hL : 0 < L) :
    badWindowBlock q L (fun k => t (i + k)) = true ↔
      IsBadStart t q L i := by
  cases L with
  | zero => omega
  | succ n =>
      unfold badWindowBlock IsBadStart
      rw [decide_eq_true_eq, localBoolCount_eq]
      simp [List.ofFn_succ]

private theorem badWindowBlock_filter_eq_badStartSet
    (t : ℕ → Bool) (q L N : ℕ) (hL : 0 < L) :
    ((Finset.range N).filter fun i =>
      badWindowBlock q L (fun k : Fin L => t (i + k)) = true) =
      badStartSet t q L N := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  unfold badStartSet
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [badWindowBlock_local_iff t q L i hL]

private theorem badWindowEmpiricalMass_eq_badRatio
    (t : ℕ → Bool) (q L N : ℕ) (hL : 0 < L) :
    (∑ y : Fin L → Bool,
      (if badWindowBlock q L y then 1 else 0) *
        empiricalLaw t N L y) =
      ((badStartSet t q L N).card : ℝ) / (N : ℝ) := by
  rw [eventEmpiricalMass_eq_card t (badWindowBlock q L) N,
    badWindowBlock_filter_eq_badStartSet t q L N hL]

private theorem cast_nat_div_le_real_div
    (N L : ℕ) (hL : 0 < L) :
    ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
  have hmul : (N / L) * L ≤ N := Nat.div_mul_le_self N L
  have hmulReal :
      ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hmul
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLreal
  calc
    ((N / L : ℕ) : ℝ) =
        (((N / L : ℕ) : ℝ) * (L : ℝ)) / (L : ℝ) := by
          field_simp [hLne]
    _ ≤ (N : ℝ) / (L : ℝ) :=
      (div_le_div_iff_of_pos_right hLreal).2 hmulReal

private theorem badRatio_le
    (t : ℕ → Bool) (q L N : ℕ) (hL : 0 < L) (hN : 0 < N) :
    ((badStartSet t q L N).card : ℝ) / (N : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) / (L : ℝ) +
        ((q - 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hpack := badStart_packing_bound t q L N hL
  have hpackReal :
      ((badStartSet t q L N).card : ℝ) ≤
        ((q - 1 : ℕ) : ℝ) * (((N / L : ℕ) : ℝ) + 1) := by
    exact_mod_cast hpack
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hdiv := cast_nat_div_le_real_div N L hL
  calc
    ((badStartSet t q L N).card : ℝ) / (N : ℝ) ≤
        (((q - 1 : ℕ) : ℝ) * (((N / L : ℕ) : ℝ) + 1)) /
          (N : ℝ) :=
      (div_le_div_iff_of_pos_right hNreal).2 hpackReal
    _ ≤ (((q - 1 : ℕ) : ℝ) * ((N : ℝ) / (L : ℝ) + 1)) /
          (N : ℝ) := by
      apply (div_le_div_iff_of_pos_right hNreal).2
      exact mul_le_mul_of_nonneg_left
        (by linarith [hdiv]) (Nat.cast_nonneg _)
    _ = ((q - 1 : ℕ) : ℝ) / (L : ℝ) +
        ((q - 1 : ℕ) : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hNreal, ne_of_gt hLreal]

private theorem badWindowMass_le
    (t : ℕ → Bool) (cutoff : ℕ → ℕ)
    (hcutoff : Tendsto cutoff atTop atTop)
    (μ : BlockFamily Bool)
    (hselector : ∀ n v,
      Tendsto (fun k => empiricalLaw t (cutoff k) n v)
        atTop (𝓝 (μ.law n v)))
    (q L : ℕ) (hL : 0 < L) :
    badWindowMass μ q L ≤ ((q - 1 : ℕ) : ℝ) / (L : ℝ) := by
  let c : ℝ := ((q - 1 : ℕ) : ℝ)
  have hbad :
      Tendsto
        (fun k => ∑ y : Fin L → Bool,
          (if badWindowBlock q L y then 1 else 0) *
            empiricalLaw t (cutoff k) L y)
        atTop (𝓝 (badWindowMass μ q L)) := by
    unfold badWindowMass
    exact finiteObservable_tendsto (fun y => hselector L y)
      (fun y => if badWindowBlock q L y then 1 else 0)
  have hrecip :
      Tendsto (fun k => (1 : ℝ) / (cutoff k : ℝ))
        atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hcutoff
  have hsmall :
      Tendsto (fun k => c / (cutoff k : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hrecip.const_mul c
  have hupper :
      Tendsto
        (fun k => c / (L : ℝ) + c / (cutoff k : ℝ))
        atTop (𝓝 (c / (L : ℝ))) := by
    simpa using tendsto_const_nhds.add hsmall
  have hpositive :
      Filter.Eventually (fun k => 0 < cutoff k) atTop :=
    hcutoff.eventually (eventually_gt_atTop 0)
  have hle :
      Filter.Eventually
        (fun k =>
          (∑ y : Fin L → Bool,
            (if badWindowBlock q L y then 1 else 0) *
              empiricalLaw t (cutoff k) L y) ≤
            c / (L : ℝ) + c / (cutoff k : ℝ))
        atTop := by
    filter_upwards [hpositive] with k hk
    rw [badWindowEmpiricalMass_eq_badRatio t q L (cutoff k) hL]
    exact badRatio_le t q L (cutoff k) hL hk
  exact le_of_tendsto_of_tendsto hbad hupper hle

/-- The eligible selector mass is at least the selector one-density minus the
packing error `(q-1)/L`.  This is the lower truncation estimate in Kamae
(1973), Lemma 4.1, p. 141. -/
theorem density_sub_le_eligibleMass
    (τ ψ : ℕ → ℕ) (hτ : StrictMono τ) (hψ : StrictMono ψ)
    (μ : BlockFamily Bool)
    (hselector : ∀ n v,
      Tendsto (fun k =>
        empiricalLaw (rangeIndicator τ) (τ (ψ k)) n v)
        atTop (𝓝 (μ.law n v)))
    (q L : ℕ) (hL : 0 < L) :
    μ.law 1 (fun _ => true) - ((q - 1 : ℕ) : ℝ) / (L : ℝ) ≤
      eligibleMass μ q L := by
  have hcutoff :
      Tendsto (fun k => τ (ψ k)) atTop atTop :=
    hτ.tendsto_atTop.comp hψ.tendsto_atTop
  have hpartition := density_le_eligible_add_bad μ q L hL
  have hbad := badWindowMass_le
    (rangeIndicator τ) (fun k => τ (ψ k)) hcutoff
    μ hselector q L hL
  linarith

end

end Agafonov.Kamae1973
