/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremOne
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A2PrefixCodes
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineProbeScores
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SelectionRanks
public import LeanPool.FiniteStateNormality.Agafonov.NormalGambler
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A positive coding score from a locally defective row

Álvarez, Becher and Carton, JCSS 103 (2019), Theorem 1.
The score is measured in physical transition time; a defective
pre-read state has a positive cofinal log gain even if some
letters have zero limiting frequency.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Theorem 1: a nonuniform nonnegative row admits a positive
probability law giving strictly positive expected log gain over
the uniform law. The row need not have total mass one. -/
theorem coding_row_entropy_gain {a : ℕ} (ha : 2 ≤ a) (v : Fin a → ℝ)
    (hv : ∀ c, 0 ≤ v c) (c : Fin a)
    (hdef : v c ≠ (∑ j, v j) / (a : ℝ)) :
    ∃ r : LetterDistribution a, (∀ j, 0 < r.prob j) ∧
      0 < ∑ j, v j * Real.log ((a : ℝ)*r.prob j) := by
  let V : ℝ := ∑ j, v j
  have hVnn : 0 ≤ V := Finset.sum_nonneg (fun j _ => hv j)
  have hV : 0 < V := by
    by_contra hn
    have hz : V = 0 := le_antisymm (le_of_not_gt hn) hVnn
    have hc : v c ≤ V := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ c)
    have he : v c = 0 := le_antisymm (hc.trans_eq hz) (hv c)
    apply hdef
    change v c = V/(a : ℝ)
    rw [he,hz,zero_div]
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have haP : 0 < (a : ℝ) := zero_lt_one.trans haR
  have hlog : 0 < Real.log (a : ℝ) := Real.log_pos haR
  let p : LetterDistribution a :=
    ⟨fun j => v j/V,fun j => div_nonneg (hv j) hVnn,by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      change V*V⁻¹=1
      exact mul_inv_cancel₀ hV.ne'⟩
  have hn : ∃ j : Fin a, p.prob j ≠ (a : ℝ)⁻¹ := by
    refine ⟨c,?_⟩
    intro h
    change v c/V=(a : ℝ)⁻¹ at h
    have he := (div_eq_iff hV.ne').mp h
    apply hdef
    change v c = V/(a : ℝ)
    rw [he,div_eq_mul_inv,mul_comm]
  obtain ⟨r,hr,hcross⟩ := A2.positiveSmoothingStatement_holds a a ha ha p hn
  rw [A2.crossEntropyIn_eq_log_sum] at hcross
  change (∑ j, p.prob j * (-Real.log (r.prob j))) / Real.log (a : ℝ) <
    Real.log (a : ℝ)/Real.log (a : ℝ) at hcross
  have hlt := (div_lt_div_iff_of_pos_right hlog).mp hcross
  have hsum : (∑ j, p.prob j * Real.log ((a : ℝ)*r.prob j)) =
      Real.log (a : ℝ) - ∑ j, p.prob j * (-Real.log (r.prob j)) := by
    calc
      _ = ∑ j, (p.prob j * Real.log (a : ℝ) -
          p.prob j * (-Real.log (r.prob j))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.log_mul haP.ne' (hr j).ne']
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,p.sum_eq_one,one_mul]
  have hscale (j : Fin a) : v j = V*p.prob j := by
    change v j = V*(v j/V)
    rw [mul_comm,div_mul_cancel₀ _ hV.ne']
  refine ⟨r,hr,?_⟩
  calc
    0 < V * (∑ j, p.prob j * Real.log ((a : ℝ)*r.prob j)) :=
      mul_pos hV (by rw [hsum]; exact sub_pos.mpr hlt)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,← hscale j]

private def rowObservation {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (t : ℕ) : Fin q × Fin a :=
  ((M.run x y t).state,M.emission x y t)

private def rowFrequency {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (c : Fin a) (t : ℕ) : ℝ :=
  Algthermo.frequency (fun i => rowObservation M x y i = (p,c)) t

private theorem row_degree {a q : ℕ} (M : CompleteDriver a a (Fin q)) (p : Fin q) :
    M.degree p = a := by
  cases h : M.table p <;> simp only [CompleteDriver.degree,h]

private theorem row_marginal {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (n : ℕ) :
    M.stateFrequency x y p n = ∑ c, rowFrequency M x y p c n := by
  classical
  let z := rowObservation M x y
  let score : Fin q × Fin a → ℝ := fun e => if e.1=p then 1 else 0
  calc
    _ = (∑ t ∈ Finset.range n, score (z t))/(n : ℝ) := by
      change Algthermo.frequency (fun t => (M.run x y t).state=p) n = _
      rw [Algthermo.event_frequency_eq_sum]
      apply congrArg (fun u : ℝ => u/(n : ℝ))
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : (M.run x y t).state = p
      · simp [score,z,rowObservation,ht]
      · simp [score,z,rowObservation,ht]
    _ = ∑ e : Fin q × Fin a, Algthermo.frequency (fun t => z t=e) n * score e :=
      Algthermo.affineEmpiricalScore_eq z score n
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · simp only [score,ite_eq_left rfl,mul_one,rowFrequency,z]
      · intro u _ hu
        simp [score,hu]
      · intro hp
        exact (hp (Finset.mem_univ _)).elim

private theorem row_tag_frequency {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (c : Fin a ⊕ Fin a)
    (hc : M.allowed p c) (n : ℕ) :
    M.edgeFrequency x y p c n = rowFrequency M x y p (Sum.elim id id c) n := by
  classical
  unfold CompleteDriver.edgeFrequency rowFrequency Algthermo.frequency
  apply congrArg (fun k : ℕ => (k : ℝ)/(n : ℝ))
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter,rowObservation,Prod.mk.injEq]
  constructor
  · rintro ⟨ht,hp,he⟩
    refine ⟨ht,hp,?_⟩
    change Sum.elim id id (M.readLabel x y (M.run x y t)) = Sum.elim id id c
    rw [he]
  · rintro ⟨ht,hp,he⟩
    refine ⟨ht,hp,?_⟩
    have hread : M.table (M.run x y t).state = M.table p := congrArg M.table hp
    cases hb : M.table p with
    | inl f =>
        cases c with
        | inl c =>
            rw [hb] at hread
            change Sum.elim id id (M.readLabel x y (M.run x y t)) = c at he
            rw [CompleteDriver.readLabel,hread] at he ⊢
            exact congrArg Sum.inl he
        | inr c => simp [CompleteDriver.allowed,hb] at hc
    | inr f =>
        cases c with
        | inl c => simp [CompleteDriver.allowed,hb] at hc
        | inr c =>
            rw [hb] at hread
            change Sum.elim id id (M.readLabel x y (M.run x y t)) = c at he
            rw [CompleteDriver.readLabel,hread] at he ⊢
            exact congrArg Sum.inr he

private theorem observation_simplex {a q : ℕ} (obs : ℕ → Fin q × Fin a) (n : ℕ) (hn : 0 < n) :
    (fun e : Fin q × Fin a => Algthermo.frequency
      (fun t => obs t =
        e) n) ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex (Fin q × Fin a) := by
  constructor
  · intro e
    exact (Algthermo.frequency_mem_unitInterval _ _).1
  · have h := Algthermo.affineEmpiricalScore_eq obs (fun _ => 1) n
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,div_self hnR]
      using h.symm

/-- Theorem 1: accumulated log gain at a single pre-read state.
All other transitions have zero gain. -/
def codingRowScore {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (r : LetterDistribution a) (n : ℕ) : ℝ := by
  classical
  exact ∑ t ∈ Finset.range n,
    if (M.run x y t).state=p then Real.log ((a : ℝ)*r.prob (M.emission x y t)) else 0

/-- A nonuniform limiting row gives positive physical-time log gain for
a full-support coding distribution on the letters of that row. -/
private theorem gain_of_observation {a q : ℕ} (ha : 2 ≤ a)
    (obs : ℕ → Fin q × Fin a) (p : Fin q) (c : Fin a)
    (hnot : ¬ Tendsto (fun n => Algthermo.frequency (fun t => obs t = (p,c)) n -
      (∑ j : Fin a, Algthermo.frequency (fun t => obs t = (p,j)) n)/(a : ℝ))
        atTop (𝓝 0)) :
    ∃ r : LetterDistribution a, (∀ c, 0 < r.prob c) ∧ ∃ g : ℝ, 0 < g ∧
      ∀ N : ℕ, ∃ n ≥ N, g*(n : ℝ) ≤ ∑ t ∈ Finset.range n,
        if (obs t).1=p then Real.log ((a : ℝ)*r.prob (obs t).2) else 0 := by
  classical
  let D n := Algthermo.frequency (fun t => obs t = (p,c)) n -
    (∑ j : Fin a, Algthermo.frequency (fun t => obs t = (p,j)) n)/(a : ℝ)
  have hsimplex (n : ℕ) (hn : 0 < n) :
      (fun e : Fin q × Fin a => Algthermo.frequency (fun t => obs t = e) n) ∈
        Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex (Fin q × Fin a) :=
          observation_simplex obs n hn
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (D n) 0 := by
    by_contra hn
    apply hnot
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    by_contra htail
    apply hn
    refine ⟨ε,hε,?_⟩
    intro N
    by_contra hN
    exact htail ⟨N,fun n hn => lt_of_not_ge (fun he => hN ⟨n,hn,he⟩)⟩
  obtain ⟨ε,hε,hcutexists⟩ := hex
  let cut (n : ℕ) := Classical.choose (hcutexists (n+1))
  have hcut (n : ℕ) : n+1 ≤ cut n := (Classical.choose_spec (hcutexists (n+1))).1
  have hdist (n : ℕ) : ε ≤ dist (D (cut n)) 0 :=
    (Classical.choose_spec (hcutexists (n+1))).2
  obtain ⟨v,hv,φ,hφ,hlim⟩ :=
    (Agafonov.MatrixNormality.ClassifierMachine.isCompact_probabilitySimplex (Fin q × Fin
      a)).tendsto_subseq
    (fun n => hsimplex (cut n) ((Nat.succ_pos n).trans_le (hcut n)))
  let f := cut ∘ φ
  have hcutlim : Tendsto cut atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hn.trans ((Nat.le_succ n).trans (hcut n))
  have hf : Tendsto f atTop atTop := hcutlim.comp hφ.tendsto_atTop
  have hcoord (e : Fin q × Fin a) : Tendsto (fun n =>
      Algthermo.frequency (fun t => obs t=e) (f n))
      atTop (𝓝 (v e)) := hlim.apply_nhds e
  have hrow := tendsto_finsetSum Finset.univ (fun j _ => hcoord (p,j))
  have hD : Tendsto (fun n => D (f n)) atTop
      (𝓝 (v (p,c)-(∑ j : Fin a, v (p,j))/(a : ℝ))) :=
    (hcoord (p,c)).sub (hrow.div_const (a : ℝ))
  have hdef : v (p,c) ≠ (∑ j : Fin a, v (p,j))/(a : ℝ) := by
    intro h
    rw [h,sub_self] at hD
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hD ε hε
    exact (not_lt_of_ge (hdist (φ N))) (hN N le_rfl)
  obtain ⟨r,hr,hgain⟩ := coding_row_entropy_gain ha
    (fun j => v (p,j)) (fun j => hv.1 (p,j)) c hdef
  let score : Fin q × Fin a → ℝ := fun e =>
    if e.1=p then Real.log ((a : ℝ)*r.prob e.2) else 0
  have hs : 0 < ∑ e, v e * score e := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single p]
    · simpa only [score,ite_eq_left rfl] using hgain
    · intro s _ hs
      simp [score,hs]
    · intro hp
      exact (hp (Finset.mem_univ _)).elim
  obtain ⟨g,hg,hco⟩ := Algthermo.affineEmpiricalScore_cofinal
    obs score v f hf hcoord hs
  exact ⟨r,hr,g,hg,hco⟩

/-- Theorem 1: a local discrepancy gives a strictly positive
physical-time cofinal score. The limiting row may have zeros;
the coding law, unlike the limiting row, has full support. -/
theorem coding_defect_score {a q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a a (Fin q)) (x y : ℕ → Fin a)
    (hbad : ¬ M.LocalBalanced x y) :
    ∃ p : Fin q, ∃ r : LetterDistribution a, (∀ c, 0 < r.prob c) ∧
      ∃ g : ℝ, 0 < g ∧ ∀ N : ℕ, ∃ n ≥ N, g*(n : ℝ) ≤ codingRowScore M x y p r n := by
  classical
  obtain ⟨p,hp⟩ := not_forall.mp hbad
  obtain ⟨tag,htag⟩ := not_forall.mp hp
  have hallowed : M.allowed p tag := by
    by_contra hn
    exact htag (fun h => (hn h).elim)
  let c : Fin a := Sum.elim id id tag
  let D (n : ℕ) := rowFrequency M x y p c n -
    (∑ j, rowFrequency M x y p j n)/(a : ℝ)
  have hnot : ¬ Tendsto D atTop (𝓝 0) := by
    intro h
    apply htag
    intro _
    apply h.congr
    intro n
    change rowFrequency M x y p c n -
      (∑ j, rowFrequency M x y p j n)/(a : ℝ) = _
    rw [← row_tag_frequency M x y p tag hallowed n,
      ← row_marginal M x y p n,row_degree]
  obtain ⟨r,hr,g,hg,hco⟩ :=
    gain_of_observation ha (rowObservation M x y) p c hnot
  exact ⟨p,r,hr,g,hg,hco⟩

/-- Accumulated marked-row score on the primary tape. At a primary
state, the score uses the digit at the actual primary cursor. -/
def codingPrimaryRowScore {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Fin q) (r : LetterDistribution a) (n : ℕ) : ℝ := by
  classical
  exact ∑ t ∈ Finset.range n, if (M.run x y t).state = p then
    Real.log ((a : ℝ)*r.prob (x (M.run x y t).left)) else 0

/-- The untagged and primary-row scores agree at a left-reading state. -/
theorem codingPrimaryRowScore_common {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (hp : M.leftSide p)
    (r : LetterDistribution a) (n : ℕ) :
    codingPrimaryRowScore M x y p r n = codingRowScore M x y p r n := by
  classical
  unfold codingPrimaryRowScore codingRowScore
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : (M.run x y t).state = p
  · cases ht : M.table p <;>
      simp_all [CompleteDriver.emission, CompleteDriver.readLabel, CompleteDriver.leftSide]
  · simp [h]

/-- A primary row with nonvanishing discrepancy admits positive cofinal
gain using only that row's primary symbols. -/
theorem coding_primary_defect_score {a b q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a b (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (p : Fin q) (c : Fin a) (hp : M.leftSide p)
    (hn : ¬ Tendsto (fun t => M.edgeFrequency x y p (.inl c) t -
      M.stateFrequency x y p t / (M.degree p : ℝ)) atTop (𝓝 0)) :
    ∃ r : LetterDistribution a, (∀ c, 0 < r.prob c) ∧ ∃ g : ℝ, 0 < g ∧
      ∀ N : ℕ, ∃ n ≥ N, g*(n : ℝ) ≤ codingPrimaryRowScore M x y p r n := by
  classical
  let obs (t : ℕ) := ((M.run x y t).state, x (M.run x y t).left)
  have hrow : ∃ f, M.table p = Sum.inl f := by
    cases h : M.table p with
    | inl f => exact ⟨f, rfl⟩
    | inr f => simp [CompleteDriver.leftSide, h] at hp
  obtain ⟨f, hf⟩ := hrow
  have he (j : Fin a) (n : ℕ) :
      Algthermo.frequency (fun t => obs t = (p,j)) n = M.edgeFrequency x y p (.inl j) n := by
    unfold Algthermo.frequency CompleteDriver.edgeFrequency
    apply congrArg (fun k : ℕ => (k : ℝ)/(n : ℝ))
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    by_cases hs : (M.run x y t).state = p
    · simp [obs, hs, CompleteDriver.readLabel, hf]
    · simp [obs, hs]
  have hz (j : Fin b) (n : ℕ) : M.edgeFrequency x y p (.inr j) n = 0 := by
    unfold CompleteDriver.edgeFrequency
    have H (t : ℕ) : ¬ ((M.run x y t).state = p ∧
        M.readLabel x y (M.run x y t) = .inr j) := by
      rintro ⟨hs, h⟩
      simp [CompleteDriver.readLabel, hs, hf] at h
    simp [H]
  have hm (n : ℕ) :
      (∑ j : Fin a, Algthermo.frequency (fun t => obs t = (p,j)) n) =
        M.stateFrequency x y p n := by
    simp_rw [he]
    have H := M.stateFrequency_eq_sum_edges x y p n
    rwa [Fintype.sum_sum_type, Finset.sum_congr rfl (fun j _ => hz j n),
      Finset.sum_const_zero, add_zero] at H
  apply gain_of_observation ha obs p c
  intro h
  apply hn
  apply h.congr
  intro t
  rw [he,hm]
  simp only [CompleteDriver.degree,hf]

private def rowGambler {a q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a a (Fin q)) (p : Fin q)
    (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c) :
    PositiveGambler (Fin a) (Fin q) := by
  classical
  let G : PositiveGambler (Fin a) (Fin q) :=
    { start := M.start
      step := (M.emissionSelector (fun _ => true)).step
      factor := fun s c => if s=p then (a : ℝ)*r.prob c else 1
      factor_pos := by
        intro s c
        split
        · exact mul_pos (Nat.cast_pos.mpr (by omega)) (hr c)
        · exact zero_lt_one
      fair := by
        intro s
        by_cases hs : s=p
        · simp only [ite_eq_left hs,← Finset.mul_sum,r.sum_eq_one,mul_one,Fintype.card_fin]
        · simp [hs] }
  exact G

private theorem row_gambler_run {a q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a a (Fin q)) (p : Fin q) (r : LetterDistribution a)
    (hr : ∀ c, 0 < r.prob c) (s : Fin q) (u : List (Fin a)) :
    (rowGambler ha M p r hr).run s u =
      (M.emissionSelector (fun _ => true)).run s u := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih =>
      exact ih ((M.emissionSelector (fun _ => true)).step s c)

private theorem row_gambler_log {a q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a a (Fin q)) (x y : ℕ → Fin a)
    (p : Fin q) (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c) (n : ℕ) :
    Real.log ((rowGambler ha M p r hr).capital M.start
      (prefixList (M.emission x y) n)) = codingRowScore M x y p r n := by
  classical
  let G := rowGambler ha M p r hr
  induction n with
  | zero => simp [prefix_zero,PositiveGambler.capital,codingRowScore]
  | succ n ih =>
      have hs : prefixList (M.emission x y) (n+1) =
          prefixList (M.emission x y) n ++ [M.emission x y n] := by
        rw [prefix_add]
        simp [prefixList]
      have hrun : G.run M.start (prefixList (M.emission x y) n) =
          (M.run x y n).state :=
        (row_gambler_run ha M p r hr M.start _).trans
          (M.emissionSelector_run (fun _ => true) x y n)
      change Real.log (G.capital M.start (prefixList (M.emission x y) n)) =
        codingRowScore M x y p r n at ih
      change Real.log (G.capital M.start (prefixList (M.emission x y) (n+1))) = _
      rw [hs,G.capital_append,
        Real.log_mul (G.capital_pos _ _).ne' (G.capital_pos _ _).ne',ih,hrun]
      unfold codingRowScore
      rw [Finset.sum_range_succ]
      apply congrArg (fun u : ℝ => (∑ t ∈ Finset.range n,
        if (M.run x y t).state=p then Real.log ((a : ℝ)*r.prob (M.emission x y t))
          else 0) + u)
      change Real.log ((if (M.run x y n).state=p then
          (a : ℝ)*r.prob (M.emission x y n) else 1)*1) = _
      rw [mul_one]
      by_cases h : (M.run x y n).state=p
      · rw [ite_eq_left h,ite_eq_left h]
      · rw [ite_eq_right h,ite_eq_right h,Real.log_one]

/-- Theorem 1: on normal marginals a locally defective complete
schedule must consume both tapes without bound. Otherwise its
copying emission is normal and the positive log score contradicts
the existing finite-state gambler theorem. -/
theorem coding_defect_productive {a q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a a (Fin q)) (x y : ℕ → Fin a)
    (hx : IsNormal x) (hy : IsNormal y) (hbad : ¬ M.LocalBalanced x y) :
    M.toSerial.Productive x y := by
  classical
  by_contra hn
  have hnormal := starving_emission_normal ha M x y hx hy hn
  obtain ⟨p,r,hr,g,hg,hco⟩ := coding_defect_score ha M x y hbad
  let G := rowGambler ha M p r hr
  obtain ⟨N,hN⟩ := G.normal_no_exponential_growth (by omega : 0 < a)
    M.start (M.emission x y) hnormal g hg
  obtain ⟨n,hn,hgain⟩ := hco (max N 1)
  have hlt := hN n ((le_max_left N 1).trans hn)
  change Real.log (G.capital M.start (prefixList (M.emission x y) n))/(n : ℝ) < g at hlt
  rw [row_gambler_log ha M x y p r hr n] at hlt
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (not_lt_of_ge ((le_div_iff₀ hnR).mpr hgain)) hlt

/-- The finite serial coding obligation after the entropy step.
Only one marked primary-reading state is required to have
nonuniform coding weights. -/
def RowGainCompilerStatement : Prop :=
  ∀ (a : ℕ) (ha : 2 ≤ a) (x y : ℕ → Fin a) (q : ℕ)
    (M : CompleteDriver a a (Fin q)) (p : Fin q) (r : LetterDistribution a)
    (g : ℝ), M.toSerial.Productive x y → M.leftSide p →
    (∀ c, 0 < r.prob c) → 0 < g →
    (∀ N : ℕ, ∃ n ≥ N, g*(n : ℝ) ≤ codingRowScore M x y p r n) →
    ∃ (d : ℕ) (hd : 2 ≤ d) (s : ℕ) (C : SerialTransducer a a d (Fin s)),
      C.SliceCompressor ∧ C.Accepts x y ∧ C.normalizedRatio ha hd x y < 1

private theorem row_score_exchange {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (r : LetterDistribution a) (n : ℕ) :
    codingRowScore M.exchange y x p r n = codingRowScore M x y p r n := by
  classical
  unfold codingRowScore
  apply Finset.sum_congr rfl
  intro t _
  have hs : (M.exchange.run y x t).state = (M.run x y t).state := by
    rw [M.exchange_run]; rfl
  rw [hs,M.exchange_emission]

private theorem row_productive_exchange {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (hp : M.toSerial.Productive x y) :
    M.exchange.toSerial.Productive y x := by
  constructor
  · intro t
    rw [CompleteDriver.toSerial_run]
    rfl
  · intro N
    obtain ⟨t,c,hc,hl,hr⟩ := hp.2 N
    rw [CompleteDriver.toSerial_run] at hc
    have he := Option.some.inj hc
    refine ⟨t,M.exchange.run y x t,CompleteDriver.toSerial_run _ _ _ _,?_,?_⟩
    · rw [M.exchange_run,he]
      exact hr
    · rw [M.exchange_run,he]
      exact hl

/-- Theorem 1, forward coding direction: the remaining serial
encoder contract, applied to the positively scoring row in the
appropriate orientation, implies the frozen imbalance statement. -/
theorem imbalanceCoding_of_row_compiler (hc : RowGainCompilerStatement) :
    ImbalanceCodingStatement := by
  intro a ha x y hx hy q M hbad
  have hp := coding_defect_productive ha M x y hx hy hbad
  obtain ⟨p,r,hr,g,hg,hgain⟩ := coding_defect_score ha M x y hbad
  cases ht : M.table p with
  | inl f =>
      have hleft : M.leftSide p := by simp [CompleteDriver.leftSide,ht]
      obtain ⟨d,hd,s,C,hC,hacc,hshort⟩ := hc a ha x y q M p r g hp hleft hr hg hgain
      exact ⟨d,hd,s,C,hC,Or.inl ⟨hacc,hshort⟩⟩
  | inr f =>
      have hleft : M.exchange.leftSide p := by
        simp [CompleteDriver.leftSide,CompleteDriver.exchange,ht,Sum.swap]
      have hgain' (N : ℕ) : ∃ n ≥ N, g*(n : ℝ) ≤ codingRowScore M.exchange y x p r n := by
        obtain ⟨n,hn,he⟩ := hgain N
        exact ⟨n,hn,by rw [row_score_exchange]; exact he⟩
      obtain ⟨d,hd,s,C,hC,hacc,hshort⟩ := hc a ha y x q M.exchange p r g
        (row_productive_exchange M x y hp) hleft hr hg hgain'
      exact ⟨d,hd,s,C,hC,Or.inr ⟨hacc,hshort⟩⟩

end
end Agafonov.Becher.A3
