/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Segments.Base

/-! # Binary entropy and crossing counts -/

@[expose] public section

namespace Halving.Segments

open Finset Real

noncomputable section

open scoped Classical in
theorem binEntropy_le_cross {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h1 : 0 < q → 0 < r) (h2 : q < 1 → r < 1) :
    binEntropy q ≤ q * (-log r) + (1 - q) * (-log (1 - r)) := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (0 < a → 0 < b) → a - b ≤ a * log a - a * log b := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with ha' | ha'
    · have hb' := hab ha'
      have h := one_sub_inv_le_log_of_pos (div_pos ha' hb')
      rw [log_div ha'.ne' hb'.ne', inv_div] at h
      have h' := mul_le_mul_of_nonneg_left h ha'.le
      have e : a * (1 - b / a) = a - b := by field_simp
      rw [e, mul_sub] at h'
      exact h'
    · subst ha'; simp; linarith
  have e1 := key q r hq0 hr0 h1
  have e2 := key (1 - q) (1 - r) (by linarith) (by linarith)
    (fun h => by have := h2 (by linarith); linarith)
  have hb : binEntropy q = -(q * log q) - (1 - q) * log (1 - q) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [negMulLog_def]; ring
  rw [hb]
  simp only [mul_neg]
  linarith

open scoped Classical in
theorem binEntropy_le_of_out {q a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (h : q < a ∨ 1 - a < q) : binEntropy q ≤ binEntropy a := by
  have hm := binEntropy_strictMonoOn.monotoneOn
  have ha2 : a ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨ha0, by norm_num; linarith⟩
  rcases h with h | h
  · exact hm ⟨hq0, by norm_num; linarith⟩ ha2 h.le
  · rw [← binEntropy_one_sub q]
    exact hm ⟨by linarith, by norm_num; linarith⟩ ha2 (by linarith)

open scoped Classical in
theorem neg_logb_one_sub_pos {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < -logb 2 (1 - a) := by
  have := logb_neg (b := 2) one_lt_two (by linarith) (by linarith : 1 - a < 1)
  linarith

open scoped Classical in
theorem int_div_bounds {v D c : ℤ} (hD : 0 < D) (h : v / D = c) : c * D ≤ v ∧ v < c * D + D := by
  have h1 := Int.mul_ediv_add_emod v D
  have h2 := Int.emod_nonneg v hD.ne'
  have h3 := Int.emod_lt_of_pos v hD
  rw [h] at h1
  exact ⟨by linarith [mul_comm D c], by linarith [mul_comm D c]⟩

open scoped Classical in
theorem int_div_eq_of_bounds {v D c : ℤ} (hD : 0 < D) (h1 : c * D ≤ v) (h2 : v < c * D + D) :
    v / D = c := by
  have e : v = (v - c * D) + D * c := by ring
  rw [e, Int.add_mul_ediv_left _ _ hD.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]
  ring

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω) {β : Type*} (P : Ω → β)

open scoped Classical in
theorem E_add (f g : Ω → ℝ) : T.E (fun ω => f ω + g ω) = T.E f + T.E g := by
  simp only [E, mul_add, sum_add_distrib]

open scoped Classical in
theorem E_const_mul (c : ℝ) (f : Ω → ℝ) : T.E (fun ω => c * f ω) = c * T.E f := by
  simp only [E, mul_sum]; exact sum_congr rfl fun ω _ => by ring

open scoped Classical in
theorem E_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : T.E f ≤ T.E g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (T.μ_pos ω).le

open scoped Classical in
theorem E_const (c : ℝ) : T.E (fun _ => c) = c := by
  simp only [E, ← sum_mul, T.μ_sum, one_mul]

open scoped Classical in
theorem E_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ T.E f :=
  sum_nonneg fun ω _ => mul_nonneg (T.μ_pos ω).le (h ω)

open scoped Classical in
theorem E_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    T.E (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, T.E (f i) := by
  simp only [E, mul_sum]; exact sum_comm

open scoped Classical in
theorem sum_range_eq_sum_ite (n N : ℕ) (hn : n ≤ N) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f i = ∑ i ∈ range N, (if i < n then f i else 0) := by
  rw [← sum_filter]
  congr 1
  ext i; simp only [mem_range, mem_filter]; omega

open scoped Classical in
theorem E_path_eq (τ : Ω → ℕ) (N : ℕ) (hN : ∀ ω, τ ω ≤ N) (f : ℕ → Ω → ℝ) :
    T.E (fun ω => ∑ i ∈ range (τ ω), f i ω) =
      ∑ i ∈ range N, ∑ ω, T.μ ω * (if i < τ ω then f i ω else 0) := by
  have h : ∀ ω, ∑ i ∈ range (τ ω), f i ω = ∑ i ∈ range N, (if i < τ ω then f i ω else 0) :=
    fun ω => sum_range_eq_sum_ite _ _ (hN ω) _
  unfold E
  simp_rw [h, mul_sum]
  exact sum_comm

open scoped Classical in
theorem E_path_le (τ : Ω → ℕ) (f g : ℕ → Ω → ℝ)
    (h : ∀ i, ∑ ω, T.μ ω * (if i < τ ω then f i ω else 0) ≤
      ∑ ω, T.μ ω * (if i < τ ω then g i ω else 0)) :
    T.E (fun ω => ∑ i ∈ range (τ ω), f i ω) ≤ T.E (fun ω => ∑ i ∈ range (τ ω), g i ω) := by
  have hN : ∀ ω, τ ω ≤ univ.sup τ := fun ω => le_sup (mem_univ ω)
  rw [T.E_path_eq τ _ hN f, T.E_path_eq τ _ hN g]
  exact sum_le_sum fun i _ => h i

open scoped Classical in
theorem sum_ite_le_of_cellP (i : ℕ) (Q : Ω → Prop) [DecidablePred Q] (g g' : Ω → ℝ)
    (hQ : ∀ ω ω', ω' ∈ T.cellP P i ω → (Q ω' ↔ Q ω))
    (hfib : ∀ ω₀, Q ω₀ →
      ∑ ω ∈ T.cellP P i ω₀, T.μ ω * g ω ≤ ∑ ω ∈ T.cellP P i ω₀, T.μ ω * g' ω) :
    ∑ ω, T.μ ω * (if Q ω then g ω else 0) ≤ ∑ ω, T.μ ω * (if Q ω then g' ω else 0) := by
  have e : ∀ g : Ω → ℝ, ∑ ω, T.μ ω * (if Q ω then g ω else 0) =
      ∑ ω, T.μ ω * (if Q ω then 1 else 0) * g ω := fun g =>
    sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [e g, e g']
  refine T.sum_le_sum_of_cellP P i _ g g' ?_ ?_ ?_
  · intro ω ω' h
    by_cases hq : Q ω <;> simp [hq, hQ ω ω' h]
  · intro ω; split_ifs <;> norm_num
  · intro ω₀ hp
    by_cases hq : Q ω₀
    · exact hfib ω₀ hq
    · simp [hq] at hp

open scoped Classical in
theorem path_le (τ : Ω → ℕ) (hτ : T.IsStop τ) (Q : ℕ → Ω → Prop) [∀ i ω, Decidable (Q i ω)]
    (g g' : ℕ → Ω → ℝ)
    (hQ : ∀ i ω ω', ω' ∈ T.cellP P i ω → (Q i ω' ↔ Q i ω))
    (hfib : ∀ i ω₀, i < τ ω₀ → Q i ω₀ →
      ∑ ω ∈ T.cellP P i ω₀, T.μ ω * g i ω ≤ ∑ ω ∈ T.cellP P i ω₀, T.μ ω * g' i ω) :
    T.E (fun ω => ∑ i ∈ range (τ ω), if Q i ω then g i ω else 0) ≤
      T.E (fun ω => ∑ i ∈ range (τ ω), if Q i ω then g' i ω else 0) := by
  refine T.E_path_le τ _ _ fun i => ?_
  simp only [← ite_and]
  refine T.sum_ite_le_of_cellP P i (fun ω => i < τ ω ∧ Q i ω) (g i) (g' i) ?_ ?_
  · intro ω ω' h
    rw [hτ i ω ω' ((T.mem_cellP P).1 h).2, hQ i ω ω' h]
  · intro ω₀ hq
    exact hfib i ω₀ hq.1 hq.2

open scoped Classical in
theorem mem_cell_of_mem_cellP {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    ω' ∈ T.cellP triv i ω := (T.mem_cell).2 ((T.mem_cellP P).1 h).2

open scoped Classical in
theorem leftP_pos_iff (i : ℕ) (ω : Ω) :
    0 < T.leftP P i ω ↔ ∃ ω' ∈ T.cellP P i ω, T.IsLeft i ω' := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have he : T.leftSet P i ω = ∅ := by
      unfold leftSet; rw [filter_eq_empty_iff]; exact hne
    unfold leftP at h; rw [he] at h; simp [mass] at h
  · rintro ⟨ω', h1, h2⟩
    exact div_pos (T.mass_pos (mem_filter.2 ⟨h1, h2⟩)) (T.cmP_pos P i ω)

open scoped Classical in
theorem one_sub_leftP (i : ℕ) (ω : Ω) :
    1 - T.leftP P i ω =
      T.mass ((T.cellP P i ω).filter fun ω' => ¬ T.IsLeft i ω') / T.cmP P i ω := by
  rw [T.mass_right P, leftP]
  field_simp [(T.cmP_pos P i ω).ne']

open scoped Classical in
theorem leftP_lt_one_iff (i : ℕ) (ω : Ω) :
    T.leftP P i ω < 1 ↔ ∃ ω' ∈ T.cellP P i ω, ¬ T.IsLeft i ω' := by
  rw [← sub_pos, T.one_sub_leftP P]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have he : ((T.cellP P i ω).filter fun ω' => ¬ T.IsLeft i ω') = ∅ := by
      rw [filter_eq_empty_iff]; intro x hx; simpa using hne x hx
    rw [he] at h; simp [mass] at h
  · rintro ⟨ω', h1, h2⟩
    exact div_pos (T.mass_pos (mem_filter.2 ⟨h1, h2⟩)) (T.cmP_pos P i ω)

open scoped Classical in
theorem gibbs_cell (i : ℕ) (ω₀ : Ω) :
    ∑ ω ∈ T.cellP P i ω₀, T.μ ω * T.infoP P i ω ≤ ∑ ω ∈ T.cellP P i ω₀, T.μ ω * T.J i ω := by
  rw [T.sum_cellP_infoP P]
  have hJ : ∀ ω ∈ T.cellP P i ω₀, T.J i ω = if T.IsLeft i ω then -logb 2 (T.left i ω₀)
      else -logb 2 (1 - T.left i ω₀) :=
    fun ω h => T.infoP_eq_ite triv (T.mem_cell_of_mem_cellP P h)
  rw [sum_congr rfl fun ω h => by rw [hJ ω h], T.sum_cellP_ite P]
  apply mul_le_mul_of_nonneg_left _ (T.cmP_pos P i ω₀).le
  have h1 : 0 < T.leftP P i ω₀ → 0 < T.left i ω₀ := by
    intro h
    obtain ⟨ω', h1, h2⟩ := (T.leftP_pos_iff P i ω₀).1 h
    exact (T.leftP_pos_iff triv i ω₀).2 ⟨ω', T.mem_cell_of_mem_cellP P h1, h2⟩
  have h2 : T.leftP P i ω₀ < 1 → T.left i ω₀ < 1 := by
    intro h
    obtain ⟨ω', h1, h2⟩ := (T.leftP_lt_one_iff P i ω₀).1 h
    exact (T.leftP_lt_one_iff triv i ω₀).2 ⟨ω', T.mem_cell_of_mem_cellP P h1, h2⟩
  have hg := binEntropy_le_cross (T.leftP_nonneg P i ω₀) (T.leftP_le_one P i ω₀)
    (T.leftP_nonneg triv i ω₀) (T.leftP_le_one triv i ω₀) h1 h2
  have e : T.leftP P i ω₀ * -logb 2 (T.left i ω₀) + (1 - T.leftP P i ω₀) * -logb 2 (1 - T.left i ω₀)
      = (T.leftP P i ω₀ * -log (T.left i ω₀) + (1 - T.leftP P i ω₀) * -log (1 - T.left i ω₀))
        / log 2 := by
    unfold logb; ring
  rw [e]
  exact div_le_div_of_nonneg_right hg (log_pos one_lt_two).le

open scoped Classical in
theorem infoP_ge_of_bal {i : ℕ} {ω : Ω} {a : ℝ} (h1 : a ≤ T.leftP P i ω)
    (h2 : T.leftP P i ω ≤ 1 - a) : -logb 2 (1 - a) ≤ T.infoP P i ω := by
  unfold infoP
  have hp := T.pP_pos P i ω
  have hle : T.pP P i ω ≤ 1 - a := by
    rw [T.pP_eq P]; split_ifs
    · exact h2
    · linarith
  have := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp hle
  linarith

open scoped Classical in
theorem count_balanced_le (τ : Ω → ℕ) (Θ : ℝ) (hΘ : 0 ≤ Θ)
    (hthr : ∀ ω i, i < τ ω → (2 : ℝ) ^ (-Θ) < T.cm i ω) (lam : ℝ) (hl : 0 < lam)
    (hl' : lam < 1) (ω : Ω) :
    ∑ i ∈ range (τ ω), (if lam ≤ T.sb i ω then (1 : ℝ) else 0) ≤
      Θ / (-logb 2 (1 - lam)) + 1 := by
  have hc := neg_logb_one_sub_pos hl hl'
  rcases Nat.eq_zero_or_pos (τ ω) with h0 | hpos
  · rw [h0]; simp only [range_zero, sum_empty]; positivity
  · obtain ⟨n, hn⟩ : ∃ n, τ ω = n + 1 := ⟨τ ω - 1, by omega⟩
    rw [hn, sum_range_succ]
    have hJ : ∑ i ∈ range n, T.J i ω < Θ := by
      change ∑ i ∈ range n, T.infoP triv i ω < Θ
      rw [T.sum_infoP triv n ω]
      have h1 := hthr ω n (by omega)
      have h2 := logb_lt_logb one_lt_two (by positivity) h1
      rw [logb_rpow two_pos (by norm_num)] at h2
      have h0 : T.cmP triv 0 ω = 1 := T.cm_zero ω
      rw [h0, logb_one]
      change -Θ < logb 2 (T.cmP triv n ω) at h2
      linarith
    have hle : (∑ i ∈ range n, (if lam ≤ T.sb i ω then (1 : ℝ) else 0)) * (-logb 2 (1 - lam))
        ≤ ∑ i ∈ range n, T.J i ω := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      split_ifs with h
      · rw [one_mul]; exact T.J_ge_of_sb h
      · rw [zero_mul]; exact T.infoP_nonneg triv i ω
    have h3 : ∑ i ∈ range n, (if lam ≤ T.sb i ω then (1 : ℝ) else 0) ≤
        Θ / (-logb 2 (1 - lam)) := by
      rw [le_div_iff₀ hc]; linarith
    have h4 : (if lam ≤ T.sb n ω then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    linarith

open scoped Classical in
/-- The near given by `|x ω * 2 ^ i - ((T.key i ω : ℝ) + 1 / 2)| < κ`. -/
def Near (x : Ω → ℝ) (κ : ℝ) (i : ℕ) (ω : Ω) : Prop :=
  |x ω * 2 ^ i - ((T.key i ω : ℝ) + 1 / 2)| < κ

open scoped Classical in
/--
The filtered set `T.mass ((T.cellP P i ω).filter (T.Near x κ i)) / T.cmP P i ω` used by
`FlagTree`.
-/
def nearMass (x : Ω → ℝ) (κ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  T.mass ((T.cellP P i ω).filter (T.Near x κ i)) / T.cmP P i ω

open scoped Classical in
theorem nearMass_congr (x : Ω → ℝ) (κ : ℝ) {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.nearMass P x κ i ω' = T.nearMass P x κ i ω := by
  unfold nearMass; rw [T.cellP_congr P h, T.cmP_congr P h]

open scoped Classical in
/-- The numerical good at used in the flag tree estimate. -/
def GoodAt (lam α γ : ℝ) (r i : ℕ) (ω : Ω) : Prop :=
  lam ≤ T.sb i ω ∧ ∃ kL kR : ℤ, kL / 2 ^ r = 2 * T.key i ω ∧ kR / 2 ^ r = 2 * T.key i ω + 1 ∧
    α * T.cmP P i ω ≤ T.mass ((T.cellP P i ω).filter fun ω' => T.key (i + 1 + r) ω' = kL) ∧
    α * T.cmP P i ω ≤ T.mass ((T.cellP P i ω).filter fun ω' => T.key (i + 1 + r) ω' = kR) ∧
    γ * 2 ^ (r + 1) ≤ (kR : ℝ) - kL - 1

open scoped Classical in
theorem goodAt_congr (lam α γ : ℝ) (r : ℕ) {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.GoodAt P lam α γ r i ω' ↔ T.GoodAt P lam α γ r i ω := by
  have hk : T.key i ω' = T.key i ω := ((T.mem_cellP P).1 h).2
  unfold GoodAt
  rw [T.sb_congr hk, hk, T.cellP_congr P h, T.cmP_congr P h]

open scoped Classical in
theorem key_add_div (j r : ℕ) (ω : Ω) : T.key (j + r) ω / 2 ^ r = T.key j ω := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
      show j + (r + 1) = (j + r) + 1 by omega, T.key_succ, ih]

open scoped Classical in
theorem exists_heavy_fine (j r : ℕ) (c : ℤ) (G : Finset Ω)
    (hG : ∀ ω ∈ G, T.key (j + 1) ω = c) (hpos : 0 < T.mass G) :
    ∃ v : ℤ, v / 2 ^ r = c ∧
      T.mass G ≤ 2 ^ r * T.mass (G.filter fun ω => T.key (j + 1 + r) ω = v) ∧
      (G.filter fun ω => T.key (j + 1 + r) ω = v).Nonempty := by
  set D : ℤ := 2 ^ r with hD
  have hDpos : 0 < D := by positivity
  set S : Finset ℤ := Ico (c * D) (c * D + D) with hS
  have hmaps : ∀ ω ∈ G, T.key (j + 1 + r) ω ∈ S := by
    intro ω hω
    have h1 := T.key_add_div (j + 1) r ω
    rw [hG ω hω] at h1
    have := int_div_bounds hDpos h1
    rw [hS, mem_Ico]; exact this
  have hsum : ∑ v ∈ S, T.mass (G.filter fun ω => T.key (j + 1 + r) ω = v) = T.mass G := by
    unfold mass
    exact sum_fiberwise_of_maps_to hmaps _
  have hcardZ : (S.card : ℤ) = D := by
    rw [hS, Int.card_Ico, Int.toNat_of_nonneg (by linarith)]; ring
  have hcard : (S.card : ℝ) = 2 ^ r := by
    have h : ((S.card : ℤ) : ℝ) = ((D : ℤ) : ℝ) := by rw [hcardZ]
    rw [hD] at h; push_cast at h; exact h
  obtain ⟨v, hvS, hv⟩ : ∃ v ∈ S,
      T.mass G ≤ 2 ^ r * T.mass (G.filter fun ω => T.key (j + 1 + r) ω = v) := by
    by_contra hne
    push Not at hne
    have hne' : S.Nonempty := ⟨c * D, by rw [hS, mem_Ico]; constructor <;> linarith⟩
    have := sum_lt_sum_of_nonempty hne' hne
    rw [← mul_sum, hsum, sum_const, nsmul_eq_mul, hcard] at this
    linarith
  refine ⟨v, ?_, hv, ?_⟩
  · rw [hS, mem_Ico] at hvS
    exact int_div_eq_of_bounds hDpos hvS.1 hvS.2
  · rw [← ne_empty_iff_nonempty]
    intro he
    rw [he, show T.mass ∅ = 0 by simp [mass], mul_zero] at hv
    linarith

variable (x : Ω → ℝ) (hkey : ∀ i ω, T.key i ω = ⌊x ω * 2 ^ i⌋)
include hkey

open scoped Classical in
theorem left_far_bound {κ : ℝ} {i : ℕ} {ω : Ω} (hl : T.IsLeft i ω) (hn : ¬ T.Near x κ i ω) :
    x ω * 2 ^ i ≤ (T.key i ω : ℝ) + 1 / 2 - κ := by
  have h1 := Int.lt_floor_add_one (x ω * 2 ^ (i + 1))
  rw [← hkey (i + 1) ω, hl] at h1
  push_cast at h1
  rw [pow_succ] at h1
  have h2 : x ω * 2 ^ i < (T.key i ω : ℝ) + 1 / 2 := by linarith
  unfold Near at hn
  push Not at hn
  rw [abs_of_neg (by linarith)] at hn
  linarith

open scoped Classical in
theorem right_far_bound {κ : ℝ} {i : ℕ} {ω : Ω} (hl : ¬ T.IsLeft i ω)
    (hn : ¬ T.Near x κ i ω) : (T.key i ω : ℝ) + 1 / 2 + κ ≤ x ω * 2 ^ i := by
  rw [not_isLeft_iff] at hl
  have h1 := Int.floor_le (x ω * 2 ^ (i + 1))
  rw [← hkey (i + 1) ω, hl] at h1
  push_cast at h1
  rw [pow_succ] at h1
  have h2 : (T.key i ω : ℝ) + 1 / 2 ≤ x ω * 2 ^ i := by linarith
  unfold Near at hn
  push Not at hn
  rw [abs_of_nonneg (by linarith)] at hn
  linarith

open scoped Classical in
theorem fine_key_le (i r : ℕ) (ω : Ω) :
    (T.key (i + 1 + r) ω : ℝ) ≤ x ω * 2 ^ i * 2 ^ (r + 1) := by
  rw [hkey, mul_assoc, ← pow_add, show i + (r + 1) = i + 1 + r by omega]
  exact Int.floor_le _

open scoped Classical in
theorem fine_key_gt (i r : ℕ) (ω : Ω) :
    x ω * 2 ^ i * 2 ^ (r + 1) - 1 < (T.key (i + 1 + r) ω : ℝ) := by
  rw [hkey, mul_assoc, ← pow_add, show i + (r + 1) = i + 1 + r by omega]
  have := Int.lt_floor_add_one (x ω * 2 ^ (i + 1 + r))
  linarith

open scoped Classical in
theorem goodAt_of_bal {lam α1 κ : ℝ} {r i : ℕ} {ω : Ω} (hlam : lam ≤ T.sb i ω)
    (hb1 : α1 ≤ T.leftP P i ω) (hb2 : T.leftP P i ω ≤ 1 - α1)
    (hn : T.nearMass P x κ i ω < α1 / 2) (hα1 : 0 < α1) (hκr : 1 ≤ κ * 2 ^ r) :
    T.GoodAt P lam (α1 / 2 ^ (r + 1)) κ r i ω := by
  have hM := T.cmP_pos P i ω
  set F := T.cellP P i ω with hF
  set M := T.cmP P i ω with hMdef
  set k := T.key i ω with hk
  have hnear : T.mass (F.filter (T.Near x κ i)) < α1 / 2 * M := by
    unfold nearMass at hn; rw [div_lt_iff₀ hM] at hn; exact hn
  have hkF : ∀ ω' ∈ F, T.key i ω' = k := fun ω' h => ((T.mem_cellP P).1 h).2
  set GL := F.filter fun ω' => T.IsLeft i ω' ∧ ¬ T.Near x κ i ω' with hGL
  set GR := F.filter fun ω' => ¬ T.IsLeft i ω' ∧ ¬ T.Near x κ i ω' with hGR
  have hmGL : α1 / 2 * M < T.mass GL := by
    have e : T.mass (T.leftSet P i ω) = T.mass ((T.leftSet P i ω).filter (T.Near x κ i)) +
        T.mass ((T.leftSet P i ω).filter fun ω' => ¬ T.Near x κ i ω') := by
      unfold mass; rw [sum_filter_add_sum_filter_not]
    have e2 : ((T.leftSet P i ω).filter fun ω' => ¬ T.Near x κ i ω') = GL := by
      ext y; simp [leftSet, hGL, hF, and_assoc]
    have e3 : T.mass ((T.leftSet P i ω).filter (T.Near x κ i)) ≤ T.mass (F.filter (T.Near x κ i)) :=
      T.mass_mono (filter_subset_filter _ (filter_subset _ _))
    have e4 : α1 * M ≤ T.mass (T.leftSet P i ω) := by
      unfold leftP at hb1; rw [le_div_iff₀ hM] at hb1; exact hb1
    rw [e2] at e
    linarith
  have hmGR : α1 / 2 * M < T.mass GR := by
    have e : T.mass (F.filter fun ω' => ¬ T.IsLeft i ω') =
        T.mass ((F.filter fun ω' => ¬ T.IsLeft i ω').filter (T.Near x κ i)) +
        T.mass ((F.filter fun ω' => ¬ T.IsLeft i ω').filter fun ω' => ¬ T.Near x κ i ω') := by
      unfold mass; rw [sum_filter_add_sum_filter_not]
    have e2 : ((F.filter fun ω' => ¬ T.IsLeft i ω').filter fun ω' => ¬ T.Near x κ i ω') = GR := by
      ext y; simp [hGR, and_assoc]
    have e3 : T.mass ((F.filter fun ω' => ¬ T.IsLeft i ω').filter (T.Near x κ i)) ≤
        T.mass (F.filter (T.Near x κ i)) :=
      T.mass_mono (filter_subset_filter _ (filter_subset _ _))
    have e4 : α1 * M ≤ T.mass (F.filter fun ω' => ¬ T.IsLeft i ω') := by
      have h := T.one_sub_leftP P i ω
      have : α1 ≤ 1 - T.leftP P i ω := by linarith
      rw [h, le_div_iff₀ hM] at this; exact this
    rw [e2] at e
    linarith
  have hpos : 0 < α1 / 2 * M := by positivity
  obtain ⟨vL, hvL, hmL, ⟨yL, hyL⟩⟩ := T.exists_heavy_fine i r (2 * k) GL (by
    intro y hy
    rw [hGL, mem_filter] at hy
    have := hy.2.1; unfold IsLeft at this; rw [this, hkF y hy.1]) (by linarith)
  obtain ⟨vR, hvR, hmR, ⟨yR, hyR⟩⟩ := T.exists_heavy_fine i r (2 * k + 1) GR (by
    intro y hy
    rw [hGR, mem_filter] at hy
    have := hy.2.1; rw [not_isLeft_iff] at this; rw [this, hkF y hy.1]) (by linarith)
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  refine ⟨hlam, vL, vR, hvL, hvR, ?_, ?_, ?_⟩
  · have hsub : (GL.filter fun ω => T.key (i + 1 + r) ω = vL) ⊆
        F.filter fun ω' => T.key (i + 1 + r) ω' = vL := by
      intro y hy; rw [mem_filter] at hy ⊢; exact ⟨(mem_filter.1 hy.1).1, hy.2⟩
    have := T.mass_mono hsub
    have e : α1 / 2 ^ (r + 1) * M = (α1 / 2 * M) / 2 ^ r := by rw [pow_succ]; field_simp
    rw [e, div_le_iff₀ h2r]
    nlinarith
  · have hsub : (GR.filter fun ω => T.key (i + 1 + r) ω = vR) ⊆
        F.filter fun ω' => T.key (i + 1 + r) ω' = vR := by
      intro y hy; rw [mem_filter] at hy ⊢; exact ⟨(mem_filter.1 hy.1).1, hy.2⟩
    have := T.mass_mono hsub
    have e : α1 / 2 ^ (r + 1) * M = (α1 / 2 * M) / 2 ^ r := by rw [pow_succ]; field_simp
    rw [e, div_le_iff₀ h2r]
    nlinarith
  · rw [mem_filter] at hyL hyR
    have hyL1 := mem_filter.1 hyL.1
    have hyR1 := mem_filter.1 hyR.1
    have bL := T.left_far_bound x hkey hyL1.2.1 hyL1.2.2
    have bR := T.right_far_bound x hkey hyR1.2.1 hyR1.2.2
    rw [hkF yL hyL1.1] at bL
    rw [hkF yR hyR1.1] at bR
    have fL := T.fine_key_le x hkey i r yL
    have fR := T.fine_key_gt x hkey i r yR
    rw [hyL.2] at fL
    rw [hyR.2] at fR
    have p2 : (0 : ℝ) < 2 ^ (r + 1) := by positivity
    have m1 : x yL * 2 ^ i * 2 ^ (r + 1) ≤ ((k : ℝ) + 1 / 2 - κ) * 2 ^ (r + 1) :=
      mul_le_mul_of_nonneg_right bL p2.le
    have m2 : ((k : ℝ) + 1 / 2 + κ) * 2 ^ (r + 1) ≤ x yR * 2 ^ i * 2 ^ (r + 1) :=
      mul_le_mul_of_nonneg_right bR p2.le
    have e : κ * 2 ^ (r + 1) = 2 * (κ * 2 ^ r) := by rw [pow_succ]; ring
    nlinarith

omit hkey in
open scoped Classical in
theorem good_positions (x : Ω → ℝ) (hkey : ∀ i ω, T.key i ω = ⌊x ω * 2 ^ i⌋)
    (τ : Ω → ℕ) (hτ : T.IsStop τ) (Θ : ℝ) (hΘ : 0 ≤ Θ)
    (hthr : ∀ ω i, i < τ ω → (2 : ℝ) ^ (-Θ) < T.cm i ω)
    (lam0 α1 κ ε16 c4_3 η : ℝ) (r : ℕ)
    (hlam0 : 0 < lam0) (hlam0' : lam0 < 1) (hα1 : 0 < α1) (hα1' : α1 ≤ 1 / 2)
    (hκr : 1 ≤ κ * 2 ^ r)
    (h16 : T.E (fun ω => ∑ i ∈ range (τ ω), if T.sb i ω < lam0 then T.J i ω else 0) ≤ ε16)
    (h17 : c4_3 ≤ T.E (fun ω => ∑ i ∈ range (τ ω), T.infoP P i ω))
    (h18 : T.E (fun ω => ∑ i ∈ range (τ ω),
      if T.Near x κ i ω then T.infoP P i ω else 0) ≤ η) :
    c4_3 - ε16 - binEntropy α1 / log 2 * (Θ / (-logb 2 (1 - lam0)) + 1)
        - 2 / (α1 * (-logb 2 (1 - α1))) * η ≤
      T.E (fun ω => ∑ i ∈ range (τ ω),
        if T.GoodAt P lam0 (α1 / 2 ^ (r + 1)) κ r i ω then 1 else 0) := by
  set hα := binEntropy α1 / log 2 with hhα
  set c0 := -logb 2 (1 - lam0) with hc0def
  set c1 := -logb 2 (1 - α1) with hc1def
  have hc0 : 0 < c0 := neg_logb_one_sub_pos hlam0 hlam0'
  have hc1 : 0 < c1 := neg_logb_one_sub_pos hα1 (by linarith)
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hhα0 : 0 ≤ hα := div_nonneg (binEntropy_nonneg hα1.le (by linarith)) hlog2.le
  have mmaj : ∀ i ω ω', ω' ∈ T.cellP P i ω → T.sb i ω' = T.sb i ω :=
    fun i ω ω' h => T.sb_congr ((T.mem_cellP P).1 h).2
  have mleft : ∀ i ω ω', ω' ∈ T.cellP P i ω → T.leftP P i ω' = T.leftP P i ω :=
    fun i ω ω' h => T.leftP_congr P h
  have mnear : ∀ i ω ω', ω' ∈ T.cellP P i ω → T.nearMass P x κ i ω' = T.nearMass P x κ i ω :=
    fun i ω ω' h => T.nearMass_congr P x κ h
  have hA : T.E (fun ω => ∑ i ∈ range (τ ω), if T.sb i ω < lam0 then T.infoP P i ω else 0)
      ≤ ε16 := by
    refine le_trans (T.path_le P τ hτ (fun i ω => T.sb i ω < lam0) (fun i => T.infoP P i)
      (fun i => T.J i) ?_ ?_) h16
    · intro i ω ω' h; rw [mmaj i ω ω' h]
    · intro i ω₀ _ _; exact T.gibbs_cell P i ω₀
  have hB : T.E (fun ω => ∑ i ∈ range (τ ω),
      if lam0 ≤ T.sb i ω ∧ ¬ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1)
      then T.infoP P i ω else 0) ≤ hα * (Θ / c0 + 1) := by
    refine le_trans (T.path_le P τ hτ
      (fun i ω => lam0 ≤ T.sb i ω ∧ ¬ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1))
      (fun i => T.infoP P i) (fun _ _ => hα) ?_ ?_) ?_
    · intro i ω ω' h; rw [mmaj i ω ω' h, mleft i ω ω' h]
    · intro i ω₀ _ hq
      rw [T.sum_cellP_infoP P, ← sum_mul]
      change T.cmP P i ω₀ * (binEntropy (T.leftP P i ω₀) / log 2) ≤ T.cmP P i ω₀ * hα
      apply mul_le_mul_of_nonneg_left _ (T.cmP_pos P i ω₀).le
      apply div_le_div_of_nonneg_right _ hlog2.le
      apply binEntropy_le_of_out hα1.le hα1' (T.leftP_nonneg P i ω₀) (T.leftP_le_one P i ω₀)
      by_contra hc
      push Not at hc
      exact hq.2 ⟨hc.1, hc.2⟩
    · have : ∀ ω, (∑ i ∈ range (τ ω), if lam0 ≤ T.sb i ω ∧
          ¬ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) then hα else 0) ≤
          hα * (Θ / c0 + 1) := by
        intro ω
        calc (∑ i ∈ range (τ ω), if lam0 ≤ T.sb i ω ∧
              ¬ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) then hα else 0)
            ≤ ∑ i ∈ range (τ ω), hα * (if lam0 ≤ T.sb i ω then (1 : ℝ) else 0) := by
              apply sum_le_sum; intro i _
              by_cases h1 : lam0 ≤ T.sb i ω ∧ ¬ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1)
              · rw [ite_eq_left h1, ite_eq_left h1.1, mul_one]
              · rw [ite_eq_right h1]
                split_ifs
                · rw [mul_one]; exact hhα0
                · rw [mul_zero]
          _ = hα * ∑ i ∈ range (τ ω), (if lam0 ≤ T.sb i ω then (1 : ℝ) else 0) := by
              rw [mul_sum]
          _ ≤ hα * (Θ / c0 + 1) :=
              mul_le_mul_of_nonneg_left
                (T.count_balanced_le τ Θ hΘ hthr lam0 hlam0 hlam0' ω) hhα0
      calc _ ≤ T.E (fun _ => hα * (Θ / c0 + 1)) := T.E_mono this
        _ = _ := T.E_const _
  have hC : T.E (fun ω => ∑ i ∈ range (τ ω),
      if lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1)
      then T.infoP P i ω else 0) ≤
      T.E (fun ω => ∑ i ∈ range (τ ω),
      if lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1)
      then 1 else 0) := by
    refine T.path_le P τ hτ _ (fun i => T.infoP P i) (fun _ _ => 1) ?_ ?_
    · intro i ω ω' h; rw [mmaj i ω ω' h, mleft i ω ω' h]
    · intro i ω₀ _ _
      rw [T.sum_cellP_infoP P]
      simp only [mul_one]
      change T.cmP P i ω₀ * (binEntropy (T.leftP P i ω₀) / log 2) ≤ T.cmP P i ω₀
      have : binEntropy (T.leftP P i ω₀) / log 2 ≤ 1 := by
        rw [div_le_one hlog2]; exact binEntropy_le_log_two
      nlinarith [T.cmP_pos P i ω₀]
  have hD : T.E (fun ω => ∑ i ∈ range (τ ω),
      if lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) ∧
        α1 / 2 ≤ T.nearMass P x κ i ω then 1 else 0) ≤
      T.E (fun ω => ∑ i ∈ range (τ ω),
      if lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) ∧
        α1 / 2 ≤ T.nearMass P x κ i ω then 2 / α1 * (if T.Near x κ i ω then 1 else 0)
        else 0) := by
    refine T.path_le P τ hτ _ (fun _ _ => 1)
      (fun i ω => 2 / α1 * (if T.Near x κ i ω then 1 else 0)) ?_ ?_
    · intro i ω ω' h; rw [mmaj i ω ω' h, mleft i ω ω' h, mnear i ω ω' h]
    · intro i ω₀ _ hq
      have hM := T.cmP_pos P i ω₀
      have e1 : ∑ ω ∈ T.cellP P i ω₀, T.μ ω * (1 : ℝ) = T.cmP P i ω₀ := by
        simp only [mul_one]; rfl
      have e2 : ∑ ω ∈ T.cellP P i ω₀, T.μ ω * (2 / α1 * (if T.Near x κ i ω then 1 else 0)) =
          2 / α1 * T.mass ((T.cellP P i ω₀).filter (T.Near x κ i)) := by
        rw [mass, sum_filter, mul_sum]
        exact sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [e1, e2]
      have h3 := hq.2.2
      unfold nearMass at h3
      rw [le_div_iff₀ hM] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ hα1]
      nlinarith
  have P1 : ∀ ω, ∑ i ∈ range (τ ω), T.infoP P i ω =
      (∑ i ∈ range (τ ω), if T.sb i ω < lam0 then T.infoP P i ω else 0) +
      (∑ i ∈ range (τ ω), if lam0 ≤ T.sb i ω ∧
        ¬ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) then T.infoP P i ω else 0) +
      (∑ i ∈ range (τ ω), if lam0 ≤ T.sb i ω ∧
        (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) then T.infoP P i ω else 0) := by
    intro ω
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (T.sb i ω) lam0 with h | h
    · have h' : ¬ lam0 ≤ T.sb i ω := not_le.mpr h
      simp [h, h']
    · have h' : ¬ T.sb i ω < lam0 := not_lt.mpr h
      by_cases hb : α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1
      · simp [h, h', hb]
      · simp only [h', h, hb, true_and, not_false_eq_true, ite_true, ite_false]; ring
  have P3 : ∀ ω, (∑ i ∈ range (τ ω),
      if lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) ∧
        α1 / 2 ≤ T.nearMass P x κ i ω then 2 / α1 * (if T.Near x κ i ω then 1 else 0)
        else 0) ≤
      2 / (α1 * c1) * ∑ i ∈ range (τ ω), if T.Near x κ i ω then T.infoP P i ω else 0 := by
    intro ω
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hk : 0 ≤ 2 / (α1 * c1) := by positivity
    by_cases hq : lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) ∧
        α1 / 2 ≤ T.nearMass P x κ i ω
    · rw [ite_eq_left hq]
      by_cases hn : T.Near x κ i ω
      · rw [ite_eq_left hn, ite_eq_left hn, mul_one]
        have hi := T.infoP_ge_of_bal P hq.2.1.1 hq.2.1.2
        have e : 2 / α1 = 2 / (α1 * c1) * c1 := by field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left hi hk
      · rw [ite_eq_right hn, ite_eq_right hn]; simp
    · rw [ite_eq_right hq]
      apply mul_nonneg hk
      split_ifs
      · exact T.infoP_nonneg P i ω
      · exact le_refl 0
  have P4 : ∀ ω, (∑ i ∈ range (τ ω),
      if lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) then (1 : ℝ) else 0) ≤
      (∑ i ∈ range (τ ω), if T.GoodAt P lam0 (α1 / 2 ^ (r + 1)) κ r i ω then 1 else 0) +
      (∑ i ∈ range (τ ω),
      if lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) ∧
        α1 / 2 ≤ T.nearMass P x κ i ω then 1 else 0) := by
    intro ω
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hq : lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1)
    · rw [ite_eq_left hq]
      by_cases hn : α1 / 2 ≤ T.nearMass P x κ i ω
      · have hq3 : lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) ∧
            α1 / 2 ≤ T.nearMass P x κ i ω := ⟨hq.1, hq.2, hn⟩
        rw [ite_eq_left hq3]
        have : (0 : ℝ) ≤ if T.GoodAt P lam0 (α1 / 2 ^ (r + 1)) κ r i ω then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · have hg := T.goodAt_of_bal P x hkey hq.1 hq.2.1 hq.2.2 (not_le.mp hn) hα1 hκr
        rw [ite_eq_left hg]
        have : (0 : ℝ) ≤ if lam0 ≤ T.sb i ω ∧ (α1 ≤ T.leftP P i ω ∧ T.leftP P i ω ≤ 1 - α1) ∧
          α1 / 2 ≤ T.nearMass P x κ i ω then 1 else 0 := by split_ifs <;> norm_num
        linarith
    · rw [ite_eq_right hq]
      apply add_nonneg <;> (split_ifs <;> norm_num)
  have e1 := congrArg T.E (funext P1)
  rw [T.E_add, T.E_add] at e1
  have i3 := T.E_mono P3
  rw [T.E_const_mul] at i3
  have i4 := T.E_mono P4
  rw [T.E_add] at i4
  have hη : 2 / (α1 * c1) * T.E (fun ω => ∑ i ∈ range (τ ω),
      if T.Near x κ i ω then T.infoP P i ω else 0) ≤ 2 / (α1 * c1) * η :=
    mul_le_mul_of_nonneg_left h18 (by positivity)
  linarith

end FlagTree

end

end Halving.Segments
