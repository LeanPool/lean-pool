/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.LocalLimit
public import LeanPool.KPZDirectedLandscape.RandomWalk.Counting
public import LeanPool.KPZDirectedLandscape.RandomWalk.Bounds
public import LeanPool.KPZDirectedLandscape.RandomWalk.GaussianBounds
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-! # Bridge increment moment -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace RandomWalk

/-- The positive endpoint local-limit estimate needed for the bridge limit invoked
in Corwin–Hammond §6, proof of Lemmas 2.6–2.7. -/
theorem walkProbability_eventually_lower (m : ℕ → ℕ) (z : ℕ → ℤ) (x : ℝ)
    (hm : Tendsto m atTop atTop) (hparity : ∀ n, Even ((m n : ℤ) + z n))
    (hz : Tendsto (fun n => (z n : ℝ) / Real.sqrt (m n : ℝ)) atTop (𝓝 x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c / Real.sqrt (m n : ℝ) ≤ walkProbability (m n) (z n) := by
  -- Apply the period-two local limit at reciprocal time scale.
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).2 hm
  have hε : Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hmR
  have hmpos : ∀ᶠ n in atTop, 0 < (m n : ℝ) := hmR.eventually_gt_atTop 0
  have hmε : Tendsto (fun n => (m n : ℝ) * (m n : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmpos] with n hn
    exact (mul_inv_cancel₀ hn.ne').symm
  have hzε : Tendsto (fun n => (z n : ℝ) * Real.sqrt ((m n : ℝ)⁻¹)) atTop (𝓝 x) := by
    convert hz using 1
    ext n
    rw [Real.sqrt_inv, div_eq_mul_inv]
  let a : ℝ := (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(x ^ 2) / (2 * 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hlim := (tendsto_walkProbability_div_two_sqrt
    (fun n => (m n : ℝ)⁻¹) m z 1 x hε hparity zero_lt_one hmε hzε).2
  have hbound : ∀ᶠ n in atTop,
      a / 2 < walkProbability (m n) (z n) / (2 * Real.sqrt ((m n : ℝ)⁻¹)) :=
    hlim.eventually_const_lt (by dsimp [a] at *; linarith)
  -- Rearrange the eventual lower bound using positivity of the square root.
  refine ⟨a, ha, ?_⟩
  filter_upwards [hmpos, hbound] with n hn hb
  have hs : 0 < Real.sqrt (m n : ℝ) := Real.sqrt_pos.2 hn
  rw [Real.sqrt_inv] at hb
  have hh : 0 < 2 * (Real.sqrt (m n : ℝ))⁻¹ := by positivity
  have hb' := (lt_div_iff₀ hh).1 hb
  rw [div_eq_mul_inv]
  nlinarith

/-- Inputs to the bridge limit invoked in Corwin–Hammond §6, proof of Lemmas
2.6–2.7: permuting coordinates preserves the endpoint and reindexes the
endpoint-filtered sum. Since the normalization is common, the uniform
endpoint-conditioned average is preserved as well. -/
theorem walkBridge_permute_expect (m : ℕ) (z : ℤ) (σ : Equiv.Perm (Fin m))
    (F : (Fin m → Bool) → ℝ) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z),
      F (fun j => e (σ j))) =
    ∑ e ∈ Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z), F e := by
  -- Reindex the endpoint sum by the given coordinate permutation.
  have hpos (e : Fin m → Bool) : walkPosition (fun j => e (σ j)) m = walkPosition e m := by
    simp only [walkPosition, Fin.is_lt, Finset.filter_true]
    exact Equiv.sum_comp σ (fun j => if e j then (1 : ℤ) else -1)
  -- The induced bijection of words maps the conditioned set to itself.
  let E : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  apply Finset.sum_equiv E
  · intro e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change walkPosition e m = z ↔ walkPosition (fun j => e (σ j)) m = z
    exact (show walkPosition e m = z ↔
      walkPosition (fun j => e (σ j)) m = z by rw [hpos])
  · intro e _
    rfl

/-- The one-time case of `walkVisitProbability_endpoint_eq_card_div` gives the
conditioned prefix displacement mass for any endpoint (Corwin–Hammond §6,
proof of Lemmas 2.6–2.7). -/
theorem walkBridge_prefix_mass (m d : ℕ) (z u : ℤ) (hd : d ≤ m) :
    (((Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).filter
      (fun e => walkPosition e d = u)).card : ℝ) /
      ((Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).card : ℝ) =
      walkProbability d u * walkProbability (m - d) (z - u) / walkProbability m z := by
  -- Specialize the arbitrary-endpoint visit law to the single observation at time d.
  have h := walkVisitProbability_endpoint_eq_card_div m 1 (fun _ => d) (fun _ => u) z
    (monotone_const) (fun _ => hd)
  simpa [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ,
    Fin.snoc_zero, Fin.snoc_last, Fin.snoc] using h.symm

private lemma position_succ (m : ℕ) (e : Fin m → Bool) (i : ℕ) (hi : i < m) :
    walkPosition e (i + 1) = walkPosition e i + (if e ⟨i, hi⟩ then 1 else -1) := by
  -- Separate the final coordinate from the preceding prefix.
  unfold walkPosition
  have hset : Finset.univ.filter (fun j : Fin m => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin m => j.val < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma cyclic_prefix (m a d : ℕ) (ha : a < m) (had : a + d ≤ m)
    (e : Fin m → Bool) :
    walkPosition (fun j => e (finCycle (⟨a, ha⟩ : Fin m) j)) d =
      walkPosition e (a + d) - walkPosition e a := by
  -- Each successive prefix coordinate rotates to the next coordinate in the block.
  induction d with
  | zero => simp [walkPosition]
  | succ d ih =>
    have hd : d < m := by omega
    have hadm : a + d < m := by omega
    have hcycle : finCycle (⟨a, ha⟩ : Fin m) ⟨d, hd⟩ = ⟨a + d, hadm⟩ := by
      apply Fin.ext
      simp [finCycle_apply, Fin.add_def, Nat.mod_eq_of_lt hadm, Nat.add_comm]
    rw [position_succ _ _ d hd, ih (by omega), ← Nat.add_assoc,
      position_succ _ _ (a + d) hadm, hcycle]
    omega

/-- The endpoint-filtered sum identity `walkBridge_permute_expect` moves any
consecutive block to the prefix and preserves its conditioned displacement mass
(Corwin–Hammond §6, proof of Lemmas 2.6–2.7). -/
theorem walkBridge_block_mass (m a d : ℕ) (z u : ℤ) (had : a + d ≤ m) :
    (((Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).filter
      (fun e => walkPosition e (a + d) - walkPosition e a = u)).card : ℝ) /
      ((Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).card : ℝ) =
      walkProbability d u * walkProbability (m - d) (z - u) / walkProbability m z := by
  -- Degenerate endpoint blocks have zero displacement.
  by_cases ha : a < m
  · -- Rotate coordinates and apply the prefix counting law.
    have h := walkBridge_permute_expect m z (finCycle (⟨a, ha⟩ : Fin m))
      (fun e => if walkPosition e d = u then 1 else 0)
    simp_rw [cyclic_prefix m a d ha had] at h
    have hc :
        (((Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).filter
          (fun e => walkPosition e (a + d) - walkPosition e a = u)).card : ℝ) =
        (((Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).filter
          (fun e => walkPosition e d = u)).card : ℝ) := by
      simpa [Finset.sum_ite, Finset.sum_const_zero] using h
    rw [hc, walkBridge_prefix_mass m d z u (by omega)]
  · have hd : d = 0 := by omega
    subst d
    simpa [walkPosition] using walkBridge_prefix_mass m 0 z u (by omega)

/-- The prefix law `walkBridge_prefix_mass`, endpoint local limit and Gaussian
upper estimate give uniform domination for short prefix blocks (Corwin–Hammond
§6, proof of Lemmas 2.6–2.7). -/
theorem walkBridge_prefix_mass_eventually_le (m : ℕ → ℕ) (z : ℕ → ℤ) (x : ℝ)
    (hm : Tendsto m atTop atTop) (hparity : ∀ n, Even ((m n : ℤ) + z n))
    (hz : Tendsto (fun n => (z n : ℝ) / Real.sqrt (m n : ℝ)) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ d : ℕ, 2 * d ≤ m n → ∀ u : ℤ,
      (((Finset.univ.filter (fun e : Fin (m n) → Bool => walkPosition e (m n) = z n)).filter
        (fun e => walkPosition e d = u)).card : ℝ) /
        ((Finset.univ.filter (fun e : Fin (m n) → Bool => walkPosition e (m n) = z n)).card : ℝ)
        ≤ C * walkProbability d u := by
  -- The local limit bounds the endpoint denominator from below.
  obtain ⟨c, hc, hlow⟩ := walkProbability_eventually_lower m z x hm hparity hz
  obtain ⟨cg, Cg, hcg, hCg, hGaussian, _⟩ := walkProbability_gaussian_bounds
  refine ⟨2 * Cg / c, by positivity, ?_⟩
  filter_upwards [hlow, hm.eventually_ge_atTop 2] with n hlow hn d hd u
  have hdm : d ≤ m n := by omega
  have hrem : 1 ≤ m n - d := by omega
  have hs : 0 < Real.sqrt (m n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m n))
  have ht : 0 < Real.sqrt ((m n - d : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hrem)
  have hsq : Real.sqrt (m n : ℝ) ≤ 2 * Real.sqrt ((m n - d : ℕ) : ℝ) := by
    have h1 := Real.sq_sqrt (show 0 ≤ (m n : ℝ) by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ ((m n - d : ℕ) : ℝ) by positivity)
    have h3 : (m n : ℝ) ≤ 2 * ((m n - d : ℕ) : ℝ) := by
      exact_mod_cast (show m n ≤ 2 * (m n - d) by omega)
    nlinarith
  have hp : 0 < walkProbability (m n) (z n) := lt_of_lt_of_le (div_pos hc hs) hlow
  -- Apply the Gaussian upper estimate and bound its exponential factor by one.
  have hupper0 := hGaussian (m n - d) (z n - u) hrem
  have hexp : Real.exp (-cg * (z n - u : ℝ) ^ 2 / ((m n - d : ℕ) : ℝ)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg ((z n - u : ℤ) : ℝ)]
    · positivity
  have hupper : walkProbability (m n - d) (z n - u) ≤
      Cg * (Real.sqrt ((m n - d : ℕ) : ℝ))⁻¹ := by
    have hrpow : ((m n - d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt ((m n - d : ℕ) : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    rw [hrpow] at hupper0
    push_cast at hupper0
    calc
      walkProbability (m n - d) (z n - u) ≤
          Cg * (Real.sqrt ((m n - d : ℕ) : ℝ))⁻¹ *
            Real.exp (-cg * (z n - u : ℝ) ^ 2 / ((m n - d : ℕ) : ℝ)) := hupper0
      _ ≤ Cg * (Real.sqrt ((m n - d : ℕ) : ℝ))⁻¹ := by
        nlinarith [mul_nonneg (mul_nonneg hCg.le (inv_nonneg.mpr ht.le))
          (sub_nonneg.mpr (by linarith : 1 - Real.exp
            (-cg * (z n - u : ℝ) ^ 2 / ((m n - d : ℕ) : ℝ)) ≥ 0))]
  -- Since the remaining length is at least half the total length, its inverse
  -- square root is at most twice the total inverse square root.
  have hratio : walkProbability (m n - d) (z n - u) / walkProbability (m n) (z n) ≤ 2 * Cg / c := by
    apply (div_le_iff₀ hp).2
    have haux : Cg * (Real.sqrt ((m n - d : ℕ) : ℝ))⁻¹ ≤
        (2 * Cg / c) * (c / Real.sqrt (m n : ℝ)) := by
      field_simp
      nlinarith
    exact hupper.trans (haux.trans (mul_le_mul_of_nonneg_left hlow (by positivity)))
  rw [walkBridge_prefix_mass _ _ _ _ hdm, mul_div_assoc]
  have hp0 : 0 ≤ walkProbability d u := by unfold walkProbability; positivity
  nlinarith

/-- The block law `walkBridge_block_mass` transfers the uniform prefix domination
`walkBridge_prefix_mass_eventually_le` to every consecutive short block
(Corwin–Hammond §6, proof of Lemmas 2.6–2.7). -/
theorem walkBridge_block_mass_eventually_le (m : ℕ → ℕ) (z : ℕ → ℤ) (x : ℝ)
    (hm : Tendsto m atTop atTop) (hparity : ∀ n, Even ((m n : ℤ) + z n))
    (hz : Tendsto (fun n => (z n : ℝ) / Real.sqrt (m n : ℝ)) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ a d : ℕ, a + d ≤ m n →
      2 * d ≤ m n → ∀ u : ℤ,
      (((Finset.univ.filter (fun e : Fin (m n) → Bool => walkPosition e (m n) = z n)).filter
        (fun e => walkPosition e (a + d) - walkPosition e a = u)).card : ℝ) /
        ((Finset.univ.filter (fun e : Fin (m n) → Bool => walkPosition e (m n) = z n)).card : ℝ)
        ≤ C * walkProbability d u := by
  -- Rewrite the arbitrary block mass and the prefix mass using the same product law.
  obtain ⟨C, hC, h⟩ := walkBridge_prefix_mass_eventually_le m z x hm hparity hz
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n hn a d had hd u
  rw [walkBridge_block_mass _ _ _ _ _ had, ← walkBridge_prefix_mass _ _ _ _ (by omega)]
  exact hn d hd u

private lemma sum_words_succ (n : ℕ) (f : ℝ → ℝ) :
    (∑ e : Fin (n + 1) → Bool, f (walkPosition e (n + 1) : ℝ)) =
      ∑ e : Fin n → Bool, (f ((walkPosition e n : ℝ) + 1) +
        f ((walkPosition e n : ℝ) - 1)) := by
  -- Split each word into its first sign and the remaining independent word.
  have hpos (b : Bool) (e : Fin n → Bool) :
      (walkPosition (Fin.cons b e) (n + 1) : ℝ) =
        (if b then 1 else -1) + (walkPosition e n : ℝ) := by
    have he (k : ℕ) (w : Fin k → Bool) : walkPosition w k =
        ∑ j, (if w j then (1 : ℤ) else -1) := by
      simp [walkPosition]
    rw [he, he, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Int.cast_add, Int.cast_sum]
    split <;> simp_all
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change f (walkPosition (Fin.cons true e) (n + 1) : ℝ) +
    f (walkPosition (Fin.cons false e) (n + 1) : ℝ) = _
  rw [hpos, hpos]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1 <;> ring_nf

private lemma word_moments (n : ℕ) :
    (∑ e : Fin n → Bool, (walkPosition e n : ℝ) ^ 2) = (2 : ℝ)^n * n ∧
    (∑ e : Fin n → Bool, (walkPosition e n : ℝ) ^ 4) =
      (2 : ℝ)^n * (3 * (n : ℝ)^2 - 2 * n) := by
  -- Append an independent sign and expand both moments.
  induction n with
  | zero => simp [walkPosition]
  | succ n ih =>
    constructor
    · rw [sum_words_succ n (fun x => x ^ 2)]
      simp_rw [show ∀ x : ℝ, (x + 1)^2 + (x - 1)^2 = 2 * x^2 + 2 by intro x; ring]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      rw [ih.1, pow_succ]
      ring
    · rw [sum_words_succ n (fun x => x ^ 4)]
      simp_rw [show ∀ x : ℝ, (x + 1)^4 + (x - 1)^4 = 2 * x^4 + 12 * x^2 + 2 by intro x; ring]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_add, Nat.cast_one]
      rw [ih.1, ih.2, pow_succ]
      ring

/-- The second- and fourth-moment expansion for independent uniform signs yields
the fourth-moment bound for the finite simple-walk word law `walkPosition`
(Corwin–Hammond §6, proof of Lemmas 2.6–2.7). -/
theorem walk_fourth_moment_le (n : ℕ) :
    (∑ e : Fin n → Bool, (walkPosition e n : ℝ) ^ 4) / (2 : ℝ)^n ≤
      3 * (n : ℝ)^2 := by
  -- Divide the exact fourth moment by the number of words.
  rw [(word_moments n).2, mul_div_cancel_left₀ _ (by positivity)]
  have hn : (0 : ℝ) ≤ n := by positivity
  linarith

private lemma fourth_sum_fibers {α : Type*} (s : Finset α)
    (f : α → ℤ) (t : Finset ℤ) (ht : ∀ e ∈ s, f e ∈ t) :
    (∑ e ∈ s, (f e : ℝ)^4) =
      ∑ u ∈ t, ((s.filter (fun e => f e = u)).card : ℝ) * (u : ℝ)^4 := by
  -- Partition the finite sum by displacement.
  rw [← Finset.sum_fiberwise_of_maps_to ht (fun e => (f e : ℝ)^4)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_card_nsmul (b := (u : ℝ)^4)]
  · simp
  · intro e he
    have := (Finset.mem_filter.mp he).2
    rw [this]

/-- The short-block mass bound `walkBridge_block_mass_eventually_le` and the
independent-sign fourth moment `walk_fourth_moment_le` bound conditioned increments
(Corwin–Hammond §6, proof of Lemmas 2.6–2.7). -/
theorem walkBridge_increment_fourth_moment (m : ℕ → ℕ) (z : ℕ → ℤ) (x : ℝ)
    (hm : Tendsto m atTop atTop) (hparity : ∀ n, Even ((m n : ℤ) + z n))
    (hz : Tendsto (fun n => (z n : ℝ) / Real.sqrt (m n : ℝ)) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ a d : ℕ, a + d ≤ m n →
      2 * d ≤ m n →
      (∑ e ∈ Finset.univ.filter (fun e : Fin (m n) → Bool => walkPosition e (m n) = z n),
        ((walkPosition e (a + d) - walkPosition e a : ℤ) : ℝ)^4) /
        ((Finset.univ.filter (fun e : Fin (m n) → Bool => walkPosition e (m n) = z n)).card : ℝ)
        ≤ C * (d : ℝ)^2 := by
  -- Use one eventual domination constant for all blocks and displacements.
  obtain ⟨K, hK, hmass⟩ := walkBridge_block_mass_eventually_le m z x hm hparity hz
  refine ⟨3 * K, by positivity, ?_⟩
  filter_upwards [hmass] with n hn a d had hd
  let s := Finset.univ.filter (fun e : Fin (m n) → Bool => walkPosition e (m n) = z n)
  let f : (Fin (m n) → Bool) → ℤ := fun e => walkPosition e (a + d) - walkPosition e a
  let g : (Fin d → Bool) → ℤ := fun e => walkPosition e d
  let t := s.image f ∪ Finset.univ.image g
  have hs : ∀ e ∈ s, f e ∈ t := by
    intro e he
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem f he)
  have hg : ∀ e ∈ Finset.univ, g e ∈ t := by
    intro e he
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem g he)
  have hsum := fourth_sum_fibers s f t hs
  have hsumg := fourth_sum_fibers Finset.univ g t hg
  -- Compare the two distributions fiber by fiber, then use the walk moment.
  calc
    (∑ e ∈ s, (f e : ℝ)^4) / (s.card : ℝ) =
        ∑ u ∈ t, (((s.filter (fun e => f e = u)).card : ℝ) / (s.card : ℝ)) * (u : ℝ)^4 := by
          rw [hsum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro u _
          ring
    _ ≤ ∑ u ∈ t, (K * walkProbability d u) * (u : ℝ)^4 := by
      apply Finset.sum_le_sum
      intro u _
      exact mul_le_mul_of_nonneg_right (hn a d had hd u) (by positivity)
    _ = K * ((∑ e : Fin d → Bool, (walkPosition e d : ℝ)^4) / (2 : ℝ)^d) := by
      rw [hsumg, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      unfold walkProbability
      dsimp [g]
      ring
    _ ≤ K * (3 * (d : ℝ)^2) := mul_le_mul_of_nonneg_left (walk_fourth_moment_le d) hK.le
    _ = (3 * K) * (d : ℝ)^2 := by ring

end RandomWalk
