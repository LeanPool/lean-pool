/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

/-!
# Simple random walk: counting formulas

The binomial formula for `p_m(z)`, nonemptiness of bridges of even length, the cone and parity
bounds of a bridge, the visit-probability product formula, and the identity saying that the
uniform average over bridges is simple random walk conditioned to return to `0`.

Origin: Run 063 (F1), Run 084 (pos_F1), Run 087 (restated for `RandomWalk`).
-/

open scoped BigOperators
open Finset

public section

namespace RandomWalk

section helpers

variable {m : ℕ}

private lemma walkPosition_zero' (e : Fin m → Bool) : walkPosition e 0 = 0 := by
  simp [walkPosition]

private lemma walkPosition_succ' (e : Fin m → Bool) (i : ℕ) (hi : i < m) :
    walkPosition e (i + 1) = walkPosition e i + (if e ⟨i, hi⟩ then 1 else -1) := by
  unfold walkPosition
  have hset : univ.filter (fun j : Fin m => j.val < i + 1) =
      insert ⟨i, hi⟩ (univ.filter (fun j : Fin m => j.val < i)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hset, sum_insert (by simp), add_comm]

private lemma walkPosition_self' (e : Fin m → Bool) :
    walkPosition e m = ∑ j, (if e j then (1 : ℤ) else -1) := by
  unfold walkPosition
  congr 1
  ext j
  simp

private lemma abs_walkPosition_add_sub_le (e : Fin m → Bool) (i : ℕ) :
    ∀ k : ℕ, i + k ≤ m → |walkPosition e (i + k) - walkPosition e i| ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [← add_assoc, walkPosition_succ' e (i + k) (by omega)]
    have h := ih (by omega)
    have h1 : |(if e ⟨i + k, by omega⟩ then (1 : ℤ) else -1)| ≤ 1 := by split_ifs <;> simp
    calc |walkPosition e (i + k) + (if e ⟨i + k, by omega⟩ then (1 : ℤ) else -1) -
          walkPosition e i|
        = |(walkPosition e (i + k) - walkPosition e i) +
            (if e ⟨i + k, by omega⟩ then (1 : ℤ) else -1)| := by ring_nf
      _ ≤ |walkPosition e (i + k) - walkPosition e i| +
            |(if e ⟨i + k, by omega⟩ then (1 : ℤ) else -1)| := abs_add_le _ _
      _ ≤ (k : ℤ) + 1 := add_le_add h h1
      _ = ((k + 1 : ℕ) : ℤ) := by push_cast; ring

private lemma even_add_walkPosition (e : Fin m → Bool) :
    ∀ i : ℕ, i ≤ m → Even ((i : ℤ) + walkPosition e i) := by
  intro i
  induction i with
  | zero => intro _; simp [walkPosition_zero']
  | succ i ih =>
    intro hi
    rw [walkPosition_succ' e i (by omega)]
    have h := ih (by omega)
    split_ifs
    · have : ((i + 1 : ℕ) : ℤ) + (walkPosition e i + 1) = ((i : ℤ) + walkPosition e i) + 2 := by
        push_cast; ring
      rw [this]; exact h.add even_two
    · have : ((i + 1 : ℕ) : ℤ) + (walkPosition e i + -1) = (i : ℤ) + walkPosition e i := by
        push_cast; ring
      rw [this]; exact h

private lemma walkPosition_self_eq_two_mul_card (e : Fin m → Bool) :
    walkPosition e m = 2 * ((univ.filter (fun j => e j = true)).card : ℤ) - m := by
  rw [walkPosition_self', sum_ite]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun j => e j = true)
  rw [card_univ, Fintype.card_fin] at h
  have h' : ((univ.filter (fun j => e j = true)).card : ℤ) +
      ((univ.filter (fun j => ¬ e j = true)).card : ℤ) = m := by exact_mod_cast h
  linarith

private lemma card_filter_card_eq_choose (a : ℕ) :
    (univ.filter (fun e : Fin m → Bool => (univ.filter (fun j => e j = true)).card = a)).card =
      m.choose a := by
  have hc : m.choose a = (powersetCard a (univ : Finset (Fin m))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hc]
  refine card_nbij' (fun e => univ.filter (fun j => e j = true)) (fun s j => decide (j ∈ s))
    ?_ ?_ ?_ ?_
  · intro e he
    have he' : (univ.filter (fun j => e j = true)).card = a := by simpa using he
    simp [mem_powersetCard, he']
  · intro s hs
    have hs' : s.card = a := (mem_powersetCard.mp hs).2
    simp [hs']
  · intro e _
    funext j
    simp
  · intro s _
    ext j
    simp

private lemma walkPosition_append_of_le {a b : ℕ} (e₁ : Fin a → Bool) (e₂ : Fin b → Bool)
    {i : ℕ} (hi : i ≤ a) : walkPosition (Fin.append e₁ e₂) i = walkPosition e₁ i := by
  unfold walkPosition
  rw [sum_filter, sum_filter, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have h : ∀ j : Fin b, ¬ (a + (j : ℕ) < i) := fun j => by omega
  simp [h]

private lemma walkPosition_append_self {a b : ℕ} (e₁ : Fin a → Bool) (e₂ : Fin b → Bool) :
    walkPosition (Fin.append e₁ e₂) (a + b) = walkPosition e₁ a + walkPosition e₂ b := by
  rw [walkPosition_self', walkPosition_self', walkPosition_self', Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private lemma card_filter_append {a b : ℕ} (P : (Fin a → Bool) → Prop) [DecidablePred P]
    (Q : (Fin b → Bool) → Prop) [DecidablePred Q] :
    (univ.filter (fun e : Fin (a + b) → Bool =>
      P (fun j => e (Fin.castAdd b j)) ∧ Q (fun j => e (Fin.natAdd a j)))).card =
      (univ.filter P).card * (univ.filter Q).card := by
  rw [← card_product]
  refine card_nbij' (fun e => ((fun j => e (Fin.castAdd b j)), (fun j => e (Fin.natAdd a j))))
    (fun p => Fin.append p.1 p.2) ?_ ?_ ?_ ?_
  · intro e he
    simpa using he
  · intro p hp
    simpa [Fin.append_left, Fin.append_right] using hp
  · intro e _
    exact Fin.append_castAdd_natAdd
  · intro p _
    ext j <;> simp [Fin.append_left, Fin.append_right]

/-- Corwin–Hammond, §6 (author PDF, pp. 44–45): the number of Boolean words of
length `s + t` with `k` up-steps in the first `s` positions and `r` up-steps
overall is the product of the two block counts. -/
theorem card_walk_bridge_split (s t k r : ℕ) (hkr : k ≤ r) :
    (univ.filter (fun w : Fin (s + t) → Bool =>
      (univ.filter (fun i : Fin s => w (Fin.castAdd t i) = true)).card = k ∧
      (univ.filter (fun i : Fin (s + t) => w i = true)).card = r)).card =
      s.choose k * t.choose (r - k) := by
  classical
  -- Split the total up-step count into its prefix and suffix contributions.
  have hsplit (w : Fin (s + t) → Bool) :
      (univ.filter (fun i : Fin (s + t) => w i = true)).card =
        (univ.filter (fun i : Fin s => w (Fin.castAdd t i) = true)).card +
          (univ.filter (fun i : Fin t => w (Fin.natAdd s i) = true)).card := by
    simp only [Finset.card_filter]
    exact Fin.sum_univ_add (fun i => if w i = true then 1 else 0)
  -- Re-express the full-word condition as the required suffix count.
  have hfilter :
      univ.filter (fun w : Fin (s + t) → Bool =>
        (univ.filter (fun i : Fin s => w (Fin.castAdd t i) = true)).card = k ∧
        (univ.filter (fun i : Fin (s + t) => w i = true)).card = r) =
      univ.filter (fun w : Fin (s + t) → Bool =>
        (univ.filter (fun i : Fin s => w (Fin.castAdd t i) = true)).card = k ∧
        (univ.filter (fun i : Fin t => w (Fin.natAdd s i) = true)).card = r - k) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rw [hsplit]
    omega
  -- The append count factors into the two fixed-cardinality block counts.
  rw [hfilter, card_filter_append
    (fun a : Fin s → Bool => (univ.filter (fun i => a i = true)).card = k)
    (fun b : Fin t → Bool => (univ.filter (fun i => b i = true)).card = r - k)]
  rw [card_filter_card_eq_choose, card_filter_card_eq_choose]

/-- The multi-time counting identity: for times `0 = t_0 ≤ t_1 ≤ ⋯ ≤ t_{k+1} = L` and sites with
`s_0 = 0`, the proportion of words of length `L` with `S(t_j) = s_j` for all `j` is the product of
the block probabilities. -/
private lemma card_constraints_div (k : ℕ) :
    ∀ (L : ℕ) (t : Fin (k + 2) → ℕ) (s : Fin (k + 2) → ℤ),
    Monotone t → t 0 = 0 → t (Fin.last (k + 1)) = L → s 0 = 0 →
    ((univ.filter (fun e : Fin L → Bool => ∀ j, walkPosition e (t j) = s j)).card : ℝ) /
        (2 : ℝ) ^ L =
      ∏ j : Fin (k + 1), walkProbability (t j.succ - t j.castSucc) (s j.succ - s j.castSucc) := by
  induction k with
  | zero =>
    intro L t s _ ht0 htL hs0
    rw [Fin.prod_univ_one]
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    have h0 : (0 : Fin 1).castSucc = 0 := rfl
    rw [h1, h0, htL, ht0, hs0, Nat.sub_zero, sub_zero]
    unfold walkProbability
    congr 3
    ext e
    simp only [mem_filter, mem_univ, true_and]
    rw [Fin.forall_fin_succ, Fin.forall_fin_one, h1, ht0, hs0, walkPosition_zero', htL]
    simp
  | succ k ih =>
    intro L t s ht ht0 htL hs0
    set a := t (Fin.last (k + 1)).castSucc with ha
    have haL : a ≤ L := htL ▸ ht (Fin.le_last _)
    obtain ⟨b, rfl⟩ : ∃ b, L = a + b := ⟨L - a, by omega⟩
    have hIH := ih a (fun j => t j.castSucc) (fun j => s j.castSucc)
      (ht.comp Fin.strictMono_castSucc.monotone) ht0 rfl hs0
    have hfilter : univ.filter (fun e : Fin (a + b) → Bool => ∀ j, walkPosition e (t j) = s j) =
        univ.filter (fun e : Fin (a + b) → Bool =>
          (fun e₁ : Fin a → Bool => ∀ j : Fin (k + 2),
              walkPosition e₁ (t j.castSucc) = s j.castSucc) (fun i => e (Fin.castAdd b i)) ∧
          (fun e₂ : Fin b → Bool => walkPosition e₂ b =
              s (Fin.last (k + 2)) - s (Fin.last (k + 1)).castSucc)
            (fun i => e (Fin.natAdd a i))) := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      have he : e = Fin.append (fun i => e (Fin.castAdd b i)) (fun i => e (Fin.natAdd a i)) :=
        Fin.append_castAdd_natAdd.symm
      have hpre : ∀ j : Fin (k + 2), walkPosition e (t j.castSucc) =
          walkPosition (fun i => e (Fin.castAdd b i)) (t j.castSucc) := by
        intro j
        conv_lhs => rw [he]
        exact walkPosition_append_of_le _ _
          (ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)))
      have hlast : walkPosition e (a + b) = walkPosition (fun i => e (Fin.castAdd b i)) a +
          walkPosition (fun i => e (Fin.natAdd a i)) b := by
        conv_lhs => rw [he]
        exact walkPosition_append_self _ _
      constructor
      · intro h
        refine ⟨fun j => (hpre j).symm.trans (h j.castSucc), ?_⟩
        have hL := h (Fin.last (k + 2))
        rw [htL, hlast] at hL
        have hA := (hpre (Fin.last (k + 1))).symm.trans (h (Fin.last (k + 1)).castSucc)
        rw [← ha] at hA
        linarith
      · rintro ⟨h1, h2⟩ j
        induction j using Fin.lastCases with
        | last =>
          rw [htL, hlast]
          have hA := h1 (Fin.last (k + 1))
          rw [← ha] at hA
          linarith
        | cast j => rw [hpre j]; exact h1 j
    rw [hfilter, card_filter_append
      (fun e₁ : Fin a → Bool => ∀ j : Fin (k + 2), walkPosition e₁ (t j.castSucc) = s j.castSucc)
      (fun e₂ : Fin b → Bool => walkPosition e₂ b =
        s (Fin.last (k + 2)) - s (Fin.last (k + 1)).castSucc), Fin.prod_univ_castSucc]
    have hlastfac : walkProbability (t (Fin.last (k + 1)).succ - t (Fin.last (k + 1)).castSucc)
        (s (Fin.last (k + 1)).succ - s (Fin.last (k + 1)).castSucc) =
        ((univ.filter (fun e₂ : Fin b → Bool => walkPosition e₂ b =
          s (Fin.last (k + 2)) - s (Fin.last (k + 1)).castSucc)).card : ℝ) / 2 ^ b := by
      rw [Fin.succ_last, htL, ← ha, Nat.add_sub_cancel_left]
      rfl
    rw [hlastfac]
    simp only [Fin.succ_castSucc]
    rw [← hIH]
    push_cast
    rw [pow_add]
    ring

end helpers

/-- `p_m(z) = 2^{-m} C(m, (m + z)/2)` when `|z| ≤ m` and `z ≡ m (mod 2)`, and `0` otherwise.
This includes `m = 0`. -/
theorem walkProbability_eq_choose (m : ℕ) (z : ℤ) :
    walkProbability m z = if |z| ≤ (m : ℤ) ∧ Even ((m : ℤ) + z) then
      (m.choose (((m : ℤ) + z) / 2).toNat : ℝ) / (2 : ℝ) ^ m else 0 := by
  unfold walkProbability
  simp_rw [walkPosition_self_eq_two_mul_card]
  split_ifs with h
  · obtain ⟨hz, ⟨r, hr⟩⟩ := h
    rw [abs_le] at hz
    have hr0 : 0 ≤ r := by omega
    have hdiv : ((m : ℤ) + z) / 2 = r := by omega
    rw [hdiv, ← card_filter_card_eq_choose (m := m)]
    congr 2
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro he; omega
    · intro he; omega
  · rw [div_eq_zero_iff]
    left
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro e _ he
    apply h
    set c := (univ.filter (fun j => e j = true)).card with hcdef
    have he' : 2 * (c : ℤ) - m = z := he
    have hc : c ≤ m := by
      calc c ≤ (univ : Finset (Fin m)).card := card_filter_le _ _
        _ = m := by simp
    constructor
    · rw [abs_le]; constructor <;> omega
    · exact ⟨c, by omega⟩

/-- The binomial formula `walkProbability_eq_choose` is positive at every feasible endpoint. -/
theorem walkProbability_pos {m : ℕ} {z : ℤ} (hz : |z| ≤ (m : ℤ))
    (hparity : Even ((m : ℤ) + z)) : 0 < walkProbability m z := by
  -- The feasible binomial coefficient has an index between zero and `m`.
  rw [walkProbability_eq_choose]
  simp only [hz, hparity, and_self, ite_true]
  apply div_pos _ (by positivity)
  have hindex : (((m : ℤ) + z) / 2).toNat ≤ m := by
    rw [abs_le] at hz
    omega
  exact_mod_cast Nat.choose_pos hindex

/-- The return probability at an even time is positive. -/
theorem walkProbability_zero_pos {m : ℕ} (hm : Even m) : 0 < walkProbability m 0 := by
  have hg : |(0 : ℤ)| ≤ (m : ℤ) ∧ Even ((m : ℤ) + 0) := ⟨by simp, by simpa using hm⟩
  rw [walkProbability_eq_choose]
  simp only [hg, and_self, ite_true]
  apply div_pos _ (by positivity)
  exact_mod_cast Nat.choose_pos (by omega)

/-- There is a bridge of every even length. -/
theorem walkBridges_nonempty {m : ℕ} (hm : Even m) : (walkBridges m).Nonempty := by
  have h := walkProbability_zero_pos hm
  unfold walkProbability at h
  rw [← card_pos]
  have : (0 : ℝ) < ((univ.filter (fun e : Fin m → Bool => walkPosition e m = 0)).card : ℝ) :=
    (div_pos_iff_of_pos_right (by positivity)).mp h
  exact_mod_cast this

/-- A bridge of length `m` stays in both endpoint cones, `|S_e(i)| ≤ min(i, m - i)`, and in the
parity class of the time, `S_e(i) ≡ i (mod 2)`, for `0 ≤ i ≤ m`. -/
theorem abs_walkPosition_le_and_even {m : ℕ} {e : Fin m → Bool} (he : e ∈ walkBridges m)
    {i : ℕ} (hi : i ≤ m) :
    |walkPosition e i| ≤ ((min i (m - i) : ℕ) : ℤ) ∧ Even ((i : ℤ) + walkPosition e i) := by
  have hm : walkPosition e m = 0 := by simpa [walkBridges] using he
  refine ⟨?_, even_add_walkPosition e i hi⟩
  have h1 : |walkPosition e i| ≤ i := by
    simpa [walkPosition_zero'] using abs_walkPosition_add_sub_le e 0 i (by omega)
  have h2 : |walkPosition e i| ≤ ((m - i : ℕ) : ℤ) := by
    have := abs_walkPosition_add_sub_le e i (m - i) (by omega)
    rw [show i + (m - i) = m by omega, hm, zero_sub, abs_neg] at this
    exact this
  rw [Nat.cast_min]
  exact le_min h1 h2

/-- The finite counting identity `card_constraints_div` gives the conditional visit law for
an arbitrary endpoint, including infeasible endpoints where both ratios are zero. -/
theorem walkVisitProbability_endpoint_eq_card_div (m k : ℕ) (i : Fin k → ℕ)
    (z : Fin k → ℤ) (zEnd : ℤ)
    (hi : Monotone i) (him : ∀ j, i j ≤ m) :
    (let t : Fin (k + 2) → ℕ := Fin.cons 0 (Fin.snoc i m)
     let s : Fin (k + 2) → ℤ := Fin.cons 0 (Fin.snoc z zEnd)
     (∏ j : Fin (k + 1), walkProbability (t j.succ - t j.castSucc)
       (s j.succ - s j.castSucc)) / walkProbability m zEnd) =
      (((univ.filter (fun e : Fin m → Bool => walkPosition e m = zEnd)).filter
        (fun e => ∀ j, walkPosition e (i j) = z j)).card : ℝ) /
        ((univ.filter (fun e : Fin m → Bool => walkPosition e m = zEnd)).card : ℝ) := by
  -- Extend the observation times and sites by the initial and final values.
  set t : Fin (k + 2) → ℕ := Fin.cons 0 (Fin.snoc i m) with htdef
  set s : Fin (k + 2) → ℤ := Fin.cons 0 (Fin.snoc z zEnd) with hsdef
  have hsnoc : Monotone (Fin.snoc i m : Fin (k + 1) → ℕ) := by
    rw [Fin.monotone_iff_le_succ]
    intro j
    rw [Fin.snoc_castSucc]
    by_cases hj : j.val + 1 < k
    · have h1 : j.succ = Fin.castSucc ⟨j.val + 1, hj⟩ := by ext; simp
      rw [h1, Fin.snoc_castSucc]
      exact hi (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨j.val + 1, hj⟩)
    · have h1 : j.succ = Fin.last k := by ext; simp; omega
      rw [h1, Fin.snoc_last]
      exact him j
  have ht : Monotone t := by
    rw [htdef]
    exact monotone_vecCons.2 ⟨Nat.zero_le _, hsnoc⟩
  -- Apply the existing product count and identify its constrained words.
  have hmain := card_constraints_div k m t s ht rfl
    (by rw [htdef, show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cons_succ,
      Fin.snoc_last]) rfl
  have hfilter : univ.filter (fun e : Fin m → Bool => ∀ j, walkPosition e (t j) = s j) =
      (univ.filter (fun e : Fin m → Bool => walkPosition e m = zEnd)).filter
        (fun e => ∀ j, walkPosition e (i j) = z j) := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    rw [Fin.forall_fin_succ]
    simp only [htdef, hsdef, Fin.cons_zero, Fin.cons_succ, walkPosition_zero', true_and]
    rw [Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    tauto
  rw [hfilter] at hmain
  -- Cancel the common positive power of two, even when the endpoint count vanishes.
  dsimp only
  rw [← hmain]
  unfold walkProbability
  rw [div_div_div_cancel_right₀ (by positivity)]

/-- The visit-probability formula: for times `i_1 ≤ ⋯ ≤ i_k ≤ m` and arbitrary sites, the
proportion of bridges of length `m` that are at `z_j` at time `i_j` for every `j` is
`walkVisitProbability m k i z`. For odd `m` both sides are `0`. -/
theorem walkVisitProbability_eq_card_div (m k : ℕ) (i : Fin k → ℕ) (z : Fin k → ℤ)
    (hi : Monotone i) (him : ∀ j, i j ≤ m) :
    walkVisitProbability m k i z =
      (((walkBridges m).filter (fun e => ∀ j, walkPosition e (i j) = z j)).card : ℝ) /
        ((walkBridges m).card : ℝ) := by
  -- Specialize the endpoint law to return to zero.
  simpa only [walkVisitProbability, walkBridges] using
    walkVisitProbability_endpoint_eq_card_div m k i z 0 hi him

/-- The uniform average over bridges is simple random walk conditioned to return to `0`:
`𝔼_{bridges} F = (2^{-m} ∑_e 1_{S_e(m) = 0} F(e)) / p_m(0)`. For odd `m` both sides are `0`. -/
theorem expect_walkBridges_eq (m : ℕ) (F : (Fin m → Bool) → ℝ) :
    𝔼 e ∈ walkBridges m, F e =
      ((∑ e : Fin m → Bool, if walkPosition e m = 0 then F e else 0) / (2 : ℝ) ^ m) /
        walkProbability m 0 := by
  rw [← sum_filter, Finset.expect_eq_sum_div_card]
  unfold walkProbability walkBridges
  rw [div_div_div_cancel_right₀ (by positivity)]

end RandomWalk

end
