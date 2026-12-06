/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Poisson.Trials

/-!
# Uniform shuffles of count fibers

Sampling words conditioned on their discrete rare-letter counts.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology NNReal
namespace C185Poisson
variable {ι : Type*} [Fintype ι]

/-- The finite set of ordered trial words having the specified reported-label histogram. -/
def fiber (n : ℕ) (k : ι → ℕ) : Finset (Fin n → Option ι) := by
  classical
  exact univ.filter fun w => hist w = k

/-- The uniform mass on words with histogram `k`, with a point mass at the all-ordinary word
when the fiber is empty. -/
def shuffle (n : ℕ) (k : ι → ℕ) (w : Fin n → Option ι) : ℝ := by
  classical
  exact if (fiber n k).Nonempty then
    (if w ∈ fiber n k then 1 / ((fiber n k).card : ℝ) else 0)
    else (if w = (fun _ => none) then 1 else 0)

theorem shuffle_nonneg (n : ℕ) (k : ι → ℕ) (w : Fin n → Option ι) : 0 ≤ shuffle n k w := by
  classical
  unfold shuffle
  split_ifs <;> positivity

theorem shuffle_normalized (n : ℕ) (k : ι → ℕ) : ∑ w, shuffle n k w = 1 := by
  classical
  by_cases h : (fiber n k).Nonempty
  · simp only [shuffle, h, ↓reduceIte]
    simp [(Nat.cast_ne_zero.mpr h.card_pos.ne' : ((fiber n k).card : ℝ) ≠ 0)]
  · simp [shuffle,h]

private def letters {n : ℕ} (w : Fin n → Option ι) (a : Option ι) : ℕ := by
  classical exact (univ.filter fun j => w j = a).card

omit [Fintype ι] in
private theorem letters_some {n : ℕ} (w : Fin n → Option ι) (i : ι) :
    letters w (some i) = hist w i := by
  classical
  simp only [letters, hist, Finset.sum_apply, card_filter]
  apply sum_congr rfl; intro j hj
  cases hw : w j <;> simp [inc]

private theorem letters_none {n : ℕ} (w : Fin n → Option ι) :
    letters w none = n - total (hist w) := by
  classical
  have h : n = ∑ a, letters w a := by
    simpa [letters] using (card_eq_sum_card_fiberwise (f := w) (s := univ) (t := univ) (by simp))
  rw [Fintype.sum_option] at h
  simp_rw [letters_some] at h
  unfold total
  omega

private theorem weight_factors {n : ℕ} (p : ι → ℝ) (w : Fin n → Option ι) :
    (∏ j, wt p (w j)) = (1-q p)^(n-total (hist w)) * ∏ i, p i ^ hist w i := by
  classical
  calc
    (∏ j, wt p (w j)) = ∏ a, wt p a ^ letters w a := by
      simpa [letters] using (prod_fiberwise' univ w (wt p)).symm
    _ = _ := by simp [Fintype.prod_option, letters_none, letters_some, wt]

private theorem trial_fiber (n : ℕ) (p : ι → ℝ) (k : ι → ℕ) :
    trials n p k = ((fiber n k).card : ℝ) * ((1-q p)^(n-total k) * ∏ i, p i ^ k i) := by
  classical
  rw [trials, ← sum_filter]
  change (∑ w ∈ fiber n k, ∏ j, wt p (w j)) = _
  calc
    _ = ∑ _w ∈ fiber n k, ((1-q p)^(n-total k) * ∏ i, p i ^ k i) := by
      apply sum_congr rfl; intro w hw; rw [weight_factors]
      rw [show hist w = k from (mem_filter.mp hw).2]
    _ = _ := by simp

/-- A single parameter-free reverse channel, also defined on impossible histograms.
It recovers the law of every ordered (lumped) block sequence exactly. -/
theorem shuffle_recovers (n : ℕ) (p : ι → ℝ) (w : Fin n → Option ι) :
    (∑' k, trials n p k * shuffle n k w) = ∏ j, wt p (w j) := by
  classical
  have hw : w ∈ fiber n (hist w) := by simp [fiber]
  have hne : (fiber n (hist w)).Nonempty := ⟨w, hw⟩
  rw [tsum_eq_single (hist w)]
  · rw [trial_fiber, shuffle, ite_eq_left hne, ite_eq_left hw, weight_factors]
    have hf : ((fiber n (hist w)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    field_simp
  · intro k hk
    by_cases he : (fiber n k).Nonempty
    · have hn : w ∉ fiber n k := by simp [fiber, Ne.symm hk]
      simp [shuffle,he,hn]
    · simp [trial_fiber, not_nonempty_iff_eq_empty.mp he]

/-- Section 18 fixed-block scale: count × width^4 has a finite limit and each
category's true marginal mass / width^4 converges to its rate. -/
theorem fourth_order_blocks {b : ℕ → ℕ} {width : ℕ → ℝ} {p : ℕ → ι → ℝ}
    {A : ℝ≥0} {β : ι → ℝ≥0}
    (hb : Tendsto b atTop atTop) (hs : ∀ᶠ t in atTop, width t ≠ 0)
    (hA : Tendsto (fun t => (b t : ℝ) * width t ^ 4) atTop (𝓝 (A : ℝ)))
    (hp : ∀ t i, 0 ≤ p t i) (hq : ∀ t, q (p t) ≤ 1)
    (hβ : ∀ i, Tendsto (fun t => p t i / width t ^ 4) atTop (𝓝 (β i : ℝ))) :
    Tendsto (fun t => tv (trials (b t) (p t)) (pois fun i => A * β i)) atTop (𝓝 0) := by
  apply ordered_blocks_poisson_tv hb hp hq
  intro i
  refine (hA.mul (hβ i)).congr' ?_
  filter_upwards [hs] with t ht
  field_simp

end C185Poisson
