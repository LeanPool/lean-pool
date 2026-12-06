/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Fine.Channels

/-!
# Experiment in fine-block comparison
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology NNReal
namespace C185Fine
variable {X : Type*} [Fintype X] [DecidableEq X]
variable (O : X → Prop) [DecidablePred O]

/-- Collapse ordinary cells to the empty tag and retain each rare cell label. -/
def tag (x : X) : Option (Rare O) := if h : O x then none else some ⟨x,h⟩

private theorem one_tag (q : X → ℝ) (nq : ∑ x, q x = 1) (c : Option (Rare O)) :
    (∑ x, if tag O x = c then q x else 0) = C185Poisson.wt (rare O q) c := by
  have ho (i : Ord O) : tag O i = none := by simp [tag,i.property]
  have hr (i : Rare O) : tag O i = some i := by simp [tag,i.property]
  rw [← Fintype.sum_subtype_add_sum_subtype O]
  cases c with
  | none =>
    simp only [ho,hr,Option.some_ne_none,ite_false,ite_true,sum_const_zero,add_zero]
    have hh := Fintype.sum_subtype_add_sum_subtype O q
    rw [nq] at hh
    change (∑ i : Ord O, q i) = 1-(∑ i : Rare O, q i)
    linarith
  | some c => simp [ho,hr,C185Poisson.wt,rare]

/-- Count the occurrences of each rare label in an ordered fine-cell word. -/
def observe {n : ℕ} (w : Fin n → X) := C185Poisson.hist fun j => tag O (w j)

/-- Sum the product word mass over the fiber of a rare-label histogram. -/
def counts (n : ℕ) (q : X → ℝ) (k : Rare O → ℕ) : ℝ := by
  classical exact ∑ w, if observe O w = k then word n q w else 0

omit [DecidableEq X] in
/-- Deterministic projection of the original ordered fine cells to counts. -/
theorem counts_eq (n : ℕ) (q : X → ℝ) (nq : ∑ x, q x = 1) :
    counts O n q = C185Poisson.trials n (rare O q) := by
  classical
  have fiber (c : Fin n → Option (Rare O)) :
      word n (C185Poisson.wt (rare O q)) c =
        ∑ w : Fin n → X, if (fun j => tag O (w j)) = c then word n q w else 0 := by
    have h := prod_univ_sum (fun _ : Fin n => (univ : Finset X))
      (fun j x => if tag O x = c j then q x else 0)
    simpa only [Fintype.piFinset_univ,one_tag O q nq,Fintype.prod_ite_zero,← funext_iff,
      word] using h
  funext k
  unfold counts C185Poisson.trials
  change _ = ∑ c, if C185Poisson.hist c = k then word n (C185Poisson.wt (rare O q)) c else 0
  have distribute (c : Fin n → Option (Rare O)) :
      (if C185Poisson.hist c = k then word n (C185Poisson.wt (rare O q)) c else 0) =
      ∑ w : Fin n → X, if C185Poisson.hist c = k then
        (if (fun j => tag O (w j)) = c then word n q w else 0) else 0 := by
    by_cases h : C185Poisson.hist c = k <;> simp [h,fiber]
  simp_rw [distribute]
  rw [sum_comm]
  apply sum_congr rfl; intro w _
  rw [sum_eq_single (fun j => tag O (w j))]
  · by_cases h : (C185Poisson.hist fun j => tag O (w j)) = k <;> simp [observe,h]
  · intro c _ hc; have h := Ne.symm hc; simp [h]
  · simp

/-- Shuffle a histogram into tags, then refill ordinary cells from the reference law. -/
def reverse (n : ℕ) (p : X → ℝ) :=
  compK (C185Poisson.shuffle (ι := Rare O) n) (fill O p)

theorem reverse_rows (n : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : 0 < mass O p) :
    Rows (reverse O n p) :=
  compose_rows (fun k => ⟨C185Poisson.shuffle_nonneg n k,C185Poisson.shuffle_normalized n k⟩)
    (fill_stochastic O p hp hP)

omit [DecidableEq X] in
private theorem trials_summable (n : ℕ) (g : Rare O → ℝ) : Summable (C185Poisson.trials n g) := by
  rw [C185Poisson.trials_eq_occ]; exact (C185Poisson.occ_hasSum n g).summable

theorem reverse_counts (n : ℕ) (p q : X → ℝ) (nq : ∑ x, q x = 1) :
    runK (counts O n q) (reverse O n p) = word n (lifted O p q) := by
  rw [counts_eq O n q nq,reverse,compose_action
    (fun k => ⟨C185Poisson.shuffle_nonneg n k,C185Poisson.shuffle_normalized n k⟩)
    (trials_summable O n (rare O q))]
  funext w
  unfold runK
  rw [tsum_fintype]
  simp_rw [C185Poisson.shuffle_recovers]
  exact fill_action O p q nq w

private theorem swap_tv {I : Type*} (u v : I → ℝ) : C185Poisson.tv u v = C185Poisson.tv v u := by
  unfold C185Poisson.tv; congr 1; apply tsum_congr; intro i; exact abs_sub_comm ..

/-- Both directions on literal ternary m-edge blocks, for any fixed retained
rare set. The deterministic forward channel ignores the alternative. The
same reverse channel built from p works for p itself and every eligible q. -/
theorem ternary_block_comparison {m : ℕ} (ordinary : Cell m → Prop) [DecidablePred ordinary]
    {p q : ℕ → Cell m → ℝ} {s : ℕ → ℝ} {n : ℕ → ℕ} {A : ℝ≥0}
    {β γ : Rare ordinary → ℝ≥0}
    (hs : ∀ t, 0 < s t) (hs0 : Tendsto s atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) (scale : Tendsto (fun t => (n t : ℝ) * s t ^ 4) atTop (𝓝 (A : ℝ)))
    (hp : ∀ t x, 0 ≤ p t x) (hq : ∀ t x, 0 ≤ q t x)
    (np : ∀ t, ∑ x, p t x = 1) (nq : ∀ t, ∑ x, q t x = 1)
    (hP : ∀ t, 0 < mass ordinary (p t))
    (ratesP : ∀ i : Rare ordinary, Tendsto (fun t => p t i/s t^4) atTop (𝓝 (β i : ℝ)))
    (ratesQ : ∀ i : Rare ordinary, Tendsto (fun t => q t i/s t^4) atTop (𝓝 (γ i : ℝ)))
    (sameOrOrders : q = p ∨ ∀ x : Ord ordinary, OrdinaryOrder s (fun t => p t x) (fun t => q t x)) :
    Tendsto (fun t => C185Poisson.tv (counts ordinary (n t) (q t)) (C185Poisson.pois (fun i =>
      A*γ i)))
      atTop (𝓝 0) ∧
    Tendsto (fun t => C185Poisson.tv
      (runK (C185Poisson.pois (fun i => A*γ i)) (reverse ordinary (n t) (p t))) (word (n t) (q t)))
      atTop (𝓝 0) := by
  have qle (t) : C185Poisson.q (rare ordinary (q t)) ≤ 1 := by
    have hh := Fintype.sum_subtype_add_sum_subtype ordinary (q t)
    rw [nq] at hh
    have ho : 0 ≤ ∑ i : Ord ordinary, q t i := sum_nonneg fun _ _ => hq _ _
    change (∑ i : Rare ordinary, q t i) ≤ 1; linarith
  have fw := C185Poisson.fourth_order_blocks (A := A) (p := fun t => rare ordinary (q t)) hn
    (Eventually.of_forall fun t => (hs t).ne')
    scale (fun t (i : Rare ordinary) => hq t i) qle ratesQ
  have fw' : Tendsto (fun t => C185Poisson.tv (counts ordinary (n t) (q t))
      (C185Poisson.pois (fun i => A*γ i))) atTop (𝓝 0) := by
    simpa only [counts_eq ordinary _ _ (nq _)] using fw
  refine ⟨fw',?_⟩
  have ft : Tendsto (fun t => C185Poisson.tv (word (n t) (lifted ordinary (p t) (q t)))
      (word (n t) (q t))) atTop (𝓝 0) := by
    rcases sameOrOrders with rfl | orders
    · simp [reference_exact ordinary _ (hP _),C185Poisson.tv]
    · exact fine_block_tv ordinary hs hs0 scale hp hq hP nq
        (mass_tends_one ordinary hs hs0 np ratesP) (mass_tends_one ordinary hs hs0 nq ratesQ) orders
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using fw'.add ft)
  · intro t; exact div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  · intro t
    have hh := contraction (reverse_rows ordinary (n t) (p t) (hp t) (hP t))
      (C185Poisson.pois_hasSum (fun i => A*γ i)).summable
      (show Summable (counts ordinary (n t) (q t)) by
        rw [counts_eq ordinary _ _ (nq t)]
        exact trials_summable ..)
    have ht := finite_triangle (runK (C185Poisson.pois (fun i => A*γ i)) (reverse ordinary (n
      t) (p t))) (runK (counts ordinary (n t) (q t)) (reverse ordinary (n t) (p t))) (word (n
        t) (q t))
    apply ht.trans
    rw [reverse_counts ordinary _ _ _ (nq t)] at hh ⊢
    rw [swap_tv (C185Poisson.pois _)] at hh
    exact add_le_add hh le_rfl

end C185Fine
