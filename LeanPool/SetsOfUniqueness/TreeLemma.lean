/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Pseudofunction
import Mathlib.Order.KonigLemma

/-!
# The tree lemma (PROOF.md, 9.1)

The states `s` of a tree carry pseudofunctions `val s`, supported in closed sets `H s` that decrease
along the tree, and every `val s` is a limit of linear combinations of the values of the successors
of `s`. Then arbitrarily close to `val s₀` there is a pseudofunction supported in a closed set, each
point of which lies in all the sets of an infinite path from `s₀`. The splitting theorem (9.4) uses
this for the positions of a game.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- A finite sum of pseudofunctions supported in `F` is supported in `F`. -/
theorem suppIn_sum {ι : Type*} (s : Finset ι) (T : ι → PF) (F : Set 𝕋)
    (h : ∀ i ∈ s, SuppIn (T i) F) :
    SuppIn (∑ i ∈ s, T i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using suppIn_zero F
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

section
variable {σ : Type*}

/-- The parent of a path: the path without its last state. A path is written as (last state, earlier
states); a path with only one state is its own parent. -/
def par : σ × List σ → σ × List σ
  | (t, []) => (t, [])
  | (_, s :: l) => (s, l)

/-- The value of a finite combination `W` of paths: the sum of `W(p) val(s)` over the paths `p`,
where `s` is the last state of `p`. -/
noncomputable def V (val : σ → PF) (W : (σ × List σ) →₀ ℂ) : PF :=
  ∑ p ∈ W.support, W p • val p.1

/-- The value `V` is Mathlib's `Finsupp.linearCombination`, so it is linear in `W`. -/
theorem V_eq (val : σ → PF) (W : (σ × List σ) →₀ ℂ) :
    V val W = Finsupp.linearCombination ℂ (fun p : σ × List σ => val p.1) W := by
  rw [Finsupp.linearCombination_apply]; rfl

/-- One step of (9.1): a combination `W` of paths can be replaced by a combination of paths that
extend those of `W` by one successor, and the value changes by at most `δ`. -/
theorem exists_next (val : σ → PF) (succ : σ → Set σ)
    (happ : ∀ s, val s ∈ closure (Submodule.span ℂ (val '' succ s) : Set PF))
    (W : (σ × List σ) →₀ ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ W' : (σ × List σ) →₀ ℂ,
      (∀ q ∈ W'.support, ∃ p ∈ W.support, ∃ t ∈ succ p.1, q = (t, p.1 :: p.2)) ∧
      ‖V val W' - V val W‖ ≤ δ := by
  classical
  set A : ℝ := ∑ p ∈ W.support, ‖W p‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hη : 0 < δ / (1 + A) := by positivity
  have hw : ∀ s : σ, ∃ w : σ →₀ ℂ, (w.support : Set σ) ⊆ succ s ∧
      ‖Finsupp.linearCombination ℂ val w - val s‖ ≤ δ / (1 + A) := by
    intro s
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (happ s) _ hη
    obtain ⟨w, hw1, hw2⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hy
    refine ⟨w, (Finsupp.mem_supported ℂ w).mp hw1, ?_⟩
    rw [hw2, ← dist_eq_norm, dist_comm]; exact hd.le
  choose w hw1 hw2 using hw
  let g : (σ × List σ) → (σ × List σ) →₀ ℂ := fun p =>
    (w p.1).mapDomain (fun t => (t, p.1 :: p.2))
  refine ⟨∑ p ∈ W.support, W p • g p, ?_, ?_⟩
  · intro q hq
    have h1 := Finsupp.support_finsetSum (s := W.support) (f := fun p => W p • g p) hq
    rw [Finset.mem_biUnion] at h1
    obtain ⟨p, hp, hq'⟩ := h1
    have h2 := Finsupp.support_smul hq'
    have h3 := Finsupp.mapDomain_support h2
    rw [Finset.mem_image] at h3
    obtain ⟨t, ht, rfl⟩ := h3
    exact ⟨p, hp, t, hw1 p.1 ht, rfl⟩
  · have e1 : V val (∑ p ∈ W.support, W p • g p) =
        ∑ p ∈ W.support, W p • Finsupp.linearCombination ℂ val (w p.1) := by
      rw [V_eq, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, Finsupp.linearCombination_mapDomain]
      rfl
    rw [e1, V, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ W.support, ‖W p • Finsupp.linearCombination ℂ val (w p.1) - W p • val p.1‖
        ≤ ∑ p ∈ W.support, ‖W p‖ * (δ / (1 + A)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← smul_sub, norm_smul]
          exact mul_le_mul_of_nonneg_left (hw2 p.1) (norm_nonneg _)
      _ = A * (δ / (1 + A)) := by rw [← Finset.sum_mul]
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

end

/-- (9.1) The tree lemma: let `val s`, supported in `H s`, be a limit of linear combinations of the
values of the successors of `s`, whose sets lie in `H s`. Then within `ε` of `val s₀` some `T` is
supported in a closed set, each point of which lies in all sets of an infinite path from `s₀`. -/
theorem tree_lemma {σ : Type*} (val : σ → PF) (H : σ → Set 𝕋) (succ : σ → Set σ)
    (hcl : ∀ s, IsClosed (H s)) (hsupp : ∀ s, SuppIn (val s) (H s))
    (hmono : ∀ s, ∀ t ∈ succ s, H t ⊆ H s)
    (happ : ∀ s, val s ∈ closure (Submodule.span ℂ (val '' succ s) : Set PF))
    (s₀ : σ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : PF) (F : Set 𝕋), IsClosed F ∧ SuppIn T F ∧ ‖T - val s₀‖ ≤ ε ∧
      ∀ x ∈ F, ∃ p : ℕ → σ, p 0 = s₀ ∧ (∀ n, p (n + 1) ∈ succ (p n)) ∧ ∀ n, x ∈ H (p n) := by
  classical
  have hstep : ∀ (n : ℕ) (W : (σ × List σ) →₀ ℂ), ∃ W' : (σ × List σ) →₀ ℂ,
      (∀ q ∈ W'.support, ∃ p ∈ W.support, ∃ t ∈ succ p.1, q = (t, p.1 :: p.2)) ∧
      ‖V val W' - V val W‖ ≤ ε / 2 * (1 / 2) ^ n := fun n W =>
    exists_next val succ happ W _ (by positivity)
  choose nx hnx1 hnx2 using hstep
  let W : ℕ → (σ × List σ) →₀ ℂ := fun n =>
    Nat.rec (Finsupp.single (s₀, []) 1) (fun n q => nx n q) n
  have hW : ∀ n, W (n + 1) = nx n (W n) := fun n => rfl
  have hW0 : W 0 = Finsupp.single (s₀, []) 1 := rfl
  have hV0 : V val (W 0) = val s₀ := by
    rw [V_eq, hW0, Finsupp.linearCombination_single, one_smul]
  have hdist : ∀ n, dist (V val (W n)) (V val (W (n + 1))) ≤ ε / 2 * (1 / 2) ^ n := fun n => by
    rw [dist_comm, dist_eq_norm, hW]; exact hnx2 n (W n)
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (ε / 2) (by norm_num) hdist)
  let F : ℕ → Set 𝕋 := fun n => ⋃ p ∈ (W n).support, H p.1
  have hFcl : ∀ n, IsClosed (F n) := fun n => isClosed_biUnion_finset fun p _ => hcl p.1
  have hpar : ∀ n, ∀ q ∈ (W (n + 1)).support, par q ∈ (W n).support ∧ q.1 ∈ succ (par q).1 ∧
      H q.1 ⊆ H (par q).1 := by
    intro n q hq
    obtain ⟨p, hp, t, ht, rfl⟩ := hnx1 n (W n) q hq
    exact ⟨hp, ht, hmono _ _ ht⟩
  have hanti : Antitone F := antitone_nat_of_succ_le fun n => by
    refine iUnion₂_subset fun q hq => ?_
    obtain ⟨h1, -, h3⟩ := hpar n q hq
    exact h3.trans (subset_biUnion_of_mem (u := fun p : σ × List σ => H p.1) h1)
  have hFs : ∀ n, SuppIn (V val (W n)) (F n) := fun n =>
    suppIn_sum _ _ _ fun p hp => ((hsupp p.1).mono
      (subset_biUnion_of_mem (u := fun p : σ × List σ => H p.1) hp)).const_smul _
  refine ⟨T, ⋂ n, F n, isClosed_iInter hFcl,
    suppIn_iInter_of_tendsto _ T F hFcl hanti hFs hT, ?_, ?_⟩
  · have := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (ε / 2) (by norm_num) hdist hT
    rw [dist_comm, dist_eq_norm, hV0] at this
    calc ‖T - val s₀‖ ≤ ε / 2 / (1 - 1 / 2) := this
      _ = ε := by ring
  · intro x hx
    rw [mem_iInter] at hx
    let A : ℕ → Set (σ × List σ) := fun n => {p | p ∈ (W n).support ∧ x ∈ H p.1}
    have hAfin : ∀ n, (A n).Finite := fun n =>
      (Finset.finite_toSet (W n).support).subset fun p hp => hp.1
    have hAne : ∀ n, (A n).Nonempty := fun n => by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hx n)
      exact ⟨p, hp, hxp⟩
    have hApar : ∀ n, ∀ q ∈ A (n + 1), par q ∈ A n := fun n q hq =>
      ⟨(hpar n q hq.1).1, (hpar n q hq.1).2.2 hq.2⟩
    have hAit : ∀ d i, ∀ q ∈ A (i + d), par^[d] q ∈ A i := by
      intro d
      induction d with
      | zero => intro i q hq; exact hq
      | succ d ih =>
        intro i q hq
        rw [Function.iterate_succ_apply]
        exact ih i _ (hApar (i + d) q hq)
    have hA0 : Finite (A 0) := (hAfin 0).to_subtype
    have hAn : ∀ n, Nonempty (A n) := fun n => (hAne n).to_subtype
    obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := fun n => A n)
      (fun {i j} hij q => ⟨par^[j - i] q.val, hAit (j - i) i q.val (by
        have : i + (j - i) = j := by omega
        rw [this]; exact q.property)⟩)
      (fun i a => by simp)
      (fun i j k hij hjk a => by
        apply Subtype.ext
        change par^[j - i] (par^[k - j] a.val) = par^[k - i] a.val
        rw [← Function.iterate_add_apply]; congr 1; omega)
      (fun i a => have := (hAfin (i + 1)).to_subtype; Set.toFinite _)
    have hf1 : ∀ n, par (f (n + 1)).val = (f n).val := fun n => by
      have h1 := congrArg Subtype.val (hf (Nat.le_succ n))
      have h2 : par^[n.succ - n] (f (n + 1)).val = (f n).val := h1
      have h3 : n.succ - n = 1 := by omega
      rw [h3] at h2; exact h2
    refine ⟨fun n => (f n).val.1, ?_, fun n => ?_, fun n => (f n).property.2⟩
    · have h0 : (f 0).val ∈ (W 0).support := (f 0).property.1
      rw [hW0] at h0
      have := Finsupp.support_single_subset h0
      rw [Finset.mem_singleton] at this
      change (f 0).val.1 = s₀
      rw [this]
    · have h := (hpar n _ (f (n + 1)).property.1).2.1
      rw [hf1] at h; exact h

end Uniq
