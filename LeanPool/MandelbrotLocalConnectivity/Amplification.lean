/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Nat.Periodic
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push

/-! # Combinatorial core of linear amplification ([Jas26a], Sections 2.5, 3 and 4)

Only the parts of the proof of Theorem 1.4 that involve no Riemann surfaces. All fully proved. -/

@[expose] public section

open Set Finset

namespace MLC.Amp

/-! ## Lemma 3.3: an orbit of length `8p` meets the critical piece at most eight times -/

theorem critical_visits_eq (p j : ℕ) (hp : 0 < p) :
    #{t ∈ Finset.range (8 * p) | p ∣ j + t} = 8 := by
  have key : ∀ m, #{t ∈ Finset.range (m * p) | p ∣ j + t} = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hper : Function.Periodic (fun t => p ∣ j + t) p := fun t => by
        simp [← add_assoc]
      have h1 : #{t ∈ Finset.Ico (m * p) (m * p + p) | p ∣ j + t} = 1 := by
        rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ hper]
        have h2 := Nat.filter_Ico_card_eq_of_periodic j p (fun t => p ∣ t) (fun t => by simp)
        have h3 := Nat.filter_Ico_card_eq_of_periodic 0 p (fun t => p ∣ j + t) hper
        have h4 : #{t ∈ Finset.Ico j (j + p) | p ∣ t} = #{t ∈ Finset.Ico 0 (0 + p) | p ∣ j + t} :=
            by
          refine Finset.card_bij' (fun t _ => t - j) (fun t _ => j + t) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
            exact ⟨by omega, by rw [Nat.add_sub_cancel' ht.1.1]; exact ht.2⟩
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
            exact ⟨by omega, ht.2⟩
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_Ico] at ht
            omega
          · intro t _; omega
        rw [← h3, ← h4, h2, Nat.count_eq_card_filter_range]
        rw [Finset.card_eq_one]
        refine ⟨0, ?_⟩
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1, fun h => by subst h; simp [hp]⟩
      rw [Finset.range_eq_Ico, add_mul, one_mul,
        ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (m * p)) (Nat.le_add_right _ p),
        Finset.filter_union, Finset.card_union_of_disjoint, h1, ← Finset.range_eq_Ico, ih]
      exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  exact key 8

/-! ## Lemma 4.2: pruning -/

section Pruning
variable {α : Type*} (R : Set α → Set α) (S : Set α)

/-- `S₀ = S`, `Sₖ₊₁ = Sₖ ∩ R(Sₖ)`. -/
def prune : ℕ → Set α
  | 0 => S
  | k + 1 => prune k ∩ R (prune k)

lemma prune_anti : Antitone (prune R S) := antitone_nat_of_succ_le fun _ => inter_subset_left

theorem subset_prune (hR : Monotone R) {X : ℕ → Set α} {N : ℕ} (hS : ∀ t, X t ⊆ S)
    (hX : ∀ t < N, X t ⊆ R (X (t + 1))) : ∀ k t, t + k ≤ N → X t ⊆ prune R S k
  | 0, t, _ => hS t
  | k + 1, t, h => subset_inter (subset_prune hR hS hX k t (by omega))
      ((hX t (by omega)).trans (hR (subset_prune hR hS hX k (t + 1) (by omega))))

theorem prune_stable (hfin : S.Finite) :
    ∃ k ≤ S.ncard, prune R S (k + 1) = prune R S k ∧ prune R S k ⊆ R (prune R S k) := by
  by_contra hcon
  push Not at hcon
  have hne : ∀ k ≤ S.ncard, prune R S (k + 1) ≠ prune R S k := fun k hk he =>
    hcon k hk he (by
      have h : prune R S (k + 1) ⊆ R (prune R S k) := Set.inter_subset_right
      rwa [he] at h)
  have hf : ∀ k, (prune R S k).Finite := fun k => hfin.subset (prune_anti R S (Nat.zero_le k))
  have hc : ∀ k ≤ S.ncard + 1, (prune R S k).ncard + k ≤ S.ncard := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (prune R S (k + 1)).ncard < (prune R S k).ncard := Set.ncard_lt_ncard
        ((prune_anti R S (Nat.le_succ k)).ssubset_of_ne (hne k (by omega))) (hf k)
      omega
  have := hc _ le_rfl
  omega
end Pruning

/-! ## Lemma 2.8: disjoint flags in a tree of complete graphs -/

/-- A tree of complete graphs (Definition 2.7). -/
structure Blocks {V : Type*} (G : SimpleGraph V) where
  /-- The type indexing the complete blocks of the graph. -/
  B : Type*
  /-- The vertex set of each complete block. -/
  verts : B → Set V
  complete : ∀ Q, ∀ u ∈ verts Q, ∀ v ∈ verts Q, u ≠ v → G.Adj u v
  cover : ∀ {u v}, G.Adj u v → ∃ Q, u ∈ verts Q ∧ v ∈ verts Q
  edge_unique : ∀ {u v Q Q'}, u ≠ v → u ∈ verts Q → v ∈ verts Q → u ∈ verts Q' → v ∈ verts Q' →
    Q = Q'
  /-- distinct blocks at `v` lie in different components of `G \ v` -/
  sep : ∀ {v u u' Q Q'}, v ∈ verts Q → v ∈ verts Q' → u ∈ verts Q → u' ∈ verts Q' → u ≠ v →
    u' ≠ v → (∃ w : G.Walk u u', v ∉ w.support) → Q = Q'

namespace Blocks
variable {V : Type*} {G : SimpleGraph V} (T : Blocks G)

/-- The flag of edges of the block `Q` at `v`. -/
def flag (v : V) (Q : T.B) : Set (Sym2 V) := {e | ∃ u ∈ T.verts Q, u ≠ v ∧ e = s(v, u)}

/-- After its last visit to `x`, a walk from `x` to `y ≠ x` leaves by an edge `x u` and then
avoids `x`. -/
lemma exists_last_exit {x : V} : ∀ {v y : V} (w : G.Walk v y), x ∈ w.support →
    y ≠ x → ∃ u, G.Adj x u ∧ s(x, u) ∈ w.edges ∧ ∃ w' : G.Walk u y, x ∉ w'.support
  | _, _, .nil, hx, hy => by simp at hx; exact absurd hx.symm hy
  | v, y, .cons (v := b) h w, hx, hy => by
    classical
    by_cases hw : x ∈ w.support
    · obtain ⟨u, h1, h2, h3⟩ := exists_last_exit w hw hy
      exact ⟨u, h1, by simp [h2], h3⟩
    · have hxv : x = v := by simpa [hw] using hx
      subst hxv
      exact ⟨b, h, by simp, w, hw⟩

end Blocks

/-! ## Lemma 3.5: the successive cutoffs; Section 4.4: the final count -/

/-- Cutoffs `a₀ = 1 ≥ a₁ ≥ … > 0` with `7 d Mₛ aₛ ≤ η/m`, where `Mₛ = ∑_{k<s} (2d/aₛ₋₁)^k`. -/
theorem exists_cutoffs {η d m : ℝ} (hη : 0 < η) (hd : 0 < d) (hm : 0 < m) :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ (∀ s, 0 < a s) ∧ Antitone a ∧
      ∀ s, 7 * d * (∑ k ∈ Finset.range (s + 1), (2 * d / a s) ^ k) * a (s + 1) ≤ η / m := by
  let M : ℕ → ℝ → ℝ := fun s x => ∑ k ∈ Finset.range (s + 1), (2 * d / x) ^ k
  let a : ℕ → ℝ := fun n => Nat.rec 1 (fun s x => min x (η / m / (7 * d * M s x))) n
  have hM : ∀ s x, 0 < x → 0 < M s x := fun s x hx =>
    Finset.sum_pos (fun k _ => by positivity) ⟨0, by simp⟩
  have hsucc : ∀ s, a (s + 1) = min (a s) (η / m / (7 * d * M s (a s))) := fun _ => rfl
  have hpos : ∀ s, 0 < a s := by
    intro s
    induction s with
    | zero => exact one_pos
    | succ s ih =>
      rw [hsucc]; have := hM s _ ih; exact lt_min ih (by positivity)
  refine ⟨a, rfl, hpos, antitone_nat_of_succ_le fun s => by rw [hsucc]; exact min_le_left _ _,
    fun s => ?_⟩
  have h := hM s _ (hpos s)
  have h7 : 0 < 7 * d * M s (a s) := by positivity
  calc 7 * d * M s (a s) * a (s + 1) ≤ 7 * d * M s (a s) * (η / m / (7 * d * M s (a s))) := by
        gcongr; rw [hsucc]; exact min_le_right _ _
    _ = η / m := by field_simp

end MLC.Amp
