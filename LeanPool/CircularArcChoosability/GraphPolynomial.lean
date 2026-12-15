/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
module

public import LeanPool.CircularArcChoosability.Coefficient
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# The graph polynomial argument (Tao, arXiv:2611.20947, proof of Theorem 2.1)

Abstract setting: every vertex `v` lies in a `k`-element set `Q v`, any two distinct members
`w, w'` of a `Q v` satisfy `w ∈ Q w'` or `w' ∈ Q w`, and some colouring `c₀` with values in a
`k`-element set `B` is injective on every `Q v`. Then for all lists `S v` of size `k` there is
`s` with `s v ∈ S v` and `s v ≠ s w` whenever `w ∈ Q v`, `w ≠ v`.

The polynomial is `P = ∏_v ∏_{w ∈ Q v ∖ {v}} (x_v - x_w)`. By
`CircularArcChoosability.coeff_eq_sum` with
`B_v = B`, its coefficient at `∏ x_v ^ (k - 1)` is the number of `c ∈ B^V` with `P(c) ≠ 0`,
which is positive (`c₀`), and the Combinatorial Nullstellensatz finishes.
-/

@[expose] public section

open Finset MvPolynomial

namespace CircularArcChoosability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph polynomial `∏_v ∏_{w ∈ Q v ∖ {v}} (x_v - x_w)`. -/
noncomputable def graphPoly (Q : V → Finset V) : MvPolynomial V ℚ :=
  ∏ v, ∏ w ∈ (Q v).erase v, (X v - X w)

theorem eval_graphPoly (Q : V → Finset V) (c : V → ℚ) :
    eval c (graphPoly Q) = ∏ v, ∏ w ∈ (Q v).erase v, (c v - c w) := by
  simp [graphPoly, map_prod]

theorem eval_graphPoly_ne_zero_iff (Q : V → Finset V) (c : V → ℚ) :
    eval c (graphPoly Q) ≠ 0 ↔ ∀ v, ∀ w ∈ Q v, w ≠ v → c v ≠ c w := by
  rw [eval_graphPoly, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, Finset.prod_ne_zero_iff, Finset.mem_erase,
    ne_eq, sub_eq_zero]
  constructor
  · intro h v w hw hwv; exact h v w ⟨hwv, hw⟩
  · intro h v w hw; exact h v w hw.2 hw.1

theorem totalDegree_graphPoly (Q : V → Finset V) (k : ℕ) (hQc : ∀ v, (Q v).card = k)
    (hQv : ∀ v, v ∈ Q v) : (graphPoly Q).totalDegree ≤ Fintype.card V * (k - 1) := by
  unfold graphPoly
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finset.card_univ.symm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ w ∈ (Q v).erase v, (X v - X w : MvPolynomial V ℚ).totalDegree
      ≤ ∑ _w ∈ (Q v).erase v, 1 := by
        refine Finset.sum_le_sum fun w _ => (totalDegree_sub _ _).trans ?_
        simp [totalDegree_X]
    _ = k - 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (hQv v), hQc v]

/-- If `P(c) ≠ 0` and the clique condition holds, `c` is injective on each `Q v`. -/
theorem injOn_of_eval_ne_zero (Q : V → Finset V)
    (hcl : ∀ v, ∀ w ∈ Q v, ∀ w' ∈ Q v, w ≠ w' → w ∈ Q w' ∨ w' ∈ Q w)
    (c : V → ℚ) (hc : eval c (graphPoly Q) ≠ 0) (v : V) : Set.InjOn c (Q v) := by
  rw [eval_graphPoly_ne_zero_iff] at hc
  intro w hw w' hw' hww'
  by_contra hne
  rcases hcl v w hw w' hw' hne with h | h
  · exact hc w' w h hne hww'.symm
  · exact hc w w' h (Ne.symm hne) hww'

omit [Fintype V] in
theorem prod_erase_eq (B : Finset ℚ) (k : ℕ) (hB : B.card = k) (Q : Finset V) (hQ : Q.card = k)
    (v : V) (hv : v ∈ Q) (c : V → ℚ) (hcB : ∀ w, c w ∈ B) (hinj : Set.InjOn c Q) :
    ∏ w ∈ Q.erase v, (c v - c w) = ∏ a ∈ B.erase (c v), (c v - a) := by
  have hinj' : Set.InjOn c (Q.erase v) := hinj.mono fun x hx => Finset.mem_of_mem_erase hx
  have himg' : (Q.erase v).image c = B.erase (c v) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
      refine Finset.mem_erase.2 ⟨fun h => ?_, hcB w⟩
      exact (Finset.mem_erase.1 hw).1 (hinj (Finset.mem_of_mem_erase hw) hv h)
    · rw [Finset.card_image_of_injOn hinj', Finset.card_erase_of_mem hv,
        Finset.card_erase_of_mem (hcB v), hQ, hB]
  rw [← himg', Finset.prod_image]
  intro x hx y hy hxy
  exact hinj (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy

omit [Fintype V] [DecidableEq V] in
theorem exists_eval_ne_zero [Finite V] (k : ℕ) (hk : 1 ≤ k) (Q : V → Finset V) (hQv : ∀ v, v ∈ Q v)
    (hQc : ∀ v, (Q v).card = k)
    (hcl : ∀ v, ∀ w ∈ Q v, ∀ w' ∈ Q v, w ≠ w' → w ∈ Q w' ∨ w' ∈ Q w)
    (B : Finset ℚ) (hB : B.card = k) (c₀ : V → ℚ) (hc₀B : ∀ v, c₀ v ∈ B)
    (hc₀ : ∀ v, Set.InjOn c₀ (Q v))
    (S : V → Finset ℚ) (hS : ∀ v, (S v).card = k) :
    ∃ s : V → ℚ, (∀ v, s v ∈ S v) ∧ ∀ v, ∀ w ∈ Q v, w ≠ v → s v ≠ s w := by
  classical
  have := Fintype.ofFinite V
  set P := graphPoly Q
  have hdeg := totalDegree_graphPoly Q k hQc hQv
  have hcoeff := coeff_eq_sum k hk (fun _ => B) (fun _ => hB) P hdeg
  -- each term is `1` or `0`
  have hterm : ∀ c ∈ Fintype.piFinset fun _ : V => B,
      eval c P / ∏ v, ∏ a ∈ B.erase (c v), (c v - a) = if eval c P ≠ 0 then 1 else 0 := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    split_ifs with h
    · have : eval c P = ∏ v, ∏ a ∈ B.erase (c v), (c v - a) := by
        rw [eval_graphPoly]
        exact Finset.prod_congr rfl fun v _ =>
          prod_erase_eq B k hB (Q v) (hQc v) v (hQv v) c hc
            (injOn_of_eval_ne_zero Q hcl c h v)
      rw [← this, div_self h]
    · rw [not_not.1 h, zero_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole] at hcoeff
  have hc₀P : eval c₀ P ≠ 0 := by
    rw [eval_graphPoly_ne_zero_iff]
    intro v w hw hwv h
    exact hwv (hc₀ v hw (hQv v) h.symm)
  have hne : P.coeff (constExp V (k - 1)) ≠ 0 := by
    rw [hcoeff, Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ⟨c₀, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hc₀B, hc₀P⟩⟩
  have hdeg' : P.totalDegree = (constExp V (k - 1)).degree := by
    rw [Finsupp.degree_eq_sum]
    simp only [constExp_apply, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    refine le_antisymm hdeg ?_
    have := le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    simpa using this
  obtain ⟨s, hsS, hs⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P
    (constExp V (k - 1)) hne hdeg' S (fun v => by rw [constExp_apply, hS]; omega)
  exact ⟨s, hsS, (eval_graphPoly_ne_zero_iff Q s).1 hs⟩

end CircularArcChoosability
