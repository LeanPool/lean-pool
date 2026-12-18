/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Edge
public import LeanPool.SixthSombor.Cut

/-! The signed balance decomposition and its sharp equality conditions. -/

@[expose] public section

noncomputable section
namespace SixthSombor
open Finset SimpleGraph

variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Orient unequal-degree edges towards their lower-degree endpoint. Tied
    edges have weight zero and do not affect either balance. -/
private theorem pair_bound {D : ℝ} (hd : ∀ v, (G.degree v : ℝ) ≤ D) (v w : V) :
    (if G.Adj v w then F (G.degree v) (G.degree w) else 0) ≤
      (flow G v w : ℝ) * Q D (G.degree v) + (flow G w v : ℝ) * Q D (G.degree w) := by
  by_cases he : G.Adj v w
  · rcases lt_trichotomy (G.degree v) (G.degree w) with h | h | h
    · simp only [flow, ite_eq_left he, ite_eq_left he.symm, ite_eq_left h,
        ite_eq_right (not_lt.mpr h.le), Int.cast_one, Int.cast_neg, one_mul, neg_mul]
      rw [← sub_eq_add_neg]
      exact edge_le (by positivity) (by exact_mod_cast h.le) (hd w)
    · simp [flow, he, he.symm, h, F]
    · simp only [flow, ite_eq_left he, ite_eq_left he.symm, ite_eq_left h,
        ite_eq_right (not_lt.mpr h.le), Int.cast_one, Int.cast_neg, one_mul, neg_mul]
      rw [normalizedEdgeWeight_comm, add_comm, ← sub_eq_add_neg]
      exact edge_le (by positivity) (by exact_mod_cast h.le) (hd v)
  · have hf : ¬ G.Adj w v := fun h => he h.symm
    simp [flow, he, hf]

private theorem sum_bound {D : ℝ} (hd : ∀ v, (G.degree v : ℝ) ≤ D) :
    score G ≤ ∑ v : V, (bal G v : ℝ) * Q D (G.degree v) := by
  unfold score
  simp only [G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  let A (v w : V) := (flow G v w : ℝ) * Q D (G.degree v)
  calc
    _ ≤ ∑ v : V, ∑ w : V, (A v w + A w v) :=
      sum_le_sum (fun v _ => sum_le_sum (fun w _ => pair_bound G hd v w))
    _ = _ := by
      rw [mul_two]
      simp only [sum_add_distrib, bal, Int.cast_sum, sum_mul, A]
      rw [sum_comm (f := fun v w => (flow G w v : ℝ) * Q D (G.degree w))]

private theorem vertex_bound {D : ℝ} (hd : ∀ v, (G.degree v : ℝ) ≤ D) (v : V) :
    (bal G v : ℝ) * Q D (G.degree v) ≤
      if 0 < bal G v then g D (bal G v).toNat else 0 := by
  by_cases hv : 0 < bal G v
  · rw [ite_eq_left hv, g, ← Int.cast_natCast (bal G v).toNat, Int.toNat_of_nonneg hv.le]
    apply mul_le_mul_of_nonneg_left _ (Int.cast_pos.mpr hv).le
    rcases (bal_le G v).eq_or_lt with h | h
    · rw [← Int.toNat_of_nonneg hv.le, h, Int.cast_natCast]
    · exact (Q_strict (Int.cast_pos.mpr hv).le (by exact_mod_cast
        (show bal G v < (G.degree v : ℤ) by omega)) (hd v)).le
  · rw [ite_eq_right hv]
    exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (le_of_not_gt hv))
      (sq_nonneg _)

/-- Bound the normalized sixth Sombor index using only positive balances. -/
theorem flow_bound {D : ℝ} (hd : ∀ v, (G.degree v : ℝ) ≤ D) :
    score G ≤ ∑ v ∈ pos G, g D (bal G v).toNat := by
  rw [pos, sum_filter]
  exact (sum_bound G hd).trans (sum_le_sum (fun v _ => vertex_bound G hd v))

/-- Equality forces each positive balance to be the full degree, and every
    negative balance to belong to a vertex of degree D. -/
theorem flow_eq {D : ℝ} (hd : ∀ v, (G.degree v : ℝ) ≤ D)
    (heq : score G = ∑ v ∈ pos G, g D (bal G v).toNat) :
    (∀ v ∈ pos G, (bal G v).toNat = G.degree v) ∧
    (∀ v : V, bal G v < 0 → (G.degree v : ℝ) = D) := by
  rw [pos, sum_filter] at heq
  have hh := fun v (_ : v ∈ (univ : Finset V)) => vertex_bound G hd v
  have hevery := (sum_eq_sum_iff_of_le hh).mp
    (le_antisymm (sum_le_sum hh) (heq ▸ sum_bound G hd))
  constructor
  · intro v hv
    have hc := (mem_filter.mp hv).2
    have h := hevery v (mem_univ v)
    rw [ite_eq_left hc, g, ← Int.cast_natCast (bal G v).toNat, Int.toNat_of_nonneg hc.le] at h
    by_contra hne
    have hlt : bal G v < (G.degree v : ℤ) := by
      have := bal_le G v
      omega
    exact (mul_lt_mul_of_pos_left
      (Q_strict (Int.cast_pos.mpr hc).le (by exact_mod_cast hlt) (hd v))
      (Int.cast_pos.mpr hc)).ne h
  · intro v hv
    have h := hevery v (mem_univ v)
    rw [ite_eq_right (not_lt.mpr hv.le)] at h
    by_contra hne
    have hlt := Q_strict (by positivity) ((hd v).lt_of_ne hne) le_rfl
    have hpos : 0 < Q D (G.degree v) := (sq_nonneg _).trans_lt hlt
    exact (mul_neg_of_neg_of_pos (show (bal G v : ℝ) < 0 by exact_mod_cast hv) hpos).ne h

end SixthSombor
