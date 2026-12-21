/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Correspondence
public import LeanPool.SparseCirculantTwists.Jacobian

/-! A finite statement with the half-range of indices in TSS (4)–(5). -/

@[expose] public section

noncomputable section
namespace Twist
variable {n : ℕ} [NeZero n]

/-- Every simple graph invariant under cyclic translations is represented. -/
theorem circulant_of_translation (G : SimpleGraph (ZMod n)) [DecidableRel G.Adj]
    (ht : ∀ u v a, G.Adj (u + a) (v + a) ↔ G.Adj u v) :
    G = circulant (G.neighborFinset 0) := by
  have h (u v : ZMod n) : u - v ∈ G.neighborFinset 0 ↔ G.Adj v u := by
    rw [SimpleGraph.mem_neighborFinset]
    simpa only [← sub_eq_add_neg, sub_self] using ht v u (-v)
  ext u v
  rw [circulant, SimpleGraph.fromRel_adj, h, h]
  exact ⟨fun e => ⟨e.ne, Or.inr e⟩, fun e => e.2.elim (fun f => f.symm) id⟩

theorem stable_neg {T : Finset (ZMod n)} {p : ZMod n} (hp : Stable T p) :
    Stable T (-p) := by
  have e (u v : ZMod n) :
      Real.cos (twist (-p) u - twist (-p) v) = Real.cos (twist p u - twist p v) := by
    rw [cos_diff, cos_diff, show twist (-p) (u - v) = twist p (-(u - v)) by
      simp only [twist, neg_mul, mul_neg], cos_neg_jump]
  intro x hx hsum
  simpa only [form, e] using hp x hx hsum

/-- One representative from the half-range, with the field derivative
and the signed Fourier expression both strictly negative off constants. -/
theorem tss_half_range {T : Finset (ZMod n)} (hc : (circulant T).Connected)
    (h : ((circulant T).degree 0 : ℝ) < Real.logb 2 n) :
    ∃ p : ZMod n, p ≠ 0 ∧ 1 ≤ p.val ∧ p.val ≤ n / 2 ∧
      field (circulant T) (twist p) = 0 ∧ Stable T p ∧
      (∀ k, k ≠ 0 → jacobianMode T p k < 0) ∧
      ∀ x : ZMod n → ℝ, x ≠ 0 → ∑ u, x u = 0 →
        (∑ u, x u * fderiv ℝ (field (circulant T)) (twist p) x u) < 0 := by
  obtain ⟨p, hp, hs⟩ := exists_stable_log hc h
  obtain ⟨q, hq, hval, hstable⟩ : ∃ q : ZMod n, q ≠ 0 ∧ q.val ≤ n / 2 ∧ Stable T q := by
    by_cases hle : p.val ≤ n / 2
    · exact ⟨p, hp, hle, hs⟩
    refine ⟨-p, neg_ne_zero.mpr hp, ?_, stable_neg hs⟩
    rw [ZMod.neg_val, ite_eq_right hp]
    omega
  have hne := (ZMod.val_eq_zero q).not.mpr hq
  exact ⟨q, hq, Nat.pos_of_ne_zero hne, hval, equilibrium T q, hstable,
    fun _ hk => stable_jacobianMode_neg hstable hk,
    (stable_iff_fderiv_field_negative T q).mp hstable⟩

end Twist
