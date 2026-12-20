/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Model
public import LeanPool.SparseCirculantTwists.Energy

/-! # Stability -/

@[expose] public section

noncomputable section
namespace Twist
variable {n : ℕ} [NeZero n]

/-- Strict positivity of the energy Hessian on nonzero zero-sum perturbations of a twist. -/
def Stable (T : Finset (ZMod n)) (p : ZMod n) : Prop :=
  ∀ x : ZMod n → ℝ, x ≠ 0 → ∑ u, x u = 0 → 0 < form (circulant T) (twist p) x

lemma edge_variation {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hc : G.Connected) (x : V → ℝ) (hx : x ≠ 0) (hs : ∑ u, x u = 0) :
    ∃ u v, G.Adj u v ∧ x u ≠ x v := by
  by_contra! h
  have const (i j : V) : x i = x j := by
    obtain ⟨w⟩ := hc i j
    induction w with
    | nil => rfl
    | cons e _ ih => exact (h _ _ e).trans ih
  apply hx
  funext i
  have hz : (Fintype.card V : ℝ) * x i = 0 := by
    calc
      _ = ∑ _j : V, x i := by simp
      _ = ∑ j, x j := Finset.sum_congr rfl fun j _ => const i j
      _ = 0 := hs
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem stable_of_positive {T : Finset (ZMod n)} {p : ZMod n}
    (hc : (circulant T).Connected)
    (hp : ∀ u v, (circulant T).Adj u v → 0 < Real.cos (twist p u - twist p v)) :
    Stable T p := by
  intro x hx hs
  obtain ⟨i, j, hij, hne⟩ := edge_variation hc x hx hs
  have nonneg (u v) (hv : v ∈ (circulant T).neighborFinset u) :
      0 ≤ Real.cos (twist p u - twist p v) * (x u - x v) ^ 2 :=
    mul_nonneg (hp u v (((circulant T).mem_neighborFinset _ _).mp hv)).le (sq_nonneg _)
  unfold form
  refine div_pos (Finset.sum_pos' (fun u _ => Finset.sum_nonneg (nonneg u))
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (nonneg i) ⟨j,
    ((circulant T).mem_neighborFinset _ _).mpr hij, ?_⟩⟩) (by norm_num)
  exact mul_pos (hp _ _ hij) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

lemma quarter_bound {a b : ℕ} (h : 4 * a / n = 4 * b / n) :
    4 * a < 4 * b + n := by
  have hn := NeZero.pos n
  have ha := Nat.mod_add_div (4 * a) n
  have hb := Nat.mod_add_div (4 * b) n
  have hlt := Nat.mod_lt (4 * a) hn
  rw [h] at ha
  omega

lemma cos_pos_of_box {j k a : ZMod n}
    (h : 4 * (j * a).val / n = 4 * (k * a).val / n) :
    0 < Real.cos (twist (j - k) a) := by
  unfold twist
  rw [sub_mul, ← periodic_sub _ Real.cos_add_two_pi]
  have h₁ : 4 * ((j * a).val : ℝ) < 4 * (k * a).val + (n : ℝ) := by
    exact_mod_cast quarter_bound h
  have h₂ : 4 * ((k * a).val : ℝ) < 4 * (j * a).val + (n : ℝ) := by
    exact_mod_cast quarter_bound h.symm
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  apply Real.cos_pos_of_mem_Ioo
  unfold angle
  rw [← sub_div]
  constructor
  · rw [lt_div_iff₀ hn]
    linarith only [mul_lt_mul_of_pos_left h₂ Real.pi_pos]
  · rw [div_lt_iff₀ hn]
    linarith only [mul_lt_mul_of_pos_left h₁ Real.pi_pos]

end Twist
