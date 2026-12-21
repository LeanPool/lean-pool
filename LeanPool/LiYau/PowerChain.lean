/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PowerGain

/-! # Iterating time derivative bounds to remove an arbitrary polynomial loss -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X : Type*} {U : Set X} {r a b B : ℝ} {k : ℕ}

variable {G : ℕ → ℝ → X → ℝ}

/-- A uniform inverse-power bound for each function in the family at small times. -/
def PowerBound (G : ℕ → ℝ → X → ℝ) (U : Set X) (r : ℝ) (k : ℕ) :=
  ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 r, ∀ x ∈ U, |G i t x| ≤ M/t^k

/-- A time-derivative bound in terms of the next function in the family. -/
def ChainEstimate (G : ℕ → ℝ → X → ℝ) (U : Set X) (r : ℝ) :=
  ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 r, ∀ x ∈ U,
    ∃ d, HasDerivAt (fun s => G i s x) d t ∧ |d| ≤ 2*t*(|G (i+1) t x|+M)

theorem ChainEstimate.derivative (q : ChainEstimate G U r) (s : r ≤ 1)
    (b : PowerBound G U r (k + 1)) (i : ℕ) : ∃ B ≥ 0, ∀ t ∈ Ioc 0 r, ∀ x ∈ U,
      ∃ d, HasDerivAt (fun s => G i s x) d t ∧ |d| ≤ B/t^k := by
  obtain ⟨M,p,u⟩ := q i
  obtain ⟨A,z,l⟩ := b (i+1)
  refine ⟨2*(A+M),by positivity,?_⟩
  intro t ht x hx
  obtain ⟨d,h,e⟩ := u t ht x hx
  have t₀ := ht.1
  have f : M ≤ M/t^(k+1) :=
    le_div_self p (by positivity) (pow_le_one₀ t₀.le (ht.2.trans s))
  refine ⟨d,h,e.trans ((mul_le_mul_of_nonneg_left (add_le_add (l t ht x hx) f)
    (by positivity : 0 ≤ 2*t)).trans_eq ?_)⟩
  rw [← add_div,pow_succ]
  field_simp

theorem ChainEstimate.gain (q : ChainEstimate G U r) (p : 0 < r) (s : r ≤ 1)
    (b : PowerBound G U r (k + 2)) : PowerBound G U r (k+1) := by
  intro i
  obtain ⟨A,z,l⟩ := b i
  obtain ⟨B,hB,y⟩ := q.derivative s b i
  refine ⟨A/r^(k+2)+B,by positivity,?_⟩
  intro t ht x hx
  have h := power_gain (g:=fun t => G i t x) (Nat.succ_pos k) ht.1 ht.2 hB
    (by
      intro u hu
      have pu := ht.1.trans_le hu.1
      obtain ⟨d,w,l⟩ := y u ⟨pu,hu.2⟩ x hx
      refine ⟨d, w, l.trans ?_⟩
      rw [pow_succ _ (k + 1), ← div_div]
      exact le_div_self (by positivity) pu (hu.2.trans s))
  rw [add_div]
  exact h.trans (add_le_add_left ((l r ⟨p,le_rfl⟩ x hx).trans
    (le_div_self (by positivity) (pow_pos ht.1 _) (pow_le_one₀ ht.1.le (ht.2.trans s)))) _)

theorem ChainEstimate.bounded_derivative (q : ChainEstimate G U r) (p : 0 < r) (s : r ≤ 1)
    (b : PowerBound G U r (k + 1)) :
    ∃ B ≥ 0, ∀ t ∈ Ioc 0 r, ∀ x ∈ U, ∃ d, HasDerivAt (fun s => G 0 s x) d t ∧ |d| ≤ B := by
  induction k with
  | zero => simpa using q.derivative s b 0
  | succ k ih => exact ih (q.gain p s b)

end
end LiYau.FormData
