/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerClass

/-! Polynomial distortion in a local metric. A single conjugation
has bounded cost. Along a word we expand only the error terms of
lower central height. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Subgroup Finset
open scoped Pointwise commutatorElement

variable {W : Type} [Group W] [DecidableEq W] {S T : Finset W} {i j r n m N : ℕ}
    {x y : W}

/-- A nested family of finite balls with local inversion and product bounds. -/
structure Gauge (W : Type) [Group W] (N : ℕ) where
  /-- The finite ball at a given integral radius. -/
  B : ℕ → Finset W
  mono : Monotone B
  unit : 1 ∈ B 1
  inv : ∀ {i x}, i ≤ N → x ∈ B i → x⁻¹ ∈ B i
  mul : ∀ {i j x y}, i + 2 * j ≤ N → x ∈ B i → y ∈ B j → x * y ∈ B (i + 2 * j)
  comm : ∀ {i x y}, i ≤ N → x ∈ B N → y ∈ B i → ⁅x, y⁆ ∈ B i
  free : ∀ g : W, (∀ n : ℕ, g ^ n ∈ B N) → g = 1

/-- The word-length bound for iterating the commutator tests. -/
def cost (m i : ℕ) := (2 * m + 1) ^ i

theorem cost_pos (m i) : 1 ≤ cost m i := Nat.one_le_pow _ _ (by omega)
theorem cost_step (m i) : cost m (i + 1) + 2 * cost m i ≤ cost (m + 1) (i + 1) := by
  unfold cost
  rw [pow_succ', pow_succ' _ i]
  calc
    _ = (2 * (m + 1) + 1) * (2 * m + 1) ^ i := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem cost_mono {l : ℕ} (a : m ≤ n) (b : i ≤ l) : cost m i ≤ cost n l :=
  (Nat.pow_le_pow_left (by omega : 2 * m + 1 ≤ 2 * n + 1) _).trans (Nat.pow_le_pow_right (by
      omega) b)

namespace Gauge
variable (A : Gauge W N)

omit [DecidableEq W] in
theorem flip (li : i ≤ N) (hx : x ∈ A.B i) (hy : y ∈ A.B N) : ⁅x, y⁆ ∈ A.B i := by
  rw [← commutatorElement_inv]
  exact A.inv li (A.comm li hy hx)

theorem distort (hx : x ∈ (A.B N) ^ m) (hy : y ∈ A.B 1)
    (level : y ∈ upperCentralSeries W i) (ok : cost m i ≤ N) :
    x * y * x⁻¹ ∈ A.B (cost m i) := by
  induction m generalizing x y i with
  | zero =>
    rw [pow_zero, mem_one] at hx
    simpa [hx, cost] using hy
  | succ m ih =>
    cases i with
    | zero =>
      have e : y = 1 := level
      simpa [e, cost] using A.unit
    | succ i =>
      rw [pow_succ] at hx
      obtain ⟨a, ha, s, hs, rfl⟩ := mem_mul.mp hx
      have c := cost_step m i
      have p := cost_pos m i
      have h := ih ha hy level (by omega)
      have z := A.flip (by omega : 1 ≤ N) (A.inv (by omega) hy) hs
      have d := ih ha z (mem_upperCentralSeries_succ_iff.mp
        ((upperCentralSeries W (i + 1)).inv_mem level) s) (by omega : cost m i ≤ N)
      have e : a * s * y * (a * s)⁻¹ = (a * y * a⁻¹) * (a*⁅y⁻¹, s⁆*a⁻¹) := by
        rw [commutatorElement_def]
        group
      rw [e]
      exact A.mono c (A.mul (c.trans ok) h d)

theorem motion (top : upperCentralSeries W r = ⊤)
    (hx : x ∈ (A.B N) ^ m) (hy : y ∈ A.B 1) (ok : cost m r ≤ N) :
    x * y * x⁻¹ ∈ A.B (cost m r) := A.distort hx hy (by rw [top]; trivial) ok

omit [DecidableEq W] in
theorem repeated (hx : x ∈ A.B j) (ok : j ≤ N) (p : Path (A.B N) i) :
    test (A.B N) i x p ∈ A.B j := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih => exact ih (A.flip ok hx p.1.property) p.2

theorem bounded (top : upperCentralSeries W r = ⊤)
    (ok : 9 * cost m r ≤ N) : BoundedTests (A.B N) (A.B 1) r m := by
  intro i _ t ht p a g h
  have large := cost_pos m r
  have b (n : ℕ) : a * g ^ n ∈ A.B (cost m r + 2 * 1) := by
    obtain ⟨x, hx, e⟩ := h n
    rw [← e]
    apply A.repeated _ (by omega)
    rw [commutatorElement_def]
    exact A.mul (by omega) (A.motion top hx ht (by omega)) (A.inv (by omega) ht)
  have f : a ∈ A.B (cost m r + 2 * 1) := by simpa using b 0
  apply A.free
  intro n
  have le : cost m r + 2 * 1 + 2 * (cost m r + 2 * 1) ≤ N := by omega
  have v := A.mono le (A.mul le (A.inv (by omega) f) (b n))
  simpa using v

theorem small_power (cap : 1 + 2 * i ≤ N) :
    (A.B 1) ^ i ⊆ A.B (1 + 2 * i) := by
  induction i with
  | zero =>
    rw [pow_zero]
    intro x hx
    simpa [mem_one.mp hx] using A.unit
  | succ i ih =>
    rw [pow_succ]
    intro x hx
    obtain ⟨x', hx', t, ht, rfl⟩ := mem_mul.mp hx
    rw [show 1 + 2 * (i + 1) = 1 + 2 * i + 2 * 1 by omega]
    exact A.mul (by omega) (ih (by omega) hx') ht

end Gauge
end BGT.Layers
