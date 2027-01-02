/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Crossing
public import LeanPool.Gichev.Extension.Harmonic
public import LeanPool.Gichev.Extension.Avoid

/-!
# Quadratic cones shared by harmonics of every degree above four
-/

@[expose] public section

/-! The second half of the circle theorem, including all odd and even degrees.
    The parameters and common root are constructed inside the proof. -/
noncomputable section
namespace Niven
open MvPolynomial Conic Finset

theorem H_zero {m e f : ℕ} (r : Roots m) (t : ℝ) (i : Fin m) (z : Fin 3 → ℝ)
    (h : eval z (K t (r i)) = 0) : eval z (H e f t r) = 0 := by
  rw [H, map_mul, map_prod, prod_eq_zero (mem_univ i) h, mul_zero]

theorem all_degrees {n : ℕ} (hn : 5 ≤ n) :
    ∃ f g : Form, f.IsHomogeneous n ∧ g.IsHomogeneous n ∧ lap f = 0 ∧ lap g = 0 ∧
    LinearIndependent ℝ ![f, g] ∧
    ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z : Fin 3 → ℝ, z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 ∧ eval z f = 0 ∧ eval z g = 0 ∧
        ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 := by
  let m := n / 2
  let q := (n - 1) / 2
  let e := n % 2
  let f := 1 - e
  have he : e ≤ 1 := by omega
  have hf : f ≤ 1 := by omega
  have hb : 0 < 1 + 2 * e := by omega
  have hc : 0 < 1 + 2 * f := by omega
  have eq : 1 + 2 * e + 4 * m = 1 + 2 * f + 4 * q + 2 := by omega
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin q := ⟨0, by omega⟩
  let l : Fin q := ⟨1, by omega⟩
  obtain ⟨t, ht, x, y, fx, gy, hxy⟩ := crossing hb hc eq i rfl j l rfl rfl
  have hpx : ∀ s, 0 < gaps 1 t x s := fx.pos
  have hpy : ∀ s, 0 < gaps 2 t y s := gy.pos
  let r := node 1 t x
  let s := node 2 t y
  refine ⟨H 0 e t r, H 1 f t s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := H_deg 0 e t r
    rw [show 0 + e + m * 2 = n by omega] at hh
    exact hh
  · have hh := H_deg 1 f t s
    rw [show 1 + f + q * 2 = n by omega] at hh
    exact hh
  · exact harmonic (by decide : 0 ≤ 1) he ht fx
  · exact harmonic (by decide : 1 ≤ 1) hf ht gy
  · exact H_indep (node_good ht hpx) (node_good ht hpy)
  · intro P hP
    have hr : r i = t * x i := ite_eq_left (show i.val < 1 from Nat.zero_lt_one)
    have hs : s j = t * y j := ite_eq_left (show j.val < 2 by simp [j])
    have same : r i = s j := by rw [hr, hs, hxy]
    have lt : r i < t := by
      rw [hr]
      exact mul_lt_of_lt_one_right ht.1 (interior hpx i).2
    obtain ⟨z, hu, hz, h⟩ := avoid_K (show 0 < r i from (node_bounds ht hpx i).1) lt ht.2 P hP
    exact ⟨z, hu, H_zero r t i z hz, H_zero s t j z (by rw [←same]; exact hz), h⟩

end Niven
end
