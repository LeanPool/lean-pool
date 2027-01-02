/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.PhaseValue

/-!
# The sign of a winding number by Euclidean reduction
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

namespace Quadrants

/-- A subtractive Euclidean algorithm that keeps track of the phase. -/
theorem reduced (k l : ℕ) (u : ℝ) (D : ℤ)
    (hk : k > 0) (co : Nat.gcd k l = 1) (hw : Winds (w (sn k) (rot l u)) D) :
    (D : ℝ) = answer k l u := by
  by_cases hl : l = 0
  · subst l
    rw [Nat.gcd_zero_right] at co
    subst k
    exact constant_winding_answer hw
  rcases lt_trichotomy k l with h|h|h
  · by_cases s : l ≤ 2 * k
    · let m := 2 * k - l
      have eq : m + l = 2 * k := by unfold m;omega
      have cp := (reflected_gcd k l m (Or.inl eq)).trans co
      have hh := fold (m:=m) (v:=-u) hk hw (Or.inl ⟨eq, rfl⟩)
      rw [reduced k m (-u) D hk cp hh]
      simp only [answer, show m%2 = l%2 by omega, mul_neg, cos_neg]
    · let m := l - 2 * k
      have eq : l = m + 2 * k := by unfold m;omega
      have cp := (reflected_gcd k l m (Or.inr eq)).trans co
      have hh := fold (m:=m) (v:=u) hk hw (Or.inr ⟨eq, rfl⟩)
      rw [reduced k m u D hk cp hh]
      simp only [answer, show m%2 = l%2 by omega]
  · subst l
    rw [Nat.gcd_self] at co
    subst k
    exact diagonal hw
  have lp : 0 < l := Nat.pos_of_ne_zero hl
  have h' := reduced l k (shiftedPhase k l u) (-D) lp
    ((Nat.gcd_comm l k).trans co) (exchange lp hw)
  rw [swap_answer lp, Int.cast_neg] at h'
  exact neg_injective h'
termination_by 2 * (k + l) + if l < k then 1 else 0
decreasing_by all_goals split_ifs <;> omega

/-- The signed answer for arbitrary positive orders. In the odd-odd case
    the shift is multiplied by the first reduced frequency. -/
theorem cosine_sign {k p : ℕ} {u : ℝ} {D : ℤ} (hk : k > 0)
    (hw : Winds (w (sn k) (rot p u)) D) :
    let g := k.gcd p
    (D : ℝ) = g * answer (k / g) (p / g) u := by
  let g := k.gcd p
  let a := k / g
  let b := p / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  have ha : k = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k p)).symm
  have hb : p = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k p)).symm
  have ap : a > 0 := Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at ha;omega)
  have cp : Nat.gcd a b = 1 := Nat.coprime_div_gcd_div_gcd hg
  have rep (j : ℕ) (t s : I) (h : (s : ℝ) = ((j : ℝ) + t) / g) :
      w (sn k) (rot p u) s = w (sn a) (rot b u) t := by
    have hg' : (g : ℝ) ≠ 0 := by positivity
    unfold w sn rot
    rw [ha, hb, h, show (↑(g * a) : ℝ) * (2 * π * ((j + t) / g)) =
      a * (2 * π * t) + ↑(a * j) * (2 * π) by
      push_cast;field_simp;ring,
      show (↑(g * b) : ℝ) * (2 * π * ((j + t) / g)) - u =
        (b * (2 * π * t) - u) + ↑(b * j) * (2 * π) by
        push_cast;field_simp;ring, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]
  have nz (t : I) : w (sn a) (rot b u) t ≠ 0 := by
    have hh : (1 : ℝ) ≤ g := by exact_mod_cast hg
    let s : I := ⟨(t : ℝ) / g, by
      constructor
      · exact div_nonneg t.property.1 (Nat.cast_nonneg _)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < g), one_mul]
      exact t.property.2.trans hh⟩
    rw [←rep 0 t s (by simp [s])]
    exact hw.1 _
  let γ : Boundary := ⟨⟨w (sn a) (rot b u), joined_cont (by unfold sn;fun_prop)
    (by unfold rot;fun_prop)⟩, by
      change w (sn a) (rot b u) 1 = w (sn a) (rot b u) 0
      simp [w, sn, rot, cos_nat_mul_two_pi_sub, show sin ((a : ℝ) * (2 * π)) = 0 by
        simpa using Real.sin_add_nat_mul_two_pi 0 a], nz⟩
  have e := increment γ hg hw (fun j _ => rep j)
  have h := reduced a b u γ.degree ap cp (Winds.of_boundary γ)
  change (D : ℝ) = g * answer a b u
  rw [e, Int.cast_mul, Int.cast_natCast, h]
end Quadrants
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
