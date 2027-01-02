/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Lower
public import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.LinearCombination

/-! Any admissible homogeneous matrix yields the same determinant integral. -/

@[expose] public section
noncomputable section
open Real MvPolynomial Finset
namespace ForgetDB.Harmonics.Angular.Cartesian

variable {n : ℕ} {f g : R} {A B : Fin n → Coeff}

theorem difference {a b a' b' : R} (ha : a.IsHomogeneous (n - 1))
    (ha' : a'.IsHomogeneous (n - 1)) (h : a * x + b * y = a' * x + b' * y) :
    ∃ r : R, r.IsHomogeneous (n - 2) ∧ a = a' + y * r ∧ b = b' - x * r := by
  have he : (a - a') * x = (b' - b) * y := by
    linear_combination h
  have hd : y ∣ (a - a') * x := by rw [he]; exact dvd_mul_left _ _
  have hn : ¬ y ∣ x := fun hy => (by decide : (1 : Fin 3) ≠ 0) (X_dvd_X.mp hy)
  obtain ⟨r, hr⟩ := (X_dvd_mul_iff.mp hd).resolve_right hn
  have hg := ha.sub ha'
  rw [hr, mul_comm] at hg
  have hl : r.IsHomogeneous (n - 2) := by
    intro w hw
    have hc : (r * y).coeff (w + Finsupp.single 1 1) ≠ 0 := by rw [y, coeff_mul_X]; exact hw
    have hk : Finsupp.degree (w + Finsupp.single 1 1) = n - 1 := by
      rw [Finsupp.degree_eq_weight_one]; exact hg hc
    rw [map_add, Finsupp.degree_single] at hk
    have hw' : Finsupp.degree w = n - 2 := by omega
    rw [Finsupp.degree_eq_weight_one] at hw'
    exact hw'
  refine ⟨r, hl, by linear_combination hr, ?_⟩
  apply mul_right_cancel₀ (show y ≠ 0 from X_ne_zero _)
  rw [hr] at he
  linear_combination he

theorem rows_first (D : Signed.Rows n f g 0) : f = D.a * x + D.b * y := by
  simpa [x, y] using D.first

theorem rows_second (D : Signed.Rows n f g 0) : g = D.c * x + D.d * y := by
  simpa [x, y] using D.second

theorem independent [NeZero n] (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (ha : Represents n f A) (hb : Represents n g B) (D E : Signed.Rows n f g 0) :
    Signed.average D.det = Signed.average E.det := by
  obtain ⟨r, hr, h₁, h₂⟩ := difference D.ha E.ha ((rows_first D).symm.trans (rows_first E))
  obtain ⟨s, hs, h₃, h₄⟩ := difference D.hc E.hc ((rows_second D).symm.trans (rows_second E))
  have he : D.det - E.det = g * r - f * s := by
    have hf' := rows_first E
    have hg' := rows_second E
    calc
      _ = (E.c * x + E.d * y) * r - (E.a * x + E.b * y) * s := by
        rw [Signed.Rows.det, Signed.Rows.det, h₁, h₂, h₃, h₄]
        ring
      _ = _ := congrArg₂ (· - ·) (congrArg (· * r) hg'.symm) (congrArg (· * s) hf'.symm)
  have hn : n - 2 < n := by have := NeZero.ne n; omega
  apply sub_eq_zero.mp
  rw [← mean_sub, he, mean_sub, orthogonal_lower hg hb hr hn, orthogonal_lower hf ha hs hn,
    sub_zero]

theorem rowX_pole [NeZero n] (A : Fin n → Coeff) :
    rowX A 1 0 = (q (0 : Fin n)).eval 1 * (A 0).a := by
  rw [rowX, wave, sum_eq_single 0]
  · simp [amplitude, radialPart, mode]
  · intro j _ hj
    simp [amplitude, radialPart, radius, zero_pow (Fin.val_ne_zero_iff.mpr hj)]
  · simp

theorem determinant_pole [NeZero n] (A B : Fin n → Coeff) :
    determinant A B 1 0 = J (harmonic A) (harmonic B) := by
  change rowX A 1 0 * rowX (turn ∘ B) 1 0 - rowX (turn ∘ A) 1 0 * rowX B 1 0 = _
  rw [rowX_pole, rowX_pole, rowX_pole, rowX_pole, jacobian_formula, ← first_square]
  simp only [Function.comp_apply, turn, det]
  ring

theorem shared_formulas [NeZero n] (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (ha : Represents n f A) (hb : Represents n g B) :
    Nonempty (Signed.Rows n f g 0) ∧
    (∀ D : Signed.Rows n f g 0, Signed.average D.det = moment A B) ∧
    Signed.jacobian f g 0 = J (harmonic A) (harmonic B) := by
  obtain ⟨E, he⟩ := matrix hf hg ha hb
  refine ⟨⟨E⟩, fun D => (independent hf hg ha hb D E).trans (chart_average E.homogeneous he), ?_⟩
  rw [← E.at_root, Signed.onChart, ← point_pole 0, he 1 (by constructor <;> norm_num),
    determinant_pole]

end ForgetDB.Harmonics.Angular.Cartesian
