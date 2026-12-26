/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Data

/-! # The lines in the printed table determine all 46 points

All six forms below act on ordinary Cartesian coordinates. Multiplying
their coefficients by three clears the only denominator on the left.
-/
@[expose] public section

namespace FourTranslations.Cert.Example

/-- The radical parameter in the coordinates printed with the construction. -/
noncomputable def τ := 3 - 13 * W / (3 + W)

theorem tau_eq : τ = (14 + 39 * S - 78 * W - 13 * S * W) / 22 := by
  have e : 3 + W ≠ 0 := by linarith [W_bounds.1]
  unfold τ
  rw [sub_eq_iff_eq_add',← sub_eq_iff_eq_add, eq_div_iff e]
  linear_combination (78 + 13 * S) / 22 * W_sq + 26 / 22 * S_sq

/-- The real linear or affine form selected by a printed line family. -/
noncomputable def Key.form : Key → ℂ → ℝ
  | .X, z => 4 * z.re
  | .Y, z => 2 * (S * z.im - W * z.re) / 3
  | .U, z => 2 * (S * z.re + W * z.im) - τ
  | .Z, z => 4 * S * z.im
  | .P, z => 4 * S * z.im + 12 * z.re
  | .M, z => 4 * S * z.im - 12 * z.re

/-- Every printed line incident to index `i` passes through `z`. -/
def described (i : ℕ) (z : ℂ) :=
  ∀ r ∈ rows, i ∈ r.ids → r.key.form z = r.rhs.val

private def Key.A : Key → Scalar
  | .X => ⟨12, 0, 0, 0⟩
  | .Y => ⟨0, 0,-2, 0⟩
  | .U => ⟨0, 6, 0, 0⟩
  | .Z => ⟨0, 0, 0, 0⟩
  | .P => ⟨36, 0, 0, 0⟩
  | .M => ⟨-36, 0, 0, 0⟩

private def Key.B : Key → Scalar
  | .X => ⟨0, 0, 0, 0⟩
  | .Y => ⟨0, 2, 0, 0⟩
  | .U => ⟨0, 0, 6, 0⟩
  | _ => ⟨0, 12, 0, 0⟩

private def Key.offset : Key → Scalar
  | .U => ⟨504, 1404,-2808,-468⟩
  | _ => ⟨0, 0, 0, 0⟩

private def Row.check (r : Row) (p : Point) : Bool :=
  ((((r.key.A.times p.x).plus (r.key.B.times p.y)).minus r.key.offset).minus
    (r.rhs.times ⟨792, 0, 0, 0⟩)).zero

private def transverse (r s : Row) :=
  ((r.key.A.times s.key.B).minus (r.key.B.times s.key.A)).positive

private theorem all_rows : (rows.all fun r => r.ids.all (fun i => r.check (square.point i))) =
    true := by decide +kernel

private theorem all_points :
    ((List.range 46).all fun i => rows.any fun r => r.ids.contains i &&
      rows.any fun s => s.ids.contains i && transverse r s) = true := by decide +kernel

private theorem form_eq (k : Key) (z : ℂ) :
    k.A.val * z.re + k.B.val * z.im - k.offset.val / 264 = 3 * k.form z := by
  cases k <;> norm_num [Key.form, Key.A, Key.B, Key.offset, tau_eq, Scalar.val] <;> ring

theorem table_sound (i : ℕ) : described i (square.loc i) := by
  intro r hr hi
  have e := List.all_eq_true.mp (List.all_eq_true.mp all_rows r hr) i hi
  unfold Row.check at e
  have g := Scalar.zero_val _ e
  simp only [Scalar.val_minus, Scalar.val_plus, Scalar.val_times] at g
  have v : (⟨792, 0, 0, 0⟩ : Scalar).val = 792 := by norm_num [Scalar.val]
  rw [v] at g
  have f := form_eq r.key (square.loc i)
  change r.key.A.val * ((square.point i).x.val / 264) +
    r.key.B.val * ((square.point i).y.val / 264) - _ = _ at f
  linarith only [f, g]

theorem table_unique {i : ℕ} (hi : i < 46) (z : ℂ) :
    described i z ↔ z = square.loc i := by
  refine ⟨?_, fun e => e.symm ▸ table_sound i⟩
  intro h
  obtain ⟨r, hr, p⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp all_points i (List.mem_range.mpr hi))
  obtain ⟨ir, q⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨s, hs, u⟩ := List.any_eq_true.mp q
  obtain ⟨is, t⟩ := Bool.and_eq_true_iff.mp u
  unfold transverse at t
  have pos := Scalar.positive_val _ t
  rw [Scalar.val_minus, Scalar.val_times, Scalar.val_times] at pos
  have lin (r : Row) (hr : r ∈ rows) (ir : r.ids.contains i = true) :
      r.key.A.val * (z.re - (square.loc i).re) + r.key.B.val * (z.im - (square.loc i).im) = 0 := by
    have a := form_eq r.key z
    have b := form_eq r.key (square.loc i)
    rw [h r hr (List.contains_iff_mem.mp ir)] at a
    rw [table_sound i r hr (List.contains_iff_mem.mp ir)] at b
    linarith only [a, b]
  have a := lin r hr ir
  have b := lin s hs is
  apply Complex.ext <;> apply sub_eq_zero.mp <;> apply (mul_eq_zero.mp _).resolve_left pos.ne'
  · linear_combination s.key.B.val * a - r.key.B.val * b
  linear_combination r.key.A.val * b - s.key.A.val * a

end FourTranslations.Cert.Example
