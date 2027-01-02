/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Endpoint
public import LeanPool.Gichev.Extension.Viete

/-!
# Crossing of two equilibrium roots
-/

@[expose] public section

noncomputable section
namespace Niven
variable {m q b c : ℕ} {hb : 0 < b} {hc : 0 < c}

theorem left_compare {t : ℝ} (ht : t = 0 ∨ t = 1)
    (eq : b + 4 * m = c + 4 * q + 2) (i : Fin m) (hi : i.val = 0)
    (j l : Fin q) (hj : j.val = 0) (hl : l.val = 1)
    {x : Roots m} {y : Roots q}
    (fx : (system m 1 1 b (by decide) hb).Best t x)
    (gy : (system q 2 3 c (by decide) hc).Best t y) :
    (t = 0 → y j < x i) ∧ (t = 1 → x i < y j) := by
  have hp : ∀ s, 0 < gaps 1 t x s := fx.pos
  have hr : ∀ s, 0 < gaps 2 t y s := gy.pos
  have hi' := interior hp i
  have hj' := interior hr j
  have hl' := interior hr l
  have hjl : j < l := Fin.lt_def.mpr (by omega)
  have hy : y j < y l := by
    have hu : 0 < sep 2 t y j l := hr (.inr (.inr (.inr (j, l))))
    simpa [sep, hjl, hl] using hu
  have he := clear_single hi' (single ht fx i hi)
  obtain ⟨hs, hp'⟩ := viete hj' hl' hy
    (double ht gy j l (by omega) (by omega) hjl.ne)
    (double ht gy l j (by omega) (by omega) hjl.ne')
  constructor
  · intro ht0
    simp only [ht0, mul_zero, add_zero] at he hs hp'
    have h := compare_low hy hs hp'
    linarith
  · intro ht1
    simp only [ht1, mul_one] at he hs hp'
    have c0 : (0 : ℝ) < c := by exact_mod_cast hc
    have q2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    have hq : (b : ℝ) + 4 * m = c + 4 * q + 2 := by exact_mod_cast eq
    apply compare_high (y := y l) (b := 1 + (c + 4 * ((q : ℝ) - 2))) (by linarith) hj'.1 _ hs hp'
    rw [show 1 + ((c : ℝ) + 4 * (q - 2)) + 7 = 1 + (1 + (b + 4 * (m - 1))) by linarith]
    exact he

theorem crossing (hb : 0 < b) (hc : 0 < c) (eq : b + 4 * m = c + 4 * q + 2)
    (i : Fin m) (hi : i.val = 0) (j l : Fin q) (hj : j.val = 0) (hl : l.val = 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ (x : Roots m) (y : Roots q),
      (system m 1 1 b (by decide) hb).Best t x ∧
      (system q 2 3 c (by decide) hc).Best t y ∧ x i = y j := by
  let f := system m 1 1 b (by decide) hb
  let g := system q 2 3 c (by decide) hc
  let d := fun t => g.root t j - f.root t i
  have cont : ContinuousOn d (Set.Icc (0 : ℝ) 1) :=
    ((continuous_apply j).comp_continuousOn g.root_cont).sub
      ((continuous_apply i).comp_continuousOn f.root_cont)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 : d 0 < 0 := sub_neg.mpr ((left_compare (Or.inl rfl) eq i hi j l hj hl
    (f.root_best h0) (g.root_best h0)).1 rfl)
  have hd1 : 0 < d 1 := sub_pos.mpr ((left_compare (Or.inr rfl) eq i hi j l hj hl
    (f.root_best h1) (g.root_best h1)).2 rfl)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one cont
    (show (0 : ℝ) ∈ Set.Icc (d 0) (d 1) from ⟨hd0.le, hd1.le⟩)
  have ht0 : 0 ≠ t := by rintro rfl; exact hd0.ne he
  have ht1 : t ≠ 1 := by rintro rfl; exact hd1.ne' he
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 ht0, lt_of_le_of_ne ht.2 ht1⟩, _, _,
    f.root_best ht, g.root_best ht,
    (sub_eq_zero.mp he).symm⟩
end Niven
end
