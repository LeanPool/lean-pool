/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Uniform.Potential

/-!
SmallStep.lean — steps of size r ≤ 1/2.

  * `slot_small`     a child on one of the planes Y₁, Y₂ gives no advantage:  3y ≤ G(u₁) + 2G(u₀)
  * `small_step`     G(s+r) + 2G(s) ≤ 3G(λ(r)(s + r/3)),  λ(r) = 1 - k r²
  * `slot_step_small`   together: y ≤ G(t) with t ≤ λ(r)(s + r/3).  Summed over three functions
    with r = -(s₁+s₂+s₃) the
                        right-hand sides add up to λ(r)·0 = 0.
-/

@[expose] public section

open Set

namespace UniformEMC

open MatchingCertificate

/-! ### Special children -/

lemma cast_sc (k : ℕ) : ((sc k : ℤ) : ℝ) = 32768 * k := by
  rw [sc, Int.ofNat_eq_natCast, Int.cast_natCast]
  push_cast
  ring

lemma eT_pw {l n m : ℝ} (h : l + m + n = 1) : eT l n m pw = 262144 ^ 8 := by
  rw [pw, (tri_powT 262144 262144 262144 8).2]
  push_cast
  rw [show (262144 : ℝ) * l + 262144 * m + 262144 * n = 262144 * (l + m + n) by ring, h, mul_one]

lemma eT_gf {l n m u : ℝ} (h : l + m + n = 1) {x₁ x₂ x₃ : ℤ} (e : (x₁ : ℝ) * l + x₂ * m + x₃ * n =
    262144 * (u + 2)) :
    eT l n m (gf x₁ x₂ x₃) = 262144 ^ 8 * (3000000 * G u) := by
  rw [gf, eT_comp, ← Gh_eq, e]
  congr 1
  push_cast
  rw [show (262144 : ℝ) * l + 262144 * m + 262144 * n = 262144 * (l + m + n) by ring, h, mul_one]

/-- **Soundness of the check on a segment.** -/
lemma chkL_sound {α β γ x₁ y₁ x₀ y₀ : ℤ} (h : chkL α β γ x₁ y₁ x₀ y₀ = true) {t u₀ u₁ : ℝ} (h0 : 0
    ≤ t) (h1 : t ≤ 1)
    (e0 : 262144 * (u₀ + 2) = x₀ * (1 - t) + y₀ * t) (e1 : 262144 * (u₁ + 2) = x₁ * (1 - t) + y₁ *
      t) :
    0 ≤ (α : ℝ) * 3000000 * G u₁ + β * 3000000 * G u₀ + γ := by
  have h := chkT_sound (l := 1 - t) (n := 0) (m := t) (by linarith) le_rfl h0 h
  have e : (1 - t) + t + 0 = 1 := by ring
  rw [eT_pw e, eT_gf (u := u₁) e (by linear_combination (-1) * e1), eT_gf (u :=
    u₀) e (by linear_combination (-1) * e0)] at h
  push_cast at h
  have h' : (0 : ℝ) ≤ 262144 ^ 8 * ((α : ℝ) * 3000000 * G u₁ + β * 3000000 * G u₀ + γ)
    := by linarith
  exact nonneg_of_mul_nonneg_right h' (by positivity)

lemma chkSeg_sound {d : ℤ × ℤ × ℤ} {i j i₁ j₁ : ℕ} (h : chkSeg d i j i₁ j₁ = true) {t u₀ u₁ : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (e0 : 8 * (u₀ + 2) = i * (1 - t) + j * t) (e1 : 8 * (u₁ + 2) = i₁ * (1 - t) + j₁ * t) :
    0 ≤ (100000 + (d.1 : ℝ)) * 3000000 * G u₁ + (200000 + (d.2.1 : ℝ)) * 3000000 * G u₀ + d.2.2
      := by
  have hseg := chkL_sound h h0 h1 (u₀ := u₀) (u₁ := u₁)
  have e₀' : 262144 * (u₀ + 2) = (sc i : ℤ) * (1 - t) + (sc j : ℤ) * t := by
    rw [cast_sc, cast_sc]
    linear_combination 32768 * e0
  have e₁' : 262144 * (u₁ + 2) = (sc i₁ : ℤ) * (1 - t) + (sc j₁ : ℤ) * t := by
    rw [cast_sc, cast_sc]
    linear_combination 32768 * e1
  have hseg' := hseg e₀' e₁'
  push_cast at hseg'
  exact hseg'

/-- The segment `i ≤ 8(u₀+2) ≤ j ≤ 20`, with `u₁ = u₀ + 1/2`. -/
lemma seg_shift {d : ℤ × ℤ × ℤ} {i j : ℕ} (h : chkSeg d i j (i + 4) (j + 4) = true) (hij : i < j)
    {u₀ : ℝ}
    (h0 : i ≤ 8 * (u₀ + 2)) (h1 : 8 * (u₀ + 2) ≤ j) :
    0 ≤ (100000 + (d.1 : ℝ)) * 3000000 * G (u₀ + 1 / 2) + (200000 + (d.2.1 : ℝ)) * 3000000 * G u₀ +
      d.2.2 := by
  have hd : (0 : ℝ) < j - i := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  refine chkSeg_sound h (t := (8 * (u₀ + 2) - i) / (j - i)) (div_nonneg (by linarith) hd.le)
    ((div_le_one hd).mpr (by linarith)) ?_ ?_
  · field_simp
    ring
  · push_cast
    field_simp
    ring

/-- The segment `i ≤ 8(u₀+2) ≤ j`, with `u₁ = 1`. -/
lemma seg_cap {d : ℤ × ℤ × ℤ} {i j : ℕ} (h : chkSeg d i j 24 24 = true) (hij : i < j) {u₀ : ℝ}
    (h0 : i ≤ 8 * (u₀ + 2)) (h1 : 8 * (u₀ + 2) ≤ j) :
    0 ≤ (100000 + (d.1 : ℝ)) * 3000000 * G 1 + (200000 + (d.2.1 : ℝ)) * 3000000 * G u₀ + d.2.2 := by
  have hd : (0 : ℝ) < j - i := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  refine chkSeg_sound h (t := (8 * (u₀ + 2) - i) / (j - i)) (div_nonneg (by linarith) hd.le)
    ((div_le_one hd).mpr (by linarith)) ?_ ?_
  · field_simp
    ring
  · push_cast
    ring

/-- A bound with `A ≥ N/3` which is weaker than the bound for plain children at `u₁ = min(1,
  u₀ + 1/2)`. -/
lemma plain_of_bd {d : ℤ × ℤ × ℤ} (hA : d.1 ≤ -100000) {u₁ u₀ y : ℝ} (h0 : -2 ≤ u₀) (h01 : u₀ ≤ u₁)
    (h1 : u₁ ≤ 1)
    (h2 : u₁ ≤ u₀ + 1 / 2)
    (h3 : u₀ ≤ 1 / 2 → 0 ≤ (100000 + (d.1 : ℝ)) * 3000000 * G (u₀ + 1 / 2) + (200000 + (d.2.1 : ℝ))
      * 3000000 * G u₀ + d.2.2)
    (h4 : 1 / 2 ≤ u₀ → 0 ≤ (100000 + (d.1 : ℝ)) * 3000000 * G 1 + (200000 + (d.2.1 : ℝ)) * 3000000
      * G u₀ + d.2.2)
    (h : Bd d u₁ u₀ y) : 3 * y ≤ G u₁ + 2 * G u₀ := by
  have hA' : (d.1 : ℝ) ≤ -100000 := by exact_mod_cast hA
  unfold Bd at h
  rcases le_total u₀ (1 / 2) with hu | hu
  · have k1 := G_mono (by linarith) h2 (by linarith)
    have k2 := mul_le_mul_of_nonpos_left k1 (by linarith : (100000 + (d.1 : ℝ)) * 3000000 ≤ 0)
    linarith [h3 hu]
  · have k1 := G_mono (by linarith) h1 le_rfl
    have k2 := mul_le_mul_of_nonpos_left k1 (by linarith : (100000 + (d.1 : ℝ)) * 3000000 ≤ 0)
    linarith [h4 hu]

/-- **For `u₁ ≤ u₀ + 1/2` all kinds of children satisfy the bound for plain children.** -/
theorem slot_small {u₁ u₀ y : ℝ} (h0 : -2 ≤ u₀) (h01 : u₀ ≤ u₁) (h1 : u₁ ≤ 1) (h2 : u₁ ≤ u₀ + 1 /
    2) (h : Slot u₁ u₀ y) :
    3 * y ≤ G u₁ + 2 * G u₀ := by
  have hD := runD
  simp only [Bool.and_eq_true, and_assoc] at hD
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, d1, d2⟩ := hD
  rcases h with h | h | h | h | h
  · have : Bd (-100000, -200000, 0) u₁ u₀ y := h 0
    simp only [Bd] at this
    push_cast at this
    linarith
  · refine plain_of_bd (by decide) h0 h01 h1 h2 (fun hu => ?_) (fun hu => ?_) (h 1)
    · rcases le_total (8 * (u₀ + 2)) 18 with h' | h'
      · exact seg_shift a1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
      · exact seg_shift a2 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    · exact seg_cap a3 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · refine plain_of_bd (by decide) h0 h01 h1 h2 (fun hu => ?_) (fun hu => ?_) (h 4)
    · rcases le_total (8 * (u₀ + 2)) 8 with h' | h'
      · exact seg_shift b1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
      · exact seg_shift b2 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    · exact seg_cap b3 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · refine plain_of_bd (by decide) h0 h01 h1 h2 (fun hu => ?_) (fun hu => ?_) (h 1)
    · exact seg_shift c1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    · exact seg_cap c2 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · refine plain_of_bd (by decide) h0 h01 h1 h2 (fun hu => ?_) (fun hu => ?_) (h 1)
    · exact seg_shift d1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    · exact seg_cap d2 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

/-! ### The inequality for plain children -/

lemma eP_gV {a b c d : ℝ} (hab : a + b = 1) (hcd : c + d = 1) (p₀ p₁ A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : ℤ)
    {X t : ℝ}
    (hX : p₀ * a + p₁ * b = X) (ht : c ^ 3 * (A₀ * X + B₀) + c ^ 2 * d * (A₁ * X + B₁) + c * d ^ 2
      * (A₂ * X + B₂) +
      d ^ 3 * (A₃ * X + B₃) = 30720000 * (t + 2)) :
    eP a b c d (gV p₀ p₁ A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃) = 30720000 ^ 8 * (3000000 * G t) := by
  have h1 : Rect [[(1 : ℤ)]] 1 := by simp [Rect]
  have h2 : Rect [[qTop]] 1 := by simp [Rect]
  have e1 : eP a b c d [[(1 : ℤ)]] = 1 := by simp [eP, eB]
  have e2 : eP a b c d [[qTop]] = qTop := by simp [eP, eB]
  rw [gV, rect_compV _ _ _ _ _ _ _ _ _ _ _ _ qs h1 h2 rfl, e1, e2, hv_qs, ← Gh_eq, ← ht]
  congr 1
  · rw [lV, ← hX]
    have : b = 1 - a := by linarith
    subst this
    push_cast
    ring
  · rw [lV]
    have h3 : b = 1 - a := by linarith
    have h4 : d = 1 - c := by linarith
    subst h3 h4
    push_cast
    ring

lemma box_core {P₁ P₂ P₃ : List (List ℤ)} (h : chkE P₁ P₂ P₃ = true) {a b c d x y z : ℝ} (ha : 0 ≤
    a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h1 : eP a b c d P₁ = 30720000 ^ 8 * (3000000 * x)) (h2 : eP a b c d P₂ = 30720000
      ^ 8 * (3000000 * y))
    (h3 : eP a b c d P₃ = 30720000 ^ 8 * (3000000 * z)) : y + 2 * z ≤ 3 * x := by
  have h := (chkP_sound ha hb hc hd h).1
  rw [h1, h2, h3] at h
  push_cast at h
  have h' : (0 : ℝ) ≤ 30720000 ^ 8 * 3000000 * (3 * x - y - 2 * z) := by linarith
  linarith [nonneg_of_mul_nonneg_right h' (by positivity)]

lemma coord {p₀ p₁ : ℤ} (hp : p₀ < p₁) {X : ℝ} (h0 : p₀ ≤ X) (h1 : X ≤ p₁) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ p₀ * a + p₁ * b = X := by
  have hd : (0 : ℝ) < p₁ - p₀ := by
    have : (p₀ : ℝ) < p₁ := by exact_mod_cast hp
    linarith
  refine ⟨(p₁ - X) / (p₁ - p₀), (X - p₀) / (p₁ - p₀), div_nonneg (by linarith) hd.le,
    div_nonneg (by linarith) hd.le, ?_, ?_⟩ <;>
  · field_simp
    ring

lemma boxaL_sound {p₀ p₁ : ℤ} (h : boxaL p₀ p₁ = true) (hp : p₀ < p₁) {s r : ℝ} (h0 : p₀ ≤ 8 * (s +
    2)) (h1 : 8 * (s + 2) ≤ p₁)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) : G (s + r) + 2 * G s ≤ 3 * G ((1 - 1961 / 10000 * r ^ 2) * (s
      + r / 3)) := by
  obtain ⟨a, b, ha, hb, hab, hX⟩ := coord hp h0 h1
  have hcd : (1 - 4 * r) + 4 * r = 1 := by ring
  refine box_core h ha hb (by linarith : 0 ≤ 1 - 4 * r) (by linarith : 0 ≤ 4 * r) (eP_gV hab hcd _
    _ _ _ _ _ _ _ _ _ hX ?_)
    (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) <;>
  · push_cast
    ring

lemma boxaR_sound {p₀ p₁ : ℤ} (h : boxaR p₀ p₁ = true) (hp : p₀ < p₁) {s r : ℝ} (h0 : p₀ ≤ 8 * (s +
    r + 2))
    (h1 : 8 * (s + r + 2) ≤ p₁) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    G (s + r) + 2 * G s ≤ 3 * G ((1 - 1961 / 10000 * r ^ 2) * (s + r / 3)) := by
  obtain ⟨a, b, ha, hb, hab, hX⟩ := coord hp h0 h1
  have hcd : (1 - 4 * r) + 4 * r = 1 := by ring
  refine box_core h ha hb (by linarith : 0 ≤ 1 - 4 * r) (by linarith : 0 ≤ 4 * r) (eP_gV hab hcd _
    _ _ _ _ _ _ _ _ _ hX ?_)
    (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) <;>
  · push_cast
    ring

lemma boxcL_sound {p₀ p₁ : ℤ} (h : boxcL p₀ p₁ = true) (hp : p₀ < p₁) {s r : ℝ} (h0 : p₀ ≤ 8 * (s +
    2)) (h1 : 8 * (s + 2) ≤ p₁)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 8) : G (s + r) + 2 * G s ≤ 3 * G ((1 - 1961 / 10000 * r ^ 2) * (s
      + r / 3)) := by
  obtain ⟨a, b, ha, hb, hab, hX⟩ := coord hp h0 h1
  have hcd : (1 - 8 * r) + 8 * r = 1 := by ring
  refine box_core h ha hb (by linarith : 0 ≤ 1 - 8 * r) (by linarith : 0 ≤ 8 * r) (eP_gV hab hcd _
    _ _ _ _ _ _ _ _ _ hX ?_)
    (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) <;>
  · push_cast
    ring

lemma boxdL_sound {p₀ p₁ : ℤ} (h : boxdL p₀ p₁ = true) (hp : p₀ < p₁) {s r : ℝ} (h0 : p₀ ≤ 8 * (s +
    2)) (h1 : 8 * (s + 2) ≤ p₁)
    (hr0 : 1 / 8 ≤ r) (hr1 : r ≤ 1 / 4) : G (s + r) + 2 * G s ≤ 3 * G ((1 - 1961 / 10000 * r ^ 2) *
      (s + r / 3)) := by
  obtain ⟨a, b, ha, hb, hab, hX⟩ := coord hp h0 h1
  have hcd : (2 - 8 * r) + (8 * r - 1) = 1 := by ring
  refine box_core h ha hb (by linarith : 0 ≤ 2 - 8 * r) (by linarith : 0 ≤ 8 * r - 1) (eP_gV hab
    hcd _ _ _ _ _ _ _ _ _ _ hX ?_)
    (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) <;>
  · push_cast
    ring

lemma boxbL_sound {p₀ p₁ : ℤ} (h : boxbL p₀ p₁ = true) (hp : p₀ < p₁) {s r : ℝ} (h0 : p₀ ≤ 8 * (s +
    2)) (h1 : 8 * (s + 2) ≤ p₁)
    (hr0 : 1 / 4 ≤ r) (hr1 : r ≤ 1 / 2) : G (s + r) + 2 * G s ≤ 3 * G ((1 - 1937 / 10000 * r ^ 2) *
      (s + r / 3)) := by
  obtain ⟨a, b, ha, hb, hab, hX⟩ := coord hp h0 h1
  have hcd : (2 - 4 * r) + (4 * r - 1) = 1 := by ring
  refine box_core h ha hb (by linarith : 0 ≤ 2 - 4 * r) (by linarith : 0 ≤ 4 * r - 1) (eP_gV hab
    hcd _ _ _ _ _ _ _ _ _ _ hX ?_)
    (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) <;>
  · push_cast
    ring

lemma boxbR_sound {p₀ p₁ : ℤ} (h : boxbR p₀ p₁ = true) (hp : p₀ < p₁) {s r : ℝ} (h0 : p₀ ≤ 8 * (s +
    r + 2))
    (h1 : 8 * (s + r + 2) ≤ p₁) (hr0 : 1 / 4 ≤ r) (hr1 : r ≤ 1 / 2) :
    G (s + r) + 2 * G s ≤ 3 * G ((1 - 1937 / 10000 * r ^ 2) * (s + r / 3)) := by
  obtain ⟨a, b, ha, hb, hab, hX⟩ := coord hp h0 h1
  have hcd : (2 - 4 * r) + (4 * r - 1) = 1 := by ring
  refine box_core h ha hb (by linarith : 0 ≤ 2 - 4 * r) (by linarith : 0 ≤ 4 * r - 1) (eP_gV hab
    hcd _ _ _ _ _ _ _ _ _ _ hX ?_)
    (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) (eP_gV hab hcd _ _ _ _ _ _ _ _ _ _ hX ?_) <;>
  · push_cast
    ring

/-- The constant `k` in `λ(r) = 1 - k r²`. -/
noncomputable def kr (r : ℝ) : ℝ := if r ≤ 1 / 4 then 1961 / 10000 else 1937 / 10000

/-- **The inequality for plain children**, `0 ≤ r ≤ 1/2`. -/
theorem small_step {s r : ℝ} (hs : -2 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hsr : s + r ≤ 1) :
    G (s + r) + 2 * G s ≤ 3 * G ((1 - kr r * r ^ 2) * (s + r / 3)) := by
  unfold kr
  split_ifs with hr
  · rcases le_total s 0 with h | h
    · rcases le_total (8 * (s + 2)) 1 with h1 | h1
      · rcases le_total r (1 / 8) with h2 | h2
        · exact boxcL_sound runcL0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
            hr0 h2
        · exact boxdL_sound rundL0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
            h2 hr
      rcases le_total (8 * (s + 2)) 10 with h2 | h2
      · exact boxaL_sound runaL0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr0 hr
      · exact boxaL_sound runaL1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr0 hr
    · rcases le_total (8 * (s + r + 2)) 21 with h1 | h1
      · exact boxaR_sound runaR0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr0 hr
      rcases le_total (8 * (s + r + 2)) 23 with h2 | h2
      · exact boxaR_sound runaR1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr0 hr
      · exact boxaR_sound runaR2 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr0 hr
  · have hr' : 1 / 4 ≤ r := (not_le.mp hr).le
    rcases le_total s 0 with h | h
    · rcases le_total (8 * (s + 2)) 8 with h1 | h1
      · exact boxbL_sound runbL0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr' hr1
      rcases le_total (8 * (s + 2)) 11 with h2 | h2
      · exact boxbL_sound runbL1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr' hr1
      · exact boxbL_sound runbL2 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr' hr1
    · rcases le_total (8 * (s + r + 2)) 23 with h1 | h1
      · exact boxbR_sound runbR0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr' hr1
      · exact boxbR_sound runbR1 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
          hr' hr1

/-! ### One slot -/

lemma kr_mem (r : ℝ) : 1937 / 10000 ≤ kr r ∧ kr r ≤ 1961 / 10000 := by
  unfold kr
  split_ifs <;> constructor <;> norm_num

lemma kr_anti {r r' : ℝ} (h : r' ≤ r) : kr r ≤ kr r' := by
  unfold kr
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h.trans h1) h2
  · norm_num
  · exact le_rfl

/-- `r ↦ λ(r)(s + r/3)` is increasing for `0 ≤ s ≤ 1`, `0 ≤ r ≤ 1/2`. -/
lemma lam_mono {s r r' : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ r') (h : r' ≤ r) (hr : r ≤ 1 / 2)
    :
    (1 - kr r' * r' ^ 2) * (s + r' / 3) ≤ (1 - kr r * r ^ 2) * (s + r / 3) := by
  obtain ⟨a1, a2⟩ := kr_mem r'
  have b := kr_anti h
  have hr0 : 0 ≤ r := h0.trans h
  generalize kr r = k at *
  generalize kr r' = k' at *
  have e1 : k * (r ^ 2 * (s + r / 3)) ≤ k' * (r ^ 2 * (s + r / 3)) := mul_le_mul_of_nonneg_right b
    (by positivity)
  have e2 : s * (r + r') + (r ^ 2 + r * r' + r' ^ 2) / 3 ≤ 5 / 4 := by nlinarith
  have e3 : k' * (s * (r + r') + (r ^ 2 + r * r' + r' ^ 2) / 3) ≤ 1961 / 10000 * (5 / 4) := by
    exact mul_le_mul a2 e2 (by positivity) (by norm_num)
  have e4 : 0 ≤ (r - r') * (1 / 3 - k' * (s * (r + r') + (r ^ 2 + r * r' + r' ^ 2) / 3)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- **One slot of a step `r ≤ 1/2`.** -/
theorem slot_step_small {s r y : ℝ} (hs : s ∈ Icc (-2 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (h :
    Slot (min 1 (s + r)) s y) :
    ∃ t ∈ Icc (-2 : ℝ) 1, y ≤ G t ∧ t ≤ (1 - kr r * r ^ 2) * (s + r / 3) := by
  have h3 := slot_small hs.1 (le_min hs.2 (by linarith)) (min_le_left _ _) ((min_le_right _
    _).trans (by linarith)) h
  -- the case `s + r ≤ 1`, for an arbitrary `r`
  have key : ∀ r' : ℝ, 0 ≤ r' → r' ≤ 1 / 2 → s + r' ≤ 1 → (1 - kr r' * r' ^ 2) * (s + r' / 3) ∈ Icc
    (-2 : ℝ) 1 := by
    intro r' a0 a1 a2
    obtain ⟨b1, b2⟩ := kr_mem r'
    have c1 : kr r' * r' ^ 2 ≤ 1 := by nlinarith
    have c2 : 0 ≤ kr r' * r' ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hs1 := hs.1
    constructor
    · rcases le_total 0 (s + r' / 3) with h' | h'
      · linarith [mul_nonneg (by linarith : 0 ≤ 1 - kr r' * r' ^ 2) h']
      · linarith [mul_nonneg c2 (by linarith : 0 ≤ -(s + r' / 3))]
    · rcases le_total 0 (s + r' / 3) with h' | h'
      · linarith [mul_nonneg c2 h']
      · linarith [mul_nonneg (by linarith : 0 ≤ 1 - kr r' * r' ^ 2) (by linarith : 0 ≤ -(s + r' /
        3))]
  rcases le_total (s + r) 1 with h1 | h1
  · rw [min_eq_right h1] at h3
    have := small_step hs.1 hr0 hr1 h1
    exact ⟨_, key r hr0 hr1 h1, by linarith, le_rfl⟩
  · rw [min_eq_left h1] at h3
    have h4 : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
    have := small_step (r := 1 - s) hs.1 h4 (by linarith) (by linarith)
    rw [show s + (1 - s) = 1 by ring] at this
    exact ⟨_, key (1 - s) h4 (by linarith) (by linarith), by linarith,
      lam_mono (by linarith) hs.2 h4 (by linarith) hr1⟩

end UniformEMC
