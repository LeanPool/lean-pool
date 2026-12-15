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

public import LeanPool.ErdosMatchingThree.Uniform.Front

/-!
Compare.lean — two comparisons for functions on the subsets of the front [m].

  * `Ex_shift`     u(S) ≤ v(T) for all S ⊆ T with #T = #S + i  ⟹  E u ≤ E v + i · 3√(2m)/(2m)
    (one more point hardly changes μ_{1/3})
  * `Av_le_Ex`     the mean of a over the r-subsets of [N + m] is at most E_S [mean of a(J S Z)
    over the Z with #S + #Z = r] + mη, if all
                   ratios (r-j)/(N+i) that occur are within η of 1/3
-/

@[expose] public section

open Finset

namespace UniformEMC

variable {N m : ℕ}

/-! ### The number of points of a random set -/

lemma Ex_add (f g : Finset (Fin m) → ℝ) : Ex (fun S => f S + g S) = Ex f + Ex g := by
  rw [Ex, Ex, Ex, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma Ex_mul_left (c : ℝ) (f : Finset (Fin m) → ℝ) : Ex (fun S => c * f S) = c * Ex f := by
  rw [Ex, Ex, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The variance of `3 #S`. -/
lemma Ex_sq : ∀ m : ℕ, Ex (fun S : Finset (Fin m) => ((m : ℝ) - 3 * #S) ^ 2) = 2 * m := by
  intro m
  induction m with
  | zero => simp [Ex_zero]
  | succ m ih =>
    rw [Ex_succ]
    have e1 : lk (fun S : Finset (Fin (m + 1)) => (((m + 1 : ℕ) : ℝ) - 3 * #S) ^ 2) = fun S :
      Finset (Fin m) => ((m : ℝ) - 3 * #S - 2) ^ 2 := by
      funext S
      rw [lk, card_insert_of_notMem (zero_notMem_map_succ S), card_map]
      push_cast
      ring
    have e2 : dl (fun S : Finset (Fin (m + 1)) => (((m + 1 : ℕ) : ℝ) - 3 * #S) ^ 2) = fun S :
      Finset (Fin m) => ((m : ℝ) - 3 * #S + 1) ^ 2 := by
      funext S
      rw [dl, card_map]
      push_cast
      ring
    rw [e1, e2]
    have e3 : Ex (fun S : Finset (Fin m) => ((m : ℝ) - 3 * #S - 2) ^ 2) + 2 * Ex (fun S : Finset
      (Fin m) => ((m : ℝ) - 3 * #S + 1) ^ 2) =
        3 * Ex (fun S : Finset (Fin m) => ((m : ℝ) - 3 * #S) ^ 2) + Ex fun _ : Finset (Fin m) =>
          (6 : ℝ) := by
      rw [← Ex_mul_left, ← Ex_mul_left, ← Ex_add, ← Ex_add]
      congr 1
      funext S
      ring
    rw [e3, ih, Ex_const]
    push_cast
    ring

/-- The mean deviation of `3 #S` from `m`. -/
lemma Ex_dev (hm : 0 < m) : Ex (fun S : Finset (Fin m) => |(m : ℝ) - 3 * #S|) ≤ Real.sqrt (2 * m)
    := by
  have hm' : (0 : ℝ) < 2 * m := by positivity
  set t := Real.sqrt (2 * m) with ht
  have t0 : 0 < t := Real.sqrt_pos.mpr hm'
  have tt : t * t = 2 * m := Real.mul_self_sqrt hm'.le
  have h1 : Ex (fun S : Finset (Fin m) => |(m : ℝ) - 3 * #S|) ≤ Ex fun S : Finset (Fin m) =>
    1 / (2 * t) * ((m : ℝ) - 3 * #S) ^ 2 + t / 2 := by
    refine Ex_mono fun S => ?_
    set x := (m : ℝ) - 3 * #S
    rw [← sq_abs x, one_div, inv_mul_eq_div, div_add_div _ _ (by positivity) (by norm_num),
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|x| - t)]
  rw [Ex_add, Ex_mul_left, Ex_sq, Ex_const, ← tt] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-! ### One more point -/

/-- The weight of a set. -/
noncomputable def wt (S : Finset (Fin m)) : ℝ := (1 / 3) ^ #S * (2 / 3) ^ (m - #S)

lemma wt_nonneg (S : Finset (Fin m)) : 0 ≤ wt S := by unfold wt; positivity

lemma wt_insert {S : Finset (Fin m)} {x : Fin m} (hx : x ∉ S) : wt (insert x S) = wt S / 2 := by
  have h1 := card_le_m (insert x S)
  rw [card_insert_of_notMem hx] at h1
  rw [wt, wt, card_insert_of_notMem hx, show m - #S = m - (#S + 1) + 1 by omega, pow_succ, pow_succ]
  ring

lemma Ex_wt (f : Finset (Fin m) → ℝ) : Ex f = ∑ S, wt S * f S := rfl

/-- **One more point**: `u(S) ≤ v(S ∪ {x})` for all `x ∉ S` implies `E u ≤ E v + 3√(2m)/(2m)`. -/
theorem Ex_step (hm : 0 < m) {u v : Finset (Fin m) → ℝ} (hu : Unit01 u) (hv : Unit01 v) (h : ∀ S,
    ∀ x ∉ S, u S ≤ v (insert x S)) :
    Ex u ≤ Ex v + 3 * Real.sqrt (2 * m) / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- count the pairs (S, S ∪ {x}) in two ways
  have h1 := sum_up_mul (fun _ => (1 : ℝ)) fun T : Finset (Fin m) => wt T * v T
  have e1 : ∑ T : Finset (Fin m), up (fun _ => (1 : ℝ)) T * (wt T * v T) = Ex fun T =>
    #T * v T := by
    rw [Ex_wt]
    refine sum_congr rfl fun T _ => ?_
    rw [up, sum_const, nsmul_eq_mul, mul_one]
    ring
  have e2 : Ex (fun S => ((m : ℝ) - #S) / 2 * u S) ≤ ∑ S : Finset (Fin m),
    1 * dn (fun T : Finset (Fin m) => wt T * v T) S := by
    rw [Ex_wt]
    refine sum_le_sum fun S _ => ?_
    have : ∑ x ∈ Sᶜ, wt S / 2 * u S ≤ dn (fun T : Finset (Fin m) => wt T * v T) S := by
      refine sum_le_sum fun x hx => ?_
      rw [mem_compl] at hx
      change wt S / 2 * u S ≤ wt (insert x S) * v (insert x S)
      rw [wt_insert hx]
      exact mul_le_mul_of_nonneg_left (h S x hx) (by linarith [wt_nonneg S])
    rw [sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (card_le_m S)] at this
    linarith
  rw [e1] at h1
  rw [← h1] at e2
  -- replace #S by m/3
  have e3 : Ex (fun T => (#T : ℝ) * v T) ≤ Ex fun T : Finset (Fin m) =>
    (m : ℝ) / 3 * v T + 1 / 3 * |(m : ℝ) - 3 * #T| := by
    refine Ex_mono fun T => ?_
    have a1 := neg_abs_le ((m : ℝ) - 3 * #T)
    have a2 := abs_nonneg ((m : ℝ) - 3 * #T)
    obtain ⟨v0, v1⟩ := hv T
    nlinarith
  have e4 : Ex (fun S : Finset (Fin m) => (m : ℝ) / 3 * u S + -(1 / 6) * |(m : ℝ) - 3 * #S|) ≤ Ex
    fun S => ((m : ℝ) - #S) / 2 * u S := by
    refine Ex_mono fun S => ?_
    have a1 := neg_abs_le ((m : ℝ) - 3 * #S)
    have a2 := abs_nonneg ((m : ℝ) - 3 * #S)
    obtain ⟨u0, u1⟩ := hu S
    nlinarith
  rw [Ex_add, Ex_mul_left, Ex_mul_left] at e3 e4
  have e5 := Ex_dev hm
  have e6 : (m : ℝ) / 3 * Ex u ≤ m / 3 * Ex v + 1 / 2 * Real.sqrt (2 * m) := by linarith
  have e7 : (m : ℝ) / 3 * Ex u ≤ m / 3 * (Ex v + 3 * Real.sqrt (2 * m) / (2 * m)) := by
    refine e6.trans (le_of_eq ?_)
    field_simp
  exact le_of_mul_le_mul_left e7 (by positivity)

/-- **`i` more points**: `u(S) ≤ v(T)` for all `S ⊆ T` with `#T = #S + i` implies `E u ≤ E v + i ·
  3√(2m)/(2m)`. -/
theorem Ex_shift (hm : 0 < m) : ∀ (i : ℕ) {u v : Finset (Fin m) → ℝ}, Unit01 u → Unit01 v → (∀ S T,
    S ⊆ T → #T = #S + i → u S ≤ v T) →
    Ex u ≤ Ex v + i * (3 * Real.sqrt (2 * m) / (2 * m)) := by
  intro i
  induction i with
  | zero =>
    intro u v _ _ h
    have := Ex_mono fun S => h S S subset_rfl rfl
    simpa using this
  | succ i ih =>
    intro u v hu hv h
    -- w(T) = max of u(T \ {x})
    set w : Finset (Fin m) → ℝ := fun T => if hT : T.Nonempty then T.sup' hT fun x =>
      u (T.erase x) else 0 with hw
    have w1 : ∀ S, ∀ x ∉ S, u S ≤ w (insert x S) := by
      intro S x hx
      rw [hw]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true (insert_nonempty x S))]
      have := le_sup' (f := fun y => u ((insert x S).erase y)) (mem_insert_self x S)
      rwa [erase_insert hx] at this
    have w2 : ∀ T, w T = 0 ∨ ∃ x ∈ T, w T = u (T.erase x) := by
      intro T
      by_cases hT : T.Nonempty
      · obtain ⟨x, hx, e⟩ := exists_mem_eq_sup' hT fun x => u (T.erase x)
        exact Or.inr ⟨x, hx, by rw [hw]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hT), e]⟩
      · exact Or.inl (by rw [hw]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hT)])
    have hwu : Unit01 w := by
      intro T
      rcases w2 T with e | ⟨x, _, e⟩
      · rw [e]; exact ⟨le_rfl, zero_le_one⟩
      · rw [e]; exact hu _
    have a1 := Ex_step hm hu hwu w1
    have a2 := ih hwu hv fun S T hST hc => by
      rcases w2 S with e | ⟨x, hx, e⟩
      · rw [e]; exact (hv T).1
      · rw [e]
        refine h _ _ ((erase_subset x S).trans hST) ?_
        rw [card_erase_of_mem hx]
        have := card_pos.mpr ⟨x, hx⟩
        omega
    push_cast
    linarith

/-! ### Slices and the product measure -/

lemma lk_dB {r : ℕ} (a : Finset (Fin (N + (m + 1))) → ℝ) : lk (dB r a) = dB (r - 1) (lk (m :=
    N + m) a) := by
  funext S
  rw [lk, dB, dB, card_insert_of_notMem (zero_notMem_map_succ S), card_map,
    show r - (#S + 1) = r - 1 - #S by omega]
  exact Av_congr fun Z _ => by rw [lk, J_insert]

lemma dl_dB {r : ℕ} (a : Finset (Fin (N + (m + 1))) → ℝ) : dl (dB r a) = dB r (dl (m :=
    N + m) a) := by
  funext S
  rw [dl, dB, dB, card_map]
  exact Av_congr fun Z _ => by rw [dl, J_map]

/-- **The mean over the `r`-subsets of `[N + m]` against `μ_{1/3}` on the first `m` points.** -/
theorem Av_le_Ex {η : ℝ} (hη : 0 ≤ η) : ∀ (m r : ℕ) (a : Finset (Fin (N + m)) → ℝ),
    Unit01 a → m ≤ r → r ≤ N →
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → j ≤ m → |((r : ℝ) - j) / (N + i : ℕ) - 1 / 3| ≤ η) → Av r a ≤ Ex
      (dB r a) + m * η := by
  intro m
  induction m with
  | zero =>
    intro r a _ _ _ _
    have e : dB r a ∅ = Av r a := by
      rw [dB, card_empty, Nat.sub_zero]
      refine Av_congr fun Z _ => congrArg a ?_
      ext x
      rw [mem_J]
      constructor
      · rintro (⟨i, hi, _⟩ | ⟨i, hi, e⟩)
        · exact absurd hi (notMem_empty i)
        · rwa [← Fin.ext (e : i.val = x.val)]
      · exact fun hx => Or.inr ⟨x, hx, rfl⟩
    rw [Ex_zero, e]
    simp
  | succ m ih =>
    intro r a ha hmr hr hb
    have r1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h1 := ih (r - 1) (lk a) (Unit01.lk ha) (by omega) (by omega) fun i j hi1 hi2 hj => by
      have := hb i (j + 1) hi1 (by omega) (by omega)
      rw [r1]
      push_cast at this ⊢
      rwa [show (r : ℝ) - (j + 1) = r - 1 - j by ring] at this
    have h2 := ih r (dl a) (Unit01.dl ha) (by omega) hr fun i j hi1 hi2 hj =>
      hb i j hi1 (by omega) (by omega)
    have h3 := hb (m + 1) 0 (by omega) le_rfl (by omega)
    rw [Nat.cast_zero, sub_zero] at h3
    have A := Av_mem (by omega : r - 1 ≤ N + m) (Unit01.lk ha)
    have B := Av_mem (by omega : r ≤ N + m) (Unit01.dl ha)
    rw [Av_first (N := N + m) (by omega) a, Ex_succ, lk_dB, dl_dB]
    have e3 : ((N + (m + 1) : ℕ) : ℝ) = (N + m + 1 : ℕ) := rfl
    rw [e3] at h3
    generalize (r : ℝ) / (N + m + 1 : ℕ) = p at h3 ⊢
    generalize Av (r - 1) (lk a) = x at *
    generalize Av r (dl a) = y at *
    obtain ⟨h4, h5⟩ := abs_le.mp h3
    have h6 : (p - 1 / 3) * (x - y) ≤ η := by
      have q1 : |x - y| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [A.1, A.2, B.1, B.2]
      calc (p - 1 / 3) * (x - y) ≤ |(p - 1 / 3) * (x - y)| := le_abs_self _
        _ = |p - 1 / 3| * |x - y| := abs_mul _ _
        _ ≤ η * 1 := mul_le_mul h3 q1 (abs_nonneg _) hη
        _ = η := mul_one η
    push_cast
    linarith

end UniformEMC
