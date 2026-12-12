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

public import LeanPool.ErdosMatchingThree.Uniform.Certificate
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

/-!
Potential.lean — the function G, its inverse H, the potential Ψ = H ∘ Y,
    and the linear bounds for one step.

  A shifted increasing function g on the subsets of [m] has the state (a, b) = (E lk g, E dl g),
    0 ≤ b ≤ a ≤ 1; its mean is (a + 2b)/3.

      Y(a,b) = min( (1/3 - w) a + (2/3 + w) b ,  0.0349 + 0.247 a + 1.1436 b ,
        0.003 + 0.31 a + 0.951 b ),  w = 0.0101,      Ψ(a,b) = H(Y(a,b)).

  The first term is the mean minus w times the influence a - b of the first point.  The other two
    are smaller only near the star {S : 1 ∈ S},
  with state (1, 0), and near {S : 1, 2 ∈ S}, with state (1/3, 0).

  * `G_strictMono`, `G_bijOn`     G : [-2, 1] → [0, 1] is an increasing bijection;  G(0) = 0.5531…
    < 5/9
  * `Y_diag`                      Y(z, z) = z for 0 ≤ z ≤ 1
  * `Slot u₁ u₀ y`                y satisfies all linear bounds of at least one kind of children
  * `slot_of_children`            the value y = Y(parent) does, if Y(first half) ≤ G(u₁) and
    Y(second half) ≤ G(u₀)
-/

@[expose] public section

open Set

namespace UniformEMC

open MatchingCertificate

/-! ### The polynomial G -/

/-- `3·10⁶ σ⁸ G(L/σ - 2)`, a homogeneous polynomial of degree 8. -/
def Gh (L σ : ℝ) : ℝ :=
  -5300 * L ^ 8 + 61360 * L ^ 7 * σ - 258681 * L ^ 6 * σ ^ 2 + 459124 * L ^ 5 * σ ^ 3 - 317583 * L
    ^ 4 * σ ^ 4 +
    186735 * L ^ 3 * σ ^ 5 + 117679 * L ^ 2 * σ ^ 6 + 71188 * L * σ ^ 7

/-- **The function `G`.** -/
noncomputable def G (s : ℝ) : ℝ := Gh (s + 2) 1 / 3000000

lemma Gh_scale (c X σ : ℝ) : Gh (c * X) (c * σ) = c ^ 8 * Gh X σ := by
  unfold Gh
  ring

lemma Gh_eq (c X : ℝ) : Gh (c * (X + 2)) c = c ^ 8 * (3000000 * G X) := by
  have h := Gh_scale c (X + 2) 1
  rw [mul_one] at h
  rw [h, G]
  ring

lemma G_neg_two : G (-2) = 0 := by norm_num [G, Gh]

lemma G_zero : G 0 = 414827 / 750000 := by norm_num [G, Gh]

lemma G_one : G 1 = 1 := by norm_num [G, Gh]

lemma hv_qs (L σ : ℝ) : hv L σ qs 1 (qTop : ℝ) = Gh L σ := by
  simp only [hv, qs, qTop, Gh]
  push_cast
  ring

/-- The kernel program `comp` computes `Gh`. -/
lemma eT_comp {l n m : ℝ} (x₁ x₂ x₃ s₁ s₂ s₃ : ℤ) :
    eT l n m (comp x₁ x₂ x₃ (qpows s₁ s₂ s₃ qs [[1]]) [[qTop]]) =
      Gh (x₁ * l + x₂ * m + x₃ * n) (s₁ * l + s₂ * m + s₃ * n) := by
  have h := (tri_comp (l := l) (n := n) (m := m) x₁ x₂ x₃ s₁ s₂ s₃ qs (k := 0) (P := [[1]]) (T :=
    [[qTop]])
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).2
  rw [h, ← hv_qs]
  simp [eT, eB]

/-- The density `3·10⁶ G'`, as a function of `x = s + 2`. -/
def gd (x : ℝ) : ℝ :=
  -42400 * x ^ 7 + 429520 * x ^ 6 - 1552086 * x ^ 5 + 2295620 * x ^ 4 - 1270332 * x ^ 3 + 560205 *
    x ^ 2 + 235358 * x + 71188

lemma gd_pos {x : ℝ} (h0 : 0 ≤ x) (h3 : x ≤ 3) : 0 < gd x := by
  have h := chkT_sound (l := 1 - x / 3) (n := 0) (m := x / 3) (by linarith) le_rfl (by linarith)
    runG
  have e1 := (tri_comp (l := 1 - x / 3) (n := 0) (m := x / 3) 0 24 24 8 8 8
    [-42400, 429520, -1552086, 2295620, -1270332, 560205, 235358, 71188] (k := 0) (P :=
      [[1]]) (T := [[0]])
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).2
  have e2 := (tri_powT (l := 1 - x / 3) (n := 0) (m := x / 3) 8 8 8 8).2
  rw [e1, e2] at h
  have e3 : hv (((0 : ℤ) : ℝ) * (1 - x / 3) + ((24 : ℤ) : ℝ) * (x / 3) + ((24 : ℤ) : ℝ) * 0)
      (((8 : ℤ) : ℝ) * (1 - x / 3) + ((8 : ℤ) : ℝ) * (x / 3) + ((8 : ℤ) : ℝ) * 0)
      [-42400, 429520, -1552086, 2295620, -1270332, 560205, 235358, 71188]
      (eT (1 - x / 3) 0 (x / 3) [[1]]) (eT (1 - x / 3) 0 (x / 3) [[0]]) = 8 ^ 8 * gd x := by
    simp only [hv, gd, eT, eB, List.length_nil, pow_zero]
    push_cast
    ring
  rw [e3] at h
  have e4 : (((8 : ℤ) : ℝ) * (1 - x / 3) + ((8 : ℤ) : ℝ) * (x / 3) + ((8 : ℤ) : ℝ) * 0) = 8 := by
    push_cast
    ring
  rw [e4] at h
  push_cast at h
  linarith

lemma hasDerivAt_G (s : ℝ) : HasDerivAt G (gd (s + 2) / 3000000) s := by
  have h : ∀ x : ℝ, HasDerivAt (fun x => Gh x 1) (gd x) x := by
    intro x
    have := ((((((((hasDerivAt_pow 8 x).const_mul (-5300)).add ((hasDerivAt_pow 7 x).const_mul
      61360)).add
      ((hasDerivAt_pow 6 x).const_mul (-258681))).add ((hasDerivAt_pow 5 x).const_mul 459124)).add
      ((hasDerivAt_pow 4 x).const_mul (-317583))).add ((hasDerivAt_pow 3 x).const_mul 186735)).add
      ((hasDerivAt_pow 2 x).const_mul 117679)).add ((hasDerivAt_pow 1 x).const_mul 71188)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [gd]
      push_cast
      ring
    · simp only [Gh, Pi.add_apply]
      ring
  exact ((h (s + 2)).comp_add_const s 2).div_const 3000000

lemma continuous_G : Continuous G := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_G s).continuousAt

lemma G_strictMono : StrictMonoOn G (Icc (-2) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_G.continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_G s).deriv]
  exact div_pos (gd_pos (by linarith [hs.1]) (by linarith [hs.2])) (by norm_num)

lemma G_mono {s t : ℝ} (hs : -2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : G s ≤ G t :=
  G_strictMono.monotoneOn ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst

lemma G_mem {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 1) : G s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← G_neg_two]
    exact G_mono le_rfl hs.1 hs.2
  · rw [← G_one]
    exact G_mono hs.1 hs.2 le_rfl

lemma G_bijOn : BijOn G (Icc (-2) 1) (Icc 0 1) := by
  refine ⟨fun s hs => G_mem hs, G_strictMono.injOn, ?_⟩
  have h := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 1) continuous_G.continuousOn
  rwa [G_neg_two, G_one] at h

/-! ### The inverse function H -/

/-- `H = G⁻¹ : [0, 1] → [-2, 1]`. -/
noncomputable def H : ℝ → ℝ := Function.invFunOn G (Icc (-2) 1)

lemma H_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : H y ∈ Icc (-2 : ℝ) 1 :=
    Function.invFunOn_mem (G_bijOn.surjOn hy)

lemma G_H {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : G (H y) = y := Function.invFunOn_eq (G_bijOn.surjOn hy)

lemma H_le_iff {y s : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-2 : ℝ) 1) : H y ≤ s ↔ y ≤ G s
    := by
  rw [← G_strictMono.le_iff_le (H_mem hy) hs, G_H hy]

lemma H_G {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 1) : H (G s) = s := by
  have hy := G_mem hs
  exact G_strictMono.injOn (H_mem hy) hs (G_H hy)

lemma H_zero : H 0 = -2 := by
  have h := H_G (s := -2) ⟨le_rfl, by norm_num⟩
  rwa [G_neg_two] at h

lemma H_one : H 1 = 1 := by
  have h := H_G (s := 1) ⟨by norm_num, le_rfl⟩
  rwa [G_one] at h

/-! ### The potential -/

/-- The mean `(a + 2b)/3` minus `w (a - b)`, `w = 0.0101`. -/
noncomputable def Y₀ (a b : ℝ) : ℝ := (a + 2 * b) / 3 - 101 / 10000 * (a - b)

/-- The plane near the star, whose state is `(1, 0)`. -/
noncomputable def Y₁ (a b : ℝ) : ℝ := 349 / 10000 + 247 / 1000 * a + 11436 / 10000 * b

/-- The plane near `{S : 1, 2 ∈ S}`, whose state is `(1/3, 0)`. -/
noncomputable def Y₂ (a b : ℝ) : ℝ := 3 / 1000 + 31 / 100 * a + 951 / 1000 * b

/-- The concave function `Y = min(Y₀, Y₁, Y₂)`. -/
noncomputable def Y (a b : ℝ) : ℝ := min (Y₀ a b) (min (Y₁ a b) (Y₂ a b))

/-- **The potential** `Ψ = H ∘ Y`. -/
noncomputable def Ψ (a b : ℝ) : ℝ := H (Y a b)

/-- The states: `0 ≤ b ≤ a ≤ 1`. -/
def St (a b : ℝ) : Prop := 0 ≤ b ∧ b ≤ a ∧ a ≤ 1

lemma Y_le₀ (a b : ℝ) : Y a b ≤ Y₀ a b := min_le_left _ _

lemma Y_le₁ (a b : ℝ) : Y a b ≤ Y₁ a b := (min_le_right _ _).trans (min_le_left _ _)

lemma Y_le₂ (a b : ℝ) : Y a b ≤ Y₂ a b := (min_le_right _ _).trans (min_le_right _ _)

/-- One of the three planes attains the minimum. -/
lemma Y_cases (a b : ℝ) : Y a b = Y₀ a b ∨ (Y a b = Y₁ a b ∧ Y₁ a b ≤ Y₀ a b) ∨ (Y a b = Y₂ a b ∧
    Y₂ a b ≤ Y₀ a b) := by
  unfold Y
  rcases le_total (Y₀ a b) (min (Y₁ a b) (Y₂ a b)) with h | h
  · exact Or.inl (min_eq_left h)
  · rw [min_eq_right h]
    rcases le_total (Y₁ a b) (Y₂ a b) with h' | h'
    · rw [min_eq_left h'] at h ⊢
      exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rw [min_eq_right h'] at h ⊢
      exact Or.inr (Or.inr ⟨rfl, h⟩)

lemma Y_mem {a b : ℝ} (h : St a b) : Y a b ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨le_min ?_ (le_min ?_ ?_), (Y_le₀ a b).trans ?_⟩
  · unfold Y₀; linarith
  · unfold Y₁; linarith
  · unfold Y₂; linarith
  · unfold Y₀; linarith

lemma Ψ_mem {a b : ℝ} (h : St a b) : Ψ a b ∈ Icc (-2 : ℝ) 1 := H_mem (Y_mem h)

lemma G_Ψ {a b : ℝ} (h : St a b) : G (Ψ a b) = Y a b := G_H (Y_mem h)

lemma Ψ_le_iff {a b s : ℝ} (h : St a b) (hs : s ∈ Icc (-2 : ℝ) 1) : Ψ a b ≤ s ↔ Y a b ≤ G s :=
    H_le_iff (Y_mem h) hs

/-- On the diagonal `Y(z, z) = z`. -/
lemma Y_diag {z : ℝ} (h0 : 0 ≤ z) : Y z z = z := by
  unfold Y Y₀ Y₁ Y₂
  have e : (z + 2 * z) / 3 - 101 / 10000 * (z - z) = z := by ring
  rw [e, min_eq_left]
  exact le_min (by linarith) (by linarith)

/-- The potential of a constant function. -/
lemma Ψ_diag {z : ℝ} (h0 : 0 ≤ z) : Ψ z z = H z := by rw [Ψ, Y_diag h0]

/-! ### The linear bounds for one step -/

/-- The bound `d = (-A, -B, -K)`:  `N D y ≤ D (A G(u₁) + B G(u₀)) + K`. -/
def Bd (d : ℤ × ℤ × ℤ) (u₁ u₀ y : ℝ) : Prop :=
  900000000000 * y ≤ -(d.1 : ℝ) * 3000000 * G u₁ - (d.2.1 : ℝ) * 3000000 * G u₀ - d.2.2

/-- `y` satisfies all bounds of the list. -/
def BdL (l : List (ℤ × ℤ × ℤ)) (u₁ u₀ y : ℝ) : Prop := ∀ i, Bd (nthD l i) u₁ u₀ y

/-- `y` satisfies all bounds of at least one of the five lists. -/
def Slot (u₁ u₀ y : ℝ) : Prop :=
  BdL dl0 u₁ u₀ y ∨ BdL dl1 u₁ u₀ y ∨ BdL dl2 u₁ u₀ y ∨ BdL dl3 u₁ u₀ y ∨ BdL dl4 u₁ u₀ y

lemma bdL_nil {u₁ u₀ y : ℝ} (hy : y ≤ 1) : BdL [] u₁ u₀ y := by
  intro i
  change 900000000000 * y ≤ -((0 : ℤ) : ℝ) * 3000000 * G u₁ - ((0 : ℤ) : ℝ) * 3000000 * G u₀ -
    ((-900000000000 : ℤ) : ℝ)
  push_cast
  linarith

lemma bdL_cons {d : ℤ × ℤ × ℤ} {l : List (ℤ × ℤ × ℤ)} {u₁ u₀ y : ℝ} (h : Bd d u₁ u₀ y) (hl : BdL l
    u₁ u₀ y) :
    BdL (d :: l) u₁ u₀ y := by
  intro i
  cases i with
  | zero => exact h
  | succ i => exact hl i

/-- **One step.**  Let `(a₁, b₁)` and `(a₀, b₀)` be the states of the two halves of a shifted
  increasing function, so
`a₁ ≥ b₁ ≥ a₀ ≥ b₀`.  If `Y(first half) ≤ G(u₁)` and `Y(second half) ≤ G(u₀)`,
    then the value `Y` of the function itself satisfies
the linear bounds of `Certificate.lean`.  The middle inequality `b₁ ≥ a₀` is the only trace of the
shiftedness. -/
theorem slot_of_children {a₁ b₁ a₀ b₀ u₁ u₀ : ℝ} (h1 : a₁ ≤ 1) (h2 : b₁ ≤ a₁) (h3 : a₀ ≤ b₁) (h4 :
    b₀ ≤ a₀) (h5 : 0 ≤ b₀)
    (hl : Y a₁ b₁ ≤ G u₁) (hd : Y a₀ b₀ ≤ G u₀) : Slot u₁ u₀ (Y ((a₁ + 2 * b₁) / 3) ((a₀ + 2 * b₀)
      / 3)) := by
  set y := Y ((a₁ + 2 * b₁) / 3) ((a₀ + 2 * b₀) / 3) with hy
  have p0 : y ≤ ((a₁ + 2 * b₁) / 3 + 2 * ((a₀ + 2 * b₀) / 3)) / 3 - 101 / 10000 * ((a₁ + 2 * b₁) /
    3 - (a₀ + 2 * b₀) / 3) := Y_le₀ _ _
  have p1 : y ≤ 349 / 10000 + 247 / 1000 * ((a₁ + 2 * b₁) / 3) + 11436 / 10000 * ((a₀ + 2 * b₀) /
    3) := Y_le₁ _ _
  have p2 : y ≤ 3 / 1000 + 31 / 100 * ((a₁ + 2 * b₁) / 3) + 951 / 1000 * ((a₀ + 2 * b₀) / 3) :=
    Y_le₂ _ _
  have hy1 : y ≤ 1 := by linarith
  have nil := bdL_nil (u₁ := u₁) (u₀ := u₀) hy1
  clear_value y
  rcases Y_cases a₁ b₁ with e1 | ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases Y_cases a₀ b₀ with e0 | ⟨e0,
    f0⟩ | ⟨e0, f0⟩ <;>
    rw [e1] at hl <;> rw [e0] at hd <;> simp only [Y₀, Y₁, Y₂] at *
  · refine Or.inl (bdL_cons ?_ (bdL_cons ?_ (bdL_cons ?_ (bdL_cons ?_ nil))))
    all_goals (simp only [Bd]; push_cast; linarith)
  · refine Or.inr (Or.inl (bdL_cons ?_ (bdL_cons ?_ (bdL_cons ?_ (bdL_cons ?_ nil)))))
    all_goals (simp only [Bd]; push_cast; linarith)
  · refine Or.inr (Or.inr (Or.inl (bdL_cons ?_ (bdL_cons ?_ (bdL_cons ?_ (bdL_cons ?_ (bdL_cons ?_
    nil)))))))
    all_goals (simp only [Bd]; push_cast; linarith)
  · refine Or.inr (Or.inr (Or.inr (Or.inl (bdL_cons ?_ (bdL_cons ?_ (bdL_cons ?_ nil))))))
    all_goals (simp only [Bd]; push_cast; linarith)
  · exfalso; linarith
  · exfalso; linarith
  · refine Or.inr (Or.inr (Or.inr (Or.inr (bdL_cons ?_ (bdL_cons ?_ nil)))))
    all_goals (simp only [Bd]; push_cast; linarith)
  · exfalso; linarith
  · exfalso; linarith

end UniformEMC
