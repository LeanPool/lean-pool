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

public import LeanPool.ErdosMatchingThree.Uniform.SmallStep
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.Boundary
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.IntervalZero
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.IntervalOne
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.IntervalTwo
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.IntervalThree
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.IntervalFour
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.IntervalFive
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.Derivative

/-!
EndPotential.lean — the end potential G_h (a polynomial of degree 10), its inverse h_end,
    and the three inequalities (E0), (E2), (E3).

  * `E0`    t₁ + t₂ + t₃ ≤ 0  ⟹  G_h(t₁) + G_h(t₂) + G_h(t₃) ≤ 2
  * `E2`    ρ = t₁ + t₂ + t₃ > 0 and G_h(t₁) + G_h(t₂) + G_h(t₃) ≤ 2  ⟹  ∑_j h_end((G_h(t_j - ρ) +
    2 G_h(t_j))/3) ≤ 0
  * `E3`    t₁ + t₂ + t₃ ≤ 0  ⟹  ∑_j H(G_h(t_j)) ≤ 0;   `E3'`:  ∑ h_end(x_j) ≤ 0  ⟹  ∑ H(x_j) ≤ 0
  Here t_j ∈ [-2, 1], x_j ∈ [0, 1], and H = G⁻¹ is the potential of `Potential.lean`.

  Instead of a truncated Gaussian distribution function for G_h, a degree-10 polynomial does the
    same job and needs only integer arithmetic.
-/

@[expose] public section

open Set

namespace UniformEMC

open MatchingCertificate

/-! ### The polynomial G_h -/

/-- `3·10⁹ σ¹⁰ G_h(L/σ - 2)`, a homogeneous polynomial of degree 10. -/
def Eh (L σ : ℝ) : ℝ :=
  12574912 * L ^ 10 - 193670278 * L ^ 9 * σ + 1220819090 * L ^ 8 * σ ^ 2 - 4021127419 * L ^ 7 * σ ^
    3 + 7344881598 * L ^ 6 * σ ^ 4 -
    7400330333 * L ^ 5 * σ ^ 5 + 4049570330 * L ^ 4 * σ ^ 6 - 1041110761 * L ^ 3 * σ ^ 7 + 87378808
      * L ^ 2 * σ ^ 8 + 19229857 * L * σ ^ 9

/-- The degree-ten end potential `G_h` from the paper. -/
noncomputable def endPotential (t : ℝ) : ℝ := Eh (t + 2) 1 / 3000000000

lemma Eh_eq (c t : ℝ) : Eh (c * (t + 2)) c = c ^ 10 * (3000000000 * endPotential t) := by
  unfold endPotential Eh
  ring

lemma G_h_neg_two : endPotential (-2) = 0 := by norm_num [endPotential, Eh]

lemma G_h_one : endPotential 1 = 1 := by norm_num [endPotential, Eh]

lemma hv_es (L σ : ℝ) : hv L σ es 1 (eTop : ℝ) = Eh L σ := by
  simp only [hv, es, eTop, Eh]
  push_cast
  ring

lemma hv_qs10 (L σ : ℝ) : hv L σ qs10 1 ((0 : ℤ) : ℝ) = σ ^ 2 * Gh L σ := by
  simp only [hv, qs10, Gh]
  push_cast
  ring

lemma hv_xs10 (L σ : ℝ) : hv L σ xs10 1 ((0 : ℤ) : ℝ) = L * σ ^ 9 := by
  simp only [hv, xs10]
  push_cast
  ring

/-- The kernel program `sg` at the point with barycentric coordinates `1 - f`, `f`. -/
lemma eT_sg (s : ℤ) (q : List ℤ) (top x₁ x₂ : ℤ) (f : ℝ) :
    eT (1 - f) 0 f (sg s q top x₁ x₂) = hv (x₁ * (1 - f) + x₂ * f) s q 1 top := by
  have h := (tri_comp (l := 1 - f) (n := 0) (m := f) x₁ x₂ x₂ s s s q (k := 0) (P := [[1]]) (T :=
    [[top]]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).2
  rw [sg, h]
  congr 1
  · ring
  · ring
  · simp [eT, eB]
  · simp [eT, eB]

lemma chk2_sound {α β : ℤ} {P₁ P₂ : List (List ℤ)} (h : chk2 α β P₁ P₂ = true) {f : ℝ} (h0 : 0 ≤ f)
    (h1 : f ≤ 1) :
    0 ≤ α * eT (1 - f) 0 f P₁ + β * eT (1 - f) 0 f P₂ := by
  have h := chkT_sound (l := 1 - f) (n := 0) (m := f) (by linarith) le_rfl h0 h
  push_cast at h
  linarith

lemma eT_pow (s : ℤ) (k : ℕ) (f : ℝ) : eT (1 - f) 0 f (powT s s s k) = (s : ℝ) ^ k := by
  rw [(tri_powT s s s k).2]
  congr 1
  ring

/-! ### G_h is increasing -/

/-- The density `3·10⁹ G_h'`, as a function of `x = t + 2`. -/
def ed (x : ℝ) : ℝ :=
  125749120 * x ^ 9 - 1743032502 * x ^ 8 + 9766552720 * x ^ 7 - 28147891933 * x ^ 6 + 44069289588 *
    x ^ 5 - 37001651665 * x ^ 4 +
    16198281320 * x ^ 3 - 3123332283 * x ^ 2 + 174757616 * x + 19229857

lemma hv_ds (L : ℝ) : hv L 8 ds 1 ((0 : ℤ) : ℝ) = 8 ^ 10 * ed (L / 8) := by
  simp only [hv, ds, ed]
  push_cast
  ring

lemma ed_pos {x : ℝ} (h0 : 0 ≤ x) (h3 : x ≤ 3) : 0 < ed x := by
  have hR := runGh
  rw [Bool.and_eq_true] at hR
  have key : ∀ (a b : ℤ) (f : ℝ), chk2 1 (-7500000) (comp a b b (qpows 8 8 8 ds [[1]]) [[0]]) (powT
    8 8 8 10) = true → 0 ≤ f → f ≤ 1 →
      a * (1 - f) + b * f = 8 * x → 0 < ed x := by
    intro a b f h f0 f1 e
    have h := chk2_sound h f0 f1
    rw [eT_pow, show comp a b b (qpows 8 8 8 ds [[1]]) [[0]] = sg 8 ds 0 a b from rfl, eT_sg, e,
      show ((8 : ℤ) : ℝ) = 8 by norm_num, hv_ds,
      show 8 * x / 8 = x by ring] at h
    push_cast at h
    linarith
  rcases le_total (8 * x) 3 with h | h
  · exact key 0 3 (8 * x / 3) hR.1 (by positivity) (by linarith) (by push_cast; ring)
  · exact key 3 24 ((8 * x - 3) / 21) hR.2 (by linarith) (by linarith) (by push_cast; ring)

lemma hasDerivAt_G_h (t : ℝ) : HasDerivAt endPotential (ed (t + 2) / 3000000000) t := by
  have h : ∀ x : ℝ, HasDerivAt (fun x => Eh x 1) (ed x) x := by
    intro x
    have := ((((((((((hasDerivAt_pow 10 x).const_mul 12574912).add ((hasDerivAt_pow 9 x).const_mul
      (-193670278))).add
      ((hasDerivAt_pow 8 x).const_mul 1220819090)).add ((hasDerivAt_pow 7 x).const_mul
        (-4021127419))).add
      ((hasDerivAt_pow 6 x).const_mul 7344881598)).add ((hasDerivAt_pow 5 x).const_mul
        (-7400330333))).add
      ((hasDerivAt_pow 4 x).const_mul 4049570330)).add ((hasDerivAt_pow 3 x).const_mul
        (-1041110761))).add
      ((hasDerivAt_pow 2 x).const_mul 87378808)).add ((hasDerivAt_pow 1 x).const_mul 19229857)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [ed]
      push_cast
      ring
    · simp only [Eh, Pi.add_apply]
      ring
  exact ((h (t + 2)).comp_add_const t 2).div_const 3000000000

lemma continuous_G_h : Continuous endPotential := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_G_h t).continuousAt

lemma G_h_strictMono : StrictMonoOn endPotential (Icc (-2) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_G_h.continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_G_h s).deriv]
  exact div_pos (ed_pos (by linarith [hs.1]) (by linarith [hs.2])) (by norm_num)

lemma G_h_mono {s t : ℝ} (hs : -2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    endPotential s ≤ endPotential t :=
  G_h_strictMono.monotoneOn ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst

lemma G_h_mem {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 1) : endPotential s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← G_h_neg_two]
    exact G_h_mono le_rfl hs.1 hs.2
  · rw [← G_h_one]
    exact G_h_mono hs.1 hs.2 le_rfl

lemma G_h_bijOn : BijOn endPotential (Icc (-2) 1) (Icc 0 1) := by
  refine ⟨fun s hs => G_h_mem hs, G_h_strictMono.injOn, ?_⟩
  have h := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 1) continuous_G_h.continuousOn
  rwa [G_h_neg_two, G_h_one] at h

/-- The inverse of the end potential from `[0, 1]` to `[-2, 1]`. -/
noncomputable def endInverse : ℝ → ℝ := Function.invFunOn endPotential (Icc (-2) 1)

lemma h_end_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : endInverse y ∈ Icc (-2 : ℝ) 1 :=
    Function.invFunOn_mem (G_h_bijOn.surjOn hy)

lemma G_h_h_end {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : endPotential (endInverse y) = y :=
    Function.invFunOn_eq (G_h_bijOn.surjOn hy)

lemma h_end_le_iff {y s : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-2 : ℝ) 1) :
    endInverse y ≤ s ↔ y ≤ endPotential s := by
  rw [← G_h_strictMono.le_iff_le (h_end_mem hy) hs, G_h_h_end hy]

lemma h_end_G_h {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 1) : endInverse (endPotential s) = s :=
  G_h_strictMono.injOn (h_end_mem (G_h_mem hs)) hs (G_h_h_end (G_h_mem hs))

lemma h_end_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    endInverse x ≤ endInverse y := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hxy, hy⟩
  apply (h_end_le_iff ⟨hx, hxy.trans hy⟩ (h_end_mem hy')).mpr
  rwa [G_h_h_end hy']

lemma h_end_zero : endInverse 0 = -2 := by
  have h := h_end_G_h (s := -2) ⟨le_rfl, by norm_num⟩
  rwa [G_h_neg_two] at h

lemma h_end_one : endInverse 1 = 1 := by
  have h := h_end_G_h (s := 1) ⟨by norm_num, le_rfl⟩
  rwa [G_h_one] at h

/-! ### Tables on the mesh 1/8 -/

lemma allLT_all {f : ℕ → Bool} {n : ℕ} (h : allLT f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change Bool.casesOn (motive := fun _ => Bool) (f n) false (allLT f n) = true at h
    cases hf : f n with
    | false => rw [hf] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hf] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact ih h i h'
      · exact hf

/-- The cell of a point of `[-2, 1]`: `8(t+2) = i + f`. -/
lemma cell {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 1) : ∃ (i : ℕ) (f : ℝ), i ≤ 24 ∧ 0 ≤ f ∧ f < 1 ∧ (i = 24
    → f = 0) ∧ 8 * (t + 2) = i + f := by
  have h0 : 0 ≤ 8 * (t + 2) := by linarith [ht.1]
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (8 * (t + 2))
  have h3 : ⌊8 * (t + 2)⌋₊ ≤ 24 := Nat.floor_le_of_le (by push_cast; linarith [ht.2])
  refine ⟨⌊8 * (t + 2)⌋₊, 8 * (t + 2) - ⌊8 * (t + 2)⌋₊, h3, by linarith, by linarith, fun h => ?_,
    by ring⟩
  have h4 : (⌊8 * (t + 2)⌋₊ : ℝ) = 24 := by exact_mod_cast h
  linarith [ht.2]

/-- **Sums of a piecewise linear function over three points with `T₁ + T₂ + T₃ = 48`**: the maximum
  is attained at lattice points. -/
lemma pl_sum {X : ℕ → ℝ} {c : ℝ} (h : ∀ i j k : ℕ, i ≤ 24 → j ≤ 24 → k ≤ 24 → i + j + k = 48 → X i
    + X j + X k ≤ c) {i j k : ℕ} {f g e : ℝ}
    (hi : i ≤ 24) (hj : j ≤ 24) (hk : k ≤ 24) (f0 : 0 ≤ f) (g0 : 0 ≤ g) (e0 : 0 ≤ e) (f1 : f < 1)
      (g1 : g < 1) (e1 : e < 1)
    (hf : i = 24 → f = 0) (hg : j = 24 → g = 0) (he : k = 24 → e = 0) (hs : ((i : ℝ) + f) + (j + g)
      + (k + e) = 48) :
    ((1 - f) * X i + f * X (i + 1)) + ((1 - g) * X j + g * X (j + 1)) + ((1 - e) * X k + e * X (k +
      1)) ≤ c := by
  have hs' : f + g + e = 48 - ((i + j + k : ℕ) : ℝ) := by push_cast; linarith
  have b1 : ((i + j + k : ℕ) : ℝ) ≤ (48 : ℕ) := by push_cast at hs' ⊢; linarith
  have b2 : ((45 : ℕ) : ℝ) < ((i + j + k : ℕ) : ℝ) := by push_cast at hs' ⊢; linarith
  rw [Nat.cast_le] at b1
  rw [Nat.cast_lt] at b2
  have mul : ∀ {w S : ℝ}, 0 ≤ w → (0 < w → S ≤ c) → w * S ≤ w * c := fun {w S} hw hS => by
    rcases hw.eq_or_lt with h' | h'
    · rw [← h', zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hS h') hw
  obtain h' | h' | h' : i + j + k = 48 ∨ i + j + k = 47 ∨ i + j + k = 46 := by omega
  · rw [h'] at hs'
    push_cast at hs'
    have hf' : f = 0 := by linarith
    have hg' : g = 0 := by linarith
    have he' : e = 0 := by linarith
    rw [hf', hg', he']
    linarith [h i j k hi hj hk h']
  · rw [h'] at hs'
    push_cast at hs'
    have up : ∀ {i : ℕ} {f : ℝ}, i ≤ 24 → (i = 24 → f = 0) → 0 < f → i + 1 ≤ 24 :=
      fun {i f} hi hf hp =>
      lt_of_le_of_ne hi fun q => hp.ne' (hf q)
    have a1 := mul (S := X (i + 1) + X j + X k) f0 fun hp => h _ _ _ (up hi hf hp) hj hk (by omega)
    have a2 := mul (S := X i + X (j + 1) + X k) g0 fun hp => h _ _ _ hi (up hj hg hp) hk (by omega)
    have a3 := mul (S := X i + X j + X (k + 1)) e0 fun hp => h _ _ _ hi hj (up hk he hp) (by omega)
    have e' : e = 1 - f - g := by linarith
    subst e'
    linarith
  · rw [h'] at hs'
    push_cast at hs'
    have i' : i < 24 := lt_of_le_of_ne hi fun q => by linarith [hf q]
    have j' : j < 24 := lt_of_le_of_ne hj fun q => by linarith [hg q]
    have k' : k < 24 := lt_of_le_of_ne hk fun q => by linarith [he q]
    have a1 := mul (S := X i + X (j + 1) + X (k + 1)) (sub_nonneg.mpr f1.le) fun _ =>
      h _ _ _ hi j' k' (by omega)
    have a2 := mul (S := X (i + 1) + X j + X (k + 1)) (sub_nonneg.mpr g1.le) fun _ =>
      h _ _ _ i' hj k' (by omega)
    have a3 := mul (S := X (i + 1) + X (j + 1) + X k) (sub_nonneg.mpr e1.le) fun _ =>
      h _ _ _ i' j' hk (by omega)
    have e' : e = 2 - f - g := by linarith
    subst e'
    linarith

/-- Three numbers with sum `≤ 0` can be raised to three numbers with sum `0`. -/
lemma raise {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ∈ Icc (-2 : ℝ) 1) (h₂ : t₂ ∈ Icc (-2 : ℝ) 1) (h₃ : t₃ ∈ Icc (-2
    : ℝ) 1) (h : t₁ + t₂ + t₃ ≤ 0) :
    ∃ s₁ ∈ Icc (-2 : ℝ) 1, ∃ s₂ ∈ Icc (-2 : ℝ) 1, t₁ ≤ s₁ ∧ t₂ ≤ s₂ ∧ s₁ + s₂ + t₃ = 0 := by
  obtain ⟨a1, b1⟩ := h₁
  obtain ⟨a2, b2⟩ := h₂
  obtain ⟨a3, b3⟩ := h₃
  rcases le_total (-t₂ - t₃) 1 with h' | h'
  · exact ⟨-t₂ - t₃, ⟨by linarith, h'⟩, t₂, ⟨a2, b2⟩, by linarith, le_rfl, by ring⟩
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, -1 - t₃, ⟨by linarith, by linarith⟩, b1, by linarith, by ring⟩

lemma lat : ∀ i ≤ 24, nthN tX i ≤ 786432 ∧ ∀ j ≤ 24, ∀ k ≤ 24, i + j + k = 48 →
    nthN tX i + nthN tX j + nthN tX k ≤ 1572864 ∧ nthN tZ i + nthN tZ j + nthN tZ k ≤ 524288 := by
  intro i hi
  have h := allLT_all runLat i (by omega)
  simp only [Bool.and_eq_true] at h
  refine ⟨Nat.le_of_ble_eq_true h.1, fun j hj k hk hs => ?_⟩
  have h2 := allLT_all h.2 j (by omega)
  have h3 : Nat.ble 24 (i + j) = true := Nat.ble_eq_true_of_le (by omega)
  rw [h3, Bool.cond_true, Bool.and_eq_true, show 48 - i - j = k by omega] at h2
  exact ⟨Nat.le_of_ble_eq_true h2.1, Nat.le_of_ble_eq_true h2.2⟩

/-! ### (E0) -/

lemma E0_cell {t : ℝ} {i : ℕ} {f : ℝ} (hi : i ≤ 24) (f0 : 0 ≤ f) (f1 : f < 1) (hf : i = 24 → f = 0)
    (h : 8 * (t + 2) = i + f) :
    endPotential t ≤ (1 - f) * (nthN tZ i / 262144) + f * (nthN tZ (i + 1) / 262144) := by
  rcases hi.eq_or_lt with rfl | hi
  · have ht : t = 1 := by push_cast at h; linarith [hf rfl]
    rw [hf rfl, ht, G_h_one, show nthN tZ 24 = 262144 from rfl]
    norm_num
  · have hc := chk2_sound (allLT_all runE0 i hi) f0 f1.le
    rw [eT_sg, eT_sg, hv_xs10, hv_es, cast_sc, cast_sc] at hc
    have e : 32768 * (i : ℝ) * (1 - f) + 32768 * ((i + 1 : ℕ) : ℝ) * f = ((262144 : ℤ) : ℝ) * (t +
      2) := by
      push_cast
      linear_combination (-32768) * h
    rw [e, Eh_eq] at hc
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hc
    push_cast at hc
    have h' : (0 : ℝ) ≤ 262144 ^ 10 * 3000000000 * ((1 - f) * (nthN tZ i / 262144) + f * (nthN tZ
      (i + 1) / 262144) - endPotential t) := by
      linarith
    linarith [nonneg_of_mul_nonneg_right h' (by positivity)]

/-- **(E0)** -/
theorem E0 {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ∈ Icc (-2 : ℝ) 1) (h₂ : t₂ ∈ Icc (-2 : ℝ) 1) (h₃ : t₃ ∈ Icc (-2
    : ℝ) 1) (h : t₁ + t₂ + t₃ ≤ 0) :
    endPotential t₁ + endPotential t₂ + endPotential t₃ ≤ 2 := by
  obtain ⟨s₁, m₁, s₂, m₂, l₁, l₂, hs⟩ := raise h₁ h₂ h₃ h
  obtain ⟨i, f, hi, f0, f1, hf, ef⟩ := cell m₁
  obtain ⟨j, g, hj, g0, g1, hg, eg⟩ := cell m₂
  obtain ⟨k, e, hk, e0, e1, he, ee⟩ := cell h₃
  have := pl_sum (X := fun i => (nthN tZ i : ℝ) / 262144) (c := 2) (fun i j k hi hj hk hs => by
    have := ((lat i hi).2 j hj k hk hs).2
    have h' : (nthN tZ i : ℝ) + nthN tZ j + nthN tZ k ≤ 524288 := by exact_mod_cast this
    change (nthN tZ i : ℝ) / 262144 + nthN tZ j / 262144 + nthN tZ k / 262144 ≤ 2
    linarith) hi hj hk f0 g0 e0 f1 g1 e1 hf hg he (by linarith)
  linarith [E0_cell hi f0 f1 hf ef, E0_cell hj g0 g1 hg eg, E0_cell hk e0 e1 he ee,
    G_h_mono h₁.1 l₁ m₁.2, G_h_mono h₂.1 l₂ m₂.2]

/-! ### (E3) -/

lemma tX_mem {i : ℕ} {f : ℝ} (hi : i ≤ 24) (f0 : 0 ≤ f) (f1 : f < 1) (hf : i = 24 → f = 0) :
    (1 - f) * ((nthN tX i : ℝ) / 262144 - 2) + f * ((nthN tX (i + 1) : ℝ) / 262144 - 2) ∈ Icc (-2 :
      ℝ) 1 := by
  have b : ∀ i ≤ 24, (nthN tX i : ℝ) / 262144 - 2 ∈ Icc (-2 : ℝ) 1 := fun i hi => by
    have h1 : (nthN tX i : ℝ) ≤ 786432 := by exact_mod_cast (lat i hi).1
    have h2 : (0 : ℝ) ≤ nthN tX i := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  rcases hi.eq_or_lt with h | h
  · rw [hf h, sub_zero, one_mul, zero_mul, add_zero]
    exact b i hi
  · have := (convex_Icc (-2 : ℝ) 1) (b i hi) (b (i + 1) h) (by linarith : (0 : ℝ) ≤ 1 - f) f0 (by
    ring)
    simpa only [smul_eq_mul] using this

lemma E3_cell {t : ℝ} {i : ℕ} {f : ℝ} (hi : i ≤ 24) (f0 : 0 ≤ f) (f1 : f < 1) (hf : i = 24 → f = 0)
    (h : 8 * (t + 2) = i + f) :
    endPotential t ≤
      G ((1 - f) * ((nthN tX i : ℝ) / 262144 - 2) + f * ((nthN tX (i + 1) : ℝ) / 262144 - 2))
      := by
  rcases hi.eq_or_lt with rfl | hi
  · have ht : t = 1 := by push_cast at h; linarith [hf rfl]
    rw [hf rfl, ht, G_h_one, show nthN tX 24 = 786432 from rfl, show (1 - 0 : ℝ) * (((786432 : ℕ) :
      ℝ) / 262144 - 2) +
      0 * (((nthN tX (24 + 1) : ℕ) : ℝ) / 262144 - 2) = 1 by push_cast; ring, G_one]
  · have hc := chk2_sound (allLT_all runE3 i hi) f0 f1.le
    rw [eT_sg, eT_sg, hv_qs10, hv_es, cast_sc, cast_sc] at hc
    have e : 32768 * (i : ℝ) * (1 - f) + 32768 * ((i + 1 : ℕ) : ℝ) * f = ((262144 : ℤ) : ℝ) * (t +
      2) := by
      push_cast
      linear_combination (-32768) * h
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hc
    have e' : (nthN tX i : ℝ) * (1 - f) + (nthN tX (i + 1) : ℝ) * f = ((262144 : ℤ) : ℝ) *
        (((1 - f) * ((nthN tX i : ℝ) / 262144 - 2) + f * ((nthN tX (i + 1) : ℝ) / 262144 - 2)) + 2)
          := by
      push_cast
      ring
    rw [e, e', Eh_eq, Gh_eq] at hc
    push_cast at hc
    generalize G ((1 - f) * ((nthN tX i : ℝ) / 262144 - 2) + f * ((nthN tX (i + 1) : ℝ) / 262144 -
      2)) = y at hc ⊢
    have h' : (0 : ℝ) ≤ 262144 ^ 10 * 3000000000 * (y - endPotential t) := by linarith
    linarith [nonneg_of_mul_nonneg_right h' (by positivity)]

lemma H_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : H x ≤ H y := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hxy, hy⟩
  apply (H_le_iff ⟨hx, hxy.trans hy⟩ (H_mem hy')).mpr
  rwa [G_H hy']

/-- **(E3)** -/
theorem E3 {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ∈ Icc (-2 : ℝ) 1) (h₂ : t₂ ∈ Icc (-2 : ℝ) 1) (h₃ : t₃ ∈ Icc (-2
    : ℝ) 1) (h : t₁ + t₂ + t₃ ≤ 0) :
    H (endPotential t₁) + H (endPotential t₂) + H (endPotential t₃) ≤ 0 := by
  obtain ⟨s₁, m₁, s₂, m₂, l₁, l₂, hs⟩ := raise h₁ h₂ h₃ h
  obtain ⟨i, f, hi, f0, f1, hf, ef⟩ := cell m₁
  obtain ⟨j, g, hj, g0, g1, hg, eg⟩ := cell m₂
  obtain ⟨k, e, hk, e0, e1, he, ee⟩ := cell h₃
  have := pl_sum (X := fun i => (nthN tX i : ℝ) / 262144 - 2) (c := 0) (fun i j k hi hj hk hs => by
    have := ((lat i hi).2 j hj k hk hs).1
    have h' : (nthN tX i : ℝ) + nthN tX j + nthN tX k ≤ 1572864 := by exact_mod_cast this
    change ((nthN tX i : ℝ) / 262144 - 2) + (nthN tX j / 262144 - 2) + (nthN tX k / 262144 - 2) ≤ 0
    linarith) hi hj hk f0 g0 e0 f1 g1 e1 hf hg he (by linarith)
  have a1 := (H_le_iff (G_h_mem m₁) (tX_mem hi f0 f1 hf)).mpr (E3_cell hi f0 f1 hf ef)
  have a2 := (H_le_iff (G_h_mem m₂) (tX_mem hj g0 g1 hg)).mpr (E3_cell hj g0 g1 hg eg)
  have a3 := (H_le_iff (G_h_mem h₃) (tX_mem hk e0 e1 he)).mpr (E3_cell hk e0 e1 he ee)
  have b1 := H_mono (G_h_mem h₁).1 (G_h_mono h₁.1 l₁ m₁.2) (G_h_mem m₁).2
  have b2 := H_mono (G_h_mem h₂).1 (G_h_mono h₂.1 l₂ m₂.2) (G_h_mem m₂).2
  linarith

/-- **(E3), in terms of the values**: `∑ h_end(x_j) ≤ 0` implies `∑ H(x_j) ≤ 0`. -/
theorem E3' {x₁ x₂ x₃ : ℝ} (h₁ : x₁ ∈ Icc (0 : ℝ) 1) (h₂ : x₂ ∈ Icc (0 : ℝ) 1) (h₃ : x₃ ∈ Icc (0 :
    ℝ) 1)
    (h : endInverse x₁ + endInverse x₂ + endInverse x₃ ≤ 0) : H x₁ + H x₂ + H x₃ ≤ 0 := by
  have := E3 (h_end_mem h₁) (h_end_mem h₂) (h_end_mem h₃) h
  rwa [G_h_h_end h₁, G_h_h_end h₂, G_h_h_end h₃] at this

/-! ### (E2): one rectangle -/

lemma eP_gE {a b c d : ℝ} (hab : a + b = 1) (hcd : c + d = 1) (α₀ α₁ α₂ α₃ β₀ β₁ β₂ β₃ : ℤ) {t : ℝ}
    (ht : lV a b c d β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ = 96000000000 * (t + 2)) :
    eP a b c d (gE α₀ α₁ α₂ α₃ β₀ β₁ β₂ β₃) =
      96000000000 ^ 10 * (3000000000 * endPotential t) := by
  have h1 : Rect [[(1 : ℤ)]] 1 := by simp [Rect]
  have h2 : Rect [[eTop]] 1 := by simp [Rect]
  have e1 : eP a b c d [[(1 : ℤ)]] = 1 := by simp [eP, eB]
  have e2 : eP a b c d [[eTop]] = eTop := by simp [eP, eB]
  rw [gE, rect_compV _ _ _ _ _ _ _ _ _ _ _ _ es h1 h2 rfl, e1, e2, hv_es, ← Eh_eq, ← ht]
  congr 1
  rw [lV]
  have h3 : b = 1 - a := by linarith
  have h4 : d = 1 - c := by linarith
  subst h3 h4
  push_cast
  ring

/-- The four coefficients `c0, …, c3` describe the cubic polynomial. -/
lemma cubic {r₀ r₁ E₀ E₁ E₂ E₃ : ℤ} {c d r : ℝ} (hcd : c + d = 1) (hr : r₀ * c + r₁ * d = r) :
    c ^ 3 * (c0 r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) + c ^ 2 * d * (c1 r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) + c * d ^ 2 * (c2
      r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) +
      d ^ 3 * (c3 r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) = E₀ + E₁ * r + E₂ * r ^ 2 + E₃ * r ^ 3 := by
  have h : d = 1 - c := by linarith
  subst h hr
  simp only [c0, c1, c2, c3]
  push_cast
  ring

/-- `G_h` of a function which is linear in `z` and cubic in `r`. -/
lemma eP_gF {a b c d r t : ℝ} (hab : a + b = 1) (hcd : c + d = 1) {r₀ r₁ E₀ E₁ E₂ E₃ F₀ F₁ F₂ F₃ :
    ℤ} (hr : r₀ * c + r₁ * d = r)
    (ht : a * (E₀ + E₁ * r + E₂ * r ^ 2 + E₃ * r ^ 3) + b * (F₀ + F₁ * r + F₂ * r ^ 2 + F₃ * r ^ 3)
      = 96000000000 * (t + 2)) :
    eP a b c d (gF r₀ r₁ E₀ E₁ E₂ E₃ F₀ F₁ F₂ F₃) =
      96000000000 ^ 10 * (3000000000 * endPotential t) := by
  refine eP_gE hab hcd _ _ _ _ _ _ _ _ ?_
  rw [← ht, ← cubic hcd hr, ← cubic hcd hr, lV]
  ring

lemma pos4_sound {r₀ r₁ E₀ E₁ E₂ E₃ : ℤ} (h : pos4 r₀ r₁ E₀ E₁ E₂ E₃ = true) {c d r : ℝ} (hc : 0 ≤
    c) (hd : 0 ≤ d) (hcd : c + d = 1)
    (hr : r₀ * c + r₁ * d = r) : 0 ≤ E₀ + E₁ * r + E₂ * r ^ 2 + E₃ * r ^ 3 := by
  simp only [pos4, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h0' : (0 : ℝ) ≤ (c0 r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ (c1 r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ (c2 r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ (c3 r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) := by exact_mod_cast h3
  rw [← cubic hcd hr]
  positivity

lemma okEll_sound {l₀ l₁ a b : ℤ} (h : okEll l₀ l₁ a b = true) {t f : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (ht : a * (1 - f) + b * f = 80 * (t + 2)) :
    (l₀ + l₁ * (t + 2)) / 1000 ≤ endPotential t - 2 / 3 := by
  have h := chkT_sound (l := 1 - f) (n := 0) (m := f) (by linarith) le_rfl f0 h
  rw [eT_sg, eT_sg, eT_pow, hv_es, hv_xs10, ht, show ((80 : ℤ) : ℝ) = 80 by norm_num, Eh_eq] at h
  push_cast at h
  have h' : (0 : ℝ) ≤ 80 ^ 10 * 3000000000 * (endPotential t - 2 / 3 - (l₀ + l₁ * (t + 2)) / 1000)
    := by linarith
  linarith [nonneg_of_mul_nonneg_right h' (by positivity)]

/-- What has to be found in one slot: a number `e ≤ G_h(t) - 2/3` such that `G_h(t-ρ) + 2G_h(t) ≤
  3G_h(ψ)` for
`ψ = (1 - kρ²)(t - ρ/3) + νe - ρ²/1000 ≥ -2`. -/
def Good (k ν ρ t : ℝ) : Prop :=
  ∃ e, e ≤ endPotential t - 2 / 3 ∧ -2 ≤ (1 - k * ρ ^ 2) * (t - ρ / 3) + ν * e - ρ ^ 2 / 1000 ∧
    endPotential (t - ρ) + 2 * endPotential t ≤
      3 * endPotential ((1 - k * ρ ^ 2) * (t - ρ / 3) + ν * e - ρ ^ 2 / 1000)

lemma okB_sound {s r₀ r₁ K N₀ N₁ N₂ p₀ p₁ l₀ l₁ : ℤ} (hs : s = 0 ∨ s = 1) (h : okB s r₀ r₁ K N₀ N₁
    N₂ p₀ p₁ l₀ l₁ = true) (hr : r₀ < r₁)
    {ρ t : ℝ} (h0 : r₀ ≤ 20 * ρ) (h1 : 20 * ρ ≤ r₁) (h2 : p₀ ≤ 16 * (t - s * ρ + 2)) (h3 : 16 * (t
      - s * ρ + 2) ≤ p₁) :
    Good (K / 1000) ((N₀ + N₁ * ρ + N₂ * ρ ^ 2) / 1000) ρ t := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hp, hl, hp0, hp1, hE⟩ := h
  obtain ⟨a, b, ha, hb, hab, hX⟩ := coord hp h2 h3
  obtain ⟨c, d, hc, hd, hcd, hR⟩ := coord hr h0 h1
  have hs2 : (s : ℝ) ^ 2 = s := by rcases hs with rfl | rfl <;> norm_num
  -- the linear function
  have hell : (l₀ + l₁ * (t + 2)) / 1000 ≤ endPotential t - 2 / 3 := by
    rcases hs with rfl | rfl
    · refine okEll_sound hl hb (by linarith) ?_
      have : a = 1 - b := by linarith
      subst this
      push_cast at hX ⊢
      linear_combination 5 * hX
    · -- 80(t+2) lies between the two ends
      have q0 : ((5 * p₀ + 4 * (1 * r₀) : ℤ) : ℝ) ≤ 80 * (t + 2) := by push_cast at h2 ⊢; linarith
      have q1 : 80 * (t + 2) ≤ ((5 * p₁ + 4 * (1 * r₁) : ℤ) : ℝ) := by push_cast at h3 ⊢; linarith
      obtain ⟨a', b', ha', hb', hab', hX'⟩ := coord (by omega : 5 * p₀ + 4 * (1 * r₀) < 5 * p₁ + 4
        * (1 * r₁)) q0 q1
      refine okEll_sound hl hb' (by linarith) ?_
      have : a' = 1 - b' := by linarith
      subst this
      exact hX'
  refine ⟨(l₀ + l₁ * (t + 2)) / 1000, hell, ?_⟩
  set ψ := (1 - (K : ℝ) / 1000 * ρ ^ 2) * (t - ρ / 3) + (N₀ + N₁ * ρ + N₂ * ρ ^ 2) / 1000 * ((l₀ +
    l₁ * (t + 2)) / 1000) - ρ ^ 2 / 1000
    with hψ
  -- t in terms of a, b
  have hb' : b = 1 - a := by linarith
  have ht : t = (p₀ * a + p₁ * (1 - a)) / 16 + s * ρ - 2 := by
    rw [hb'] at hX
    linarith
  have key : a * ((e0 N₀ p₀ l₀ l₁ : ℤ) + (e1 s N₀ N₁ p₀ l₀ l₁ : ℤ) * (20 * ρ) + (e2 s K N₁ N₂ p₀ l₀
    l₁ : ℤ) * (20 * ρ) ^ 2 +
      (e3 s K N₂ l₁ : ℤ) * (20 * ρ) ^ 3) + b * ((e0 N₀ p₁ l₀ l₁ : ℤ) + (e1 s N₀ N₁ p₁ l₀ l₁ : ℤ) *
        (20 * ρ) +
      (e2 s K N₁ N₂ p₁ l₀ l₁ : ℤ) * (20 * ρ) ^ 2 + (e3 s K N₂ l₁ : ℤ) * (20 * ρ) ^ 3) = 96000000000
        * (ψ + 2) := by
    rw [hψ, ht, hb']
    simp only [e0, e1, e2, e3]
    push_cast
    ring
  constructor
  · have n0 := mul_nonneg ha (pos4_sound hp0 hc hd hcd hR)
    have n1 := mul_nonneg hb (pos4_sound hp1 hc hd hcd hR)
    linarith
  · have P1 := eP_gF hab hcd hR key
    have P2 := eP_gF (t := t - ρ) hab hcd hR (E₀ := 6000000000 * p₀) (E₁ :=
      4800000000 * (s - 1)) (E₂ := 0) (E₃ := 0) (F₀ := 6000000000 * p₁)
      (F₁ := 4800000000 * (s - 1)) (F₂ := 0) (F₃ := 0) (by rw [ht, hb']; push_cast; ring)
    have P3 := eP_gF (t := t) hab hcd hR (E₀ := 6000000000 * p₀) (E₁ := 4800000000 * s) (E₂ :=
      0) (E₃ := 0) (F₀ := 6000000000 * p₁)
      (F₁ := 4800000000 * s) (F₂ := 0) (F₃ := 0) (by rw [ht, hb']; push_cast; ring)
    have h := (chkP_sound ha hb hc hd hE).1
    rw [P1, P2, P3] at h
    push_cast at h
    have h' : (0 : ℝ) ≤ 96000000000 ^ 10 * 3000000000 *
        (3 * endPotential ψ - endPotential (t - ρ) - 2 * endPotential t)
      := by linarith
    linarith [nonneg_of_mul_nonneg_right h' (by positivity)]

/-! ### (E2): the cover -/

lemma okC_sound {s r₀ r₁ K N₀ N₁ N₂ : ℤ} (hs : s = 0 ∨ s = 1) (hr : r₀ < r₁) {ρ t : ℝ} (h0 : r₀ ≤
    20 * ρ) (h1 : 20 * ρ ≤ r₁)
    (l : List (ℤ × ℤ × ℤ)) : ∀ {p b : ℤ}, okC s r₀ r₁ K N₀ N₁ N₂ l p b = true → p ≤ 16 * (t - s * ρ
      + 2) → 16 * (t - s * ρ + 2) ≤ b →
    Good (K / 1000) ((N₀ + N₁ * ρ + N₂ * ρ ^ 2) / 1000) ρ t := by
  induction l with
  | nil => intro p b h; exact absurd h Bool.false_ne_true
  | cons x xs ih =>
    intro p b h hp hb
    rw [okC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases le_total (16 * (t - s * ρ + 2)) x.1 with h' | h'
    · exact okB_sound hs h.1 hr h0 h1 hp h'
    · rcases h.2 with h2 | h2
      · have : (b : ℝ) ≤ x.1 := by exact_mod_cast h2
        exact okB_sound hs h.1 hr h0 h1 hp (by linarith)
      · exact ih h2 h' hb

lemma okI_sound {r₀ r₁ K N₀ N₁ N₂ z q : ℤ} {L R : List (ℤ × ℤ × ℤ)} (h : okI r₀ r₁ K N₀ N₁ N₂ z q L
    R = true) {ρ : ℝ} (h0 : r₀ ≤ 20 * ρ)
    (h1 : 20 * ρ ≤ r₁) : ∃ k ν : ℝ, 0 ≤ k ∧ 0 ≤ ν ∧ ∀ t, -2 ≤ t - ρ → t ≤ 1 → Good k ν ρ t := by
  simp only [okI, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hr, hK, n0, n1, n2, hq, hL, hR⟩ := h
  have hK' : (0 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨K / 1000, (N₀ + N₁ * ρ + N₂ * ρ ^ 2) / 1000, by positivity, ?_, fun t ht0 ht1 => ?_⟩
  · obtain ⟨c, d, hc, hd, hcd, e⟩ := coord hr h0 h1
    have n0' : (0 : ℝ) ≤ 400 * N₀ + 20 * N₁ * r₀ + N₂ * r₀ * r₀ := by exact_mod_cast n0
    have n1' : (0 : ℝ) ≤ 400 * N₀ + 10 * N₁ * (r₀ + r₁) + N₂ * r₀ * r₁ := by exact_mod_cast n1
    have n2' : (0 : ℝ) ≤ 400 * N₀ + 20 * N₁ * r₁ + N₂ * r₁ * r₁ := by exact_mod_cast n2
    have e1 : (N₀ + N₁ * ρ + N₂ * ρ ^ 2 : ℝ) / 1000 = (c ^ 2 * (400 * N₀ + 20 * N₁ * r₀ + N₂ * r₀ *
      r₀) +
        2 * (c * d) * (400 * N₀ + 10 * N₁ * (r₀ + r₁) + N₂ * r₀ * r₁) + d ^ 2 * (400 * N₀ + 20 * N₁
          * r₁ + N₂ * r₁ * r₁)) / 400000 := by
      have hd' : d = 1 - c := by linarith
      have hρ : ρ = (r₀ * c + r₁ * (1 - c)) / 20 := by rw [hd'] at e; linarith
      rw [hρ, hd']
      ring
    rw [e1]
    positivity
  · rcases le_total (16 * (t - ((1 : ℤ) : ℝ) * ρ + 2)) z with h' | h'
    · exact okC_sound (Or.inr rfl) hr h0 h1 L hL (by push_cast; linarith) h'
    · have hq' : (5 * q : ℝ) ≤ 5 * z + 4 * r₀ := by exact_mod_cast hq
      refine okC_sound (Or.inl rfl) hr h0 h1 R hR ?_ (by push_cast; linarith)
      push_cast at h' ⊢
      linarith

/-- `0 ≤ ρ ≤ 6/5`: the same `k`, `ν` for all `t`. -/
lemma good_all {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 6 / 5) : ∃ k ν : ℝ, 0 ≤ k ∧ 0 ≤ ν ∧ ∀ t,
    -2 ≤ t - ρ → t ≤ 1 → Good k ν ρ t := by
  rcases le_total (20 * ρ) 2 with a | a
  · exact okI_sound runB0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (20 * ρ) 4 with b | b
  · exact okI_sound runB1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (20 * ρ) 8 with c | c
  · exact okI_sound runB2 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (20 * ρ) 12 with d | d
  · exact okI_sound runB3 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (20 * ρ) 18 with e | e
  · exact okI_sound runB4 (by push_cast; linarith) (by push_cast; linarith)
  · exact okI_sound runB5 (by push_cast; linarith) (by push_cast; linarith)

/-- `t ≤ 1.83 (G_h(t) - 2/3) + 2/5` -/
lemma rho_bound {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 1) :
    1000 * t ≤ 1830 * (endPotential t - 2 / 3) + 400 := by
  have hR := runR
  rw [Bool.and_eq_true] at hR
  have key : ∀ (a b : ℤ) (f : ℝ), chkT 1830 (-3000000000000) (3000000000 * (2400 - 1220)) 0 (sg 2
    es eTop a b) (sg 2 xs10 0 a b)
      (powT 2 2 2 10) (powT 2 2 2 10) = true → 0 ≤ f → f ≤ 1 → a * (1 - f) + b * f = 2 * (t + 2) →
      1000 * t ≤ 1830 * (endPotential t - 2 / 3) + 400 := by
    intro a b f h f0 f1 e
    have h := chkT_sound (l := 1 - f) (n := 0) (m := f) (by linarith) le_rfl f0 h
    rw [eT_sg, eT_sg, eT_pow, hv_es, hv_xs10, e, show ((2 : ℤ) : ℝ) = 2 by norm_num, Eh_eq] at h
    push_cast at h
    linarith
  obtain ⟨h0, h1⟩ := ht
  rcases le_total (2 * (t + 2)) 3 with h | h
  · exact key 0 3 (2 * (t + 2) / 3) hR.1 (by linarith) (by linarith) (by push_cast; ring)
  · exact key 3 6 ((2 * (t + 2) - 3) / 3) hR.2 (by linarith) (by linarith) (by push_cast; ring)

/-- **(E2) with a margin, and with an error term `E`.**  Let `t₁ + t₂ + t₃ = ρ + E` with `ρ,
  E ≥ 0`, and `∑ G_h(t_j) ≤ 2`.  Then
`∑_j h_end((G_h(t_j - ρ) + 2G_h(t_j))/3) ≤ E - 3ρ²/1000`.  The error is not amplified. -/
theorem E2_margin {t₁ t₂ t₃ ρ E : ℝ} (h₁ : t₁ ∈ Icc (-2 : ℝ) 1) (h₂ : t₂ ∈ Icc (-2 : ℝ) 1) (h₃ : t₃
    ∈ Icc (-2 : ℝ) 1)
    (hρ : t₁ + t₂ + t₃ = ρ + E) (h0 : 0 ≤ ρ) (hE : 0 ≤ E) (l₁ : -2 ≤ t₁ - ρ) (l₂ : -2 ≤ t₂ - ρ) (l₃
      : -2 ≤ t₃ - ρ)
    (h : endPotential t₁ + endPotential t₂ + endPotential t₃ ≤ 2) :
    endInverse ((endPotential (t₁ - ρ) + 2 * endPotential t₁) / 3) +
      endInverse ((endPotential (t₂ - ρ) + 2 * endPotential t₂) / 3) + endInverse ((endPotential
      (t₃ - ρ) + 2 * endPotential t₃) / 3) ≤
      E - 3 * ρ ^ 2 / 1000 := by
  have h1 : ρ ≤ 6 / 5 := by linarith [rho_bound h₁, rho_bound h₂, rho_bound h₃]
  obtain ⟨k, ν, hk, hν, hg⟩ := good_all h0 h1
  have slot : ∀ {t : ℝ}, t ∈ Icc (-2 : ℝ) 1 → -2 ≤ t - ρ →
      endInverse ((endPotential (t - ρ) + 2 * endPotential t) / 3) ≤
        (1 - k * ρ ^ 2) * (t - ρ / 3) + ν * (endPotential t - 2 / 3) - ρ ^ 2 / 1000 := by
    intro t ht ht'
    obtain ⟨e, he, hψ, hG⟩ := hg t ht' ht.2
    have m1 := G_h_mem (s := t - ρ) ⟨ht', by linarith [ht.2]⟩
    have m2 := G_h_mem ht
    have hy : (endPotential (t - ρ) + 2 * endPotential t) / 3 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [m1.1, m2.1],
      by linarith [m1.2, m2.2]⟩
    have h2 := mul_le_mul_of_nonneg_left he hν
    refine le_trans ?_ (sub_le_sub_right (add_le_add_right h2 ((1 - k * ρ ^ 2) * (t - ρ / 3))) (ρ ^
      2 / 1000))
    rcases le_total ((1 - k * ρ ^ 2) * (t - ρ / 3) + ν * e - ρ ^ 2 / 1000) 1 with h3 | h3
    · exact (h_end_le_iff hy ⟨hψ, h3⟩).mpr (by linarith)
    · exact (h_end_mem hy).2.trans h3
  have s₁ := slot h₁ l₁
  have s₂ := slot h₂ l₂
  have s₃ := slot h₃ l₃
  have e : (1 - k * ρ ^ 2) * (t₁ - ρ / 3) + (1 - k * ρ ^ 2) * (t₂ - ρ / 3) + (1 - k * ρ ^ 2) * (t₃
    - ρ / 3) = E - k * ρ ^ 2 * E := by
    linear_combination (1 - k * ρ ^ 2) * hρ
  have e' : 0 ≤ k * ρ ^ 2 * E := by positivity
  have hf := mul_nonpos_of_nonneg_of_nonpos hν
    (by linarith : endPotential t₁ + endPotential t₂ + endPotential t₃ - 2 ≤ 0)
  linarith

/-- **(E2)** -/
theorem E2 {t₁ t₂ t₃ ρ : ℝ} (h₁ : t₁ ∈ Icc (-2 : ℝ) 1) (h₂ : t₂ ∈ Icc (-2 : ℝ) 1) (h₃ : t₃ ∈ Icc
    (-2 : ℝ) 1) (hρ : ρ = t₁ + t₂ + t₃)
    (h0 : 0 < ρ) (h : endPotential t₁ + endPotential t₂ + endPotential t₃ ≤ 2) :
    endInverse ((endPotential (t₁ - ρ) + 2 * endPotential t₁) / 3) +
      endInverse ((endPotential (t₂ - ρ) + 2 * endPotential t₂) / 3) + endInverse ((endPotential
      (t₃ - ρ) + 2 * endPotential t₃) / 3) ≤ 0 := by
  have := E2_margin h₁ h₂ h₃ (E := 0) (by linarith) h0.le le_rfl (by linarith [h₂.2,
    h₃.2]) (by linarith [h₁.2, h₃.2])
    (by linarith [h₁.2, h₂.2]) h
  nlinarith [sq_nonneg ρ]

end UniformEMC
