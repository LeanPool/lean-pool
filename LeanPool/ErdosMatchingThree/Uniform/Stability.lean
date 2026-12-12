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

public import LeanPool.ErdosMatchingThree.Uniform.Functions
public import Mathlib.Analysis.Convex.Deriv

/-!
Stability.lean — Proposition 3.1 (statement S′): quantitative stability at the 2-star,
    for functions.

  g : 2^[m+2] → [0, 1] shifted increasing, (g, g, g) H-dependent.  Let g₁₂, g₁, g₂,
    d be the means of g(S) given S ∩ {1, 2} = {1,2}, {1}, {2}, ∅,
  and u = 2 - g₁ - g₂.  Then E g = (g₁₂ + 2g₁ + 2g₂ + 4d)/9, and

  * `stability_S'`     (a) u ≤ 3/20 ⟹ d ≤ u/5;      (b) u ≥ 3/20 ⟹ E g ≤ 5/9 - 1/1250
  * `stability_cor`    E g ≥ 5/9 - θ, θ < 1/1250  ⟹  d ≤ (3/2) θ

  (a) uses the functional induction (`lemma1_fun`) for the three functions g(· ∪ {1}), g(· ∪ {2}),
    g on the other m points.  (b) uses `lemma1_fun` for the two halves of g.
-/

@[expose] public section

open Set

namespace UniformEMC

open MatchingCertificate

/-! ### G is concave on [0, 1] -/

/-- The second derivative `3·10⁶ G''`, as a function of `x = s + 2`. -/
def gdd (x : ℝ) : ℝ := -296800 * x ^ 6 + 2577120 * x ^ 5 - 7760430 * x ^ 4 + 9182480 * x ^ 3 -
    3810996 * x ^ 2 + 1120410 * x + 235358

lemma gdd_nonpos {x : ℝ} (h2 : 2 ≤ x) (h3 : x ≤ 3) : gdd x ≤ 0 := by
  have h := chkT_sound (l := 3 - x) (n := 0) (m := x - 2) (by linarith) le_rfl (by linarith) runConc
  have e1 := (tri_comp (l := 3 - x) (n := 0) (m := x - 2) 16 24 24 8 8 8
    [-296800, 2577120, -7760430, 9182480, -3810996, 1120410, 235358] (k := 0) (P := [[1]]) (T :=
      [[0]]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).2
  rw [e1] at h
  have e3 : hv (((16 : ℤ) : ℝ) * (3 - x) + ((24 : ℤ) : ℝ) * (x - 2) + ((24 : ℤ) : ℝ) * 0)
      (((8 : ℤ) : ℝ) * (3 - x) + ((8 : ℤ) : ℝ) * (x - 2) + ((8 : ℤ) : ℝ) * 0)
      [-296800, 2577120, -7760430, 9182480, -3810996, 1120410, 235358]
      (eT (3 - x) 0 (x - 2) [[1]]) (eT (3 - x) 0 (x - 2) [[0]]) = 8 ^ 7 * gdd x := by
    simp only [hv, gdd, eT, eB, List.length_nil, pow_zero]
    push_cast
    ring
  rw [e3] at h
  push_cast at h
  linarith

lemma hasDerivAt_gd (x : ℝ) : HasDerivAt gd (gdd x) x := by
  have := (((((((hasDerivAt_pow 7 x).const_mul (-42400)).add ((hasDerivAt_pow 6 x).const_mul
    429520)).add
    ((hasDerivAt_pow 5 x).const_mul (-1552086))).add ((hasDerivAt_pow 4 x).const_mul 2295620)).add
    ((hasDerivAt_pow 3 x).const_mul (-1270332))).add ((hasDerivAt_pow 2 x).const_mul 560205)).add
    ((hasDerivAt_pow 1 x).const_mul 235358)
  refine ((this.add_const 71188).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y => ?_)
  · simp only [gdd]
    push_cast
    ring
  · simp only [gd, Pi.add_apply]
    ring

lemma G_concave : ConcaveOn ℝ (Icc 0 1) G := by
  have anti : AntitoneOn gd (Icc 2 3) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x _ => (hasDerivAt_gd
      x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_gd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_gd x).deriv]
    exact gdd_nonpos hx.1.le hx.2.le
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) continuous_G.continuousOn
    (fun s _ => (hasDerivAt_G s).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro s hs t ht hst
  rw [(hasDerivAt_G s).deriv, (hasDerivAt_G t).deriv]
  exact div_le_div_of_nonneg_right (anti ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith
    [ht.1], by linarith [ht.2]⟩ (by linarith))
    (by norm_num)

lemma G_midpoint {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : G a + G b ≤ 2 * G
    ((a + b) / 2) := by
  have h := G_concave.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by
    norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring] at h
  linarith

/-! ### (a) The tip -/

/-- A function with mean `x ≥ 17/20` has `Y ≥ 1 - λ(1-x)`, `λ = 1 + 3w/2`. -/
lemma Y_ge_top {a b : ℝ} (h : St a b) (hx : 17 / 20 ≤ (a + 2 * b) / 3) : 1 - 20303 / 20000 * (1 -
    (a + 2 * b) / 3) ≤ Y a b := by
  obtain ⟨h0, h1, h2⟩ := h
  refine le_min ?_ (le_min ?_ ?_)
  · unfold Y₀; linarith
  · unfold Y₁; linarith
  · unfold Y₂; linarith

/-- A function with mean `≥ v`, `v ≤ 1/30`, has `Y ≥ κ v`, `κ = 1 - 3w`. -/
lemma Y_ge_bot {a b v : ℝ} (h : St a b) (hv : v ≤ 1 / 30) (hx : v ≤ (a + 2 * b) / 3) : 9697 / 10000
    * v ≤ Y a b := by
  obtain ⟨h0, h1, h2⟩ := h
  refine le_min ?_ (le_min ?_ ?_)
  · unfold Y₀; linarith
  · unfold Y₁; linarith
  · unfold Y₂; linarith

/-- `101515 G(-2+2t) ≤ 38788 (1 - G(1-t))` for `0 ≤ t ≤ 17/64`. -/
lemma tip {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 17 / 64) : 101515 * G (-2 + 2 * t) ≤ 38788 * (1 - G (1 -
    t)) := by
  have h := chkL_sound runTip (t := 64 / 17 * t) (u₀ := -2 + 2 * t) (u₁ :=
    1 - t) (by linarith) (by linarith) (by push_cast; ring)
    (by push_cast; ring)
  push_cast at h
  linarith

variable {m : ℕ}

/-- The three functions `g(· ∪ {1})`, `g(· ∪ {2})`, `g` on the remaining points are H-dependent. -/
lemma HDep.three {g : Finset (Fin (m + 2)) → ℝ} (h : HDep g g g) : HDep (dl (lk g)) (lk (dl g)) (dl
    (dl g)) :=
  fun _ _ _ d₁ d₂ d₃ => h _ _ _ (disjoint_insert_map_succ (disjoint_insert_map_succ d₁.symm).symm)
    (disjoint_insert_map_succ (disjoint_map_succ d₂)) (disjoint_map_succ (disjoint_insert_map_succ
      d₃))

theorem stability_a {g : Finset (Fin (m + 2)) → ℝ} (h01 : Unit01 g) (hs : SI g) (h : HDep g g g)
    (hu : 2 - Ex (dl (lk g)) - Ex (lk (dl g)) ≤ 3 / 20) : Ex (dl (dl g)) ≤ (2 - Ex (dl (lk g)) - Ex
      (lk (dl g))) / 5 := by
  by_contra hcon
  rw [not_le] at hcon
  have hp := lemma1_fun _ _ _ h01.lk.dl h01.dl.lk h01.dl.dl hs.lk.dl hs.dl.lk hs.dl.dl h.three
  have p1 := h01.lk.dl.Ex_le_one
  have q1 := h01.dl.lk.Ex_le_one
  have sp := state_mem h01.lk.dl hs.lk.dl
  have sq := state_mem h01.dl.lk hs.dl.lk
  have sz := state_mem h01.dl.dl hs.dl.dl
  have ep := Ex_eq_state (dl (lk g))
  have eq := Ex_eq_state (lk (dl g))
  have ez := Ex_eq_state (dl (dl g))
  set P := Ex (dl (lk g))
  set Q := Ex (lk (dl g))
  set d := Ex (dl (dl g))
  -- the three potentials
  have yp := Y_ge_top sp (by rw [← ep]; linarith)
  have yq := Y_ge_top sq (by rw [← eq]; linarith)
  rw [← ep, ← G_Ψ sp] at yp
  rw [← eq, ← G_Ψ sq] at yq
  obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v, (2 - P - Q) / 5 < v ∧ v ≤ 1 / 30 ∧ v ≤ d :=
    ⟨min (1 / 30) d, lt_min (by linarith) hcon, min_le_left _ _, min_le_right _ _⟩
  have yz := Y_ge_bot sz hv2 (by rw [← ez]; exact hv3)
  rw [← G_Ψ sz] at yz
  have mp := Ψ_mem sp
  have mq := Ψ_mem sq
  have mz := Ψ_mem sz
  change pot (dl (lk g)) + pot (lk (dl g)) + pot (dl (dl g)) ≤ 0 at hp
  unfold pot at hp
  set a := Ψ (stA (dl (lk g))) (stB (dl (lk g)))
  set b := Ψ (stA (lk (dl g))) (stB (lk (dl g)))
  set c := Ψ (stA (dl (dl g))) (stB (dl (dl g)))
  -- a, b ≥ 0
  have pos : ∀ x ∈ Icc (-2 : ℝ) 1, 4 / 5 ≤ G x → 0 ≤ x := by
    intro x hx hG
    by_contra hneg
    have := G_mono hx.1 (not_le.mp hneg).le (by norm_num : (0 : ℝ) ≤ 1)
    rw [G_zero] at this
    linarith
  have a0 := pos a mp (by linarith)
  have b0 := pos b mq (by linarith)
  -- t = 1 - (a + b)/2
  obtain ⟨t, ht⟩ : ∃ t, (a + b) / 2 = 1 - t := ⟨1 - (a + b) / 2, by ring⟩
  have t0 : 0 ≤ t := by linarith [mp.2, mq.2]
  have mid := G_midpoint ⟨a0, mp.2⟩ ⟨b0, mq.2⟩
  rw [ht] at mid
  have t1 : t ≤ 17 / 64 := by
    by_contra hc
    have h1 := G_mono (by linarith : -2 ≤ 1 - t) (by linarith : 1 - t ≤ 47 / 64) (by norm_num)
    have h2 : G (47 / 64) < 1 - 3 / 40 * (20303 / 20000) := by norm_num [G, Gh]
    linarith
  have h1 := tip t0 t1
  have h2 := G_mono mz.1 (by linarith : c ≤ -2 + 2 * t) (by linarith)
  linarith

/-! ### (b) Away from the 2-star -/

/-- One of the bounds at the root: `A G(2x) + B G(-x) + K ≤ 5/9 - 1/1250`. -/
lemma chkRt_sound {A B K i j : ℤ} (h : chkRt A B K i j = true) (hij : i < j) {x : ℝ} (h0 : (i : ℝ)
    ≤ 64 * x) (h1 : 64 * x ≤ j) :
    (A : ℝ) * 3000000 * G (2 * x) + B * 3000000 * G (-x) + K ≤ 499280000000 := by
  have hd : (0 : ℝ) < j - i := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  have h := chkL_sound h (t := (64 * x - i) / (j - i)) (u₀ := -x) (u₁ :=
    2 * x) (div_nonneg (by linarith) hd.le)
    ((div_le_one hd).mpr (by linarith)) (by push_cast; field_simp; ring) (by
      push_cast
      field_simp
      ring)
  push_cast at h
  linarith

/-- One kind of halves: the linear bound and the check give the claim for every `s ≤ 0`. -/
lemma root_kind {A B K : ℤ} (hB : 0 ≤ B) (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → (A : ℝ) * 3000000 * G (2
    * x) + B * 3000000 * G (-x) + K ≤
    499280000000) {s E : ℝ} (hs2 : -2 ≤ s) (hs : s ≤ 0)
    (hE : 900000000000 * E ≤ A * 3000000 * G (min 1 (-(2 * s))) + B * 3000000 * G s + K) : E ≤ 5 /
      9 - 1 / 1250 := by
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  rcases le_total (-1 / 2) s with h1 | h1
  · have h2 := h (-s) (by linarith) (by linarith)
    rw [min_eq_right (by linarith)] at hE
    rw [neg_neg, show 2 * -s = -(2 * s) by ring] at h2
    linarith
  · have h2 := h (1 / 2) (by norm_num) le_rfl
    rw [min_eq_left (by linarith)] at hE
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at h2
    have h3 := mul_le_mul_of_nonneg_left (G_mono hs2 h1 (by norm_num)) (by positivity : (0 : ℝ) ≤ B
      * 3000000)
    linarith

theorem stability_b {g : Finset (Fin (m + 2)) → ℝ} (h01 : Unit01 g) (hs : SI g) (h : HDep g g g)
    (hu : 3 / 20 ≤ 2 - Ex (dl (lk g)) - Ex (lk (dl g))) : Ex g ≤ 5 / 9 - 1 / 1250 := by
  have l0 := lemma1_fun _ _ _ h01.dl h01.dl h01.dl hs.dl hs.dl hs.dl h.del
  have l1 := lemma1_fun _ _ _ h01.lk h01.dl h01.dl hs.lk hs.dl hs.dl h.sec
  have hC := state_chain h01 hs
  have m₁ := Ψ_mem hC.link
  have m₀ := Ψ_mem hC.del
  have e0 : Ex g = ((stA (lk g) + 2 * stB (lk g)) / 3 + 2 * ((stA (dl g) + 2 * stB (dl g)) / 3)) /
    3 := by
    rw [Ex_succ g, Ex_eq_state (lk g), Ex_eq_state (dl g)]
  have hu' : 3 / 20 ≤ 2 - stB (lk g) - stA (dl g) := hu
  rw [e0]
  have y0 := (G_Ψ hC.del).ge
  have y1 : Y (stA (lk g)) (stB (lk g)) ≤ G (min 1 (-(2 * pot (dl g)))) := by
    refine (Ψ_le_iff hC.link ⟨le_min (by norm_num) ?_, min_le_left _ _⟩).mp (le_min m₁.2 ?_)
    · linarith
    · change pot (lk g) ≤ _
      linarith
  have s0 : pot (dl g) ≤ 0 := by linarith
  have s2 : -2 ≤ pot (dl g) := m₀.1
  change Y (stA (dl g)) (stB (dl g)) ≤ G (pot (dl g)) at y0
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  generalize stA (lk g) = a₁ at *
  generalize stB (lk g) = b₁ at *
  generalize stA (dl g) = a₀ at *
  generalize stB (dl g) = b₀ at *
  generalize pot (dl g) = s at *
  have hR := runRoot
  simp only [Bool.and_eq_true, and_assoc] at hR
  obtain ⟨r0, r0', r1, r2, r3, r4⟩ := hR
  rcases Y_cases a₁ b₁ with e1 | ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases Y_cases a₀ b₀ with e0 | ⟨e0,
    f0⟩ | ⟨e0, f0⟩ <;>
    rw [e1] at y1 <;> rw [e0] at y0 <;> simp only [Y₀, Y₁, Y₂] at *
  · refine root_kind (A := 102918) (B := 197015) (K := 201000000) (by norm_num) (fun x x0 x1 =>
    ?_) s2 s0 ?_
    · rcases le_total (64 * x) 11 with hx | hx
      · exact chkRt_sound r0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
      · exact chkRt_sound r0' (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    · push_cast; linarith
  · refine root_kind (A := 103124) (B := 116591) (K := 84209485415) (by norm_num)
      (fun x x0 x1 => chkRt_sound r1 (by norm_num) (by push_cast; linarith) (by
        push_cast
        linarith)) s2 s0 ?_
    push_cast; linarith
  · refine root_kind (A := 123203) (B := 140204) (K := -1260556000) (by norm_num)
      (fun x x0 x1 => chkRt_sound r2 (by norm_num) (by push_cast; linarith) (by
        push_cast
        linarith)) s2 s0 ?_
    push_cast; linarith
  · refine root_kind (A := 60906) (B := 197015) (K := 48491795800) (by norm_num)
      (fun x x0 x1 => chkRt_sound r3 (by norm_num) (by push_cast; linarith) (by
        push_cast
        linarith)) s2 s0 ?_
    push_cast; linarith
  · exfalso; linarith
  · exfalso; linarith
  · refine root_kind (A := 107526) (B := 164409) (K := -965592000) (by norm_num)
      (fun x x0 x1 => chkRt_sound r4 (by norm_num) (by push_cast; linarith) (by
        push_cast
        linarith)) s2 s0 ?_
    push_cast; linarith
  · exfalso; linarith
  · exfalso; linarith

/-! ### The theorem -/

/-- **Proposition 3.1(b) (S′): quantitative stability at the 2-star, for functions.**  Let `g :
  2^[m+2] → [0, 1]` be shifted increasing and
`(g, g, g)` H-dependent.  Put `g₁ = E[g(S) | S ∩ {1,2} = {1}]`, `g₂ = E[g(S) | S ∩ {1,2} = {2}]`,
    `d = E[g(S) | S ∩ {1,2} = ∅]` and
`u = 2 - g₁ - g₂`.  Then
(a) `u ≤ 3/20` implies `d ≤ u/5`  (`c₁ = 1/5`, `η₀ = 3/20`);
(b) `u ≥ 3/20` implies `E g ≤ 5/9 - 1/1250`  (`δ₀ = 8·10⁻⁴`). -/
theorem stability_S' {g : Finset (Fin (m + 2)) → ℝ} (h01 : ∀ S, 0 ≤ g S ∧ g S ≤ 1) (hs : SI g) (h :
    HDep g g g) :
    (2 - Ex (dl (lk g)) - Ex (lk (dl g)) ≤ 3 / 20 → Ex (dl (dl g)) ≤ 1 / 5 * (2 - Ex (dl (lk g)) -
      Ex (lk (dl g)))) ∧
      (3 / 20 ≤ 2 - Ex (dl (lk g)) - Ex (lk (dl g)) → Ex g ≤ 5 / 9 - 1 / 1250) :=
  ⟨fun hu => (stability_a h01 hs h hu).trans (by linarith), stability_b h01 hs h⟩

/-- `E g` in terms of the four conditional means. -/
lemma Ex_four (g : Finset (Fin (m + 2)) → ℝ) :
    Ex g = (Ex (lk (lk g)) + 2 * Ex (dl (lk g)) + 2 * Ex (lk (dl g)) + 4 * Ex (dl (dl g))) / 9 := by
  rw [Ex_succ g, Ex_succ (lk g), Ex_succ (dl g)]
  ring

/-- **Corollary.**  `E g ≥ 5/9 - θ` with `θ < 1/1250` implies `d ≤ (3/2) θ`. -/
theorem stability_cor {g : Finset (Fin (m + 2)) → ℝ} (h01 : ∀ S, 0 ≤ g S ∧ g S ≤ 1) (hs : SI g) (h
    : HDep g g g) {θ : ℝ}
    (hθ : θ < 1 / 1250) (hE : 5 / 9 - θ ≤ Ex g) : Ex (dl (dl g)) ≤ 3 / 2 * θ := by
  obtain ⟨ha, hb⟩ := stability_S' h01 hs h
  have h1 : 2 - Ex (dl (lk g)) - Ex (lk (dl g)) ≤ 3 / 20 := by
    by_contra hc
    linarith [hb (not_le.mp hc).le]
  have h2 := ha h1
  have h3 : Ex (lk (lk g)) ≤ 1 := Unit01.Ex_le_one (g := lk (lk g)) fun S => h01 _
  rw [Ex_four] at hE
  linarith

end UniformEMC
