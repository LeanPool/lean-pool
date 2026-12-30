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

public import LeanPool.ErdosMatchingThree.Uniform.SliceMean
public import LeanPool.ErdosMatchingThree.Uniform.EndPotential
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
SliceEnd.lean — the End Lemma on SLICES.  It replaces the Brownian bridge,
    the local limit theorem and the Ehrhard–Borell inequality in the
  proof of Theorem U2.

  f₁, f₂, f₃ are functions on the subsets of [N], k₁ + k₂ + k₃ = N - c with c ∈ {1, 2, 3},
    and ∑ h_end(f_j(Z_j)) ≤ 0 for pairwise disjoint Z_j with
  #Z_j = k_j.  Claim (`slice_end`):  ∑ h_end(mean of f_j over the k_j-sets) ≤ 1500/N₀ + small,
    if the f_j are shifted and do not see the
  positions of points among the first N₀ ones.

  Proof: remove the last point.  The weights are p_j = k_j/(N+1) instead of 1/3.
  * Equal errors are not amplified by (E2) (`E2_margin`).
  * ∑ p_j = 1 - c/(N+1) costs ρc/(N+1), and |p_j - 1/3| costs C|p_j - 1/3|ρ² (`weights`).  The
    margin 3ρ²/1000 pays for both, up to O(1/N²).
  * If some k_j is much smaller than N/3, then f_j = 0 by hypothesis (`Typ`).  This hypothesis is
    removed at the end: it fails with
    exponentially small probability (`Av_tail`).
-/

@[expose] public section

open Finset

namespace UniformEMC

open MatchingCertificate

/-! ### The weights -/

lemma ed_ge {x : ℝ} (h0 : 0 ≤ x) (h3 : x ≤ 3) : 7500000 ≤ ed x := by
  have hR := runGh
  rw [Bool.and_eq_true] at hR
  have key : ∀ (a b : ℤ) (f : ℝ), chk2 1 (-7500000) (comp a b b (qpows 8 8 8 ds [[1]]) [[0]]) (powT
    8 8 8 10) = true → 0 ≤ f → f ≤ 1 →
      a * (1 - f) + b * f = 8 * x → 7500000 ≤ ed x := by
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

/-- The mean value theorem for `G_h`, without an assumption on the order of the two points. -/
lemma G_h_mvt {l u a b : ℝ} (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u) :
    ∃ c ∈ Set.Icc l u, endPotential b - endPotential a = ed (c + 2) / 3000000000 * (b - a) := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope endPotential
      (fun t => ed (t + 2) / 3000000000) h
      continuous_G_h.continuousOn fun t _ => hasDerivAt_G_h t
    refine ⟨c, ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩, ?_⟩
    rw [e, div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  · exact ⟨a, ha, by rw [h]; ring⟩
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope endPotential
      (fun t => ed (t + 2) / 3000000000) h
      continuous_G_h.continuousOn fun t _ => hasDerivAt_G_h t
    refine ⟨c, ⟨hb.1.trans hc.1.le, hc.2.le.trans ha.2⟩, ?_⟩
    have h' : a - b ≠ 0 := (sub_pos.mpr h).ne'
    rw [e]
    field_simp
    ring

/-- `h_end` is Lipschitz with constant 400. -/
lemma h_end_lip {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (h : x ≤ y) :
    endInverse y ≤ endInverse x + 400 * (y - x) := by
  obtain ⟨c, hc, e⟩ := G_h_mvt (h_end_mem hx) (h_end_mem hy)
  rw [G_h_h_end hx, G_h_h_end hy] at e
  have h1 := ed_ge (x := c + 2) (by linarith [hc.1]) (by linarith [hc.2])
  have h2 : 0 ≤ endInverse y - endInverse x := sub_nonneg.mpr (h_end_mono hx.1 h hy.2)
  have h3 : 1 / 400 ≤ ed (c + 2) / 3000000000 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 h2]

/-- The density is Lipschitz on `[0, 3]`. -/
lemma ed_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.Icc (0 : ℝ) 3, ∀ y ∈ Set.Icc (0 : ℝ) 3,
    |ed x - ed y| ≤ L * |x - y| := by
  have hd : Differentiable ℝ ed := by unfold ed; fun_prop
  have hc : Continuous (deriv ed) := by
    have : ContDiff ℝ 1 ed := by unfold ed; fun_prop
    exact this.continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 3)
    hc.continuousOn
  refine ⟨L, (norm_nonneg _).trans (hL 0 ⟨le_rfl, by norm_num⟩), fun x hx y hy => ?_⟩
  have := (convex_Icc (0 : ℝ) 3).norm_image_sub_le_of_norm_deriv_le (fun z _ => hd z) hL hy hx
  simpa only [Real.norm_eq_abs] using this

/-- **Weights `p = 1/3 + δ` instead of `1/3`**: the first-order effect is `-δρ`,
  and the error is `O(|δ| ρ²)`. -/
theorem weights : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ρ δ : ℝ, -2 ≤ t - ρ → t ≤ 1 → 0 ≤ ρ → 0 ≤ 1 / 3 + δ → 1 / 3
    + δ ≤ 1 →
    endInverse ((1 / 3 + δ) * endPotential (t - ρ) + (1 - (1 / 3 + δ)) * endPotential t) ≤
      endInverse ((endPotential (t - ρ) + 2 * endPotential
      t) / 3) - δ * ρ + C * |δ| * ρ ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := ed_lip
  refine ⟨L / 7500000, by positivity, fun t ρ δ h0 h1 hρ p0 p1 => ?_⟩
  have m0 : t - ρ ∈ Set.Icc (-2 : ℝ) 1 := ⟨h0, by linarith⟩
  have m1 : t ∈ Set.Icc (-2 : ℝ) 1 := ⟨by linarith, h1⟩
  have g0 := G_h_mem m0
  have g1 := G_h_mem m1
  have hG := G_h_mono h0 (by linarith : t - ρ ≤ t) h1
  -- both values lie between `endPotential(t-ρ)` and `endPotential(t)`
  have mem : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      p * endPotential (t - ρ) + (1 - p) * endPotential t ∈ Set.Icc (0 : ℝ) 1 ∧
      endInverse (p * endPotential (t - ρ) + (1 - p) * endPotential t) ∈ Set.Icc (t - ρ) t := by
    intro p hp0 hp1
    have e0 : endPotential (t - ρ) ≤ p * endPotential (t - ρ) + (1 - p) * endPotential t := by
      nlinarith
    have e1 : p * endPotential (t - ρ) + (1 - p) * endPotential t ≤ endPotential t := by nlinarith
    have hm : p * endPotential (t - ρ) + (1 - p) * endPotential t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨g0.1.trans e0,
      e1.trans g1.2⟩
    refine ⟨hm, ?_, (h_end_le_iff hm m1).mpr e1⟩
    have := h_end_mono g0.1 e0 hm.2
    rwa [h_end_G_h m0] at this
  obtain ⟨a1, a2⟩ := mem p0 p1
  obtain ⟨b1, b2⟩ := mem (p := 1 / 3) (by norm_num) (by norm_num)
  rw [show (endPotential (t - ρ) + 2 * endPotential t) / 3 =
    1 / 3 * endPotential (t - ρ) + (1 - 1 / 3) * endPotential t by ring]
  obtain ⟨ξ, hξ, e1⟩ := G_h_mvt b2 a2
  obtain ⟨ζ, hζ, e2⟩ := G_h_mvt (l := t - ρ) (u := t) (a := t - ρ) (b := t) ⟨le_rfl,
    by linarith⟩ ⟨by linarith, le_rfl⟩
  rw [G_h_h_end a1, G_h_h_end b1] at e1
  set z := endInverse ((1 / 3 + δ) * endPotential (t - ρ) + (1 - (1 / 3 + δ)) * endPotential t)
  set z₀ := endInverse (1 / 3 * endPotential (t - ρ) + (1 - 1 / 3) * endPotential t)
  have e3 : ed (ξ + 2) * (z - z₀ + δ * ρ) = δ * ρ * (ed (ξ + 2) - ed (ζ + 2)) := by
    linear_combination (-3000000000) * e1 - 3000000000 * δ * e2
  have hd := hL (ξ + 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ (ζ + 2) ⟨by linarith [hζ.1],
    by linarith [hζ.2]⟩
  have hd' : |ξ + 2 - (ζ + 2)| ≤ ρ := by
    rw [abs_le]
    constructor <;> linarith [hξ.1, hξ.2, hζ.1, hζ.2]
  have hg := ed_ge (x := ξ + 2) (by linarith [hξ.1]) (by linarith [hξ.2])
  have e4 : ed (ξ + 2) * (z - z₀ + δ * ρ) ≤ L * |δ| * ρ ^ 2 := by
    rw [e3]
    calc δ * ρ * (ed (ξ + 2) - ed (ζ + 2)) ≤ |δ * ρ * (ed (ξ + 2) - ed (ζ + 2))| := le_abs_self _
      _ = |δ| * ρ * |ed (ξ + 2) - ed (ζ + 2)| := by rw [abs_mul, abs_mul, abs_of_nonneg hρ]
      _ ≤ |δ| * ρ * (L * ρ) := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hd'
        hL0)) (by positivity)
      _ = L * |δ| * ρ ^ 2 := by ring
  have e5 : z - z₀ + δ * ρ ≤ L / 7500000 * |δ| * ρ ^ 2 := by
    rcases le_total (z - z₀ + δ * ρ) 0 with h | h
    · exact h.trans (by positivity)
    · have := (mul_le_mul_of_nonneg_right hg h).trans e4
      rw [show L / 7500000 * |δ| * ρ ^ 2 = L * |δ| * ρ ^ 2 / 7500000 by ring,
        le_div_iff₀ (by norm_num)]
      linarith
  linarith

/-! ### The hypotheses -/

variable {N : ℕ}

/-- The value does not drop if a point is replaced by a smaller one. -/
def ShI (f : Finset (Fin N) → ℝ) : Prop := ∀ (Z : Finset (Fin N)) (i j : Fin N),
    i < j → j ∈ Z → i ∉ Z → f Z ≤ f (insert i (Z.erase j))

/-- `f` does not see the positions of the points of a set among the first `N₀` points. -/
def Blind (N₀ : ℕ) (f : Finset (Fin N) → ℝ) : Prop := ∀ Z Z' : Finset (Fin N),
    #Z = #Z' → (∀ i : Fin N, N₀ ≤ i.val → (i ∈ Z ↔ i ∈ Z')) → f Z = f Z'

/-- `Z` has at least `κM` points among the first `M` ones, for all `M ≥ N₀`. -/
def TypSet (κ : ℝ) (N₀ : ℕ) (Z : Finset (Fin N)) : Prop := ∀ M, N₀ ≤ M → M ≤ N → κ * M ≤ #(Z.filter
    fun i => i.val < M)

/-- `∑ h_end(f_j(Z_j)) ≤ 0` for pairwise disjoint sets of sizes `k₁, k₂, k₃`. -/
def SliceDep (k₁ k₂ k₃ : ℕ) (f₁ f₂ f₃ : Finset (Fin N) → ℝ) : Prop :=
  ∀ Z₁ Z₂ Z₃ : Finset (Fin N), Disjoint Z₁ Z₂ → Disjoint Z₁ Z₃ → Disjoint Z₂ Z₃ → #Z₁ = k₁ → #Z₂ =
    k₂ → #Z₃ = k₃ →
    endInverse (f₁ Z₁) + endInverse (f₂ Z₂) + endInverse (f₃ Z₃) ≤ 0

/-- What is required of each function. -/
structure Adm (κ : ℝ) (N₀ : ℕ) (f : Finset (Fin N) → ℝ) : Prop where
  unit : Unit01 f
  shift : ShI f
  blind : Blind N₀ f
  typ : ∀ Z, ¬ TypSet κ N₀ Z → f Z = 0

lemma filter_mapL (Z : Finset (Fin N)) (M : ℕ) :
    #((Z.map Fin.castSuccEmb).filter fun i => i.val < M) = #(Z.filter fun i => i.val < M) := by
  rw [filter_map, card_map]
  rfl

lemma filter_insertL (Z : Finset (Fin N)) {M : ℕ} (hM : M ≤ N) :
    #((insert (Fin.last N) (Z.map Fin.castSuccEmb)).filter fun i => i.val < M) = #(Z.filter fun i
      => i.val < M) := by
  rw [filter_insert, ite_eq_right (by rw [Fin.val_last]; omega), filter_mapL]

lemma Adm.dlL {κ : ℝ} {N₀ : ℕ} {f : Finset (Fin (N + 1)) → ℝ} (h : Adm κ N₀ f) : Adm κ N₀ (dlL f)
    := by
  refine ⟨fun Z => h.unit _, fun Z i j hij hj hi => ?_, fun Z Z' hc ht => ?_, fun Z hZ =>
    h.typ _ fun h' => hZ fun M h1 h2 => ?_⟩
  · have := h.shift (Z.map Fin.castSuccEmb) i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr
    hij) (mem_map_of_mem _ hj)
      (fun h' => hi ((mem_map' _).mp h'))
    unfold UniformEMC.dlL
    rwa [map_insert, map_erase]
  · refine h.blind _ _ (by rw [card_map, card_map, hc]) fun i hi => ?_
    refine Fin.lastCases (fun _ => ?_) (fun i hi => ?_) i hi
    · exact ⟨fun h' => absurd h' (last_notMem _), fun h' => absurd h' (last_notMem _)⟩
    · exact ((mem_map' Fin.castSuccEmb).trans (ht i hi)).trans (mem_map' Fin.castSuccEmb).symm
  · have := h' M h1 (by omega)
    rwa [filter_mapL] at this

lemma Adm.lkL {κ : ℝ} {N₀ : ℕ} {f : Finset (Fin (N + 1)) → ℝ} (h : Adm κ N₀ f) : Adm κ N₀ (lkL f)
    := by
  refine ⟨fun Z => h.unit _, fun Z i j hij hj hi => ?_, fun Z Z' hc ht => ?_, fun Z hZ =>
    h.typ _ fun h' => hZ fun M h1 h2 => ?_⟩
  · have := h.shift (insert (Fin.last N) (Z.map Fin.castSuccEmb)) i.castSucc j.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hij) (mem_insert_of_mem (mem_map_of_mem _ hj)) ?_
    · rw [erase_insert_of_ne (Fin.castSucc_lt_last j).ne', Finset.insert_comm] at this
      unfold UniformEMC.lkL
      rwa [map_insert, map_erase]
    · rw [mem_insert, not_or]
      exact ⟨(Fin.castSucc_lt_last i).ne, fun h' => hi ((mem_map' _).mp h')⟩
  · refine h.blind _ _ (by rw [card_insertL, card_insertL, hc]) fun i hi => ?_
    refine Fin.lastCases (fun _ => ?_) (fun i hi => ?_) i hi
    · exact ⟨fun _ => mem_insert_self _ _, fun _ => mem_insert_self _ _⟩
    · rw [mem_insert, mem_insert]
      exact or_congr Iff.rfl (((mem_map' Fin.castSuccEmb).trans (ht i hi)).trans (mem_map'
        Fin.castSuccEmb).symm)
  · have := h' M h1 (by omega)
    rwa [filter_insertL _ h2] at this

/-- The mean over the sets that contain the last point is the smaller one. -/
lemma lkL_le_dlL {f : Finset (Fin (N + 1)) → ℝ} (h : ShI f) {k : ℕ} (hk : k + 1 ≤ N) : Av k (lkL f)
    ≤ Av (k + 1) (dlL f) := by
  refine Av_le_up (by omega) hk fun Y Z hY hZ hYZ => ?_
  obtain ⟨x, hx⟩ : ∃ x, Z \ Y = {x} := card_eq_one.mp (by rw [card_sdiff_of_subset hYZ]; omega)
  have hxZ : x ∈ Z \ Y := by rw [hx]; exact mem_singleton_self x
  rw [mem_sdiff] at hxZ
  have hZ' : Z = insert x Y := by rw [← sdiff_union_of_subset hYZ, hx, singleton_union]
  have := h (insert (Fin.last N) (Y.map Fin.castSuccEmb)) x.castSucc (Fin.last N)
    (Fin.castSucc_lt_last x) (mem_insert_self _ _) ?_
  · rw [erase_insert (last_notMem Y)] at this
    rw [hZ']
    unfold dlL lkL
    rwa [map_insert]
  · rw [mem_insert, not_or]
    exact ⟨(Fin.castSucc_lt_last x).ne, fun h' => hxZ.2 ((mem_map' _).mp h')⟩

lemma SliceDep.rotate {k₁ k₂ k₃ : ℕ} {f₁ f₂ f₃ : Finset (Fin N) → ℝ} (h : SliceDep k₁ k₂ k₃ f₁ f₂
    f₃) : SliceDep k₂ k₃ k₁ f₂ f₃ f₁ :=
  fun Z₂ Z₃ Z₁ d₁ d₂ d₃ c₂ c₃ c₁ => by linarith [h Z₁ Z₂ Z₃ d₂.symm d₃.symm d₁ c₁ c₂ c₃]

lemma SliceDep.sec {k₁ k₂ k₃ : ℕ} {f₁ f₂ f₃ : Finset (Fin (N + 1)) → ℝ} (h : SliceDep (k₁ + 1) k₂
    k₃ f₁ f₂ f₃) :
    SliceDep k₁ k₂ k₃ (lkL f₁) (dlL f₂) (dlL f₃) := fun _ _ _ d₁ d₂ d₃ c₁ c₂ c₃ =>
  h _ _ _ (disjoint_insertL d₁) (disjoint_insertL d₂) (disjoint_mapL d₃) (by rw [card_insertL,
    c₁]) (by rw [card_map, c₂]) (by rw [card_map, c₃])

lemma SliceDep.del {k₁ k₂ k₃ : ℕ} {f₁ f₂ f₃ : Finset (Fin (N + 1)) → ℝ} (h : SliceDep k₁ k₂ k₃ f₁
    f₂ f₃) :
    SliceDep k₁ k₂ k₃ (dlL f₁) (dlL f₂) (dlL f₃) := fun _ _ _ d₁ d₂ d₃ c₁ c₂ c₃ =>
  h _ _ _ (disjoint_mapL d₁) (disjoint_mapL d₂) (disjoint_mapL d₃) (by rw [card_map,
    c₁]) (by rw [card_map, c₂]) (by rw [card_map, c₃])

/-! ### One step, for numbers -/

/-- **One step of the recursion.**  `x_j⁰`, `x_j¹` are the means of the two halves,
  `p_j` the weights, `E` the error so far. -/
lemma slice_step {C : ℝ} (hC : ∀ t ρ δ : ℝ, -2 ≤ t - ρ → t ≤ 1 → 0 ≤ ρ → 0 ≤ 1 / 3 + δ → 1 / 3 + δ
    ≤ 1 →
      endInverse ((1 / 3 + δ) * endPotential (t - ρ) + (1 - (1 / 3 + δ)) * endPotential t) ≤
      endInverse ((endPotential (t - ρ) + 2 * endPotential
        t) / 3) - δ * ρ + C * |δ| * ρ ^ 2)
    {x₁ x₂ x₃ y₁ y₂ y₃ p₁ p₂ p₃ E a : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ)
      1) (hx₃ : x₃ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) (hy₃ : y₃ ∈ Set.Icc (0 : ℝ) 1)
      (l₁ : y₁ ≤ x₁) (l₂ : y₂ ≤ x₂) (l₃ : y₃ ≤ x₃)
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
      (hp : p₁ + p₂ + p₃ = 1 - a)
    (hδ : C * (|p₁ - 1 / 3| + |p₂ - 1 / 3| + |p₃ - 1 / 3|) ≤ 3 / 2000) (hE : 0 ≤ E) (h2 : x₁ + x₂ +
      x₃ ≤ 2)
    (k₁ : endInverse y₁ + endInverse x₂ + endInverse x₃ ≤ E)
    (k₂ : endInverse y₂ + endInverse x₃ + endInverse x₁ ≤ E) (k₃ : endInverse
      y₃ + endInverse x₁ + endInverse x₂ ≤ E) :
    endInverse (p₁ * y₁ + (1 - p₁) * x₁) + endInverse (p₂ * y₂ + (1 - p₂) * x₂) +
      endInverse (p₃ * y₃ + (1 - p₃) *
      x₃) ≤ E + 500 / 3 * a ^ 2 := by
  have avg : ∀ {x y p : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    p * y + (1 - p) * x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y p hx hy hp
    have := (convex_Icc (0 : ℝ) 1) hy hx hp.1 (sub_nonneg.mpr hp.2) (by ring)
    simpa only [smul_eq_mul] using this
  have t₁ := h_end_mem hx₁
  have t₂ := h_end_mem hx₂
  have t₃ := h_end_mem hx₃
  obtain ⟨ρ, hρ⟩ : ∃ ρ, endInverse x₁ + endInverse x₂ + endInverse x₃ = ρ + E :=
    ⟨endInverse x₁ + endInverse x₂ + endInverse x₃ -
    E, by ring⟩
  rcases le_total ρ 0 with h0 | h0
  · -- each mean is at most x_j
    have le : ∀ {x y p : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → y ≤ x → p ∈ Set.Icc (0
      : ℝ) 1 →
        endInverse (p * y + (1 - p) * x) ≤ endInverse x := by
      intro x y p hx hy hl hp
      refine h_end_mono (avg hx hy hp).1 ?_ hx.2
      nlinarith [hp.1]
    have : 0 ≤ 500 / 3 * a ^ 2 := by positivity
    linarith [le hx₁ hy₁ l₁ hp₁, le hx₂ hy₂ l₂ hp₂, le hx₃ hy₃ l₃ hp₃]
  · -- y_j ≤ endPotential(t_j - ρ)
    have slot : ∀ {x y p : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ)
      1 → endInverse y ≤ endInverse x - ρ →
        endInverse (p * y + (1 - p) * x) ≤
          endInverse ((endPotential (endInverse x - ρ) + 2 * endPotential (endInverse x)) / 3) -
            (p - 1
          / 3) * ρ + C * |p - 1 / 3| * ρ ^ 2 := by
      intro x y p hx hy hp hl
      have q0 := h_end_mem hy
      have q1 := h_end_mem hx
      have m : endInverse x - ρ ∈ Set.Icc (-2 : ℝ) 1 := ⟨q0.1.trans hl, by linarith [q1.2]⟩
      have q2 := (h_end_le_iff hy m).mp hl
      have q3 := hC (endInverse x) ρ (p - 1 / 3) m.1 q1.2 h0
        (by linarith [hp.1]) (by linarith [hp.2])
      rw [show 1 / 3 + (p - 1 / 3) = p by ring] at q3
      refine le_trans (h_end_mono (avg hx hy hp).1 ?_ (avg (G_h_mem q1) (G_h_mem m) hp).2) q3
      rw [G_h_h_end hx]
      linarith [mul_le_mul_of_nonneg_left q2 hp.1]
    have s₁ := slot hx₁ hy₁ hp₁ (by linarith)
    have s₂ := slot hx₂ hy₂ hp₂ (by linarith)
    have s₃ := slot hx₃ hy₃ hp₃ (by linarith)
    have q := E2_margin t₁ t₂ t₃ hρ h0 hE (by linarith [(h_end_mem hy₁).1]) (by linarith
      [(h_end_mem hy₂).1]) (by linarith [(h_end_mem hy₃).1])
      (by rw [G_h_h_end hx₁, G_h_h_end hx₂, G_h_h_end hx₃]; exact h2)
    have e1 : (p₁ - 1 / 3) * ρ + (p₂ - 1 / 3) * ρ + (p₃ - 1 / 3) * ρ = -(a * ρ)
      := by linear_combination ρ * hp
    have e2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg ρ)
    -- aρ - 3ρ²/2000 ≤ (500/3) a²
    nlinarith [sq_nonneg (3 * ρ - 1000 * a)]

/-! ### The recursion -/

/-- **The End Lemma on slices, for functions that vanish on atypical sets.** -/
theorem slice_core : ∃ κ : ℝ, 1 / 4 ≤ κ ∧ κ < 1 / 3 ∧ ∀ c : ℕ, 1 ≤ c → c ≤ 3 → ∀ N₀ : ℕ,
    4 ≤ N₀ → ∀ N : ℕ, N₀ ≤ N → ∀ (k₁ k₂ k₃ : ℕ)
    (f₁ f₂ f₃ : Finset (Fin N) → ℝ), k₁ + k₂ + k₃ + c = N → Adm κ N₀ f₁ → Adm κ N₀ f₂ → Adm κ N₀ f₃
      → SliceDep k₁ k₂ k₃ f₁ f₂ f₃ →
    endInverse (Av k₁ f₁) + endInverse (Av k₂ f₂) + endInverse (Av k₃ f₃) ≤
      1500 * (1 / N₀ - 1 / N) := by
  obtain ⟨C, hC0, hC⟩ := weights
  set δ : ℝ := 1 / (4000 * (C + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 / 4000 := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have δC : C * (6 * δ) ≤ 3 / 2000 := by
    rw [hδ, show C * (6 * (1 / (4000 * (C + 1)))) = 3 / 2000 * (C / (C + 1)) by field_simp; ring]
    have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  refine ⟨1 / 3 - δ, by linarith, by linarith, fun c hc1 hc3 N₀ hN₀ N hN => ?_⟩
  induction N, hN using Nat.le_induction with
  | base =>
    intro k₁ k₂ k₃ f₁ f₂ f₃ hk a₁ a₂ a₃ h
    rw [sub_self, mul_zero]
    -- pairwise disjoint sets of the given sizes; the functions are constant on the slices
    obtain ⟨Z₁, -, c₁⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N₀))) (n :=
      k₁) (by rw [card_univ, Fintype.card_fin]; omega)
    obtain ⟨Z₂, s₂, c₂⟩ := exists_subset_card_eq (s := Z₁ᶜ) (n := k₂) (by
      rw [card_compl, Fintype.card_fin, c₁]
      omega)
    obtain ⟨Z₃, s₃, c₃⟩ := exists_subset_card_eq (s := (Z₁ ∪ Z₂)ᶜ) (n := k₃) (by
      rw [card_compl, Fintype.card_fin]
      have := card_union_le Z₁ Z₂
      omega)
    have d₁ : Disjoint Z₁ Z₂ := (subset_compl_iff_disjoint_right.mp s₂).symm
    have d₂ := subset_compl_iff_disjoint_right.mp s₃
    rw [disjoint_union_right] at d₂
    have e : ∀ {f : Finset (Fin N₀) → ℝ} {Z : Finset (Fin N₀)} {k : ℕ},
      Adm (1 / 3 - δ) N₀ f → #Z = k → Av k f = f Z := by
      intro f Z k hf hZ
      rw [Av_congr (g := fun _ => f Z) fun Z' hZ' => hf.blind Z' Z (by omega) fun i hi =>
        absurd i.isLt (by omega)]
      exact Av_const (by rw [← hZ]; exact (card_le_univ Z).trans (Fintype.card_fin N₀).le) _
    rw [e a₁ c₁, e a₂ c₂, e a₃ c₃]
    exact h Z₁ Z₂ Z₃ d₁ d₂.1.symm d₂.2.symm c₁ c₂ c₃
  | succ N hN ih =>
    intro k₁ k₂ k₃ f₁ f₂ f₃ hk a₁ a₂ a₃ h
    have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hN0' : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
    have hle : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have E0' : (0 : ℝ) ≤
      1500 * (1 / N₀ - 1 / N) := by
      have := one_div_le_one_div_of_le hN0' hle
      linarith
    have E1' : 1500 * (1 / (N₀ : ℝ) - 1 / N) + 500 / 3 * ((c : ℝ) / (N + 1 : ℕ)) ^ 2 ≤ 1500 * (1 /
      N₀ - 1 / (N + 1 : ℕ)) := by
      have c3 : (c : ℝ) ≤ 3 := by exact_mod_cast hc3
      have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      have q1 : ((c : ℝ) / (N + 1 : ℕ)) ^ 2 ≤ 9 * (1 / (N + 1 : ℕ)) ^ 2 := by
        rw [div_pow, one_div, inv_pow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have q2 : (1 / ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / N - 1 / (N + 1 : ℕ) := by
        rw [div_sub_div _ _ hN'.ne' hN1.ne', div_pow, one_pow, div_le_div_iff₀ (by positivity) (by
          positivity)]
        push_cast
        nlinarith
      linarith
    have E2' : (0 : ℝ) ≤ 1500 * (1 / N₀ - 1 / (N + 1 : ℕ)) := le_trans (by positivity) E1'
    -- a function with k < κ(N+1) vanishes on its slice
    have zero : ∀ {k : ℕ} {f : Finset (Fin (N + 1)) → ℝ}, Adm (1 / 3 - δ) N₀ f → (k : ℝ) < (1 / 3 -
      δ) * (N + 1 : ℕ) → endInverse (Av k f) = -2 := by
      intro k f hf hlt
      rw [Av_congr (g := fun _ => 0) fun Z hZ => hf.typ Z fun h' => ?_]
      · simp [Av, h_end_zero]
      · have := h' (N + 1) (by omega) le_rfl
        rw [filter_true_of_mem fun i _ => i.isLt, hZ] at this
        linarith
    have one : ∀ {k : ℕ} {f : Finset (Fin (N + 1)) → ℝ}, k ≤ N + 1 → Adm (1 / 3 - δ) N₀ f →
      endInverse (Av k f) ≤ 1 := fun hk hf =>
      (h_end_mem (Av_mem hk hf.unit)).2
    have o₁ := one (by omega : k₁ ≤ N + 1) a₁
    have o₂ := one (by omega : k₂ ≤ N + 1) a₂
    have o₃ := one (by omega : k₃ ≤ N + 1) a₃
    rcases lt_or_ge (k₁ : ℝ) ((1 / 3 - δ) * (N + 1 : ℕ)) with q₁ | q₁
    · linarith [zero a₁ q₁]
    rcases lt_or_ge (k₂ : ℝ) ((1 / 3 - δ) * (N + 1 : ℕ)) with q₂ | q₂
    · linarith [zero a₂ q₂]
    rcases lt_or_ge (k₃ : ℝ) ((1 / 3 - δ) * (N + 1 : ℕ)) with q₃ | q₃
    · linarith [zero a₃ q₃]
    -- the balanced case
    have hsum : (k₁ : ℝ) + k₂ + k₃ + c = (N + 1 : ℕ) := by exact_mod_cast hk
    have pos : ∀ {k : ℕ}, (1 / 3 - δ) * ((N + 1 : ℕ) : ℝ) ≤ k → 1 ≤ k := by
      intro k hk'
      have : (0 : ℝ) < k := lt_of_lt_of_le (by apply mul_pos _ hN1; linarith) hk'
      exact_mod_cast this
    obtain ⟨j₁, rfl⟩ : ∃ j, k₁ = j + 1 := ⟨k₁ - 1, by have := pos q₁; omega⟩
    obtain ⟨j₂, rfl⟩ : ∃ j, k₂ = j + 1 := ⟨k₂ - 1, by have := pos q₂; omega⟩
    obtain ⟨j₃, rfl⟩ : ∃ j, k₃ = j + 1 := ⟨k₃ - 1, by have := pos q₃; omega⟩
    have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have pr : ∀ {k : ℕ}, (1 / 3 - δ) * ((N + 1 : ℕ) : ℝ) ≤ k → (k : ℝ) ≤ (1 / 3 + 2 * δ) * (N + 1 :
      ℕ) →
        (k : ℝ) / (N + 1 : ℕ) ∈ Set.Icc (0 : ℝ) 1 ∧ |(k : ℝ) / (N + 1 : ℕ) - 1 / 3| ≤ 2 * δ := by
      intro k h1 h2
      rw [← le_div_iff₀ hN1] at h1
      rw [← div_le_iff₀ hN1] at h2
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨u₁, v₁⟩ := pr q₁ (by linarith)
    obtain ⟨u₂, v₂⟩ := pr q₂ (by linarith)
    obtain ⟨u₃, v₃⟩ := pr q₃ (by linarith)
    have part : Av (j₁ + 1) (dlL f₁) + Av (j₂ + 1) (dlL f₂) + Av (j₃ + 1) (dlL f₃) ≤ 2 :=
      Av_part_le (by omega) fun Z₁ Z₂ Z₃ d₁ d₂ d₃ c₁ c₂ c₃ => by
        have := E0 (h_end_mem (a₁.dlL.unit Z₁)) (h_end_mem (a₂.dlL.unit Z₂)) (h_end_mem
          (a₃.dlL.unit Z₃)) (h.del Z₁ Z₂ Z₃ d₁ d₂ d₃ c₁ c₂ c₃)
        rwa [G_h_h_end (a₁.dlL.unit Z₁), G_h_h_end (a₂.dlL.unit Z₂), G_h_h_end (a₃.dlL.unit Z₃)] at
          this
    have key := slice_step hC (Av_mem (by omega) a₁.dlL.unit) (Av_mem (by omega) a₂.dlL.unit)
      (Av_mem (by omega) a₃.dlL.unit)
      (Av_mem (by omega : j₁ ≤ N) a₁.lkL.unit) (Av_mem (by omega : j₂ ≤ N) a₂.lkL.unit) (Av_mem (by
        omega : j₃ ≤ N) a₃.lkL.unit)
      (lkL_le_dlL a₁.shift (by omega)) (lkL_le_dlL a₂.shift (by omega)) (lkL_le_dlL a₃.shift (by
        omega)) u₁ u₂ u₃ (a := (c : ℝ) / (N + 1 : ℕ))
      (by rw [← add_div, ← add_div, eq_sub_iff_add_eq, ← add_div, hsum, div_self hN1.ne'])
      ((mul_le_mul_of_nonneg_left (by linarith) hC0).trans δC) E0' part
      (ih _ _ _ _ _ _ (by omega) a₁.lkL a₂.dlL a₃.dlL h.sec) (ih _ _ _ _ _ _ (by omega) a₂.lkL
        a₃.dlL a₁.dlL h.rotate.sec)
      (ih _ _ _ _ _ _ (by omega) a₃.lkL a₁.dlL a₂.dlL h.rotate.rotate.sec)
    rw [Av_succ (by omega) f₁, Av_succ (by omega) f₂, Av_succ (by omega) f₃]
    exact key.trans E1'

/-! ### Atypical sets -/

lemma TypSet.shift {κ : ℝ} {N₀ : ℕ} {Z : Finset (Fin N)} (h : TypSet κ N₀ Z) {i j : Fin N} (hij : i
    < j) (hj : j ∈ Z) (hi : i ∉ Z) :
    TypSet κ N₀ (insert i (Z.erase j)) := by
  intro M h1 h2
  refine (h M h1 h2).trans ?_
  have hsub : #(Z.filter fun x => x.val < M) ≤ #((insert i (Z.erase j)).filter fun x =>
    x.val < M) := by
    refine card_le_card_of_injOn (fun x => if x = j then i else x) (fun x hx =>
      ?_) fun x hx y hy hxy => ?_
    · rw [mem_coe, mem_filter] at hx ⊢
      dsimp only
      split_ifs with h'
      · subst h'
        exact ⟨mem_insert_self _ _, lt_trans (Fin.lt_def.mp hij) hx.2⟩
      · exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨h', hx.1⟩), hx.2⟩
    · rw [mem_coe, mem_filter] at hx hy
      dsimp only at hxy
      split_ifs at hxy with h1 h2 h2
      · rw [h1, h2]
      · exact absurd (hxy ▸ hy.1) hi
      · exact absurd (hxy ▸ hx.1) hi
      · exact hxy
  exact_mod_cast hsub

lemma TypSet.blind {κ : ℝ} {N₀ : ℕ} {Z Z' : Finset (Fin N)} (hc : #Z = #Z') (ht : ∀ i : Fin N,
    N₀ ≤ i.val → (i ∈ Z ↔ i ∈ Z'))
    (h : TypSet κ N₀ Z) : TypSet κ N₀ Z' := by
  intro M h1 h2
  have e : (Z.filter fun x => ¬ x.val < M) = Z'.filter fun x => ¬ x.val < M := by
    ext x
    rw [mem_filter, mem_filter, and_congr_left_iff]
    exact fun hx => ht x (by omega)
  have e1 := card_filter_add_card_filter_not (s := Z) fun x => x.val < M
  have e2 := card_filter_add_card_filter_not (s := Z') fun x => x.val < M
  rw [e] at e1
  have : #(Z.filter fun x => x.val < M) = #(Z'.filter fun x => x.val < M) := by omega
  rw [← this]
  exact h M h1 h2

open Classical in
/-- **The End Lemma on slices.**  There is `κ < 1/3` such that for every `ε > 0` and all large `N₀`
  the following holds.  Let
`k₁ + k₂ + k₃ = N - c`, `c ∈ {1, 2, 3}`, `k_j ≥ κN`, and let `f₁, f₂, f₃ : 2^[N] → [0,
    1]` be shifted and blind on the first `N₀` points, with
`∑ h_end(f_j(Z_j)) ≤ 0` for pairwise disjoint sets of sizes `k₁, k₂, k₃`.  Then `∑ h_end(mean of
f_j over the k_j-sets) ≤ ε`. -/
theorem slice_end : ∃ κ : ℝ, κ < 1 / 3 ∧ ∀ ε > 0, ∃ N₁ : ℕ, ∀ N₀ ≥ N₁,
    ∀ (N c k₁ k₂ k₃ : ℕ) (f₁ f₂ f₃ : Finset (Fin N) → ℝ), N₀ ≤ N → 1 ≤ c →
    c ≤ 3 → k₁ + k₂ + k₃ + c = N → κ ≤ k₁ / N → κ ≤ k₂ / N → κ ≤ k₃ / N → Unit01 f₁ → Unit01 f₂ →
      Unit01 f₃ → ShI f₁ → ShI f₂ → ShI f₃ →
    Blind N₀ f₁ → Blind N₀ f₂ → Blind N₀ f₃ → SliceDep k₁ k₂ k₃ f₁ f₂ f₃ →
    endInverse (Av k₁ f₁) + endInverse
      (Av k₂ f₂) + endInverse (Av k₃ f₃) ≤ ε := by
  obtain ⟨κ, hκ0, hκ1, hcore⟩ := slice_core
  set β : ℝ := (1 / 3 - κ) / 2 with hβ
  have β0 : 0 < β := by rw [hβ]; linarith
  set q : ℝ := Real.exp (-β ^ 2) with hq
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; nlinarith [pow_pos β0 2]
  refine ⟨κ + β, by rw [hβ]; linarith, fun ε hε => ?_⟩
  -- the total error tends to 0
  have lim : Filter.Tendsto (fun n : ℕ => 1500 * (1 / (n : ℝ)) + 1200 * (q ^ n * (1 - q)⁻¹))
    Filter.atTop (nhds 0) := by
    have l1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 1500
    have l2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).mul_const (1 - q)⁻¹).const_mul 1200
    have := l1.add l2
    simpa using this
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (lim.eventually (gt_mem_nhds hε))
  refine ⟨max N₁ 4, fun N₀ hN₀ N c k₁ k₂ k₃ f₁ f₂ f₃ hN hc1 hc3 hk b₁ b₂ b₃ u₁ u₂ u₃ s₁ s₂ s₃ l₁ l₂
    l₃ h => ?_⟩
  have hN₀4 : 4 ≤ N₀ := (le_max_right _ _).trans hN₀
  have herr := (hN₁ N₀ ((le_max_left _ _).trans hN₀)).le
  have hNpos : 0 < N := by omega
  -- cut off the atypical sets
  set cut : (Finset (Fin N) → ℝ) → Finset (Fin N) → ℝ := fun f Z => if TypSet κ N₀ Z then f Z else
    0 with hcut
  have adm : ∀ {f : Finset (Fin N) → ℝ}, Unit01 f → ShI f → Blind N₀ f → Adm κ N₀ (cut f) := by
    intro f hu hs hb
    refine ⟨fun Z => ?_, fun Z i j hij hj hi => ?_, fun Z Z' hc ht => ?_, fun Z hZ =>
      ite_eq_right hZ⟩
    · rw [hcut]
      dsimp only
      split_ifs
      · exact hu Z
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [hcut]
      dsimp only
      split_ifs with h1 h2 h2
      · exact hs Z i j hij hj hi
      · exact absurd (h1.shift hij hj hi) h2
      · exact (hu _).1
      · exact le_rfl
    · have : TypSet κ N₀ Z ↔ TypSet κ N₀ Z' := ⟨fun h' => h'.blind hc ht, fun h' =>
      h'.blind hc.symm fun i hi => (ht i hi).symm⟩
      rw [hcut]
      dsimp only
      rw [hb Z Z' hc ht]
      exact if_congr this rfl rfl
  have cut_le : ∀ {f : Finset (Fin N) → ℝ}, Unit01 f → ∀ Z, cut f Z ≤ f Z := by
    intro f hu Z
    rw [hcut]
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (hu Z).1
  -- the mean changes by at most q^N₀/(1-q)
  have tail : ∀ {k : ℕ} {f : Finset (Fin N) → ℝ}, k ≤ N → κ + β ≤ k / N → Unit01 f → Av k f ≤ Av k
    (cut f) + q ^ N₀ * (1 - q)⁻¹ := by
    intro k f hk' hb hu
    have e1 : Av k f ≤ Av k (fun Z => cut f Z + ∑ M ∈ Ico N₀ (N + 1), if (#(Z.filter fun i =>
      i.val < M) : ℝ) < κ * M then (1 : ℝ) else 0) := by
      refine Av_mono fun Z _ => ?_
      have n0 : ∀ M ∈ Ico N₀ (N + 1), (0 : ℝ) ≤ if (#(Z.filter fun i =>
        i.val < M) : ℝ) < κ * M then (1 : ℝ) else 0 := fun M _ => by
        split_ifs <;> norm_num
      rw [hcut]
      dsimp only
      split_ifs with h1
      · linarith [sum_nonneg n0]
      · unfold TypSet at h1
        push Not at h1
        obtain ⟨M, h2, h3, h4⟩ := h1
        have := single_le_sum n0 (mem_Ico.mpr ⟨h2, by omega⟩ : M ∈ Ico N₀ (N + 1))
        rw [ite_eq_left h4] at this
        linarith [(hu Z).2]
    have e2 : ∀ s : Finset ℕ, Av k (fun Z : Finset (Fin N) => ∑ M ∈ s, if (#(Z.filter fun i =>
      i.val < M) : ℝ) < κ * M then (1 : ℝ) else 0) =
        ∑ M ∈ s, Av k (fun Z : Finset (Fin N) => if (#(Z.filter fun i =>
          i.val < M) : ℝ) < κ * M then (1 : ℝ) else 0) := by
      intro s
      simp only [Av]
      rw [sum_comm, sum_div]
    rw [Av_add, e2] at e1
    refine e1.trans (add_le_add_right ?_ _)
    have e3 : ∀ M ∈ Ico N₀ (N + 1), Av k (fun Z : Finset (Fin N) => if (#(Z.filter fun i =>
      i.val < M) : ℝ) < κ * M then (1 : ℝ) else 0) ≤ q ^ M := by
      intro M hM
      rw [mem_Ico] at hM
      have := Av_tail (M := M) hk' hNpos (by omega) β0.le hb
      rwa [show -(β ^ 2 * (M : ℝ)) = (M : ℝ) * -β ^ 2 by ring, Real.exp_natCast_mul] at this
    refine (sum_le_sum e3).trans ?_
    -- a geometric series
    have g := geom_sum_Ico_le_of_lt_one (m := N₀) (n := N + 1) q0.le q1
    rwa [div_eq_mul_inv] at g
  have slot : ∀ {k : ℕ} {f : Finset (Fin N) → ℝ}, k ≤ N → κ + β ≤ k / N → Unit01 f → ShI f → Blind
    N₀ f →
      endInverse (Av k f) ≤ endInverse (Av k (cut f)) + 400 * (q ^ N₀ * (1 - q)⁻¹) := by
    intro k f hk' hb hu hs hl
    have := h_end_lip (Av_mem hk' (adm hu hs hl).unit) (Av_mem hk' hu) (Av_mono fun Z _ =>
      cut_le hu Z)
    linarith [tail hk' hb hu]
  have key := hcore c hc1 hc3 N₀ hN₀4 N hN k₁ k₂ k₃ (cut f₁) (cut f₂) (cut f₃) hk (adm u₁ s₁ l₁)
    (adm u₂ s₂ l₂) (adm u₃ s₃ l₃)
    fun Z₁ Z₂ Z₃ d₁ d₂ d₃ c₁ c₂ c₃ => by
      have m : ∀ {f : Finset (Fin N) → ℝ}, Unit01 f → ShI f → Blind N₀ f → ∀ Z,
        endInverse (cut f Z) ≤ endInverse (f Z) := fun hu hs hl Z =>
        h_end_mono ((adm hu hs hl).unit Z).1 (cut_le hu Z) (hu Z).2
      linarith [h Z₁ Z₂ Z₃ d₁ d₂ d₃ c₁ c₂ c₃, m u₁ s₁ l₁ Z₁, m u₂ s₂ l₂ Z₂, m u₃ s₃ l₃ Z₃]
  have hNinv : (0 : ℝ) ≤ 1 / N := by positivity
  linarith [slot (by omega) b₁ u₁ s₁ l₁, slot (by omega) b₂ u₂ s₂ l₂, slot (by omega) b₃ u₃ s₃ l₃]

end UniformEMC
