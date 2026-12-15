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

public import LeanPool.ErdosMatchingThree.Uniform.Uniform
public import LeanPool.ErdosMatchingThree.Uniform.Compare
public import LeanPool.ErdosMatchingThree.Uniform.EndLemma

/-!
LargeR.lean — THEOREM U2: there is r₀ such that the Erdős matching theorem for three sets holds for
    every r ≥ r₀ and every n ≥ 3r + 1.
  No hypotheses beyond the statement.  The range of n is the best possible: for n = 3r the family
    of all r-subsets of [3r - 1] is larger.

  * `core_large`        a shifted up-set on [3r + c], c ∈ {1, 2, 3}, without three disjoint members
    and with density ≥ 5/9 - θ among the
                        r-sets has density ≤ η among the r-sets that avoid {1, 2}
  * `emc_large_r`       |F| ≤ C(n, r) - C(n-2, r);      `emc_large_r_eq_iff`: equality if and only
    if F is a 2-star

  Proof of `core_large`.  Cut [n] into the front [m] and the rest [N]; first N₀ is chosen large,
    then m, then r.
  1. g(S) = density of the sets Z in the rest, #S + #Z = r, that still belong to the family after
    every rearrangement of the points among
     the first N₀ points of the rest (`gB`).  g is shifted increasing.  Blindness costs N₀ points
       of the front, that is O(N₀/√m)  (`Ex_shift`).
  2. For a partition S₁, S₂, S₃ of the front the End Lemma on slices gives ∑ h_end(g(S_j)) ≤ ε
    (`slice_end`).
  3. (E3) turns this into H-dependence, and the stability theorem S′ applies to g.
-/

@[expose] public section

open Finset

namespace UniformEMC

/-! ### Lowering the potential by ε -/

/-- `G_h` is Lipschitz. -/
lemma G_h_lip : ∃ Λ : ℝ, 0 < Λ ∧ ∀ x ∈ Set.Icc (-2 : ℝ) 1, ∀ y ∈ Set.Icc (-2 : ℝ) 1,
    x ≤ y → endPotential y ≤ endPotential x + Λ * (y - x) := by
  have hc : Continuous ed := by unfold ed; fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 3)
    hc.continuousOn
  have hB0 := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨B / 3000000000 + 1, by positivity, fun x hx y hy hxy => ?_⟩
  obtain ⟨c, hc', e⟩ := G_h_mvt hx hy
  have h1 := (Real.le_norm_self _).trans (hB (c + 2) ⟨by linarith [hc'.1], by linarith [hc'.2]⟩)
  have h2 : ed (c + 2) / 3000000000 ≤ B / 3000000000 + 1 := by linarith
  linarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hxy)]

/-- The value whose end potential is lowered by `ε` (but not below `-2`). -/
noncomputable def lo (ε x : ℝ) : ℝ := endPotential (max (-2) (endInverse x - ε))

section lo

variable {ε x y : ℝ}

lemma lo_arg (hε : 0 ≤ ε) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    max (-2) (endInverse x - ε) ∈ Set.Icc (-2 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by linarith [(h_end_mem hx).2])⟩

lemma lo_mem (hε : 0 ≤ ε) (hx : x ∈ Set.Icc (0 : ℝ) 1) : lo ε x ∈ Set.Icc (0 : ℝ) 1 :=
    G_h_mem (lo_arg hε hx)

lemma h_end_lo (hε : 0 ≤ ε) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    endInverse (lo ε x) = max (-2) (endInverse x - ε) := h_end_G_h (lo_arg hε hx)

lemma lo_mono (hε : 0 ≤ ε) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : lo ε x ≤ lo ε y :=
  G_h_mono (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right (h_end_mono hx hxy hy) ε))
    (lo_arg hε ⟨hx.trans hxy, hy⟩).2

lemma le_lo {Λ : ℝ} (hΛ : 0 < Λ) (h : ∀ x ∈ Set.Icc (-2 : ℝ) 1, ∀ y ∈ Set.Icc (-2 : ℝ) 1,
    x ≤ y → endPotential y ≤ endPotential x + Λ * (y - x)) (hε : 0 ≤ ε)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : x ≤ lo ε x + Λ * ε := by
  have m := h_end_mem hx
  have := h _ (lo_arg hε hx) _ m (max_le m.1 (by linarith))
  rw [G_h_h_end hx] at this
  have h2 : endInverse x - max (-2) (endInverse x - ε) ≤ ε := by
    linarith [le_max_right (-2) (endInverse x - ε)]
  have h3 := mul_le_mul_of_nonneg_left h2 hΛ.le
  unfold lo
  linarith

end lo

/-! ### The core -/

variable {N m : ℕ}

/-- **For a partition of the front, the blind means satisfy `∑ h_end ≤ ε`.** -/
lemma front_dep {κ ε : ℝ} {N₀ r c : ℕ} (hslice : ∀ (N c k₁ k₂ k₃ : ℕ) (f₁ f₂ f₃ : Finset (Fin N) →
    ℝ), N₀ ≤ N → 1 ≤ c →
      c ≤ 3 → k₁ + k₂ + k₃ + c = N → κ ≤ k₁ / N → κ ≤ k₂ / N → κ ≤ k₃ / N → Unit01 f₁ → Unit01 f₂ →
        Unit01 f₃ → ShI f₁ → ShI f₂ → ShI f₃ →
      Blind N₀ f₁ → Blind N₀ f₂ → Blind N₀ f₃ → SliceDep k₁ k₂ k₃ f₁ f₂ f₃ → endInverse (Av k₁ f₁) +
        endInverse (Av k₂ f₂) + endInverse (Av k₃ f₃) ≤ ε)
    {a : Finset (Fin (N + m)) → ℝ} (hs : SI a) (h01 : ∀ R, a R = 0 ∨ a R = 1)
    (hd : ∀ R₁ R₂ R₃, Disjoint R₁ R₂ → Disjoint R₁ R₃ → Disjoint R₂ R₃ → ¬ (a R₁ = 1 ∧ a R₂ = 1 ∧ a
      R₃ = 1)) (hN₀ : N₀ ≤ N) (hc1 : 1 ≤ c)
    (hc3 : c ≤ 3) (hn : N + m = 3 * r + c) (hmr : m ≤ r) (hκ : ∀ s ≤ m,
      κ ≤ ((r - s : ℕ) : ℝ) / N) {S₁ S₂ S₃ : Finset (Fin m)}
    (d₁ : Disjoint S₁ S₂) (d₂ : Disjoint S₁ S₃) (d₃ : Disjoint S₂ S₃) (hu : S₁ ∪ S₂ ∪ S₃ = univ) :
    endInverse (gB N₀ r a S₁) + endInverse (gB N₀ r a S₂) + endInverse (gB N₀ r a S₃) ≤ ε := by
  have hunit : Unit01 a := fun R => by rcases h01 R with h | h <;> rw [h] <;> norm_num
  have hcard : #S₁ + #S₂ + #S₃ = m := by
    rw [← card_union_of_disjoint d₁, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨d₂, d₃⟩),
      hu, card_univ, Fintype.card_fin]
  refine hslice N c _ _ _ _ _ _ hN₀ hc1 hc3 (by omega) (hκ _ (by omega)) (hκ _ (by omega)) (hκ _
    (by omega)) (bl_unit hunit _) (bl_unit hunit _)
    (bl_unit hunit _) (bl_shift hs _) (bl_shift hs _) (bl_shift hs _) (bl_blind _) (bl_blind _)
      (bl_blind _) ?_
  intro Z₁ Z₂ Z₃ e₁ e₂ e₃ _ _ _
  have one : ∀ S Z, endInverse (bl N₀ a S Z) ≤ 1 := fun S Z => (h_end_mem (bl_unit hunit S Z)).2
  have zero : ∀ S Z, a (J S Z) = 0 → endInverse (bl N₀ a S Z) = -2 := fun S Z h => by
    have : bl N₀ a S Z = 0 := le_antisymm ((bl_le (Cl.refl N₀ Z)).trans h.le) (bl_unit hunit S Z).1
    rw [this, h_end_zero]
  have o₁ := one S₁ Z₁
  have o₂ := one S₂ Z₂
  have o₃ := one S₃ Z₃
  rcases h01 (J S₁ Z₁) with q₁ | q₁
  · linarith [zero S₁ Z₁ q₁]
  rcases h01 (J S₂ Z₂) with q₂ | q₂
  · linarith [zero S₂ Z₂ q₂]
  rcases h01 (J S₃ Z₃) with q₃ | q₃
  · linarith [zero S₃ Z₃ q₃]
  exact absurd ⟨q₁, q₂, q₃⟩ (hd _ _ _ (disjoint_J d₁ e₁) (disjoint_J d₂ e₂) (disjoint_J d₃ e₃))

/-- A function with `∑ h_end ≤ 3ε` for all partitions becomes H-dependent if its end potential is
  lowered by `ε`. -/
lemma hdep_lo {g : Finset (Fin m) → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h01 : Unit01 g) (hs : SI g)
    (h : ∀ S₁ S₂ S₃ : Finset (Fin m), Disjoint S₁ S₂ → Disjoint S₁ S₃ → Disjoint S₂ S₃ → S₁ ∪ S₂ ∪
      S₃ = univ →
      endInverse (g S₁) + endInverse (g S₂) + endInverse (g S₃) ≤ 3 * ε) :
    HDep (fun S => lo ε (g S)) (fun S => lo ε (g S)) (fun S => lo ε (g S)) := by
  intro S₁ S₂ S₃ d₁ d₂ d₃
  have hsub : S₁ ⊆ (S₂ ∪ S₃)ᶜ := by
    rw [subset_compl_iff_disjoint_right, disjoint_union_right]
    exact ⟨d₁, d₂⟩
  have k1 := h (S₂ ∪ S₃)ᶜ S₂ S₃ ((disjoint_compl_left).mono_right subset_union_left)
    ((disjoint_compl_left).mono_right subset_union_right) d₃
    (by rw [union_assoc, union_comm, union_compl])
  have m₁ := h_end_mem (h01 (S₂ ∪ S₃)ᶜ)
  have m₂ := h_end_mem (h01 S₂)
  have m₃ := h_end_mem (h01 S₃)
  have k2 : endInverse (lo ε (g (S₂ ∪ S₃)ᶜ)) + endInverse (lo ε (g S₂)) +
      endInverse (lo ε (g S₃)) ≤ 0 := by
    rw [h_end_lo hε (h01 _), h_end_lo hε (h01 _), h_end_lo hε (h01 _)]
    rcases max_cases (-2) (endInverse (g (S₂ ∪ S₃)ᶜ) - ε) with ⟨p₁, _⟩ | ⟨p₁,
      _⟩ <;> rcases max_cases (-2) (endInverse (g S₂) - ε) with ⟨p₂, _⟩ | ⟨p₂, _⟩ <;>
      rcases max_cases (-2) (endInverse (g S₃) - ε) with ⟨p₃, _⟩ | ⟨p₃, _⟩ <;> rw [p₁, p₂,
        p₃] <;> linarith [m₁.2, m₂.2, m₃.2]
  have k3 := E3' (lo_mem hε (h01 _)) (lo_mem hε (h01 _)) (lo_mem hε (h01 _)) k2
  have k4 := H_mono (lo_mem hε (h01 _)).1 (lo_mono hε (h01 _).1 (hs.mono _ _ hsub) (h01 _).2)
    (lo_mem hε (h01 _)).2
  change H (lo ε (g S₁)) + H (lo ε (g S₂)) + H (lo ε (g S₃)) ≤ 0
  linarith

/-- The cost of `N₀` points tends to `0`. -/
lemma cost_tendsto (N₀ : ℕ) : Filter.Tendsto (fun m : ℕ => (N₀ : ℝ) * (3 * Real.sqrt (2 * m) / (2 *
    m))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m : ℕ => Real.sqrt (2 * m)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h2 := (h1.inv_tendsto_atTop.const_mul 3).const_mul (N₀ : ℝ)
  rw [mul_zero, mul_zero] at h2
  refine h2.congr fun m => ?_
  simp only [Pi.inv_apply]
  congr 1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ) < 2 * m := by positivity
    have t0 := Real.sqrt_pos.mpr hm'
    nth_rewrite 3 [← Real.mul_self_sqrt hm'.le]
    field_simp

/-- **The core of Theorem U2: stability at density `5/9` for `n = 3r + c`, `c ∈ {1, 2,
  3}`.**  For every `η > 0` there are `θ > 0` and `r₀` such
that for `r ≥ r₀` the following holds.  Let `a` be the indicator function of a shifted up-set on
    `[n]`, `n = 3r + c`, without three pairwise
disjoint members.  If its density among the `r`-sets is at least `5/9 - θ`,
    then its density among the `r`-sets that avoid the first two
points is at most `η`. -/
theorem core_large : ∀ η > 0, ∃ θ > 0, ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ c : ℕ, 1 ≤ c → c ≤ 3 → ∀ (n : ℕ) (a :
    Finset (Fin (n + 2)) → ℝ), n + 2 = 3 * r + c →
    SI a → (∀ R, a R = 0 ∨ a R = 1) →
    (∀ R₁ R₂ R₃, Disjoint R₁ R₂ → Disjoint R₁ R₃ → Disjoint R₂ R₃ → ¬ (a R₁ = 1 ∧ a R₂ = 1 ∧ a R₃ =
      1)) →
    5 / 9 - θ ≤ Av r a → Av r (dl (dl a)) ≤ η := by
  intro η hη
  -- the constants
  obtain ⟨t, t0, t1, t2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 20000 ∧ 9 * t ≤ η :=
    ⟨min (1 / 20000) (η / 9), lt_min (by norm_num) (by positivity), min_le_left _ _,
      by linarith [min_le_right (1 / 20000) (η / 9)]⟩
  obtain ⟨Λ, hΛ, hlip⟩ := G_h_lip
  set ε := t / Λ with hε
  have ε0 : 0 < ε := by positivity
  have εΛ : Λ * ε = t := by rw [hε]; field_simp
  obtain ⟨κ, hκ, hslice⟩ := slice_end
  obtain ⟨N₀, hN₀⟩ := hslice (3 * ε) (by positivity)
  have hslice' := hN₀ N₀ le_rfl
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp ((cost_tendsto N₀).eventually (gt_mem_nhds t0))
  obtain ⟨m, hm0, hmM⟩ : ∃ m : ℕ, 0 < m ∧ M₀ ≤ m := ⟨M₀ + 1, by omega, by omega⟩
  have cost1 := (hM₀ (m + 2) (by omega)).le
  have cost2 := (hM₀ m hmM).le
  set M := m + 2 with hM
  have M0 : (0 : ℝ) < M := by rw [hM]; positivity
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (max ((M + N₀ : ℕ) : ℝ) (max ((4 * M + 3) / (6 * (t / M))) ((M
    + 1) / (1 - 3 * κ))))
  refine ⟨t, t0, r₀, fun r hr c hc1 hc3 n a hn hs h01 hd hdens => ?_⟩
  have hrR : max ((M + N₀ : ℕ) : ℝ) (max ((4 * M + 3) / (6 * (t / M))) ((M + 1) / (1 - 3 * κ))) ≤ r
    := hr₀.trans (by exact_mod_cast hr)
  have r1 : M + N₀ ≤ r := by exact_mod_cast (le_max_left _ _).trans hrR
  have r2 : (4 * M + 3 : ℝ) ≤ r * (6 * (t / M)) :=
    (div_le_iff₀ (by positivity)).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hrR)
  have r3 : (M + 1 : ℝ) ≤ r * (1 - 3 * κ) :=
    (div_le_iff₀ (by linarith)).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hrR)
  obtain ⟨N, rfl⟩ : ∃ N, n = N + m := ⟨n - m, by omega⟩
  have hunit : Unit01 a := fun R => by rcases h01 R with h | h <;> rw [h] <;> norm_num
  have hrN : r ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (N : ℝ) + M = 3 * r + c := by exact_mod_cast (by omega : N + M = 3 * r + c)
  have c1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have c3' : (c : ℝ) ≤ 3 := by exact_mod_cast hc3
  have rM : (M : ℝ) ≤ r := by exact_mod_cast (by omega : M ≤ r)
  -- the ratios
  have ratio : ∀ i j : ℕ, 1 ≤ i → i ≤ M → j ≤ M → |((r : ℝ) - j) / (N + i : ℕ) - 1 / 3| ≤ t / M
    := by
    intro i j _ hi hj
    have hi' : (i : ℝ) ≤ M := by exact_mod_cast hi
    have hj' : (j : ℝ) ≤ M := by exact_mod_cast hj
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hd0 : (0 : ℝ) < (N + i : ℕ) := by push_cast; linarith
    have e : ((r : ℝ) - j) / (N + i : ℕ) - 1 / 3 = (M - c - i - 3 * j) / (3 * (N + i : ℕ)) := by
      rw [div_sub_div _ _ hd0.ne' (by norm_num), div_eq_div_iff (by positivity) (by positivity)]
      push_cast
      have : (N : ℝ) = 3 * r + c - M := by linarith
      rw [this]
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (N + i : ℕ)),
      div_le_iff₀ (by positivity)]
    have h1 : |(M : ℝ) - c - i - 3 * j| ≤ 4 * M + 3 := by
      rw [abs_le]
      constructor <;> linarith
    have h2 : (2 * r : ℝ) ≤ (N + i : ℕ) := by push_cast; linarith
    have h3 : 0 < t / M := by positivity
    nlinarith
  have hκ' : ∀ s ≤ M, κ ≤ ((r - s : ℕ) : ℝ) / N := by
    intro s hsM
    have hs' : (s : ℝ) ≤ M := by exact_mod_cast hsM
    rw [le_div_iff₀ hN0, Nat.cast_sub (by omega)]
    rcases le_total κ 0 with h0 | h0
    · nlinarith
    · have : (N : ℝ) ≤ 3 * r + 3 := by linarith
      nlinarith
  -- the function on the front
  let a' : Finset (Fin (N + M)) → ℝ := a
  set g : Finset (Fin M) → ℝ := gB N₀ r a' with hg
  have gu : Unit01 g := gB_unit hunit hrN
  have gs : SI g := SI_gB hs (by omega) hrN
  have gdep := hdep_lo ε0.le gu gs fun S₁ S₂ S₃ d₁ d₂ d₃ hu =>
    front_dep (a := a') hslice' hs h01 hd (by omega) hc1 hc3 (by omega) (by omega) hκ' d₁ d₂ d₃ hu
  have lu : Unit01 fun S => lo ε (g S) := fun S => lo_mem ε0.le (gu S)
  have ls : SI fun S => lo ε (g S) := ⟨fun S T hST => lo_mono ε0.le (gu S).1 (gs.mono S T hST) (gu
    T).2,
    fun S i j hij hj hi => lo_mono ε0.le (gu S).1 (gs.shift S i j hij hj hi) (gu _).2⟩
  have gl : ∀ S, g S ≤ lo ε (g S) + t := fun S => by
    have := le_lo hΛ hlip ε0.le (gu S)
    rwa [εΛ] at this
  -- the density of the whole family
  have s1 := Av_le_Ex (by positivity : 0 ≤ t / M) M r a' hunit (by omega) hrN ratio
  have s2 := Ex_shift (by omega : 0 < M) N₀ (dB_unit (a := a') hunit hrN) gu fun S T hST hT =>
    dB_le_gB (a := a') hs (by omega) hrN hST hT
  have s3 : Ex g ≤ Ex (fun S => lo ε (g S)) + t := by
    have := Ex_mono gl
    rwa [Ex_add, Ex_const] at this
  have s0 : (M : ℝ) * (t / M) = t := by field_simp
  rw [s0] at s1
  have s4 : 5 / 9 - 4 * t ≤ Ex fun S => lo ε (g S) := by
    change 5 / 9 - t ≤ Av r a' at hdens
    linarith
  have s5 := stability_cor (m := m) lu ls gdep (θ := 4 * t) (by linarith) s4
  -- the density of the part that avoids the first two points
  have mM : (m : ℝ) ≤ M := by
    rw [hM]
    push_cast
    linarith
  have m1 : (m : ℝ) * (t / M) ≤ t := (mul_le_mul_of_nonneg_right mM (by positivity : (0 : ℝ) ≤ t /
    M)).trans s0.le
  have q1 := Av_le_Ex (by positivity : 0 ≤ t / M) m r (dl (dl a)) (Unit01.dl (Unit01.dl hunit)) (by
    omega) hrN
    fun i j h1 h2 h3 => ratio i j h1 (by omega) (by omega)
  have e1 : dB r (dl (dl a)) = dl (dl (dB r a')) := by rw [dl_dB, dl_dB]
  rw [e1] at q1
  have q2 := Ex_shift hm0 N₀ (Unit01.dl (Unit01.dl (dB_unit (a := a') hunit hrN))) (Unit01.dl
    (Unit01.dl gu)) fun S T hST hT =>
    dB_le_gB (a := a') hs (by omega) hrN (map_subset_map.mpr (map_subset_map.mpr hST)) (by rw
      [card_map, card_map, card_map, card_map, hT])
  have q3 : Ex (dl (dl g)) ≤ Ex (dl (dl fun S => lo ε (g S))) + t := by
    have : Ex (dl (dl g)) ≤ Ex fun S => dl (dl fun S => lo ε (g S)) S + t := Ex_mono fun S => gl _
    rwa [Ex_add, Ex_const] at this
  linarith

/-! ### The theorem -/

variable {n r : ℕ}

lemma Av_ind (U : Finset (Finset (Fin n))) (r : ℕ) : Av r (ind U) = #(U.filter fun S =>
    #S = r) / n.choose r := by
  have : ∑ Z ∈ powersetCard r (univ : Finset (Fin n)), ind U Z = #(U.filter fun S => #S = r) := by
    simp only [ind]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext S
    simp [mem_powersetCard, and_comm]
  rw [Av, this]

/-- The density of the 2-star, for `n ≤ 3r + 10√r`. -/
lemma star_density {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (hr : 2 ≤ r) (hrn : r ≤ n) (hr' : 10 /
    (9 * δ) ≤ Real.sqrt r)
    (hn : (n : ℝ) ≤ 3 * r + 10 * Real.sqrt r) : 5 / 9 - 2 * δ ≤ ((n.choose r - (n - 2).choose r :
      ℕ) : ℝ) / n.choose r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c0 : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hrn
  have s0 := Real.sqrt_nonneg (r : ℝ)
  have ss := Real.mul_self_sqrt hr0.le
  -- r/n ≥ 1/3 - δ
  have h1 : (1 - 3 * δ) * n ≤ 3 * r := by
    rw [div_le_iff₀ (by positivity)] at hr'
    have h2 : 10 * Real.sqrt r ≤ 9 * δ * r := by nlinarith
    nlinarith
  -- C(n-2, r) n² ≤ C(n, r) (n-r)²
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : ((k + 1).choose r : ℝ) * (k + 1 - r) = (k + 1) * k.choose r := by
    rcases Nat.lt_or_ge (k + 1) r with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : k < r)]
      simp
    · have q : (k.choose r : ℝ) * (k + 1 : ℕ) = (k + 1).choose r * (k + 1 - r : ℕ)
      := by exact_mod_cast Nat.choose_mul_succ_eq k r
      rw [Nat.cast_sub h] at q
      push_cast at q
      linarith
  have e2 : ((k + 2).choose r : ℝ) * (k + 2 - r) = (k + 2) * (k + 1).choose r := by
    have q : ((k + 1).choose r : ℝ) * (k + 1 + 1 : ℕ) = (k + 2).choose r * (k + 2 - r : ℕ) := by
      exact_mod_cast Nat.choose_mul_succ_eq (k + 1) r
    rw [Nat.cast_sub hrn] at q
    push_cast at q
    linarith
  rw [show k + 2 - 2 = k from rfl, Nat.cast_sub (Nat.choose_le_choose r (by omega)), sub_div,
    div_self c0.ne']
  push_cast at h1 hn0
  have hrk : (r : ℝ) ≤ k + 2 := by exact_mod_cast hrn
  have e3 : (k.choose r : ℝ) / (k + 2).choose r ≤ (2 / 3 + δ) ^ 2 := by
    rw [div_le_iff₀ c0]
    have k1 : (0 : ℝ) < k + 1 := by positivity
    have w1 : (k + 2 - r : ℝ) ≤ (2 / 3 + δ) * (k + 2) := by linarith
    have w2 : (k + 1 - r : ℝ) ≤ (2 / 3 + δ) * (k + 1) := by linarith
    have p1 : (0 : ℝ) ≤ (k + 1).choose r := Nat.cast_nonneg _
    have z1 : (k.choose r : ℝ) ≤ (2 / 3 + δ) * (k + 1).choose r := by
      refine le_of_mul_le_mul_left ?_ k1
      rw [← e1]
      nlinarith
    have z2 : ((k + 1).choose r : ℝ) ≤ (2 / 3 + δ) * (k + 2).choose r := by
      refine le_of_mul_le_mul_left ?_ hn0
      rw [← e2]
      nlinarith
    nlinarith
  nlinarith

lemma sqrt_aux {x s : ℝ} (h : s * s = x) (h25 : 25 ≤ s) : 10 * s ≤ 2 / 5 * x := by nlinarith

/-- **The main step for large `r`**: a shifted family with at least as many members as the 2-star
  is the 2-star on the first two points. -/
theorem shifted_star_large : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (m : ℕ) (F : Finset (Finset (Fin (m + 2)))),
    3 * r + 1 ≤ m + 2 → (∀ S ∈ F, #S = r) →
    NoThreeDisjoint F → Shifted F → (m + 2).choose r - m.choose r ≤ #F → F = starU r 0 1 := by
  obtain ⟨θ, θ0, r₁, hcore⟩ := core_large (1 / 40) (by norm_num)
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 3 ∧ 2 * δ ≤ θ :=
    ⟨min (1 / 3) (θ / 2), lt_min (by norm_num) (by positivity), min_le_left _ _,
      by linarith [min_le_right (1 / 3) (θ / 2)]⟩
  obtain ⟨r₂, hr₂⟩ := exists_nat_ge ((10 / (9 * δ)) ^ 2)
  refine ⟨max 625 (max r₁ r₂), fun r hr m F hn hF h hs hc => ?_⟩
  have q1 : 625 ≤ r := (le_max_left _ _).trans hr
  have q2 : r₁ ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have q3 : r₂ ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  -- n ≥ 3r + 10√r is Theorem U1
  rcases le_or_gt ((3 * r : ℝ) + 10 * Real.sqrt r) (m + 2 : ℕ) with hbig | hsmall
  · exact shifted_star (by omega) hbig hF h hs hc
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  refine eq_star_of_dPart_empty h01 hF hc fun hD => ?_
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have sq25 : 25 ≤ Real.sqrt r := by
    rw [show (25 : ℝ) = Real.sqrt 625 by rw [show (625 : ℝ) = 25 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast q1)
  have sqd : 10 / (9 * δ) ≤ Real.sqrt r := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 / (9 * δ))]
    exact Real.sqrt_le_sqrt (hr₂.trans (by exact_mod_cast q3))
  have ss := Real.mul_self_sqrt hr0.le
  have ne : ∀ S ∈ F, S.Nonempty := fun S hS => card_pos.mp (by rw [hF S hS]; omega)
  -- 1. the Near-Star Lemma: many members avoid the first two points
  have e1 : (2 : ℝ) / 25 < (#(missing F r 0 1) + #(missing F r 1 0) : ℝ) / m.choose (r - 1) := by
    by_contra hcon
    exact absurd (near_star_lemma (by omega) (by omega) hF h h01 hD (not_lt.mp hcon)) (not_lt.mpr
      hc)
  have hB := card_bookkeeping (by omega : 1 ≤ r) hF h01
  rw [show m + 2 - 2 = m from rfl] at hB
  have hle := Nat.choose_le_choose r (by omega : m ≤ m + 2)
  have e2 : (#(missing F r 0 1) + #(missing F r 1 0) : ℝ) ≤ #((offC F).filter fun S => #S = r) := by
    have := card_dPart_le hF
    exact_mod_cast (by omega : #(missing F r 0 1) + #(missing F r 1 0) ≤ #((offC F).filter fun S =>
      #S = r))
  have e3 : 1 / 30 ≤ Av r (dl (dl (ind (upC F)))) := by
    rw [dl_dl_ind, Av_ind]
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [show k + 1 - 1 = k from rfl] at e1
    have c1 : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have c2 : (0 : ℝ) < m.choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [lt_div_iff₀ c1] at e1
    rw [le_div_iff₀ c2]
    have e4 : (m.choose (k + 1) : ℝ) * (k + 1 : ℕ) = m.choose k * (m - k : ℕ)
      := by exact_mod_cast Nat.choose_succ_right_eq m k
    have e5 : ((m - k : ℕ) : ℝ) ≤ 12 / 5 * (k + 1 : ℕ) := by
      have s1 := sqrt_aux ss sq25
      rw [Nat.cast_sub (by omega)]
      push_cast at hsmall s1 ⊢
      linarith
    have e6 : (m.choose (k + 1) : ℝ) ≤ 12 / 5 * m.choose k := by
      refine le_of_mul_le_mul_right ?_ hr0
      rw [e4]
      linarith [mul_le_mul_of_nonneg_left e5 c1.le]
    linarith
  -- 2. the densities do not drop if r is raised to ⌊(n-1)/3⌋
  set r' := (m + 1) / 3 with hr'
  have hup : IsUpperSet (upC F : Set (Finset (Fin (m + 2)))) := isUpperSet_upC F
  have hsi := SI_upC hs
  have d1 : 5 / 9 - θ ≤ Av r' (ind (upC F)) := by
    have k1 := star_density δ0 δ1 (by omega : 2 ≤ r) (by omega : r ≤ m + 2) sqd hsmall.le
    have k2 : Av r (ind (upC F)) = (#F : ℝ) / (m + 2).choose r := by
      rw [Av_ind]
      congr 2
      refine congrArg card ?_
      ext S
      rw [mem_filter]
      exact ⟨fun h' => (mem_upC_of_card hF h'.2).mp h'.1, fun h' => ⟨(mem_upC_of_card hF (hF S
        h')).mpr h', hF S h'⟩⟩
    have k3 : (((m + 2).choose r - (m + 2 - 2).choose r : ℕ) : ℝ) / (m + 2).choose r ≤ (#F : ℝ) /
      (m + 2).choose r :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
    have k4 := Av_le_up (by omega : r ≤ r') (by omega : r' ≤ m + 2) (u := ind (upC F)) (v :=
      ind (upC F)) fun Y Z _ _ hYZ => hsi.mono Y Z hYZ
    linarith
  have d2 : Av r (dl (dl (ind (upC F)))) ≤ Av r' (dl (dl (ind (upC F)))) :=
    Av_le_up (by omega) (by omega) fun Y Z _ _ hYZ => hsi.dl.dl.mono Y Z hYZ
  -- 3. the core
  have d3 := hcore r' (by omega) (m + 2 - 3 * r') (by omega) (by omega) m (ind (upC F)) (by omega)
    hsi
    (fun R => by unfold ind; split_ifs <;> simp) (fun R₁ R₂ R₃ p₁ p₂ p₃ ⟨o₁, o₂, o₃⟩ => by
      have mem : ∀ R, ind (upC F) R = 1 → ∃ X ∈ F, X ⊆ R := fun R hR => by
        by_contra hcon
        rw [ind, ite_eq_right (fun h' => hcon (mem_upC.mp h'))] at hR
        exact zero_ne_one hR
      obtain ⟨X₁, x₁, s₁⟩ := mem R₁ o₁
      obtain ⟨X₂, x₂, s₂⟩ := mem R₂ o₂
      obtain ⟨X₃, x₃, s₃⟩ := mem R₃ o₃
      exact h.elim ne x₁ x₂ x₃ (disjoint_of_subset_left s₁ (disjoint_of_subset_right s₂ p₁))
        (disjoint_of_subset_left s₁ (disjoint_of_subset_right s₃ p₂)) (disjoint_of_subset_left s₂
          (disjoint_of_subset_right s₃ p₃))) d1
  linarith

/-- For `r ≥ r₀` and `n ≥ 3r + 1` a family with at least as many members as the 2-star is a 2-star.
-/
theorem eq_star_of_le_large : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n, 3 * r + 1 ≤ n → ∀ F : Finset (Finset (Fin
    n)), (∀ S ∈ F, #S = r) → NoThreeDisjoint F →
    n.choose r - (n - 2).choose r ≤ #F → ∃ u v : Fin n, u ≠ v ∧ F = starU r u v := by
  obtain ⟨r₀, hr₀⟩ := shifted_star_large
  refine ⟨max 2 r₀, fun r hr n hn F => ?_⟩
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
  refine shift_induction (P := fun F => (∀ S ∈ F, #S = r) → NoThreeDisjoint F → n.choose r - (n -
    2).choose r ≤ #F →
    ∃ u v : Fin n, u ≠ v ∧ F = starU r u v) ?_ ?_ F
  · intro F hs hF h hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact ⟨0, 1, by simp, hr₀ r ((le_max_right _ _).trans hr) m F hn hF h hs hc⟩
  · intro F i j hij ih hF h hc
    obtain ⟨x, y, hxy, he⟩ := ih (sized_shift hF) (h.shift i j) (by rw [card_shift]; exact hc)
    exact star_of_shift hr2 (by omega) hF h hij.ne hxy he

/-- **Theorem U2 (the Erdős matching conjecture for three sets, for all large `r` and every `n ≥ 3r
  + 1`).**  There is `r₀` such that for all
`r ≥ r₀` and all `n ≥ 3r + 1` a family of `r`-subsets of `[n]` without three pairwise disjoint
    members has at most `C(n, r) - C(n-2, r)`
members. -/
theorem emc_large_r : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n, 3 * r + 1 ≤ n → ∀ F : Finset (Finset (Fin n)),
    (∀ S ∈ F, S.card = r) → NoThreeDisjoint F →
    F.card ≤ Nat.choose n r - Nat.choose (n - 2) r := by
  obtain ⟨r₀, hr₀⟩ := eq_star_of_le_large
  refine ⟨r₀, fun r hr n hn F hF h => ?_⟩
  by_contra hc
  obtain ⟨u, v, huv, he⟩ := hr₀ r hr n hn F hF h (not_le.mp hc).le
  rw [he, card_starU r huv] at hc
  exact hc le_rfl

/-- **Theorem U2, the case of equality**: exactly the 2-stars `{S : |S| = r, u ∈ S or v ∈ S}`,
  `u ≠ v`. -/
theorem emc_large_r_eq_iff : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n, 3 * r + 1 ≤ n → ∀ F : Finset (Finset (Fin
    n)), (∀ S ∈ F, S.card = r) → NoThreeDisjoint F →
    (F.card = Nat.choose n r - Nat.choose (n - 2) r ↔ ∃ u v : Fin n, u ≠ v ∧ F = univ.filter fun S
      => S.card = r ∧ (u ∈ S ∨ v ∈ S)) := by
  obtain ⟨r₀, hr₀⟩ := eq_star_of_le_large
  refine ⟨r₀, fun r hr n hn F hF h => ⟨fun he => hr₀ r hr n hn F hF h he.ge, ?_⟩⟩
  rintro ⟨u, v, huv, rfl⟩
  exact card_starU r huv

end UniformEMC
