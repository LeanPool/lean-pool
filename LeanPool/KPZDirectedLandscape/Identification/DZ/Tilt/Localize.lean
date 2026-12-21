/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.CameronMartin
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.LppBounds

/-!
# The tilted horizon localizes the metric composition (DZ (29), (30))

Deterministic part of DZ (arXiv:2412.13032) §3.4. Fix `x₀ ≤ ⋯ ≤ x_{k-1}`, a window `[-T, T]`
with `|x_i| + k + 2 ≤ T`, and inputs `B` whose last-passage suprema are genuine with linear
growth. For the tilt with `S = n`, `N = (k + 2) n` (`tiltFamily`) and any sheet `S` whose column
`z ↦ S(z, y)` decays faster than linearly, the `i`-th component `R^n_i` of the tilted horizon
satisfies

`(R^n_i ◇ S)(y) - R^n_i(x_i) → S(x_i, y)` as `n → ∞` (`tendsto_tilt_leftComp`).

The level coupling is removed by the steep common slope (`lppValue_add_le_decouple`) and the
spike of height `N` localizes the supremum at `x_i` (`tiltProfile_peak`).
-/

public section

open Set Filter Topology
open scoped NNReal

namespace KPZIdentification.DZ.Tilt

open KPZIdentification.DZ

/-- The tilt profiles as a sequence of levels (zero from level `k` on). -/
@[expose] noncomputable def tiltSeq {k : ℕ} (T S N : ℝ) (x : Fin k → ℝ) (j : ℕ) : C(ℝ, ℝ) :=
  if h : j < k then tiltProfile T S N (x ⟨j, h⟩) j else 0

theorem natExtend_tiltFamily {k : ℕ} {T : ℝ≥0} (S N : ℝ) {x : Fin k → ℝ} (hx : ∀ i, |x i| ≤ T)
    (B : Fin k → C(ℝ, ℝ)) :
    natExtend (tiltFamily T S N x B) = natExtend B + tiltSeq T S N x := by
  funext j
  by_cases h : j < k
  · ext t
    simp only [natExtend, tiltSeq, h, dite_true, Pi.add_apply, ContinuousMap.add_apply, tiltFamily]
    exact tiltPath_apply (hx _) S N j (B ⟨j, h⟩) t
  · ext t
    simp [natExtend, tiltSeq, h]

theorem tiltSeq_monotone_sub {k : ℕ} {T S N : ℝ} (hS : 0 ≤ S) (hN : 0 ≤ N) {x : Fin k → ℝ}
    (hx : Monotone x) {i j : ℕ} (hij : i < j) (hj : j < k) :
    Monotone (⇑(tiltSeq T S N x j) - ⇑(tiltSeq T S N x i)) := by
  simp only [tiltSeq, hj, hij.trans hj, ↓reduceDIte]
  exact monotone_tiltProfile_sub hS hN (by exact_mod_cast hij.le) (hx (Fin.mk_le_mk.mpr hij.le))

theorem tiltSeq_steep {k : ℕ} {T S N : ℝ} (hS : 0 ≤ S) (hN : 0 ≤ N) {x : Fin k → ℝ}
    (hx : Monotone x) {i j : ℕ} (hij : i < j) (hj : j < k) {y z : ℝ} (hy : -T ≤ y) (hyz : y ≤ z)
    (hz : z ≤ T) :
    S * (z - y) ≤ (tiltSeq T S N x j z - tiltSeq T S N x i z) -
      (tiltSeq T S N x j y - tiltSeq T S N x i y) := by
  simp only [tiltSeq, hj, hij.trans hj, ↓reduceDIte]
  have h1 := tiltProfile_sub_steep (i := (i : ℝ)) (j := (j : ℝ)) (S := S) hN
    (hx (show (⟨i, hij.trans hj⟩ : Fin k) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr hij.le)) hy hyz hz
  have hji : (1 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  have h2 : 0 ≤ ((j : ℝ) - i - 1) * (S * (z - y)) :=
    mul_nonneg (by linarith) (mul_nonneg hS (by linarith))
  nlinarith

/-- A supremum shifted by a constant. -/
theorem iSup_add_const_of_bddAbove {ι : Type*} [Nonempty ι] {g : ι → ℝ}
    (hg : BddAbove (range g)) (c : ℝ) : ⨆ z, (g z + c) = (⨆ z, g z) + c := by
  have hg' : BddAbove (range fun z => g z + c) := by
    obtain ⟨M, hM⟩ := hg
    exact ⟨M + c, by rintro _ ⟨z, rfl⟩; linarith [hM ⟨z, rfl⟩]⟩
  refine le_antisymm (ciSup_le fun z => by linarith [le_ciSup hg z]) ?_
  have : (⨆ z, g z) ≤ (⨆ z, (g z + c)) - c :=
    ciSup_le fun z => by linarith [le_ciSup hg' z]
  linarith

variable {k : ℕ} {T : ℝ≥0} {x : Fin k → ℝ} {B : Fin k → C(ℝ, ℝ)}

/-- **DZ (29), (30), deterministic form.** The tilted horizon localizes the metric composition
at `x_i`. -/
theorem tendsto_tilt_leftComp (hx : Monotone x) (hxT : ∀ i, |x i| + k + 2 ≤ T)
    (hB : ∀ i : Fin k, LppBdd i (natExtend B) ∧
      ∃ C A : ℝ, ∀ z, lppValue i (natExtend B) z ≤ C + A * |z|)
    (i : Fin k) {Sh : C(ℝ × ℝ, ℝ)} {y : ℝ}
    (hSh : ∀ A : ℝ, BddAbove (range fun z => Sh (z, y) + A * |z|)) :
    Tendsto (fun n : ℕ => leftComp (horizon (tiltFamily T n ((k + 2) * n) x B) i) Sh y -
      horizon (tiltFamily T n ((k + 2) * n) x B) i (x i)) atTop (𝓝 (Sh (x i, y))) := by
  set f := natExtend B
  set φ : ℕ → ℕ → C(ℝ, ℝ) := fun n => tiltSeq (T : ℝ) n ((k + 2) * n) x
  set xi := x i
  have hxi : |xi| + k + 2 ≤ T := hxT i
  have hik : (i : ℕ) < k := i.2
  have hik' : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hik
  have hxabs : ∀ j, |x j| ≤ T := fun j => by linarith [hxT j, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- the tilted horizon in terms of `lppValue`
  have hR : ∀ (n : ℕ) z, horizon (tiltFamily T n ((k + 2) * n) x B) i z =
      lppValue i (f + φ n) z - lppValue i (f + φ n) 0 := fun n z => by
    rw [horizon_apply, natExtend_tiltFamily _ _ hxabs]
  have hS0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have hN0 : ∀ n : ℕ, (0 : ℝ) ≤ (k + 2) * n := fun n => by positivity
  have hmono : ∀ n : ℕ, ∀ i' j, i' < j → j ≤ (i : ℕ) → Monotone (⇑(φ n j) - ⇑(φ n i')) :=
    fun n i' j hij hj => tiltSeq_monotone_sub (hS0 n) (hN0 n) hx hij (by omega)
  obtain ⟨hfb, C, A, hgrowth⟩ := hB i
  obtain ⟨M, hM⟩ := hSh A
  have hglob : ∀ n : ℕ, LppBdd i (f + φ n) ∧
      ∀ z, lppValue i (f + φ n) z ≤ lppValue i f z + φ n i z :=
    fun n => lppValue_add_le i f (φ n) hfb (hmono n)
  have hφi : ∀ n : ℕ, φ n i = tiltProfile T n ((k + 2) * n) xi i := fun n => by
    simp only [φ, tiltSeq, hik, ↓reduceDIte]; rfl
  have hpeak : ∀ (n : ℕ) z, φ n i z - φ n i xi ≤ -(2 * n) * min |z - xi| 2 := fun n z => by
    rw [hφi]
    have h := tiltProfile_peak (T := T) (S := n) (N := (k + 2) * n) (j := (i : ℕ))
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (mul_nonneg (Nat.cast_nonneg _) (hS0 n))
      (by nlinarith [hS0 n]) z
    have hmin : 0 ≤ min |z - xi| 2 := le_min (abs_nonneg _) (by norm_num)
    have : (2 * n : ℝ) * min |z - xi| 2 ≤ ((k + 2) * n - (i : ℕ) * n) * min |z - xi| 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [hS0 n]) hmin
    linarith
  -- the localized supremum
  set W : ℕ → ℝ → ℝ := fun n z => lppValue i (f + φ n) z - lppValue i (f + φ n) xi + Sh (z, y)
  have hlow : ∀ n : ℕ, f i xi + φ n i xi ≤ lppValue i (f + φ n) xi := fun n =>
    le_lppValue i (f + φ n) (hglob n).1 xi
  have hWbound : ∀ (n : ℕ) z, W n z ≤ C + M - f i xi - (2 * n) * min |z - xi| 2 := by
    intro n z
    have h1 := (hglob n).2 z
    have h2 := hgrowth z
    have h3 : Sh (z, y) + A * |z| ≤ M := hM ⟨z, rfl⟩
    have h4 := hpeak n z
    have h5 := hlow n
    simp only [W]
    linarith
  have hWbdd : ∀ n : ℕ, BddAbove (range (W n)) := fun n =>
    ⟨C + M - f i xi, by
      rintro _ ⟨z, rfl⟩
      have := hWbound n z
      have : 0 ≤ (2 * n : ℝ) * min |z - xi| 2 :=
        mul_nonneg (by linarith [hS0 n]) (le_min (abs_nonneg _) (by norm_num))
      linarith⟩
  have hval : ∀ n : ℕ, leftComp (horizon (tiltFamily T n ((k + 2) * n) x B) i) Sh y -
      horizon (tiltFamily T n ((k + 2) * n) x B) i xi = ⨆ z, W n z := fun n => by
    unfold leftComp
    simp only [hR]
    have : ∀ z, lppValue i (f + φ n) z - lppValue i (f + φ n) 0 + Sh (z, y) =
        W n z + (lppValue i (f + φ n) xi - lppValue i (f + φ n) 0) := fun z => by
      simp only [W]; ring
    simp only [this]
    rw [iSup_add_const_of_bddAbove (hWbdd n)]
    ring
  simp only [hval]
  have hlower : ∀ n : ℕ, Sh (xi, y) ≤ ⨆ z, W n z := fun n => by
    have := le_ciSup (hWbdd n) xi
    simp only [W, sub_self, zero_add] at this
    exact this
  -- the upper bound
  have hupper : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (⨆ z, W n z) ≤ Sh (xi, y) + ε / 2 := by
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := lppValue_add_le_decouple i f hfb (xi - 1) (xi + 1) (ε / 4)
      (by positivity)
    set h : ℝ → ℝ := fun z => f i z - f i xi + Sh (z, y) - Sh (xi, y)
    have hhc : Continuous h :=
      (((f i).continuous.sub continuous_const).add
        (Sh.continuous.comp (continuous_id.prodMk continuous_const))).sub continuous_const
    obtain ⟨δ, hδ, hhδ⟩ := Metric.continuous_iff.mp hhc xi (ε / 4) (by positivity)
    obtain ⟨H, hH⟩ := (isCompact_Icc (a := xi - 1) (b := xi + 1)).exists_bound_of_continuousOn
      hhc.continuousOn
    have hδ' : 0 < min δ 1 := lt_min hδ one_pos
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max S₀ (max (H / (2 * min δ 1))
      ((C + M - f i xi - Sh (xi, y)) / 2)))
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hn' : (max S₀ (max (H / (2 * min δ 1)) ((C + M - f i xi - Sh (xi, y)) / 2))) ≤ n :=
      hn₀.trans (by exact_mod_cast hn)
    have hnS : S₀ ≤ n := (le_max_left _ _).trans hn'
    have hnH : H ≤ 2 * n * min δ 1 := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hn'
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hnC : C + M - f i xi - Sh (xi, y) ≤ 2 * n := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hn'
      linarith
    have hdec := hS₀ n hnS (φ n) (hmono n) (fun i' j hij hj y' z' hy' hyz' hz' =>
      tiltSeq_steep (hS0 n) (hN0 n) hx hij (by omega)
        (by linarith [neg_abs_le xi, (by exact_mod_cast hj : (j : ℝ) ≤ (i : ℕ))])
        hyz' (by linarith [le_abs_self xi]))
    refine ciSup_le fun z => ?_
    rcases le_or_gt 1 |z - xi| with hfar | hnear
    · have hmin : 1 ≤ min |z - xi| 2 := le_min hfar (by norm_num)
      have := hWbound n z
      have : (2 * n : ℝ) * 1 ≤ 2 * n * min |z - xi| 2 :=
        mul_le_mul_of_nonneg_left hmin (by linarith [hS0 n])
      linarith
    · have hz := abs_lt.mp hnear
      have hd := hdec z (by linarith) (by linarith)
      have hlo := hlow n
      have hpk := hpeak n z
      rw [min_eq_left (by linarith : |z - xi| ≤ 2)] at hpk
      have hWz : W n z ≤ h z + Sh (xi, y) + ε / 4 - 2 * n * |z - xi| := by
        simp only [W, h]
        linarith
      rcases lt_or_ge |z - xi| (min δ 1) with hsm | hbig
      · have := hhδ z (by rw [Real.dist_eq]; exact hsm.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at this
        have hh0 : h xi = 0 := by simp only [h]; ring
        rw [hh0, sub_zero] at this
        have := (abs_lt.mp this).2
        have : 0 ≤ 2 * n * |z - xi| := mul_nonneg (by linarith [hS0 n]) (abs_nonneg _)
        linarith
      · have hHz := hH z ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs] at hHz
        have := (abs_le.mp hHz).2
        have : 2 * n * min δ 1 ≤ 2 * n * |z - xi| :=
          mul_le_mul_of_nonneg_left hbig (by linarith [hS0 n])
        linarith
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hlower n),
    fun a ha => ?_⟩
  filter_upwards [hupper (a - Sh (xi, y)) (by linarith)] with n hn
  linarith

end KPZIdentification.DZ.Tilt

end
