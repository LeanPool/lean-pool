/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.StepSix

/-!
# Theorem C, (ii) ⇒ (i), with scale-free constants on every nontrivial space

`IICKernel.ii_to_i_unif_gen`: (ii) at the scale `R₀` gives `LY(A, A/R₀², δ)` with `A`, `δ`
depending only on `c`, `C_P`, `C`. On a bounded space of diameter `D`, (PE) is proved up to
`κR₀` with a scale-free constant: up to `D/8` by Step 5 (`PE_ii`), up to `2D` by `PE_extend`
(`k = 16`), and for `r > 2D` (then `B(z,r) = X`) by the Doeblin bound `osc_bound` applied with
`T = (D/4)²`, `p_T ≥ c_n/μ(X)` (`local_ndl`), followed by Step 5 at the radius `D/8` for `f - m`.

`IICKernel.theoremC_scale_invariant_gen`: `LY(A, 0, δ)` ⇔ (ii) at every scale with the same
constants, on every nontrivial space.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace IICKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  {scope : PoissonScope} (G : IICKernel X scope)

/-- **Theorem C, (ii) ⇒ (i)**, constants depending only on `c`, `C_P`, `C` (any nontrivial `X`). -/
theorem ii_to_i_unif_gen [Nontrivial X] {c CP C : ℝ} (hc : 1 ≤ c) (hC : 0 ≤ C) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ R0 : ℝ, 0 < R0 →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) →
      PoincR0 G.μ G.Γ G.Floc R0 CP → G.CY R0 C → G.LY A (A / R0 ^ 2) δ := by
  obtain ⟨cn, hcn, hndl⟩ := G.local_ndl c CP hc
  obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI c CP hc
  set κ := min (min cn (1 / 2)) c' with hκ
  have hκ0 : 0 < κ := lt_min (lt_min hcn (by norm_num)) hc'
  have hκcn : κ ≤ cn := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκc' : κ ≤ c' := min_le_right _ _
  set CPE0 := 4 * C + 24 * C * (c ^ 3 / cn) + 18 * (c ^ 3 / cn) with hCPE0
  have hCPE00 : 0 ≤ CPE0 := by positivity
  set CPE := max (16 * CPE0) (CPE0 * (1 / cn + 1 / 8)) with hCPEdef
  have hCPE0 : 0 ≤ CPE := le_trans (by positivity) (le_max_left _ _)
  set δ := max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) with hδ
  set K := 4 * theta0 3 CPH + 16 * 3 ^ 2 with hK
  have hθ := theta0_nonneg (b := 3) hCPH
  have hK0 : 0 < K := by positivity
  have hδ1 : 1 ≤ δ := le_max_left _ _
  set A := max (δ * K * 4) (δ * K / κ ^ 2) with hAdef
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨A, δ, hA, by linarith, fun R0 hR0 hD hP hCY => ?_⟩
  have hcont := G.harm_cont R0 c CP hR0 hc hD hP
  have hndlR := hndl R0 hR0 hD hP
  have hκR : κ * R0 ≤ cn * R0 := mul_le_mul_of_nonneg_right hκcn hR0.le
  have hκR2 : κ * R0 ≤ 1 / 2 * R0 := mul_le_mul_of_nonneg_right hκ2 hR0.le
  -- (PE) up to `κR₀` with the constant `CPE`
  have hPEκ : G.S.PE (κ * R0) CPE := by
    by_cases hunb : ∀ (x : X) (ρ : ℝ), ∃ y, ρ ≤ dist x y
    · set rr := min (cn * R0) (1 / 2 * R0) with hrr
      have hrr0 : 0 < rr := lt_min (by positivity) (by positivity)
      have hrrR : 2 * rr ≤ R0 := by have := min_le_right (cn * R0) (1 / 2 * R0); linarith
      have hPE := G.PE_ii hc hD hC hCY hcn hndlR hcont hrr0 (min_le_left _ _) hrrR
        (fun x => hunb x (2 * rr))
      refine G.PE_mono_radius (G.PE_mono_const hPE
        ((by linarith : CPE0 ≤ 16 * CPE0).trans (le_max_left _ _))) ?_
      exact le_min hκR hκR2
    push Not at hunb
    obtain ⟨x0, ρ0, hρ0⟩ := hunb
    have hbd : Bornology.IsBounded (univ : Set X) :=
      (isBounded_ball (x := x0) (r := ρ0)).subset fun y _ => by
        rw [mem_ball, dist_comm]; exact hρ0 y
    have hKc : IsCompact (univ : Set X) := isCompact_of_isClosed_isBounded isClosed_univ hbd
    set D := diam (univ : Set X) with hDdef
    have hdist : ∀ x y : X, dist x y ≤ D := fun x y =>
      dist_le_diam_of_mem hbd (mem_univ _) (mem_univ _)
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have hD0 : 0 < D := (dist_pos.2 hab).trans_le (hdist a b)
    have hfarD : ∀ x : X, ∃ y, D / 4 ≤ dist x y := by
      intro x; by_contra hn; push Not at hn
      have : D ≤ D / 2 := diam_le_of_forall_dist_le (by positivity) fun y _ y' _ => by
        linarith [dist_triangle y x y', dist_comm y x, hn y, hn y']
      linarith
    set rr := min (min (cn * R0) (1 / 2 * R0)) (D / 8) with hrr
    have hrr0 : 0 < rr := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hrrc : rr ≤ cn * R0 := (min_le_left _ _).trans (min_le_left _ _)
    have hrr2 : rr ≤ 1 / 2 * R0 := (min_le_left _ _).trans (min_le_right _ _)
    have hrrR : 2 * rr ≤ R0 := by linarith
    have hrrD : rr ≤ D / 8 := min_le_right _ _
    have hPE := G.PE_ii hc hD hC hCY hcn hndlR hcont hrr0 hrrc hrrR
      (fun x => let ⟨y, hy⟩ := hfarD x; ⟨y, by linarith⟩)
    have hPE16 := G.PE_extend (k := 16) hCPE00 (by norm_num) hPE
    intro z r hr hrr' f g M M' hPf hM hM'
    by_cases hlarge : 2 * D < r
    swap
    · push Not at hlarge
      have hr16 : r ≤ 16 * rr := by
        have : r / 16 ≤ rr := le_min (le_min (by linarith) (by linarith)) (by linarith)
        linarith
      exact G.PE_mono_const hPE16 (le_max_left _ _) z r hr hr16 f g M M' hPf hM hM'
    -- large radii: `B(z, 2r) = X`
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self (by linarith)))
    have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' z (mem_ball_self (by linarith)))
    have hall2 : ∀ y, y ∈ ball z (2 * r) := fun y => by
      rw [mem_ball, dist_comm]; linarith [hdist z y]
    have hU : ball z (2 * r) = univ := eq_univ_of_forall hall2
    rw [hU] at hPf
    have hMa : ∀ y, |f y| ≤ M := fun y => hM y (hall2 y)
    have hM'a : ∀ y, |g y| ≤ M' := fun y => hM' y (hall2 y)
    have : IsLocallyFiniteMeasure G.μ :=
      ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
    have hfin : G.μ univ < ⊤ := hKc.measure_lt_top
    have := G.isOpenPosMeasure
    set V := (G.μ univ).toReal with hV
    have hV0 : 0 < V :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos G.μ univ_nonempty).ne' hfin.ne
    set s := D / 4 with hs
    have hs0 : 0 < s := by positivity
    have hscn : s ≤ cn * R0 := by linarith
    have hlow : ∀ w y, cn / V ≤ G.p (s ^ 2) w y := by
      intro w y
      have h1 := hndlR s hs0 hscn w y (by rw [hs]; linarith [hdist w y])
      refine le_trans ?_ h1
      have hb0 : 0 < (G.μ (ball w s)).toReal :=
        ENNReal.toReal_pos (measure_ball_pos G.μ w hs0).ne' (G.measure_ball_lt_top w s).ne
      exact div_le_div_of_nonneg_left hcn.le hb0
        (ENNReal.toReal_mono hfin.ne (measure_mono (subset_univ _)))
    obtain ⟨m, hm⟩ := G.osc_bound hKc hPf hMa hM'a (by positivity) (div_pos hcn hV0) hlow
    set Kf := 2 * s ^ 2 * M' / (cn / V * V) with hKf
    have hKf0 : 0 ≤ Kf := by positivity
    set f' : X → ℝ := fun y => max m (min (m + Kf) (f y)) with hf'
    have hff' : ∀ᵐ y ∂G.μ, y ∈ univ → f y = f' y := by
      filter_upwards [hm] with y hy _
      simp only [hf']; rw [min_eq_right hy.2, max_eq_right hy.1]
    have hm' : Measurable f' :=
      measurable_const.max (measurable_const.min (G.Poisson_meas _ _ _ hPf).1)
    have hP' := PoissonScope.apply (G.Poisson_ae univ f f' g isOpen_univ hPf hff') hm'
    have hPu := G.Poisson_lin univ f' g (fun _ => m) (fun _ => 0) 1 (-1) hP'
      (G.Poisson_const univ isOpen_univ m)
    set u : X → ℝ := fun x => 1 * f' x + -1 * m with hu
    have hub : ∀ y, |u y| ≤ Kf := fun y => by
      have h1 : m ≤ f' y := le_max_left _ _
      have h2 : f' y ≤ m + Kf := max_le (by linarith) (min_le_left _ _)
      change |1 * f' y + -1 * m| ≤ Kf
      rw [abs_le]; constructor <;> linarith
    set ρ := D / 8 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρrr : ρ ≤ rr := le_min (le_min (by linarith) (by linarith)) le_rfl
    have hu_loc : ∀ᵐ y ∂G.μ, y ∈ univ → Real.sqrt (G.Γ u y) ≤ CPE0 * (Kf / ρ + ρ * M') := by
      refine G.ae_of_local fun x _ => ⟨ρ, hρ0, ?_⟩
      have h := hPE x ρ hρ0 hρrr u (fun x => 1 * g x + -1 * 0) Kf M'
        (G.Poisson_mono _ _ _ _ hPu isOpen_ball (subset_univ _)) (fun y _ => hub y)
        (fun y _ => by simpa using hM'a y)
      rw [ae_restrict_iff' measurableSet_ball, G.S_μ, G.S_Γ] at h
      exact h
    have hΓc : ∀ᵐ y ∂G.μ, G.Γ (fun _ => m) y ≤ 0 := by
      have h := (G.lipschitz isOpen_univ (LipschitzWith.const (α := X) m).lipschitzOnWith).2
      rw [Measure.restrict_univ] at h
      filter_upwards [h] with y hy; simpa using hy
    have hFu : G.Floc univ u := PoissonScope.apply (G.Poisson_Floc _ _ _ hPu) isOpen_univ
    have hFm : G.Floc univ (fun _ : X => m) :=
      (G.lipschitz isOpen_univ (LipschitzWith.const (α := X) m).lipschitzOnWith).1
    have hsub := G.tk_add_le isOpen_univ hFu hFm
    rw [Measure.restrict_univ] at hsub
    have hΓf := G.Γ_ae univ f f' isOpen_univ hff'
    have key : f' = fun x => u x + (fun _ : X => m) x := by
      funext x; simp only [hu]; ring
    have e : CPE0 * (Kf / ρ + ρ * M') = CPE0 * (1 / cn + 1 / 8) * (D * M') := by
      rw [hKf, hρ, hs]; field_simp; ring
    have hnum : CPE0 * (Kf / ρ + ρ * M') ≤ CPE * (M / r + r * M') :=
      calc CPE0 * (Kf / ρ + ρ * M') = CPE0 * (1 / cn + 1 / 8) * (D * M') := e
        _ ≤ CPE * (D * M') := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ CPE * (r * M') :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hM'0) hCPE0
        _ ≤ CPE * (M / r + r * M') :=
            mul_le_mul_of_nonneg_left (by linarith [div_nonneg hM0 hr.le]) hCPE0
    rw [ae_restrict_iff' measurableSet_ball, G.S_μ, G.S_Γ]
    filter_upwards [hu_loc, hΓc, hsub, hΓf] with y hy1 hy2 hy3 hy4 _
    rw [hy4 (mem_univ _)]
    have hy3' : Real.sqrt (G.Γ f' y) ≤ Real.sqrt (G.Γ u y) + Real.sqrt (G.Γ (fun _ => m) y) := by
      rw [key]; exact hy3
    have hc0 : Real.sqrt (G.Γ (fun _ => m) y) = 0 := Real.sqrt_eq_zero'.2 hy2
    linarith [hy1 (mem_univ _)]
  -- (PHI) and Proposition `hub-LY`(b)
  have hr00 : 0 < κ * R0 := mul_pos hκ0 hR0
  have hPHI0 : G.S.PHI (κ * R0) CPH := fun s z r hr hrr =>
    hPHI R0 hR0 hD hP s z r hr (hrr.trans (mul_le_mul_of_nonneg_right hκc' hR0.le))
  have hLY : G.LY (δ * K * 4) (δ * K * (1 / (κ * R0) ^ 2)) δ := by
    refine fun t ht x => ⟨G.logp_Floc t ht x, ?_⟩
    have h := G.S.hub_kernel hr00 hPHI0 hPEκ hCPH hCPE0 (p := G.p) (p' := G.p') (x := x)
      (G.kernel_sol x) (fun s hs y => G.pos s hs x y) ht
    rw [G.S_μ, G.S_Γ] at h
    filter_upwards [h] with y hy
    change G.Γ (fun y => Real.log (G.p t x y)) y ≤ δ * (G.p' t x y / G.p t x y) +
      δ * K * (1 / (κ * R0) ^ 2) + δ * K * 4 / t
    have e : δ * K * (4 / t + 1 / (κ * R0) ^ 2) =
        δ * K * (1 / (κ * R0) ^ 2) + δ * K * 4 / t := by ring
    linarith
  refine G.LY_mono hLY (le_max_left _ _) ?_
  rw [mul_pow, mul_one_div, ← div_div]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Theorem C, (i) ⇔ (ii), scale-invariant form**, on every nontrivial space. -/
theorem theoremC_scale_invariant_gen [Nontrivial X] :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ c CP C : ℝ, 1 ≤ c ∧ 0 ≤ C ∧ ∀ R0 : ℝ, 0 < R0 →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      PoincR0 G.μ G.Γ G.Floc R0 CP ∧ G.CY R0 C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, CP, C, hc, hC, h⟩ := G.toIIKernel.i_to_ii_unif hA hδ
    exact ⟨c, CP, C, hc, hC, fun R0 hR0 =>
      h R0 hR0 (G.LY_mono hLY le_rfl (by positivity))⟩
  · rintro ⟨c, CP, C, hc, hC, h⟩
    obtain ⟨A, δ, hA, hδ, hLY⟩ := G.ii_to_i_unif_gen hc hC
    exact ⟨A, δ, hA, hδ, G.toIIKernel.LY_of_forall_scales hA.le fun R0 hR0 =>
      let ⟨hD, hP, hCY⟩ := h R0 hR0; hLY R0 hR0 hD hP hCY⟩

end IICKernel

end LiYau
