/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.IIPE

/-!
# Theorem C: (ii) ⇒ (PE) ⇒ (i), and (i) ⇔ (ii) (paper, Sections 7.4–7.5)

* `PE_ii`: Step 5 of Proposition `local-poisson`: (PE) up to a radius `r_*`, from the Lipschitz
  estimate at approximate continuity points, McShane's extension and Lemma
  `Lipschitz-calculus`(a);
* `ii_to_i`: **Theorem C, (ii) ⇒ (i)** for nontrivial `X`;
* `theoremC_i_iff_ii`: **Theorem C, (i) ⇔ (ii)**.

The radius `r_* = min(c_nR₀, R₀/2, d(a,b)/4)` (for two distinct points `a, b`) replaces the
paper's Step 6 (large radii): (PE) is only needed up to some positive radius.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace IIKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  {scope : PoissonScope} (G : IIKernel X scope)

/-- **Proposition `local-poisson`** (small radii): (PE) up to `r_*`. -/
theorem PE_ii {R0 c C cn rr : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hC : 0 ≤ C) (hCY : G.CY R0 C) (hcn : 0 < cn)
    (hndl : ∀ s : ℝ, 0 < s → s ≤ cn * R0 → ∀ z w : X, dist z w ≤ 4 * s →
      cn / (G.μ (ball z s)).toReal ≤ G.p (s ^ 2) z w)
    (hcont : ∀ (U : Set X) (h : X → ℝ), IsOpen U → G.S.Poisson U h (fun _ => 0) →
      ∃ h' : X → ℝ, ContinuousOn h' U ∧ ∀ᵐ x ∂G.μ, x ∈ U → h x = h' x)
    (hrr : 0 < rr) (hrrc : rr ≤ cn * R0) (hrrR : 2 * rr ≤ R0)
    (hfar : ∀ x : X, ∃ y, 2 * rr ≤ dist x y) :
    G.S.PE rr (4 * C + 24 * C * (c ^ 3 / cn) + 18 * (c ^ 3 / cn)) := by
  intro z r hr hrr' f g M M' hP hM hM'
  rw [G.S_μ, G.S_Γ]
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  have := unifLocDoubling_of_doubling (by linarith : 0 < R0) (by linarith) hD
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self (by linarith)))
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' z (mem_ball_self (by linarith)))
  set K1 := c ^ 3 / cn with hK1
  have hK10 : 0 ≤ K1 := by positivity
  obtain ⟨hfm, -⟩ := G.Poisson_meas _ _ _ hP
  have hfi : IntegrableOn f (ball z (2 * r)) G.μ :=
    IntegrableOn.of_bound (G.measure_ball_lt_top z _) hfm.aestronglyMeasurable M (by
      rw [ae_restrict_iff' measurableSet_ball]
      exact ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx)
  have hAC := approx_cont (μ := G.μ) isOpen_ball hfi
  set L := 4 * C * (M + K1 * r ^ 2 * M') / r + 20 * C * K1 * r * M' + 18 * K1 * r * M' with hL
  have hL0 : 0 ≤ L := by positivity
  -- the Lipschitz estimate at approximate continuity points
  have hpair : ∀ x ∈ ball z r, ∀ y, ApproxCont G.μ f x → ApproxCont G.μ f y →
      dist x y ≤ r / 9 → |f x - f y| ≤ L * dist x y := by
    intro x hx y hxa hya hd
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · rw [← h0, dist_eq_zero.1 h0.symm, sub_self, abs_zero, mul_zero]
    have hsub : ball x r ⊆ ball z (2 * r) := by
      intro w hw; rw [mem_ball] at hx hw ⊢; have := dist_triangle w x z; linarith
    obtain ⟨y0, hy0⟩ := hfar x
    exact G.lipschitz_lebesgue hc hD hC hCY hcn hndl hcont hr (hrr'.trans hrrc) (by linarith)
      (by linarith) (G.Poisson_mono _ _ _ _ hP isOpen_ball hsub) (fun w hw => hM w (hsub hw))
      (fun w hw => hM' w (hsub hw)) hxa hya h0 hd
  -- local Lipschitz versions
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have := hDc.to_subtype
  have hw : ∀ w : D, ∀ᵐ x ∂G.μ, x ∈ ball z r ∩ ball (w : X) (r / 18) →
      Real.sqrt (G.Γ f x) ≤ L := by
    intro w
    set V := ball z r ∩ ball (w : X) (r / 18) with hV
    have hVo : IsOpen V := isOpen_ball.inter isOpen_ball
    set E := {x | x ∈ V ∧ ApproxCont G.μ f x} with hE
    have hLip : LipschitzOnWith L.toNNReal f E := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ hL0, Real.dist_eq]
      refine hpair x hx.1.1 y hx.2 hy.2 ?_
      have h1 := hx.1.2; have h2 := hy.1.2
      rw [mem_ball] at h1 h2
      have := dist_triangle x w y; rw [dist_comm (w : X) y] at this; linarith
    obtain ⟨F, hFL, hFeq⟩ := hLip.extend_real
    have hae : ∀ᵐ x ∂G.μ, x ∈ V → f x = F x := by
      filter_upwards [hAC] with x hx hxV
      exact hFeq ⟨hxV, hx (ball_subset_ball (by linarith) hxV.1)⟩
    have hΓeq := G.Γ_ae V f F hVo hae
    have hΓF := (G.lipschitz (U := V) hVo hFL.lipschitzOnWith).2
    rw [ae_restrict_iff' hVo.measurableSet] at hΓF
    filter_upwards [hΓeq, hΓF] with x h1 h2 hxV
    rw [h1 hxV]
    have := Real.sqrt_le_sqrt (h2 hxV)
    rwa [Real.coe_toNNReal _ hL0, Real.sqrt_sq hL0] at this
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ae_all_iff.2 hw] with y hy hyB
  obtain ⟨w, hwD, hyw⟩ := hDd.exists_dist_lt y (show 0 < r / 18 by positivity)
  refine (hy ⟨w, hwD⟩ ⟨hyB, by rw [mem_ball]; exact hyw⟩).trans ?_
  -- `L ≤ C_PE (M/r + rM')`
  have e : L = 4 * C * (M / r) + (24 * C * K1 + 18 * K1) * (r * M') := by
    rw [hL]; field_simp; ring
  rw [e]
  have h1 : 0 ≤ M / r := by positivity
  have h2 : 0 ≤ r * M' := by positivity
  nlinarith [mul_nonneg (by positivity : 0 ≤ 24 * C * K1 + 18 * K1) h1,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C) h2]

omit [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [ProperSpace X] [GeodesicSpace X] [BorelSpace X] in
/-- In a nontrivial metric space, some distance is attained from every point. -/
lemma exists_far [Nontrivial X] : ∃ ρ > 0, ∀ x : X, ∃ y, ρ ≤ dist x y := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  refine ⟨dist a b / 2, by have := dist_pos.2 hab; positivity, fun x => ?_⟩
  have := dist_triangle a x b; rw [dist_comm a x] at this
  by_cases h : dist a b / 2 ≤ dist x a
  · exact ⟨a, h⟩
  · exact ⟨b, by linarith⟩

/-- **Theorem C, (ii) ⇒ (i)**: volume doubling, `(P_{R₀})` and `(CY_{R₀})` give the kernel
Li–Yau inequality `LY(A, Λ, δ)` (for nontrivial `X`). -/
theorem ii_to_i [Nontrivial X] {R0 c CP C : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hP : PoincR0 G.μ G.Γ G.Floc R0 CP) (hC : 0 ≤ C) (hCY : G.CY R0 C) (hR0 : 0 < R0) :
    ∃ A Λ δ : ℝ, 0 ≤ A ∧ 0 ≤ Λ ∧ 1 ≤ δ ∧ G.LY A Λ δ := by
  obtain ⟨cn, hcn, hndl⟩ := G.local_ndl_at R0 c CP hR0 hc hD hP
  have hcont := G.harm_cont R0 c CP hR0 hc hD hP
  obtain ⟨ρ, hρ, hfar⟩ := exists_far (X := X)
  set rr := min (cn * R0) (min (R0 / 2) (ρ / 2)) with hrr
  have hrr0 : 0 < rr := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrrc : rr ≤ cn * R0 := min_le_left _ _
  have hrr2 : rr ≤ min (R0 / 2) (ρ / 2) := min_le_right _ _
  have hrrR : 2 * rr ≤ R0 := by
    have := hrr2.trans (min_le_left (R0 / 2) (ρ / 2)); linarith
  have hfar' : ∀ x : X, ∃ y, 2 * rr ≤ dist x y := fun x => by
    obtain ⟨y, hy⟩ := hfar x
    have := hrr2.trans (min_le_right (R0 / 2) (ρ / 2))
    exact ⟨y, by linarith⟩
  have hPE := G.PE_ii hc hD hC hCY hcn hndl hcont hrr0 hrrc hrrR hfar'
  obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI_at R0 c CP hR0 hc hD hP
  set r0 := min rr (c' * R0) with hr0
  have hr00 : 0 < r0 := lt_min hrr0 (by positivity)
  have hPHI0 : G.S.PHI r0 CPH := fun s z r hr hrr =>
    hPHI s z r hr (hrr.trans (min_le_right _ _))
  set CPE := 4 * C + 24 * C * (c ^ 3 / cn) + 18 * (c ^ 3 / cn) with hCPE
  have hCPE0 : 0 ≤ CPE := by positivity
  have hPE0 : G.S.PE r0 CPE := fun z r hr hrr =>
    hPE z r hr (hrr.trans (min_le_left _ _))
  set δ := max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) with hδ
  set K := 4 * theta0 3 CPH + 16 * 3 ^ 2 with hK
  have hθ := theta0_nonneg (b := 3) hCPH
  refine ⟨δ * K * 4, δ * K * (1 / r0 ^ 2), δ, by positivity, by positivity, le_max_left _ _,
    fun t ht x => ⟨G.logp_Floc t ht x, ?_⟩⟩
  have h := G.S.hub_kernel hr00 hPHI0 hPE0 hCPH hCPE0 (p := G.p) (p' := G.p') (x := x)
    (G.kernel_sol x) (fun s hs y => G.pos s hs x y) ht
  rw [G.S_μ, G.S_Γ] at h
  filter_upwards [h] with y hy
  change G.Γ (fun y => Real.log (G.p t x y)) y ≤ δ * (G.p' t x y / G.p t x y) +
    δ * K * (1 / r0 ^ 2) + δ * K * 4 / t
  have e : δ * K * (4 / t + 1 / r0 ^ 2) = δ * K * (1 / r0 ^ 2) + δ * K * 4 / t := by ring
  linarith

/-- **Theorem C, (i) ⇔ (ii)** (for nontrivial `X`). -/
theorem theoremC_i_iff_ii [Nontrivial X] {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ c CP C : ℝ, 1 ≤ c ∧ 0 ≤ C ∧
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      PoincR0 G.μ G.Γ G.Floc R0 CP ∧ G.CY R0 C) := by
  have hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 :=
    fun y x t ht => geo_step y x t ht
  constructor
  · intro h
    obtain ⟨c, Cw, hc, hCw, hD, hwBE⟩ := (G.toLinkKernel.theoremC_i_iff_iii hR0).1 h
    have hP := G.toLinkKernel.poincR0_iii hgeo hc hD hCw hwBE hR0
    obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI_at R0 c _ hR0 hc hD hP
    have hCY := G.toCYKernel.cheng_yau hgeo hc hD hCw hwBE hR0 (by positivity) hCPH hPHI
    refine ⟨c, _, _, hc, ?_, hD, hP, hCY⟩
    have he := G.toLinkKernel.eta2_pos (c := c) hCw
    have := G.cutC_nonneg c Cw
    unfold CYKernel.CCY; positivity
  · rintro ⟨c, CP, C, hc, hC, hD, hP, hCY⟩
    obtain ⟨A, Λ, δ, hA, hΛ, hδ, hLY⟩ := G.ii_to_i hc hD hP hC hCY hR0
    set A' := max 1 (max A (Λ * R0 ^ 2)) with hA'
    refine ⟨A', δ, lt_of_lt_of_le one_pos (le_max_left _ _), by linarith, ?_⟩
    refine G.LY_mono hLY ((le_max_left _ _).trans (le_max_right _ _)) ?_
    rw [le_div_iff₀ (by positivity)]
    exact (le_max_right _ _).trans (le_max_right _ _)

end IIKernel

end LiYau
