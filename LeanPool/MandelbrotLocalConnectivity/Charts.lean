/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PrimitiveSize

/-! # [Jas26a, Section 9]: Corollary 9.2 from finitely many charts

`Charts` lists what Section 8 of [Jas26a] provides for one `y ≠ 0` in `M`: finitely many charts,
the same for
all primitive copies. `Charts.near` proves Corollary 9.2 from it, by `Quot.quotient_bound`. -/

@[expose] public section

open Set Filter Topology Metric

namespace MLC

/-- The finitely many charts of [Jas26a, Section 8] for the hybrid class of `f_y`. For the copy `w
++ [i]` and the
chart `j`: `O w i j` is the open set `O_j` of parameters, `Ψ w i j c` stands for `Ψ_j(R_c)`, and
`J w i j k c` for the
scaled Taylor coefficients of `R_c`, with values `e j k` at the centre of the chart. All fields
are NEW. The
constants `S, R, δ, K` do not depend on the copy. -/
structure Charts (T : TuningData) (Ω : List T.P → T.P → Set ℂ) (y : M) {ι : Type} {n : ι → Type}
    [Fintype ι]
    [∀ j, Fintype (n j)] (O : List T.P → T.P → ι → Set ℂ) (Ψ : List T.P → T.P → ι → ℂ → ℂ)
    (J : List T.P → T.P → ∀ j, n j → ℂ → ℂ) (e : ∀ j, n j → ℂ) (S R δ K : ℝ) : Prop where
  isOpen : ∀ w i, ¬ T.satellite i → ∀ j, IsOpen (O w i j)
  /-- Lemma 8.3, and `|B| ≤ L/2` on the closure while `|B| = L` on `∂Ω` -/
  compact : ∀ w i, ¬ T.satellite i → ∀ j, IsCompact (closure (O w i j) ∩ Ω w i)
  /-- Lemma 8.3 -/
  diffΨ : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ closure (O w i j) ∩ Ω w i,
    ∀ᶠ c' in 𝓝 c, DifferentiableAt ℂ (Ψ w i j) c'
  /-- the coefficients of `R_c` are polynomials in `c` divided by powers of `A(c)`, and `A ≠ 0`
  here -/
  diffJ : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ closure (O w i j) ∩ Ω w i, ∀ l k, DifferentiableAt ℂ
      (J w i l k) c
  /-- Lemma 8.4: the only possible zero is `τ(y)` -/
  zero : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ closure (O w i j) ∩ Ω w i, Ψ w i j c = 0 →
    c = (T.comp (w ++ [i]) y : M) ∧ deriv (Ψ w i j) c ≠ 0
  /-- `|c| < 4` in Lemma 8.3 -/
  norm_le : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ closure (O w i j) ∩ Ω w i, ‖c‖ ≤ R
  /-- Cauchy's estimates, Section 9 -/
  sum_le : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ closure (O w i j) ∩ Ω w i,
    ∑ l, ∑ k, ‖J w i l k c‖ ^ 2 ≤ S ∧ ∑ k, ‖J w i j k c - e j k‖ ^ 2 ≤ S
  /-- (8.3) -/
  boundary : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ frontier (O w i j) ∩ Ω w i, 3 ≤ ∑ k,
      ‖J w i j k c - e j k‖ ^ 2
  /-- Proposition 8.5, "Limits in a chart", and Lemma 8.2: where an equation is small, another
  chart contains
  the parameter well inside, and the two equations differ by a bounded nonvanishing factor -/
  transfer : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ closure (O w i j) ∩ Ω w i, ‖Ψ w i j c‖ < δ →
    ∃ l, c ∈ O w i l ∧ ∑ k, ‖J w i l k c - e l k‖ ^ 2 < 1 ∧
      ∃ q : ℂ → ℂ, ContinuousAt q c ∧ ‖q c‖ ≤ K ∧ ∀ᶠ c' in 𝓝 c, Ψ w i l c' = q c' * Ψ w i j c'
  /-- "Limits in a chart" for the points `τ(y')`, `y' → y` (first part of the proof of Corollary
  9.2) -/
  small : ∀ ε > 0, ∃ V ∈ 𝓝 y, ∀ w i, ¬ T.satellite i → ∀ y' ∈ V,
    ∃ j, ((T.comp (w ++ [i]) y' : M) : ℂ) ∈ O w i j ∧ ‖Ψ w i j (T.comp (w ++ [i]) y' : M)‖ < ε

/-- The quotient of `π` by `Ψ`, with the singularity at `x` removed. -/
noncomputable def quot (π Ψ : ℂ → ℂ) (x c : ℂ) : ℂ :=
  open Classical in if c = x ∧ Ψ x = 0 then deriv π x / deriv Ψ x else π c / Ψ c

lemma quot_of_not {π Ψ : ℂ → ℂ} {x c : ℂ} (h : ¬ (c = x ∧ Ψ x = 0)) : quot π Ψ x c = π c / Ψ c :=
  ite_eq_right h

lemma quot_self {π Ψ : ℂ → ℂ} {x : ℂ} (h : Ψ x = 0) : quot π Ψ x x = deriv π x / deriv Ψ x :=
  ite_eq_left ⟨rfl, h⟩

lemma quot_diff {π Ψ : ℂ → ℂ} {x c : ℂ} (hπ : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ π z)
    (hΨ : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ Ψ z) (hπx : π x = 0)
    (h0 : Ψ c = 0 → c = x ∧ deriv Ψ c ≠ 0) : DifferentiableAt ℂ (quot π Ψ x) c :=
  by
  by_cases h1 : Ψ c = 0
  · obtain ⟨rfl, h2⟩ := h0 h1
    have hd :
      ∀ {g : ℂ → ℂ},
        (∀ᶠ z in 𝓝 c, DifferentiableAt ℂ g z) → DifferentiableAt ℂ (dslope g c) c :=
      by
      intro g hg
      have hU : {z | DifferentiableAt ℂ g z} ∈ 𝓝 c := hg
      exact
        ((Complex.differentiableOn_dslope hU).2 fun z hz =>
              DifferentiableAt.differentiableWithinAt hz).differentiableAt
          hU
    have h3 : quot π Ψ c = fun z => dslope π c z / dslope Ψ c z :=
      by
      funext z
      by_cases hz : z = c
      · subst hz; rw [quot_self h1, dslope_same, dslope_same]
      · rw [quot_of_not fun h => hz h.1, dslope_of_ne _ hz, dslope_of_ne _ hz,
          slope_def_field, slope_def_field, hπx, h1, sub_zero, sub_zero,
          div_div_div_cancel_right₀ (sub_ne_zero.2 hz)]
    rw [h3]
    exact (hd hπ).fun_div (hd hΨ) (by rwa [dslope_same])
  · have h3 : quot π Ψ x =ᶠ[𝓝 c] fun z => π z / Ψ z :=
      by
      filter_upwards [hΨ.self_of_nhds.continuousAt.eventually_ne h1] with z hz
      exact quot_of_not fun h => hz (by rw [h.1]; exact h.2)
    exact (hπ.self_of_nhds.fun_div hΨ.self_of_nhds h1).congr_of_eventuallyEq h3

/-- If `Ψ₂ = q Ψ₁` near `c`, the quotients differ by the factor `q c`. -/
lemma quot_transfer {π Ψ₁ Ψ₂ q : ℂ → ℂ} {x c : ℂ} (hq : ContinuousAt q c)
    (h : ∀ᶠ z in 𝓝 c, Ψ₂ z = q z * Ψ₁ z) (h1 : DifferentiableAt ℂ Ψ₁ c)
    (h2 : DifferentiableAt ℂ Ψ₂ c) (hπx : π x = 0)
    (h0 : Ψ₂ c = 0 → c = x ∧ deriv Ψ₂ c ≠ 0) : quot π Ψ₁ x c = q c * quot π Ψ₂ x c :=
  by
  have hc := h.self_of_nhds
  by_cases h3 : Ψ₁ c = 0
  · have h5 : Ψ₂ c = 0 := by rw [hc, h3, mul_zero]
    obtain ⟨rfl, h4⟩ := h0 h5
    have h6 : deriv Ψ₂ c = q c * deriv Ψ₁ c :=
      by
      refine tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope.1 h2.hasDerivAt) ?_
      refine
        ((hq.tendsto.mono_left nhdsWithin_le_nhds).mul
              (hasDerivAt_iff_tendsto_slope.1 h1.hasDerivAt)).congr'
          ?_
      filter_upwards [h.filter_mono nhdsWithin_le_nhds] with z hz
      rw [slope_def_field, slope_def_field, hz, h3, h5, sub_zero, sub_zero, mul_div_assoc]
    have h7 : q c ≠ 0 := fun h => h4 (by rw [h6, h, zero_mul])
    have h8 : deriv Ψ₁ c ≠ 0 := fun h => h4 (by rw [h6, h, mul_zero])
    rw [quot_self h3, quot_self h5, h6]; field_simp
  · rw [quot_of_not fun h => h3 (by rw [h.1]; exact h.2)]
    by_cases h5 : Ψ₂ c = 0
    · obtain ⟨rfl, -⟩ := h0 h5
      have h7 : q c = 0 := (mul_eq_zero.1 (hc ▸ h5)).resolve_right h3
      rw [hπx, h7]; simp
    · rw [quot_of_not fun h => h5 (by rw [h.1]; exact h.2), hc]
      have h7 : q c ≠ 0 := fun h => h5 (by rw [hc, h, zero_mul])
      field_simp

/-- **[Jas26a, Corollary 9.2]** (with radius `1/2`) from the charts of Section 8. -/
theorem Charts.near {T : TuningData} {Ω : List T.P → T.P → Set ℂ} {y : M} {ι : Type} {n : ι → Type}
    [Fintype ι] [∀ j, Fintype (n j)] {O : List T.P → T.P → ι → Set ℂ} {Ψ : List T.P → T.P → ι → ℂ
        → ℂ}
    {J : List T.P → T.P → ∀ j, n j → ℂ → ℂ} {e : ∀ j, n j → ℂ} {S R δ K : ℝ} (hδ : 0 < δ)
    (H : Charts T Ω y O Ψ J e S R δ K) (hΩ : ∀ w i, ¬ T.satellite i → IsOpen (Ω w i))
    (hsub : ∀ w i, ¬ T.satellite i → ∀ y : M, ((T.comp (w ++ [i]) y : M) : ℂ) ∈ Ω w i) :
    ∃ V ∈ 𝓝 y, ∀ w i, ¬ T.satellite i → ∀ ω, Unif ω (Ω w i) (T.comp (w ++ [i]) y : M) → ∀ y' ∈ V,
      ∃ t : ℂ, ‖t‖ ≤ 1 / 2 ∧ ω t = (T.comp (w ++ [i]) y' : M) := by
  set Ms := max (max 2 (2 / δ)) K with hMs
  have hMs2 : 2 ≤ Ms := (le_max_left _ _).trans (le_max_left _ _)
  have hMsδ : 2 / δ ≤ Ms := (le_max_right _ _).trans (le_max_left _ _)
  have hMsK : K ≤ Ms := le_max_right _ _
  obtain ⟨C, hC⟩ := Quot.quotient_bound (ι := ι) (n := n) (Ms := Ms) (S := S) (R := R) (by linarith)
  obtain ⟨V, hV, hVs⟩ := H.small (1 / (2 * (|C| + 1))) (by positivity)
  refine ⟨V, hV, fun w i hi ω hω y' hy' => ?_⟩
  obtain ⟨g, hgd, hgm, hgl, hgr⟩ := hω.exists_inv
  set x : ℂ := ((T.comp (w ++ [i]) y : M) : ℂ) with hx
  have hxΩ : x ∈ Ω w i := hsub w i hi y
  have hgx : g x = 0 := by rw [← hω.zero]; exact hgl 0 (mem_ball_self one_pos)
  have hgev : ∀ c ∈ Ω w i, ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ g z := fun c hc => by
    filter_upwards [(hΩ w i hi).mem_nhds hc] with z hz using hgd.differentiableAt ((hΩ w i
        hi).mem_nhds hz)
  have hd1 : ∀ j, ∀ c ∈ closure (O w i j) ∩ Ω w i, DifferentiableAt ℂ (quot g (Ψ w i j) x) c :=
    fun j c hc => quot_diff (hgev c hc.2) (H.diffΨ w i hi j c hc) hgx (H.zero w i hi j c hc)
  have hmain := hC (O w i) (Ω w i) (fun j => quot g (Ψ w i j) x) (J w i) e (H.isOpen w i hi)
      (hΩ w i hi)
    (H.compact w i hi) hd1
    (fun j c hc l k => H.diffJ w i hi j c ⟨subset_closure hc.1, hc.2⟩ l k)
    (fun j c hc l k => (H.diffJ w i hi j c hc l k).continuousAt)
    (H.norm_le w i hi) (H.sum_le w i hi) (H.boundary w i hi) (fun j c hc hbig => ?_)
  · -- conclusion
    obtain ⟨j, hj, hΨ⟩ := hVs w i hi y' hy'
    set c : ℂ := ((T.comp (w ++ [i]) y' : M) : ℂ) with hcdef
    have hcΩ : c ∈ Ω w i := hsub w i hi y'
    have hcj : c ∈ closure (O w i j) ∩ Ω w i := ⟨subset_closure hj, hcΩ⟩
    refine ⟨g c, ?_, hgr c hcΩ⟩
    by_cases h0 : Ψ w i j c = 0
    · rw [(H.zero w i hi j c hcj h0).1, ← hx, hgx]; norm_num
    · have h1 := hmain j c hcj
      rw [quot_of_not fun h => h0 (by rw [h.1]; exact h.2), norm_div,
        div_le_iff₀ (norm_pos_iff.2 h0)] at h1
      calc ‖g c‖ ≤ C * ‖Ψ w i j c‖ := h1
        _ ≤ (|C| + 1) * (1 / (2 * (|C| + 1))) :=
            mul_le_mul ((le_abs_self C).trans (by linarith)) hΨ.le (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp
  · -- transfer
    have hsmall : ‖Ψ w i j c‖ < δ := by
      by_contra hge
      push Not at hge
      have h0 : Ψ w i j c ≠ 0 := norm_pos_iff.1 (hδ.trans_le hge)
      rw [quot_of_not fun h => h0 (by rw [h.1]; exact h.2), norm_div] at hbig
      have h1 : ‖g c‖ < 1 := mem_ball_zero_iff.1 (hgm hc.2)
      have h2 : ‖g c‖ / ‖Ψ w i j c‖ ≤ 1 / δ := div_le_div₀ zero_le_one h1.le hδ hge
      have h3 : 1 / δ ≤ 2 / δ := by gcongr; norm_num
      linarith
    obtain ⟨l, hl, hP, q, hq, hqK, hev⟩ := H.transfer w i hi j c hc hsmall
    have hcl : c ∈ closure (O w i l) ∩ Ω w i := ⟨subset_closure hl, hc.2⟩
    refine ⟨l, hl, hP, ?_⟩
    have h1 := quot_transfer (π := g) (x := x) hq hev (H.diffΨ w i hi j c hc).self_of_nhds
      (H.diffΨ w i hi l c hcl).self_of_nhds hgx (H.zero w i hi l c hcl)
    rw [h1, norm_mul, div_le_iff₀ (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_left (hqK.trans hMsK) (norm_nonneg _)

end MLC
