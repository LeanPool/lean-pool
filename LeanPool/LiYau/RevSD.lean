/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DeltaLower
public import LeanPool.LiYau.RevVol
public import LeanPool.LiYau.Doubling

/-!
# Lemma `rev-SD`(b),(c): Gaussian tails under (iii) (paper, Section 6.4, `sec:rev-iii`)

Under volume doubling up to `R₀` and the Lipschitz form (`G-Lipschitz`) of the weak
Bakry–Émery estimate, `|P_t 1_E(x) - P_t 1_E(w)| ≤ C_w d(x,w)/√t` for bounded Borel `E` and
`0 < t ≤ R₀²`:
* `dg_point`: the comparison of `P_t1_E(x)` with its values on `B(x,ε)`, combined with the
  averaged Davies–Gaffney estimate;
* `annulus_bound`: `P_t 1_{A_j}(x) ≤ b_j` on the annuli `A_j = B(x,(j+1)√t) \ B(x,j√t)`, `j ≥ 2`,
  with `ε = exp(-(j-1)²/(4(1+ν)))` and the volume comparison of Lemma `rev-vol`;
* `tail_bound`: (rev-tail), `∫_{X∖B(x,n√t)} p_t(x,·) ≤ Σ_{j≥n} b_j`;
* `tailb_summable`, `moment_bound`: `∫ d(x,y)p_t(x,y)dμ(y) ≤ M₁ √t` with `M₁ < ∞`;
* `rev_lipschitz`: Lemma `rev-SD`(c), `|P_tψ - ψ| ≤ M₁ √t Lip(ψ)`, given conservativity
  (Lemma `rev-SD`(a)).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- The bound on `P_t 1_{A_j}(x)`, with `ν = log₂ c`:
`b_j = C_w e^{-(j-1)²/(4(1+ν))} + √(c³) e^{2 log c (j+1) - (j-1)²/8}`. -/
noncomputable def tailb (c Cw : ℝ) (j : ℕ) : ℝ :=
  Cw * Real.exp (-((j : ℝ) - 1) ^ 2 / (4 * (1 + Real.logb 2 c))) +
    Real.sqrt (c ^ 3) * Real.exp (2 * Real.log c * ((j : ℝ) + 1) - ((j : ℝ) - 1) ^ 2 / 8)

lemma tailb_nonneg {c Cw : ℝ} (hCw : 0 ≤ Cw) (j : ℕ) : 0 ≤ tailb c Cw j := by
  unfold tailb; positivity

/-- `(j+3) b_{j+2}` is summable. -/
lemma tailb_summable {c Cw : ℝ} (hc : 1 ≤ c) (hCw : 0 ≤ Cw) :
    Summable fun j : ℕ => ((j : ℝ) + 3) * tailb c Cw (j + 2) := by
  set w := 1 + Real.logb 2 c with hw
  have hw1 : 1 ≤ w := by have := Real.logb_nonneg (b := 2) (by norm_num) hc; linarith
  set L := Real.log c with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hc
  set K := Cw * Real.exp w + Real.sqrt (c ^ 3) * Real.exp (2 * (2 * L + 1) ^ 2 + 4 * L) with hK
  have hsum : Summable fun j : ℕ => K * ((j : ℝ) ^ 1 * Real.exp (-1 * j) +
      3 * ((j : ℝ) ^ 0 * Real.exp (-1 * j))) :=
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 one_pos).add
      ((Real.summable_pow_mul_exp_neg_nat_mul 0 one_pos).mul_left 3)).mul_left K
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (tailb_nonneg hCw _))
    (fun j => ?_) hsum
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 : (((j + 2 : ℕ) : ℝ) - 1) = (j : ℝ) + 1 := by push_cast; ring
  have e2 : (((j + 2 : ℕ) : ℝ) + 1) = (j : ℝ) + 3 := by push_cast; ring
  unfold tailb
  rw [e1, e2]
  have b1 : Real.exp (-((j : ℝ) + 1) ^ 2 / (4 * w)) ≤ Real.exp w * Real.exp (-1 * j) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((j : ℝ) + 1 - 2 * w)]
  have b2 : Real.exp (2 * L * ((j : ℝ) + 3) - ((j : ℝ) + 1) ^ 2 / 8) ≤
      Real.exp (2 * (2 * L + 1) ^ 2 + 4 * L) * Real.exp (-1 * j) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    nlinarith [sq_nonneg ((j : ℝ) + 1 - 4 * (2 * L + 1))]
  have hpos : 0 ≤ (j : ℝ) + 3 := by linarith
  calc ((j : ℝ) + 3) * (Cw * Real.exp (-((j : ℝ) + 1) ^ 2 / (4 * w)) +
        Real.sqrt (c ^ 3) * Real.exp (2 * L * ((j : ℝ) + 3) - ((j : ℝ) + 1) ^ 2 / 8))
      ≤ ((j : ℝ) + 3) * (Cw * (Real.exp w * Real.exp (-1 * j)) +
        Real.sqrt (c ^ 3) * (Real.exp (2 * (2 * L + 1) ^ 2 + 4 * L) * Real.exp (-1 * j))) := by
        gcongr
    _ = K * ((j : ℝ) ^ 1 * Real.exp (-1 * j) + 3 * ((j : ℝ) ^ 0 * Real.exp (-1 * j))) := by
        rw [hK]; ring

namespace ShortTimeKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] (G : ShortTimeKernel X)

omit [SecondCountableTopology X] in
/-- Davies–Gaffney at a point: if `P_t1_E(x) - L ≤ P_t1_E(w)` on `B(x,ε)` and
`d(E, B(x,ε)) ≥ D`, then `P_t1_E(x) - L ≤ √(μ(E)/V(x,ε)) e^{-D²/(4t)}`. -/
theorem dg_point (x : X) {t ε D L : ℝ} (ht : 0 < t) (hε : 0 < ε) (hD0 : 0 ≤ D)
    {E : Set X} (hE : MeasurableSet E) (hEf : G.μ E < ⊤)
    (hDist : ∀ z ∈ E, ∀ w ∈ ball x ε, D ≤ dist z w)
    (hL : ∀ w ∈ ball x ε, (∫ z in E, G.p t z x ∂G.μ) - L ≤ ∫ z in E, G.p t z w ∂G.μ) :
    (∫ z in E, G.p t z x ∂G.μ) - L ≤
      Real.sqrt ((G.μ E).toReal / (G.μ (ball x ε)).toReal) * Real.exp (-D ^ 2 / (4 * t)) := by
  have h := G.davies_gaffney_avg E (ball x ε) hE measurableSet_ball hEf
    (G.measure_ball_lt_top x ε) t ht D hD0 hDist _ hL
  have hF : 0 < (G.μ (ball x ε)).toReal := G.toHeatKernelSpace.V_pos x hε
  set a := (G.μ E).toReal with ha_def
  set b := (G.μ (ball x ε)).toReal with hb_def
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : b ≠ 0 := hF.ne'
  have e : Real.sqrt (a * b) = Real.sqrt (a / b) * b := by
    rw [show a * b = a / b * b ^ 2 by rw [div_mul_eq_mul_div, eq_div_iff hb0]; ring,
      Real.sqrt_mul (div_nonneg ha hF.le), Real.sqrt_sq hF.le]
  rw [e] at h
  have h' : ((∫ z in E, G.p t z x ∂G.μ) - L) * b ≤
      (Real.sqrt (a / b) * Real.exp (-D ^ 2 / (4 * t))) * b := by
    calc ((∫ z in E, G.p t z x ∂G.μ) - L) * b ≤ Real.sqrt (a / b) * b *
          Real.exp (-D ^ 2 / (4 * t)) := h
      _ = _ := by ring
  exact le_of_mul_le_mul_right h' hF

/-- One annulus: `P_t 1_{A_j}(x) ≤ b_j` for `j ≥ 2`, `0 < t ≤ R₀²`. -/
theorem annulus_bound
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hLip : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ E : Set X, MeasurableSet E →
      Bornology.IsBounded E → ∀ x w : X, |(∫ z in E, G.p t z x ∂G.μ) - ∫ z in E, G.p t z w ∂G.μ| ≤
        Cw / Real.sqrt t * dist x w)
    (x : X) {t : ℝ} (ht : 0 < t) (hR0 : 0 < R0) (htR : t ≤ R0 ^ 2) {j : ℕ} (hj : 2 ≤ j) :
    ∫ z in ball x (((j : ℝ) + 1) * Real.sqrt t) \ ball x ((j : ℝ) * Real.sqrt t), G.p t z x ∂G.μ ≤
      tailb c Cw j := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsR : Real.sqrt t ≤ R0 := by
    rw [← Real.sqrt_sq hR0.le]; exact Real.sqrt_le_sqrt htR
  set s := Real.sqrt t with hs_def
  set ν := Real.logb 2 c with hν
  have hν0 : 0 ≤ ν := Real.logb_nonneg (by norm_num) hc
  have hc0 : 0 < c := by linarith
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  set u : ℝ := ((j : ℝ) - 1) ^ 2 with hu
  have hu0 : 0 ≤ u := sq_nonneg _
  set ε := Real.exp (-u / (4 * (1 + ν))) with hε_def
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity))
  set E := ball x (((j : ℝ) + 1) * s) \ ball x ((j : ℝ) * s) with hE_def
  have hEm : MeasurableSet E := measurableSet_ball.diff measurableSet_ball
  have hEf : G.μ E < ⊤ := (measure_mono Set.sdiff_subset).trans_lt (G.measure_ball_lt_top _ _)
  have hDist : ∀ z ∈ E, ∀ w ∈ ball x (ε * s), ((j : ℝ) - 1) * s ≤ dist z w := by
    intro z hz w hw
    have h1 : (j : ℝ) * s ≤ dist z x := by
      have := hz.2; rw [mem_ball, not_lt] at this; exact this
    have h2 : dist w x < ε * s := hw
    have h3 : ε * s ≤ s := by nlinarith
    have := dist_triangle z w x
    nlinarith
  have hLip' : ∀ w ∈ ball x (ε * s), (∫ z in E, G.p t z x ∂G.μ) - Cw * ε ≤
      ∫ z in E, G.p t z w ∂G.μ := by
    intro w hw
    have h := (abs_le.1 (hLip t ht htR E hEm (isBounded_ball.subset Set.sdiff_subset) x w)).2
    have hd : dist x w < ε * s := by rw [dist_comm]; exact hw
    have h4 : Cw / s * dist x w ≤ Cw * ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs]
      calc Cw * dist x w ≤ Cw * (ε * s) := mul_le_mul_of_nonneg_left hd.le hCw
        _ = Cw * ε * s := by ring
    linarith
  have hDG := G.dg_point x ht (mul_pos hε hs) (by nlinarith : 0 ≤ ((j : ℝ) - 1) * s) hEm hEf
    hDist hLip'
  have hexp : Real.exp (-(((j : ℝ) - 1) * s) ^ 2 / (4 * t)) = Real.exp (-u / 4) := by
    congr 1; rw [mul_pow, hs2, hu]; field_simp
  rw [hexp] at hDG
  -- volume comparison
  have hV1 := rev_vol1 G.μ hgeo hc hD x hs hsR (R := ((j : ℝ) + 1) * s) (by positivity)
  have hRs : ((j : ℝ) + 1) * s / s = (j : ℝ) + 1 := by field_simp
  rw [hRs] at hV1
  have hV3 := rev_vol3 G.μ hc hD x hs hsR hε hε1
  set K1 := c ^ 2 * Real.exp (4 * Real.log c * ((j : ℝ) + 1)) with hK1
  set K3 := c * ε ^ (-ν) with hK3
  have hK1p : 0 ≤ K1 := by positivity
  have hK3p : 0 ≤ K3 := by positivity
  have hfin := G.measure_ball_lt_top x s
  have hfinε := G.measure_ball_lt_top x (ε * s)
  have hE1 : (G.μ E).toReal ≤ K1 * K3 * (G.μ (ball x (ε * s))).toReal := by
    have hle : G.μ E ≤ ENNReal.ofReal K1 * (ENNReal.ofReal K3 * G.μ (ball x (ε * s))) :=
      (measure_mono Set.sdiff_subset).trans (hV1.trans (mul_le_mul' le_rfl hV3))
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinε.ne)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK1p,
      ENNReal.toReal_ofReal hK3p] at this
    linarith
  have hFp : 0 < (G.μ (ball x (ε * s))).toReal := G.toHeatKernelSpace.V_pos x (mul_pos hε hs)
  have hratio : (G.μ E).toReal / (G.μ (ball x (ε * s))).toReal ≤ K1 * K3 := by
    rw [div_le_iff₀ hFp]; exact hE1
  -- `ε^{-ν} = e^{νu/(4(1+ν))}`
  have hεν : ε ^ (-ν) = Real.exp (ν * u / (4 * (1 + ν))) := by
    rw [hε_def, ← Real.exp_mul]; congr 1; ring
  -- the second term
  set T := Real.sqrt (c ^ 3) * Real.exp (2 * Real.log c * ((j : ℝ) + 1) - u / 8) with hT
  have hT0 : 0 ≤ T := by positivity
  have hsq : Real.sqrt ((G.μ E).toReal / (G.μ (ball x (ε * s))).toReal) * Real.exp (-u / 4)
    ≤ T := by
    have hR0' : 0 ≤ Real.sqrt ((G.μ E).toReal / (G.μ (ball x (ε * s))).toReal) *
        Real.exp (-u / 4) := by positivity
    rw [← Real.sqrt_sq hR0', ← Real.sqrt_sq hT0]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg hFp.le), hT, mul_pow,
      Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    have hc3 : c ^ 3 = c ^ 2 * c := by ring
    calc (G.μ E).toReal / (G.μ (ball x (ε * s))).toReal * Real.exp (((2 : ℕ) : ℝ) * (-u / 4))
        ≤ K1 * K3 * Real.exp (((2 : ℕ) : ℝ) * (-u / 4)) := by gcongr
      _ = c ^ 3 * Real.exp (4 * Real.log c * ((j : ℝ) + 1) + ν * u / (4 * (1 + ν)) +
            ((2 : ℕ) : ℝ) * (-u / 4)) := by
          rw [hK1, hK3, hεν, Real.exp_add, Real.exp_add, hc3]; ring
      _ ≤ c ^ 3 * Real.exp (((2 : ℕ) : ℝ) * (2 * Real.log c * ((j : ℝ) + 1) - u / 8)) := by
          gcongr
          have h5 : ν * u / (4 * (1 + ν)) ≤ u / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          push_cast; linarith
  have hfinal := hDG.trans hsq
  unfold tailb
  rw [← hν, ← hu, ← hε_def]
  linarith

omit [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- The annuli `A_{j+n}`, `j ≥ 0`, cover `X ∖ B(x,n s)`. -/
lemma cover_annuli (x : X) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (ball x ((n : ℝ) * s))ᶜ ⊆ ⋃ j : ℕ,
      ball x ((((j + n : ℕ) : ℝ) + 1) * s) \ ball x (((j + n : ℕ) : ℝ) * s) := by
  intro z hz
  rw [mem_compl_iff, mem_ball, not_lt] at hz
  have hm1 : ((⌊dist z x / s⌋₊ : ℕ) : ℝ) ≤ dist z x / s := Nat.floor_le (by positivity)
  have hm2 : dist z x / s < ((⌊dist z x / s⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnm : n ≤ ⌊dist z x / s⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hs]; exact hz)
  refine mem_iUnion.2 ⟨⌊dist z x / s⌋₊ - n, ?_⟩
  rw [Nat.sub_add_cancel hnm]
  constructor
  · rw [mem_ball]; rwa [div_lt_iff₀ hs] at hm2
  · rw [mem_ball, not_lt]; rwa [le_div_iff₀ hs] at hm1

/-- `annulus_bound` in `ℝ≥0∞`. -/
theorem annulus_lint
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hLip : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ E : Set X, MeasurableSet E →
      Bornology.IsBounded E → ∀ x w : X, |(∫ z in E, G.p t z x ∂G.μ) - ∫ z in E, G.p t z w ∂G.μ| ≤
        Cw / Real.sqrt t * dist x w)
    (x : X) {t : ℝ} (ht : 0 < t) (hR0 : 0 < R0) (htR : t ≤ R0 ^ 2) {j : ℕ} (hj : 2 ≤ j) :
    ∫⁻ z in ball x (((j : ℝ) + 1) * Real.sqrt t) \ ball x ((j : ℝ) * Real.sqrt t),
      ENNReal.ofReal (G.p t z x) ∂G.μ ≤ ENNReal.ofReal (tailb c Cw j) := by
  have hi : Integrable (fun z => G.p t z x) G.μ :=
    (G.integrable t ht x).congr (Eventually.of_forall fun z => G.symm t x z)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun z => (G.pos t ht z x).le)]
  exact ENNReal.ofReal_le_ofReal (G.annulus_bound hgeo hc hD hCw hLip x ht hR0 htR hj)

/-- (rev-tail): `∫_{X∖B(x,n√t)} p_t(x,·) ≤ Σ_{j} b_{j+n}` for `n ≥ 2`, `0 < t ≤ R₀²`. -/
theorem tail_bound
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hLip : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ E : Set X, MeasurableSet E →
      Bornology.IsBounded E → ∀ x w : X, |(∫ z in E, G.p t z x ∂G.μ) - ∫ z in E, G.p t z w ∂G.μ| ≤
        Cw / Real.sqrt t * dist x w)
    (x : X) {t : ℝ} (ht : 0 < t) (hR0 : 0 < R0) (htR : t ≤ R0 ^ 2) {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ z in (ball x ((n : ℝ) * Real.sqrt t))ᶜ, ENNReal.ofReal (G.p t z x) ∂G.μ ≤
      ∑' j : ℕ, ENNReal.ofReal (tailb c Cw (j + n)) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  calc ∫⁻ z in (ball x ((n : ℝ) * Real.sqrt t))ᶜ, ENNReal.ofReal (G.p t z x) ∂G.μ
      ≤ ∫⁻ z in ⋃ j : ℕ, ball x ((((j + n : ℕ) : ℝ) + 1) * Real.sqrt t) \
          ball x (((j + n : ℕ) : ℝ) * Real.sqrt t), ENNReal.ofReal (G.p t z x) ∂G.μ :=
        lintegral_mono_set (cover_annuli x hs n)
    _ ≤ ∑' j : ℕ, ∫⁻ z in ball x ((((j + n : ℕ) : ℝ) + 1) * Real.sqrt t) \
          ball x (((j + n : ℕ) : ℝ) * Real.sqrt t), ENNReal.ofReal (G.p t z x) ∂G.μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (tailb c Cw (j + n)) :=
        tsum_le_tsum fun j =>
          G.annulus_lint hgeo hc hD hCw hLip x ht hR0 htR (by omega)

/-- First moment: `∫ d(x,y) p_t(x,y) dμ(y) ≤ √t (2 + Σ_j (j+3) b_{j+2})`, given `∫ p_t(x,·) ≤ 1`. -/
theorem moment_bound
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hLip : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ E : Set X, MeasurableSet E →
      Bornology.IsBounded E → ∀ x w : X, |(∫ z in E, G.p t z x ∂G.μ) - ∫ z in E, G.p t z w ∂G.μ| ≤
        Cw / Real.sqrt t * dist x w)
    (x : X) {t : ℝ} (ht : 0 < t) (hR0 : 0 < R0) (htR : t ≤ R0 ^ 2)
    (hmass : ∫⁻ z, ENNReal.ofReal (G.p t z x) ∂G.μ ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (dist z x) * ENNReal.ofReal (G.p t z x) ∂G.μ ≤
      ENNReal.ofReal (Real.sqrt t) *
        (2 + ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2))) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set s := Real.sqrt t with hs_def
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := (2 : ℕ) * s))]
  have h1 : ∫⁻ z in ball x (((2 : ℕ) : ℝ) * s), ENNReal.ofReal (dist z x) *
      ENNReal.ofReal (G.p t z x) ∂G.μ ≤ ENNReal.ofReal s * 2 := by
    calc ∫⁻ z in ball x (((2 : ℕ) : ℝ) * s), ENNReal.ofReal (dist z x) *
          ENNReal.ofReal (G.p t z x) ∂G.μ
        ≤ ∫⁻ z in ball x (((2 : ℕ) : ℝ) * s), ENNReal.ofReal (2 * s) *
          ENNReal.ofReal (G.p t z x) ∂G.μ := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have := mem_ball.1 hz; push_cast at this; linarith
      _ = ENNReal.ofReal (2 * s) * ∫⁻ z in ball x (((2 : ℕ) : ℝ) * s),
          ENNReal.ofReal (G.p t z x) ∂G.μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * s) * 1 := by
          gcongr; exact (setLIntegral_le_lintegral _ _).trans hmass
      _ = ENNReal.ofReal s * 2 := by
          rw [mul_one, mul_comm, ENNReal.ofReal_mul hs.le, ENNReal.ofReal_ofNat]
  have h2 : ∫⁻ z in (ball x (((2 : ℕ) : ℝ) * s))ᶜ, ENNReal.ofReal (dist z x) *
      ENNReal.ofReal (G.p t z x) ∂G.μ ≤
      ENNReal.ofReal s * ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2)) := by
    rw [← ENNReal.tsum_mul_left]
    calc ∫⁻ z in (ball x (((2 : ℕ) : ℝ) * s))ᶜ, ENNReal.ofReal (dist z x) *
          ENNReal.ofReal (G.p t z x) ∂G.μ
        ≤ ∫⁻ z in ⋃ j : ℕ, ball x ((((j + 2 : ℕ) : ℝ) + 1) * s) \
            ball x (((j + 2 : ℕ) : ℝ) * s), ENNReal.ofReal (dist z x) *
            ENNReal.ofReal (G.p t z x) ∂G.μ := lintegral_mono_set (cover_annuli x hs 2)
      _ ≤ ∑' j : ℕ, ∫⁻ z in ball x ((((j + 2 : ℕ) : ℝ) + 1) * s) \
            ball x (((j + 2 : ℕ) : ℝ) * s), ENNReal.ofReal (dist z x) *
            ENNReal.ofReal (G.p t z x) ∂G.μ := lintegral_iUnion_le _ _
      _ ≤ _ := by
          refine tsum_le_tsum fun j => ?_
          have hA : MeasurableSet (ball x ((((j + 2 : ℕ) : ℝ) + 1) * s) \
              ball x (((j + 2 : ℕ) : ℝ) * s)) := measurableSet_ball.diff measurableSet_ball
          calc ∫⁻ z in ball x ((((j + 2 : ℕ) : ℝ) + 1) * s) \ ball x (((j + 2 : ℕ) : ℝ) * s),
                ENNReal.ofReal (dist z x) * ENNReal.ofReal (G.p t z x) ∂G.μ
              ≤ ∫⁻ z in ball x ((((j + 2 : ℕ) : ℝ) + 1) * s) \ ball x (((j + 2 : ℕ) : ℝ) * s),
                ENNReal.ofReal (((j : ℝ) + 3) * s) * ENNReal.ofReal (G.p t z x) ∂G.μ := by
                refine setLIntegral_mono' hA fun z hz => ?_
                refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
                have := mem_ball.1 hz.1; push_cast at this; linarith
            _ = ENNReal.ofReal (((j : ℝ) + 3) * s) *
                ∫⁻ z in ball x ((((j + 2 : ℕ) : ℝ) + 1) * s) \ ball x (((j + 2 : ℕ) : ℝ) * s),
                ENNReal.ofReal (G.p t z x) ∂G.μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (((j : ℝ) + 3) * s) * ENNReal.ofReal (tailb c Cw (j + 2)) := by
                gcongr
                exact G.annulus_lint hgeo hc hD hCw hLip x ht hR0 htR (by omega)
            _ = ENNReal.ofReal s * ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2)) := by
                have h3 : (0 : ℝ) ≤ (j : ℝ) + 3 := by positivity
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs.le]
                congr 1; ring
  calc _ ≤ ENNReal.ofReal s * 2 +
        ENNReal.ofReal s * ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2)) :=
        add_le_add h1 h2
    _ = _ := by rw [mul_add]

/-- The constant `M₁ = 2 + Σ_j (j+3) b_{j+2}` is finite. -/
lemma moment_const_ne_top {c Cw : ℝ} (hc : 1 ≤ c) (hCw : 0 ≤ Cw) :
    (2 + ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2))) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) (tailb_nonneg hCw _))
    (tailb_summable hc hCw)]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top, ENNReal.ofReal_ne_top⟩

/-- **Lemma `rev-SD`(c)**: `|P_tψ(x) - ψ(x)| ≤ Lip(ψ) √t M₁`, for bounded Lipschitz `ψ`,
given conservativity `∫ p_t(x,·) = 1` (Lemma `rev-SD`(a)). -/
theorem rev_lipschitz
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hLip : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ E : Set X, MeasurableSet E →
      Bornology.IsBounded E → ∀ x w : X, |(∫ z in E, G.p t z x ∂G.μ) - ∫ z in E, G.p t z w ∂G.μ| ≤
        Cw / Real.sqrt t * dist x w)
    (x : X) {t : ℝ} (ht : 0 < t) (hR0 : 0 < R0) (htR : t ≤ R0 ^ 2)
    (hcons : ∫ z, G.p t x z ∂G.μ = 1) {ψ : X → ℝ} {k : NNReal} (hψ : LipschitzWith k ψ)
    {Mψ : ℝ} (hψb : ∀ y, |ψ y| ≤ Mψ) :
    |(∫ z, G.p t x z * ψ z ∂G.μ) - ψ x| ≤ (k : ℝ) * (Real.sqrt t *
      (2 + ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2))).toReal) := by
  set M1 := 2 + ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2)) with hM1
  have hfin : M1 ≠ ⊤ := moment_const_ne_top hc hCw
  have hi0 : Integrable (fun z => G.p t x z) G.μ := G.integrable t ht x
  have hi1 : Integrable (fun z => G.p t x z * ψ z) G.μ :=
    hi0.mul_bdd hψ.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hψb z)
  have e : (∫ z, G.p t x z * ψ z ∂G.μ) - ψ x = ∫ z, G.p t x z * (ψ z - ψ x) ∂G.μ := by
    have h1 : ∫ z, G.p t x z * (ψ z - ψ x) ∂G.μ =
        (∫ z, G.p t x z * ψ z ∂G.μ) - (∫ z, G.p t x z ∂G.μ) * ψ x := by
      rw [← integral_mul_const, ← integral_sub hi1 (hi0.mul_const _)]
      congr 1; funext z; ring
    rw [h1, hcons, one_mul]
  rw [e]
  have hmass : ∫⁻ z, ENNReal.ofReal (G.p t z x) ∂G.μ ≤ 1 := by
    have hc' : ∫⁻ z, ENNReal.ofReal (G.p t z x) ∂G.μ = ∫⁻ z, ENNReal.ofReal (G.p t x z) ∂G.μ :=
      lintegral_congr fun z => by rw [G.symm t z x]
    rw [hc', ← ofReal_integral_eq_lintegral_ofReal hi0
      (ae_of_all _ fun z => (G.pos t ht x z).le), hcons, ENNReal.ofReal_one]
  have hM := G.moment_bound hgeo hc hD hCw hLip x ht hR0 htR hmass
  calc |∫ z, G.p t x z * (ψ z - ψ x) ∂G.μ|
      ≤ (∫⁻ z, ENNReal.ofReal ‖G.p t x z * (ψ z - ψ x)‖ ∂G.μ).toReal := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal k * (ENNReal.ofReal (Real.sqrt t) * M1)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)) ?_
        calc ∫⁻ z, ENNReal.ofReal ‖G.p t x z * (ψ z - ψ x)‖ ∂G.μ
            ≤ ∫⁻ z, ENNReal.ofReal k * (ENNReal.ofReal (dist z x) *
                ENNReal.ofReal (G.p t z x)) ∂G.μ := by
              refine lintegral_mono fun z => ?_
              rw [← ENNReal.ofReal_mul dist_nonneg, ← ENNReal.ofReal_mul (NNReal.coe_nonneg k)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.pos t ht x z), G.symm t x z]
              have h2 := hψ.dist_le_mul z x
              rw [Real.dist_eq] at h2
              calc G.p t z x * |ψ z - ψ x| ≤ G.p t z x * (k * dist z x) :=
                    mul_le_mul_of_nonneg_left h2 (G.pos t ht z x).le
                _ = _ := by ring
          _ = ENNReal.ofReal k * ∫⁻ z, ENNReal.ofReal (dist z x) *
                ENNReal.ofReal (G.p t z x) ∂G.μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := by gcongr
    _ = (k : ℝ) * (Real.sqrt t * M1.toReal) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg k),
          ENNReal.toReal_ofReal (Real.sqrt_nonneg t)]

end ShortTimeKernel

end LiYau
