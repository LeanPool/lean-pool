/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Conservative
public import LeanPool.LiYau.RevTV
public import LeanPool.LiYau.Overlap

/-!
# The weak `(2,2)`-Poincaré inequality

Proposition `semigroup-PI`, Section 6.4 (`sec:rev-iii`).

`PIKernel` adds the killed kernels `p^U_t` of the part forms on open sets `U`, with the facts
from Dirichlet form theory used in the proof:
* `pU_le`: domination `0 ≤ p^U_t ≤ p_t` [FOT, Section 4.4];
* `Lb χ K`: `χ ∈ Dom(L)` and `|Lχ| ≤ K` a.e. (an abstract predicate);
* `duhamel`: for a cutoff `χ` with compact support in `U`, `Lb χ K` gives
  `P^U_t 1_U ≥ 1 - tK` a.e. on `{χ = 1}` (`χ ∈ Dom(L^U)`, Duhamel's formula, sub-Markov);
* `energy`: `∫_U∫_U |f(x)-f(z)|² p^U_t(x,z) ≤ 2t ∫_U Γ(f)` [GHL15, (8.7)–(8.9)], [FOT, Lemma 1.4.1].

`PIKernel.weak_PI` is (rev-weak-PI): under (iii) and the cutoffs of Lemma `rev-cut` (hypothesis
`hcut`, not yet formalized), `∫_B |f-f_B|² ≤ 16 κ₀ r² ∫_{λB} Γ(f)` for `λr ≤ R₀`, `κ₀r² ≤ R₀²`.
The proof is the paper's: overlap of the transition measures from (rev-TV) and conservativity,
loss of mass of the killed kernels from the cutoffs, and the averaging step `avg_overlap`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- `CKernel` with killed kernels on open sets. -/
structure PIKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends CKernel X where
  /-- The kernel `p^U_t(x,z)` of the part semigroup on `U`. -/
  pU : Set X → ℝ → X → X → ℝ
  pU_meas : ∀ U t, Measurable (uncurry (pU U t))
  pU_nonneg : ∀ U t x z, 0 ≤ pU U t x z
  /-- Domination by `p_t` [FOT, Section 4.4]. -/
  pU_le : ∀ U, IsOpen U → ∀ t > 0, ∀ x z, pU U t x z ≤ p t x z
  /-- `Lb χ K`: `χ ∈ Dom(L)` and `|Lχ| ≤ K` a.e. -/
  Lb : (X → ℝ) → ℝ → Prop
  /-- `χ ∈ Dom(L^U)`, `L^Uχ = Lχ` on `U`, Duhamel's formula and the sub-Markov property:
  `P^U_t 1_U ≥ P^U_t χ ≥ χ - t‖Lχ‖_∞` on `{χ = 1}`. -/
  duhamel : ∀ U : Set X, IsOpen U → ∀ χ : X → ℝ, Continuous χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
    HasCompactSupport χ → tsupport χ ⊆ U → ∀ K : ℝ, Lb χ K → ∀ t > 0,
    ∀ᵐ x ∂μ, χ x = 1 → 1 - t * K ≤ ∫ z in U, pU U t x z ∂μ
  /-- [GHL15, (8.7)–(8.9)], [FOT, Lemma 1.4.1]: the jump bound of the killed semigroup by the
  energy, for `f ∈ 𝓕_loc` of a neighbourhood of `\bar U`. -/
  energy : ∀ U V : Set X, IsOpen U → Bornology.IsBounded U → IsOpen V → closure U ⊆ V →
    ∀ f : X → ℝ, Floc V f → ∀ t > 0,
    ∫⁻ x in U, ∫⁻ z in U, ENNReal.ofReal (pU U t x z) * ENNReal.ofReal ((f x - f z) ^ 2) ∂μ ∂μ ≤
      ENNReal.ofReal (2 * t) * ∫⁻ x in U, ENNReal.ofReal (Γ f x) ∂μ

namespace PIKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : PIKernel X)

/-- `κ₀ = 16 max(1,C_w)²`. -/
noncomputable def κ0 (Cw : ℝ) : ℝ := 16 * max 1 Cw ^ 2

/-- `λ = 2 + √(8 C_cut κ₀)`. -/
noncomputable def lamPI (Cw Ccut : ℝ) : ℝ := 2 + Real.sqrt (8 * Ccut * κ0 Cw)

/-- **(rev-weak-PI)**: `∫_B |f - f_B|² ≤ 16 κ₀ r² ∫_{λB} Γ(f)` for `B = B(o,r)`,
`λr ≤ R₀`, `κ₀ r² ≤ R₀²`, `f ∈ 𝓕_loc(V)`, `V ⊇ \bar{λB}` open. -/
theorem weak_PI
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw Ccut : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) (hCcut : 0 ≤ Ccut)
    (hcut : ∀ (z : X) (r : ℝ), 0 < r → r ≤ R0 → ∃ χ : X → ℝ, Continuous χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ ball z (r / 2), χ x = 1) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ball z r ∧ G.Lb χ (Ccut / r ^ 2))
    (o : X) {r : ℝ} (hr : 0 < r) (hlr : lamPI Cw Ccut * r ≤ R0) (hκr : κ0 Cw * r ^ 2 ≤ R0 ^ 2)
    {V : Set X} (hV : IsOpen V) (hUV : closure (ball o (lamPI Cw Ccut * r)) ⊆ V)
    {f : X → ℝ} (hfF : G.Floc V f) (hfm : Measurable f) (hfi : IntegrableOn f (ball o r) G.μ) :
    ∫⁻ x in ball o r, ENNReal.ofReal ((f x - ⨍ y in ball o r, f y ∂G.μ) ^ 2) ∂G.μ ≤
      ENNReal.ofReal (16 * κ0 Cw * r ^ 2) *
        ∫⁻ x in ball o (lamPI Cw Ccut * r), ENNReal.ofReal (G.Γ f x) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  set m := max 1 Cw with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmC : Cw ≤ m := le_max_right _ _
  set lam := lamPI Cw Ccut with hlam
  have hlam2 : 2 ≤ lam := by
    rw [hlam, lamPI]; linarith [Real.sqrt_nonneg (8 * Ccut * κ0 Cw)]
  have hlamsq : 8 * Ccut * κ0 Cw ≤ lam ^ 2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ 8 * Ccut * κ0 Cw by rw [κ0]; positivity)
    have h2 : Real.sqrt (8 * Ccut * κ0 Cw) ≤ lam := by
      rw [hlam, lamPI]; linarith
    nlinarith [Real.sqrt_nonneg (8 * Ccut * κ0 Cw)]
  set T := κ0 Cw * r ^ 2 with hT
  have hTpos : 0 < T := by rw [hT, κ0]; positivity
  have hsT : Real.sqrt T = 4 * m * r := by
    rw [hT, κ0, ← hm, show 16 * m ^ 2 * r ^ 2 = (4 * m * r) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  set B := ball o r with hB
  set U := ball o (lam * r) with hU
  have hBU : B ⊆ U := ball_subset_ball (by nlinarith)
  have hB0 : G.μ B ≠ 0 := (measure_ball_pos G.μ o hr).ne'
  have hBf : G.μ B ≠ ⊤ := (G.measure_ball_lt_top o r).ne
  -- conservativity at time `T`
  have hcons : ∀ x, ∫ z, G.p T x z ∂G.μ = 1 := fun x =>
    G.toCKernel.conservative_iii hgeo hc hD hCw hwBE hR0 hTpos x
  have hint : ∀ x, Integrable (fun z => G.p T x z) G.μ := fun x => G.integrable T hTpos x
  have hsubi : ∀ x y, Integrable (fun z => G.p T x z - G.p T y z) G.μ := fun x y =>
    (hint x).sub (hint y)
  have habsi : ∀ x y, Integrable (fun z => |G.p T x z - G.p T y z|) G.μ := fun x y =>
    (hsubi x y).abs
  have haddi : ∀ x y, Integrable (fun z => G.p T x z + G.p T y z) G.μ := fun x y =>
    (hint x).add (hint y)
  -- (rev-TV) on `B`
  have hTV : ∀ x ∈ B, ∀ y ∈ B, ∫ z, |G.p T x z - G.p T y z| ∂G.μ ≤ 1 / 2 := by
    intro x hx y hy
    have h := G.toCKernel.toRevKernel.toVKernel.rev_TV hCw hTpos (hwBE T hTpos hκr) x y
    rw [← ofReal_integral_eq_lintegral_ofReal (habsi x y)
      (ae_of_all _ fun z => abs_nonneg _)] at h
    have hd : dist x y < 2 * r := by
      have := dist_triangle x o y
      rw [mem_ball] at hx hy; rw [dist_comm o y] at this; linarith
    have hb : Cw / Real.sqrt T * dist x y ≤ 1 / 2 := by
      rw [hsT, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [dist_nonneg (x := x) (y := y)]
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 (h.trans (ENNReal.ofReal_le_ofReal hb))
  -- killed mass on `B`
  obtain ⟨χ, hχc, hχ01, hχ1, hχcs, hχsupp, hχL⟩ := hcut o (lam * r) (by positivity) hlr
  have hkill : ∀ᵐ x ∂G.μ.restrict B, 7 / 8 ≤ ∫ z in U, G.pU U T x z ∂G.μ := by
    have h := G.duhamel U isOpen_ball χ hχc hχ01 hχcs hχsupp _ hχL T hTpos
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_ball] with x hx hxB
    have hx1 : χ x = 1 := hχ1 x (by
      rw [mem_ball] at hxB ⊢
      have : r ≤ lam * r / 2 := by nlinarith
      linarith)
    have hle : T * (Ccut / (lam * r) ^ 2) ≤ 1 / 8 := by
      rw [hT, mul_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      have : κ0 Cw * Ccut ≤ lam ^ 2 / 8 := by nlinarith
      nlinarith [sq_nonneg r]
    linarith [hx hx1]
  have hpUi : ∀ x, Integrable (fun z => G.pU U T x z) G.μ := fun x =>
    (hint x).mono' ((G.pU_meas U T).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (G.pU_nonneg U T x z)]
        exact G.pU_le U isOpen_ball T hTpos x z)
  -- common mass of the killed kernels
  have hover : ∀ᵐ x ∂G.μ.restrict B, ∀ᵐ y ∂G.μ.restrict B,
      2⁻¹ ≤ ∫⁻ z in U, min (ENNReal.ofReal (G.pU U T x z))
        (ENNReal.ofReal (G.pU U T y z)) ∂G.μ := by
    filter_upwards [hkill, ae_restrict_mem measurableSet_ball] with x hx hxB
    filter_upwards [hkill, ae_restrict_mem measurableSet_ball] with y hy hyB
    have hmi : ∀ a b : X → ℝ, Integrable a G.μ → Integrable b G.μ → (∀ z, 0 ≤ a z) →
        (∀ z, 0 ≤ b z) → Measurable a → Measurable b →
        Integrable (fun z => min (a z) (b z)) G.μ := fun a b ha _ ha0 hb0 ham hbm =>
      ha.mono' (ham.min hbm).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (ha0 z) (hb0 z))]; exact min_le_left _ _)
    have hpm : ∀ x, Measurable fun z => G.p T x z := fun x => (G.p_cont hTpos x).measurable
    have hpUm : ∀ x, Measurable fun z => G.pU U T x z := fun x =>
      (G.pU_meas U T).comp measurable_prodMk_left
    have hp0 : ∀ x z, 0 ≤ G.p T x z := fun x z => (G.pos T hTpos x z).le
    have hmin := hmi _ _ (hint x) (hint y) (hp0 x) (hp0 y) (hpm x) (hpm y)
    have hminU := hmi _ _ (hpUi x) (hpUi y) (G.pU_nonneg U T x) (G.pU_nonneg U T y)
      (hpUm x) (hpUm y)
    -- `∫ min(p_x,p_y) ≥ 3/4`
    have h34 : 3 / 4 ≤ ∫ z, min (G.p T x z) (G.p T y z) ∂G.μ := by
      have e : ∀ z, min (G.p T x z) (G.p T y z) =
          (G.p T x z + G.p T y z - |G.p T x z - G.p T y z|) / 2 := fun z => by
        rcases le_total (G.p T x z) (G.p T y z) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
      rw [integral_congr_ae (ae_of_all _ e), integral_div,
        integral_sub (haddi x y) (habsi x y),
        integral_add (hint x) (hint y), hcons x, hcons y]
      linarith [hTV x hxB y hyB]
    have hUm : MeasurableSet U := measurableSet_ball
    have hsplit : ∀ h : X → ℝ, Integrable h G.μ →
        ∫ z in U, h z ∂G.μ = (∫ z, h z ∂G.μ) - ∫ z in Uᶜ, h z ∂G.μ := fun h hh => by
      rw [← integral_add_compl hUm hh]; ring
    have hc1 : ∫ z in Uᶜ, min (G.p T x z) (G.p T y z) ∂G.μ ≤ ∫ z in Uᶜ, G.p T x z ∂G.μ :=
      setIntegral_mono hmin.integrableOn (hint x).integrableOn fun z => min_le_left _ _
    have hc2 : 0 ≤ ∫ z in Uᶜ, G.p T y z ∂G.μ :=
      setIntegral_nonneg hUm.compl fun z _ => hp0 y z
    have hpt : ∀ z, min (G.p T x z) (G.p T y z) - (G.p T x z - G.pU U T x z) -
        (G.p T y z - G.pU U T y z) ≤ min (G.pU U T x z) (G.pU U T y z) := fun z => by
      have := G.pU_le U isOpen_ball T hTpos x z
      have := G.pU_le U isOpen_ball T hTpos y z
      rcases le_total (G.pU U T x z) (G.pU U T y z) with h | h
      · rw [min_eq_left h]; linarith [min_le_left (G.p T x z) (G.p T y z)]
      · rw [min_eq_right h]; linarith [min_le_right (G.p T x z) (G.p T y z)]
    have hreal : 1 / 2 ≤ ∫ z in U, min (G.pU U T x z) (G.pU U T y z) ∂G.μ := by
      have hdx : Integrable (fun z => G.p T x z - G.pU U T x z) G.μ := (hint x).sub (hpUi x)
      have hdy : Integrable (fun z => G.p T y z - G.pU U T y z) G.μ := (hint y).sub (hpUi y)
      have h1 : Integrable (fun z => min (G.p T x z) (G.p T y z) -
          (G.p T x z - G.pU U T x z)) G.μ := hmin.sub hdx
      have h2 : Integrable (fun z => min (G.p T x z) (G.p T y z) -
          (G.p T x z - G.pU U T x z) - (G.p T y z - G.pU U T y z)) G.μ := h1.sub hdy
      have hm := setIntegral_mono_on h2.integrableOn hminU.integrableOn hUm fun z _ => hpt z
      rw [integral_sub h1.integrableOn hdy.integrableOn,
        integral_sub hmin.integrableOn hdx.integrableOn,
        integral_sub (hint x).integrableOn (hpUi x).integrableOn,
        integral_sub (hint y).integrableOn (hpUi y).integrableOn,
        hsplit _ hmin, hsplit _ (hint x), hsplit _ (hint y), hcons x, hcons y] at hm
      linarith
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    have e2 : ∀ z, min (ENNReal.ofReal (G.pU U T x z)) (ENNReal.ofReal (G.pU U T y z)) =
        ENNReal.ofReal (min (G.pU U T x z) (G.pU U T y z)) := fun z =>
      (ENNReal.ofReal_min _ _).symm
    simp_rw [e2]
    rw [← ofReal_integral_eq_lintegral_ofReal hminU.integrableOn
      (ae_of_all _ fun z => le_min (G.pU_nonneg U T x z) (G.pU_nonneg U T y z))]
    exact ENNReal.ofReal_le_ofReal hreal
  -- the averaging step and the energy bound
  have hq : Measurable (uncurry fun x z => ENNReal.ofReal (G.pU U T x z)) :=
    ENNReal.measurable_ofReal.comp (G.pU_meas U T)
  have havg := avg_overlap measurableSet_ball hB0 hBf hq hover hfm hfi
  have hE := G.energy U V isOpen_ball isBounded_ball hV hUV f hfF T hTpos
  calc ∫⁻ x in B, ENNReal.ofReal ((f x - ⨍ y in B, f y ∂G.μ) ^ 2) ∂G.μ
      ≤ 8 * ∫⁻ x in B, ∫⁻ z in U, ENNReal.ofReal (G.pU U T x z) *
          ENNReal.ofReal ((f x - f z) ^ 2) ∂G.μ ∂G.μ := havg
    _ ≤ 8 * ∫⁻ x in U, ∫⁻ z in U, ENNReal.ofReal (G.pU U T x z) *
          ENNReal.ofReal ((f x - f z) ^ 2) ∂G.μ ∂G.μ := by
        gcongr
    _ ≤ 8 * (ENNReal.ofReal (2 * T) * ∫⁻ x in U, ENNReal.ofReal (G.Γ f x) ∂G.μ) := by
        gcongr
    _ = ENNReal.ofReal (16 * κ0 Cw * r ^ 2) * ∫⁻ x in U, ENNReal.ofReal (G.Γ f x) ∂G.μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num), hT]
        congr 2; ring

end PIKernel

end LiYau
