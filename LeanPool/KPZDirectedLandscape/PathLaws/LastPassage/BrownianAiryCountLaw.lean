/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryCountGenerating
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryKernelSourceBranch
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmTimeSeparation
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteCountPGFLimit

/-! # Brownian airy count law -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators NNReal

namespace PathLaws.DL

/-- The gauged finite kernel with its physical column Jacobian tends to the
spectral Airy kernel at the parabolically shifted coordinates of DOV §2,
`T:airy-line`, by `tendsto_brownian_airy_kernel_source`. -/
theorem tendsto_brownian_edge_fredholm_entry (x y u v : ℝ) :
    let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
    let t (n : ℕ) (a : ℝ) := 1 + 2*a*h n
    let s (n : ℕ) (a : ℝ) := Real.log (t n a)/2
    let φ (n : ℕ) (a w : ℝ) :=
      (2*Real.sqrt n + 2*a*(n : ℝ)^(1/6 : ℝ) + Real.sqrt (h n)*w) / Real.sqrt (t n a)
    Tendsto (fun n : ℕ => Real.exp ((n : ℝ)*(s n y-s n x)) *
      (Real.sqrt (h n) / Real.sqrt (t n y)) *
      hermiteExtendedFiniteKernel n (s n y-s n x) (φ n x u) (φ n y v)) atTop
      (𝓝 (physicalAirySpectralKernel (y-x) (u+x^2) (v+y^2))) := by
  intro h t s φ
  -- Use the spectral branch limit at the rationalized coordinates.
  obtain ⟨ht, _, _, _, hK⟩ := tendsto_brownian_airy_kernel_source x y u v
  simp only [neg_div] at ht hK
  change Tendsto _ atTop (𝓝 (physicalAirySpectralKernel (y-x) (u+x^2) (v+y^2))) at hK
  -- The reciprocal square-root column factor tends to one.
  have hh : Tendsto h atTop (𝓝 0) := by
    simpa only [h, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hty : Tendsto (fun n => t n y) atTop (𝓝 1) := by
    simpa only [t, mul_zero, add_zero] using tendsto_const_nhds.add (hh.const_mul (2*y))
  have hinv := hty.sqrt.inv₀ (by simp : Real.sqrt 1 ≠ 0)
  have hJ := hK.mul hinv
  rw [Real.sqrt_one, inv_one, mul_one] at hJ
  apply hJ.congr'
  -- Identify the exact finite gauge, clock and both normalized heights.
  filter_upwards [ht, eventually_gt_atTop 0] with n hn hn₀
  have hh₀ : h n ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hn₀) _).ne'
  have hd : (Real.log (t n y) - Real.log (t n x)) / (2*h n) * h n =
      s n y-s n x := by dsimp [s]; field_simp [hh₀]
  let P (a w : ℝ) := 2*Real.sqrt n + Real.sqrt (h n) *
    ((w + 2*a^2/(1+a*h n+Real.sqrt (t n a))) / Real.sqrt (t n a))
  change Real.sqrt (h n) * Real.exp ((n : ℝ)*
      ((Real.log (t n y) - Real.log (t n x)) / (2*h n) * h n)) *
    hermiteExtendedFiniteKernel n ((Real.log (t n y) - Real.log (t n x)) / (2*h n) * h n)
      (P x u) (P y v) * (Real.sqrt (t n y))⁻¹ = _
  rw [hd, ← show φ n x u = P x u from edge_stationary_coordinate n hn₀ x u hn.1,
    ← show φ n y v = P y v from edge_stationary_coordinate n hn₀ y v hn.2, div_eq_mul_inv]
  ring

private theorem measurable_edge_hermite_entry {I : Type*} [Countable I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (n : ℕ)
    (s a : I → ℝ) (φ : I → ℝ → ℝ) (hφ : ∀ i, Continuous (φ i)) :
    Measurable (fun p : (I × ℝ) × (I × ℝ) =>
      Real.exp ((n : ℝ)*(s p.2.1-s p.1.1)) * a p.2.1 *
        hermiteExtendedFiniteKernel n (s p.2.1-s p.1.1) (φ p.1.1 p.1.2) (φ p.2.1 p.2.2)) := by
  -- Fix the two clock labels before using continuity in the spatial coordinates.
  let F (ij : I × I) (v : ℝ × ℝ) := Real.exp ((n : ℝ)*(s ij.2-s ij.1)) * a ij.2 *
    hermiteExtendedFiniteKernel n (s ij.2-s ij.1) (φ ij.1 v.1) (φ ij.2 v.2)
  have hF : Measurable (fun p : (I × I) × (ℝ × ℝ) => F p.1 p.2) := by
    apply measurable_from_prod_countable_right
    intro ij
    change Measurable (F ij)
    have hu : Measurable (fun v : ℝ × ℝ => φ ij.1 v.1) := (hφ ij.1).measurable.comp measurable_fst
    have hv : Measurable (fun v : ℝ × ℝ => φ ij.2 v.2) := (hφ ij.2).measurable.comp measurable_snd
    have hc := (continuous_hermiteExtendedFiniteKernel n (s ij.2-s ij.1)).measurable
    exact (hc.comp (hu.prodMk hv)).const_mul (Real.exp ((n : ℝ)*(s ij.2-s ij.1)) * a ij.2)
  have hm : Measurable (fun p : (I × ℝ) × (I × ℝ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
  exact hF.comp hm

open Classical in
/-- DOV §2, `T:airy-line`, supplies the physical edge coordinates and scaling.
In these coordinates, the finite count Fredholm expansions converge by the
accepted Brownian kernel limit and branch bounds, assembled with
`tendsto_fredholm_expansion`. -/
theorem tendsto_brownian_edge_count_fredholm {k r : ℕ}
    (y : Fin (k + 1) → ℝ) (u z : Fin (k + 1) → Fin r → ℝ)
    (hz₀ : ∀ i j, 0 ≤ z i j) (hz₁ : ∀ i j, z i j ≤ 1) :
    let X := Fin (k + 1) × ℝ
    let μ : Measure X := Measure.count.prod volume
    let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
    let t (n : ℕ) (i : Fin (k + 1)) := 1 + 2*y i*h n
    let s (n : ℕ) (i : Fin (k + 1)) := Real.log (t n i)/2
    let φ (n : ℕ) (i : Fin (k + 1)) (v : ℝ) :=
      (2*Real.sqrt n + 2*y i*(n : ℝ)^(1/6 : ℝ) + Real.sqrt (h n)*v) / Real.sqrt (t n i)
    let q (i : Fin (k + 1)) (v : ℝ) := ∏ j : Fin r, if u i j < v then z i j else 1
    let Kn (n : ℕ) (x x' : X) := Real.exp ((n : ℝ)*(s n x'.1-s n x.1)) *
      (Real.sqrt (h n) / Real.sqrt (t n x'.1)) *
      hermiteExtendedFiniteKernel n (s n x'.1-s n x.1) (φ n x.1 x.2) (φ n x'.1 x'.2) *
      (1-q x'.1 x'.2)
    let K (x x' : X) := physicalAirySpectralKernel (y x'.1-y x.1)
      (x.2+(y x.1)^2) (x'.2+(y x'.1)^2) * (1-q x'.1 x'.2)
    let D (L : X → X → ℝ) (m : ℕ) (p : Fin m → X) := (Matrix.of fun i j => L (p i) (p j)).det
    (∀ m, Integrable (D K m) (Measure.pi fun _ => μ)) ∧
    (∀ᶠ n in atTop, ∀ m, Integrable (D (Kn n) m) (Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ p, D K m p ∂(Measure.pi fun _ => μ)|) ∧
    (∀ᶠ n in atTop, Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ p, D (Kn n) m p ∂(Measure.pi fun _ => μ)|)) ∧
    Tendsto (fun n => ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ p, D (Kn n) m p ∂(Measure.pi fun _ => μ)) atTop
      (𝓝 (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ p, D K m p ∂(Measure.pi fun _ => μ))) := by
  classical
  intro X μ h t s φ q Kn K D
  -- The finite affine transport fixes the masks in DOV physical coordinates.
  -- For coefficient convergence, choose a rank-independent cutoff below the thresholds.
  let b := -(∑ p : Fin (k + 1) × Fin r, |u p.1 p.2|)
  have hb (i : Fin (k + 1)) (j : Fin r) : b ≤ u i j := by
    have hs := Finset.single_le_sum (f := fun p : Fin (k + 1) × Fin r => |u p.1 p.2|)
      (fun p _ => abs_nonneg (u p.1 p.2)) (Finset.mem_univ (i, j))
    exact (neg_le_neg hs).trans (neg_abs_le _)
  let S : Set X := {x | b ≤ x.2}
  let cut (L : X → X → ℝ) (x x' : X) := if x ∈ S ∧ x' ∈ S then L x x' else 0
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_snd
  have hcut (L : X → X → ℝ) (hL : Measurable (fun p : X × X => L p.1 p.2)) :
      Measurable (fun p : X × X => cut L p.1 p.2) :=
    hL.ite ((hS.preimage measurable_fst).inter (hS.preimage measurable_snd)) measurable_const
  have hmaskFacts := (hermiteMultitimeThresholdMask_facts 0 k r u z hz₀ hz₁).1
  have hq : Measurable (fun p : X => q p.1 p.2) :=
    measurable_from_prod_countable_right hmaskFacts
  have hKn (n : ℕ) : Measurable (fun p : X × X => Kn n p.1 p.2) := by
    -- The fixed-clock Hermite entry and the count mask are measurable.
    have hφ (i : Fin (k + 1)) : Continuous (φ n i) := by unfold φ; fun_prop
    exact (measurable_edge_hermite_entry n (s n)
      (fun i => Real.sqrt (h n) / Real.sqrt (t n i)) (φ n) hφ).mul
        (measurable_const.sub (hq.comp measurable_snd))
  have hy : Measurable (fun x : X => y x.1) := (measurable_of_finite y).comp measurable_fst
  have hu : Measurable (fun x : X => x.2 + (y x.1)^2) := measurable_snd.add (hy.pow_const 2)
  have hK : Measurable (fun p : X × X => K p.1 p.2) :=
    (measurable_physicalAiry_entry ((hy.comp measurable_snd).sub (hy.comp measurable_fst))
      (hu.comp measurable_fst) (hu.comp measurable_snd)).mul
        (measurable_const.sub (hq.comp measurable_snd))
  -- Combine the accepted kernel limit and branch bounds to dominate the Fredholm coefficients.
  obtain ⟨C, c₁, c₂, c₃, hC, _, _, _, hw, hbound⟩ :=
    brownian_edge_count_cutoff_uniform_bound y u z hz₀ hz₁ b
  let w (v : ℝ) := if b ≤ v then
    Real.exp (-c₁*v) + Real.exp (-c₂*v) + Real.exp (-c₃*v) else Real.exp v
  have hwpos (x : X) : 0 < w x.2 := by unfold w; split_ifs <;> positivity
  have hwm : Measurable (fun x : X => w x.2) := by
    apply Measurable.ite hS <;> fun_prop
  have hwμ : Integrable (fun x : X => w x.2 ^ 2) μ := by
    simpa only [one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin (k + 1)))) (1 : ℝ)).mul_prod hw
  have hbnd : ∀ᶠ n in atTop, ∀ x x', |cut (Kn n) x x'| ≤ C * w x.2 * w x'.2 := by
    filter_upwards [hbound] with n hn
    exact fun x x' => (hn x x').2.2
  have hlim (x x' : X) : Tendsto (fun n => cut (Kn n) x x') atTop (𝓝 (cut K x x')) := by
    by_cases hx : x ∈ S ∧ x' ∈ S
    · simpa only [cut, ite_eq_left hx] using
        (tendsto_brownian_edge_fredholm_entry (y x.1) (y x'.1) x.2 x'.2).mul_const
          (1-q x'.1 x'.2)
    · simpa only [cut, ite_eq_right hx] using tendsto_const_nhds
  have H := tendsto_fredholm_expansion μ (fun n => cut (Kn n)) (cut K)
    (fun n => hcut _ (hKn n)) (hcut _ hK) _ hwpos hwm hwμ C hC.le hbnd hlim
  -- Undo the cutoff in each determinant by its zero columns.
  have hmask (x : X) (hx : x ∉ S) : 1-q x.1 x.2 = 0 := by
    rw [show q x.1 x.2 = 1 from brownian_count_mask_eq_one_below _ _ b _ (hb _)
      (lt_of_not_ge hx), sub_self]
  have hdet (L : X → X → ℝ) (hz : ∀ x x', x' ∉ S → L x x' = 0)
      (m : ℕ) : D (cut L) m = D L m :=
    funext (fredholm_det_cut_of_zero_columns S L hz m)
  have hdetn := fun n => hdet (Kn n) (fun _ x' hx => by dsimp [Kn]; rw [hmask x' hx, mul_zero])
  have hdetK := hdet K (fun _ x' hx => by dsimp [K]; rw [hmask x' hx, mul_zero])
  simpa only [← show ∀ (L : X → X → ℝ) m p, D L m p =
      (Matrix.of fun i j => L (p i) (p j)).det from fun _ _ _ => rfl, hdetn, hdetK] using H


open Classical in
/-- The actual Brownian melon joint upper-count PGF converges to the Airy
Fredholm series in the scaling of DOV §2, `T:airy-line`. -/
theorem tendsto_brownianMelonLaw_edge_count_pgf {k r : ℕ}
    (y : Fin (k + 1) → ℝ) (hy : StrictMono y)
    (u z : Fin (k + 1) → Fin r → ℝ)
    (hz₀ : ∀ i j, 0 ≤ z i j) (hz₁ : ∀ i j, z i j ≤ 1) :
    let X := Fin (k + 1) × ℝ
    let μ : Measure X := Measure.count.prod volume
    let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
    let t (n : ℕ) (i : Fin (k + 1)) := 1 + 2*y i*h n
    let center (n : ℕ) (i : Fin (k + 1)) := 2*Real.sqrt n + 2*y i*(n : ℝ)^(1/6 : ℝ)
    let H (n : ℕ) (w : Fin n → NonnegativePath) :=
      ∏ i : Fin (k + 1), ∏ j : Fin r, (z i j) ^
        (Finset.univ.filter (fun l : Fin n =>
          u i j < (w l (Real.toNNReal (t n i)) - center n i) / Real.sqrt (h n))).card
    let K (x x' : X) := physicalAirySpectralKernel (y x'.1-y x.1)
      (x.2+(y x.1)^2) (x'.2+(y x'.1)^2) *
        (1 - ∏ j : Fin r, if u x'.1 j < x'.2 then z x'.1 j else 1)
    (∀ m, Integrable (fun p : Fin m → X => (Matrix.of fun i j => K (p i) (p j)).det)
      (Measure.pi fun _ => μ)) ∧
    (∀ᶠ n in atTop, Integrable (H n) (brownianMelonLaw n : Measure (Fin n → NonnegativePath))) ∧
    Tendsto (fun n => ∫ w, H n w ∂(brownianMelonLaw n : Measure (Fin n → NonnegativePath)))
      atTop (𝓝 (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ p : Fin m → X, (Matrix.of fun i j => K (p i) (p j)).det ∂(Measure.pi fun _ => μ))) := by
  classical
  intro X μ h t center H K
  -- The DOV clocks are eventually positive at every observation.
  have ht : ∀ᶠ n in atTop, ∀ i, 0 < t n i := by
    rw [eventually_all]
    intro i
    simpa only [t, h, neg_div, and_self] using (brownian_edge_coordinates (y i) (y i) 0 0).1
  obtain ⟨hI, _, _, _, hlim⟩ := tendsto_brownian_edge_count_fredholm y u z hz₀ hz₁
  -- At positive rank the affine clock map preserves strict time order.
  have hfinite : ∀ᶠ n in atTop,
      Integrable (H n) (brownianMelonLaw n : Measure (Fin n → NonnegativePath)) ∧
      (∫ w, H n w ∂(brownianMelonLaw n : Measure (Fin n → NonnegativePath))) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ p : Fin m → X, (Matrix.of fun i j =>
            (let s (l : Fin (k + 1)) := Real.log (t n l) / 2
             let φ (l : Fin (k + 1)) (v : ℝ) :=
               (center n l + Real.sqrt (h n)*v) / Real.sqrt (t n l)
             Real.exp ((n : ℝ)*(s (p j).1-s (p i).1)) *
               (Real.sqrt (h n) / Real.sqrt (t n (p j).1)) *
               hermiteExtendedFiniteKernel n (s (p j).1-s (p i).1)
                 (φ (p i).1 (p i).2) (φ (p j).1 (p j).2) *
               (1 - ∏ a : Fin r, if u (p j).1 a < (p j).2 then z (p j).1 a else 1))).det
            ∂(Measure.pi fun _ => μ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), ht] with n hn htn
    let τ (i : ℕ) : ℝ≥0 := if hi : i < k + 1 then Real.toNNReal (t n ⟨i, hi⟩) else 0
    have hτ (i : Fin (k + 1)) : τ i = Real.toNNReal (t n i) := dite_eq_left i.isLt
    have hcoe (i : Fin (k + 1)) : (τ i : ℝ) = t n i := by
      rw [hτ, Real.coe_toNNReal _ (htn i).le]
    have hreal (i : Fin (k + 1)) : (Real.toNNReal (t n i) : ℝ) = t n i :=
      Real.coe_toNNReal _ (htn i).le
    have hτ₀ : 0 < τ 0 := by
      have h0 := hcoe 0
      exact_mod_cast (h0 ▸ htn 0 : 0 < (τ 0 : ℝ))
    have hh : 0 < h n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hmono : StrictMono (fun i : Fin (k + 1) => τ i) := by
      intro i j hij
      change (τ i : ℝ) < (τ j : ℝ)
      rw [hcoe, hcoe]
      have hyij := hy hij
      dsimp [t]
      nlinarith only [mul_pos (sub_pos.mpr hyij) hh]
    -- Identify each actual finite PGF with the same series used in the limit.
    obtain ⟨hHI, _, _, heq⟩ := brownianMelonLaw_edge_fredholm_count n k r hn τ hτ₀
      hmono y hcoe u z hz₀ hz₁
    exact ⟨by simpa only [H, center, hτ, h] using hHI,
      by simpa only [H, center, hτ, hreal, h, t] using heq⟩
  -- The series convergence now transfers to the actual PGFs.
  exact ⟨hI, hfinite.mono fun _ hn => hn.1, hlim.congr' (hfinite.mono fun _ hn => hn.2.symm)⟩


open Classical in
private theorem airy_count_diagonal_one {k r : ℕ}
    (y : Fin (k + 1) → ℝ) (u : Fin (k + 1) → Fin r → ℝ) :
    let X := Fin (k + 1) × ℝ
    let μ : Measure X := Measure.count.prod volume
    let z (n : ℕ) := 1 - 1 / ((n : ℝ) + 2)
    let K (n : ℕ) (x x' : X) := physicalAirySpectralKernel (y x'.1-y x.1)
      (x.2+(y x.1)^2) (x'.2+(y x'.1)^2) *
        (1 - ∏ j : Fin r, if u x'.1 j < x'.2 then z n else 1)
    (∀ n m, Integrable (fun p : Fin m → X => (Matrix.of fun i j => K n (p i) (p j)).det)
      (Measure.pi fun _ => μ)) ∧
    Tendsto (fun n => ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ p : Fin m → X, (Matrix.of fun i j => K n (p i) (p j)).det
        ∂(Measure.pi fun _ => μ)) atTop (𝓝 1) := by
  classical
  intro X μ z K
  have hz (n : ℕ) : 0 < z n ∧ z n < 1 := by
    dsimp [z]
    have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    constructor
    · exact sub_pos.mpr ((div_lt_one (by positivity)).2 hd)
    · exact sub_lt_self _ (by positivity)
  have hzt : Tendsto z atTop (𝓝 1) := by
    have hn := tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [z, one_div, sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hn)
  -- Choose a strict common cutoff. Apply physicalAirySpectralKernel_shared_bound to the finite
  -- family of clock gaps.
  let b := -(∑ p : Fin (k + 1) × Fin r, |u p.1 p.2|) - 1
  have hb (i : Fin (k + 1)) (j : Fin r) : b ≤ u i j := by
    have hs := Finset.single_le_sum (f := fun p : Fin (k + 1) × Fin r => |u p.1 p.2|)
      (fun p _ => abs_nonneg (u p.1 p.2)) (Finset.mem_univ (i, j))
    dsimp [b]
    linarith only [hs, neg_abs_le (u i j)]
  let S : Set X := {x | b < x.2}
  let A (x x' : X) := physicalAirySpectralKernel (y x'.1-y x.1)
      (x.2+(y x.1)^2) (x'.2+(y x'.1)^2)
  -- Separate the finite clock family from the empty comparison family.
  obtain ⟨δ, hδ, _, hgap, _⟩ := exists_airy_clock_gap y (fun i : Fin 0 => nomatch i)
  let c := δ / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : 2*c < δ := by dsimp [c]; linarith
  -- The accepted shared physical Airy bound supplies the envelope directly.
  obtain ⟨B, hB, hphysical⟩ := physicalAirySpectralKernel_shared_bound hc hcd
  let w (v : ℝ) := if b ≤ v then Real.exp (-c*v) else Real.exp v
  have hA (x x' : X) (hx : x ∈ S) (hx' : x' ∈ S) : |A x x'| ≤ B*w x.2*w x'.2 := by
    change b < x.2 at hx
    change b < x'.2 at hx'
    have hd : y x'.1-y x.1 ≤ 0 ∨ δ ≤ y x'.1-y x.1 := hgap x.1 x'.1
    have hentry := hphysical (y x'.1-y x.1)
      (x.2+(y x.1)^2) (x'.2+(y x'.1)^2) hd
    have harg : x.2 ≤ x.2+(y x.1)^2 ∧ x'.2 ≤ x'.2+(y x'.1)^2 := by
      constructor <;> nlinarith [sq_nonneg (y x.1), sq_nonneg (y x'.1)]
    have hex : Real.exp (-c*(x.2+(y x.1)^2)) ≤ Real.exp (-c*x.2) ∧
        Real.exp (-c*(x'.2+(y x'.1)^2)) ≤ Real.exp (-c*x'.2) := by
      constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith [hc, harg.1, harg.2]
    have hwx : w x.2 = Real.exp (-c*x.2) := by simp [w, hx.le]
    have hwx' : w x'.2 = Real.exp (-c*x'.2) := by simp [w, hx'.le]
    rw [hwx, hwx']
    calc
      |A x x'| ≤ B * Real.exp (-c*(x.2+(y x.1)^2)) *
          Real.exp (-c*(x'.2+(y x'.1)^2)) := hentry
      _ ≤ B * Real.exp (-c*x.2) * Real.exp (-c*x'.2) := by
        calc
          _ ≤ (B * Real.exp (-c*x.2)) *
              Real.exp (-c*(x'.2+(y x'.1)^2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex.1 hB)
              (Real.exp_pos _).le
          _ ≤ (B * Real.exp (-c*x.2)) * Real.exp (-c*x'.2) :=
            mul_le_mul_of_nonneg_left hex.2
              (mul_nonneg hB (Real.exp_pos _).le)
  let L (n : ℕ) (x x' : X) := if x ∈ S ∧ x' ∈ S then K n x x' else 0
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  have hwpos (x : X) : 0 < w x.2 := by unfold w; split_ifs <;> positivity
  have hwm : Measurable (fun x : X => w x.2) := by
    apply Measurable.ite (measurableSet_le measurable_const measurable_snd) <;> fun_prop
  have hwreal : Integrable (fun v : ℝ => w v ^ 2) := by
    have hsum := cutoff_exponential_weight_square_integrable b c c c hc hc hc
    have hwline : Measurable w := by
      apply Measurable.ite (measurableSet_le measurable_const measurable_id)
      · exact Real.measurable_exp.comp (measurable_const.mul measurable_id)
      · exact Real.measurable_exp
    apply hsum.mono' ((hwline.pow_const 2).aestronglyMeasurable)
    filter_upwards with v
    change ‖w v ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold w
    split_ifs with hv
    · have he := Real.exp_nonneg (-c*v)
      nlinarith [sq_nonneg (2*Real.exp (-c*v))]
    · rfl
  have hwμ : Integrable (fun x : X => w x.2 ^ 2) μ := by
    simpa only [one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin (k + 1)))) (1 : ℝ)).mul_prod hwreal
  have hy : Measurable (fun x : X => y x.1) := (measurable_of_finite y).comp measurable_fst
  have hu : Measurable (fun x : X => x.2 + (y x.1)^2) := measurable_snd.add (hy.pow_const 2)
  have hAm : Measurable (fun p : X × X => A p.1 p.2) :=
    measurable_physicalAiry_entry ((hy.comp measurable_snd).sub (hy.comp measurable_fst))
      (hu.comp measurable_fst) (hu.comp measurable_snd)
  have hq (n : ℕ) := hermiteMultitimeThresholdMask_facts 0 k r u (fun _ _ => z n)
    (fun _ _ => (hz n).1.le) (fun _ _ => (hz n).2.le)
  have hL (n : ℕ) : Measurable (fun p : X × X => L n p.1 p.2) := by
    have hm : Measurable (fun p : X => ∏ j : Fin r, if u p.1 j < p.2 then z n else 1) :=
      measurable_from_prod_countable_right (hq n).1
    exact (hAm.mul (measurable_const.sub (hm.comp measurable_snd))).ite
      ((hS.preimage measurable_fst).inter (hS.preimage measurable_snd)) measurable_const
  -- Every multiplier is in [0,1], so the cutoff envelope works for the whole sequence.
  have hLb (n : ℕ) (x x' : X) : |L n x x'| ≤ B*w x.2*w x'.2 := by
    by_cases hx : x ∈ S ∧ x' ∈ S
    · have h₀ := (hq n).2.1 x'.1 x'.2
      have h₁ := (hq n).2.2.1 x'.1 x'.2
      simp only [L, ite_eq_left hx, K, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ h₀)).trans (hA x x' hx.1 hx.2)
    · simp only [L, ite_eq_right hx, abs_zero]
      exact mul_nonneg (mul_nonneg hB (hwpos x).le) (hwpos x').le
  -- At fixed thresholds the finite product tends to one, so the kernel tends to zero.
  have hlim (x x' : X) : Tendsto (fun n => L n x x') atTop (𝓝 0) := by
    by_cases hx : x ∈ S ∧ x' ∈ S
    · have hp : Tendsto (fun n => ∏ j : Fin r, if u x'.1 j < x'.2 then z n else 1)
          atTop (𝓝 1) := by
        simpa only [Finset.prod_const_one] using
          (tendsto_finsetProd Finset.univ (f := fun j n => if u x'.1 j < x'.2 then z n else 1)
            (a := fun _ => (1 : ℝ)) fun j _ => by
              by_cases hj : u x'.1 j < x'.2
              · simpa only [ite_eq_left hj] using hzt
              · simpa only [ite_eq_right hj] using tendsto_const_nhds)
      simpa only [L, ite_eq_left hx, K, A, sub_self, mul_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul (A x x')
    · simpa only [L, ite_eq_right hx] using tendsto_const_nhds
  have hf := tendsto_fredholm_expansion μ L (fun _ _ => 0) hL measurable_const
    (fun x => w x.2) hwpos hwm hwμ B hB (Eventually.of_forall hLb) hlim
  -- The zero kernel leaves precisely the degree-zero coefficient, whose tuple measure is one.
  have hzero : (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ p : Fin m → X, (Matrix.of fun (_ _ : Fin m) => (0 : ℝ)).det
        ∂(Measure.pi fun _ => μ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [Matrix.det_isEmpty, measureReal_def, Measure.pi_empty_univ]
    · intro m hm
      let : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      rw [show (Matrix.of fun (_ _ : Fin m) => (0 : ℝ)) = 0 from rfl, Matrix.det_zero]
      simp
  -- Below the strict cutoff the original kernel already has zero columns.
  have hdet (n m : ℕ) (p : Fin m → X) :
      (Matrix.of fun i j => L n (p i) (p j)).det =
        (Matrix.of fun i j => K n (p i) (p j)).det := by
    apply fredholm_det_cut_of_zero_columns S
    intro x x' hx'
    have hle : x'.2 ≤ b := le_of_not_gt hx'
    have hqone : (∏ j : Fin r, if u x'.1 j < x'.2 then z n else 1) = 1 :=
      Finset.prod_eq_one fun j _ => ite_eq_right (not_lt.mpr (hle.trans (hb _ _)))
    simp only [K, hqone, sub_self, mul_zero]
  refine ⟨fun n => (tendsto_brownian_edge_count_fredholm y u (fun _ _ => z n)
    (fun _ _ => (hz n).1.le) (fun _ _ => (hz n).2.le)).1, ?_⟩
  simpa only [hdet, hzero] using hf.2.2.2.2


open Classical in
/-- The actual joint upper-count atoms of the Brownian melon in the DOV §2
edge scaling converge to a probability mass function with the Airy Fredholm PGF.
The finitely many tests are enumerated by `finProdFinEquiv`. -/
theorem exists_brownianMelonLaw_edge_count_limit {k r : ℕ}
    (y : Fin k → ℝ) (hy : StrictMono y) (u : Fin k → Fin r → ℝ) :
    let e : Fin k × Fin r ≃ Fin (k * r) := finProdFinEquiv
    let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
    let t (n : ℕ) (i : Fin k) := Real.toNNReal (1 + 2*y i*h n)
    let center (n : ℕ) (i : Fin k) := 2*Real.sqrt n + 2*y i*(n : ℝ)^(1/6 : ℝ)
    let count (n : ℕ) (w : Fin n → NonnegativePath) (a : Fin (k * r)) :=
      (Finset.univ.filter (fun l : Fin n =>
        u (e.symm a).1 (e.symm a).2 <
          (w l (t n (e.symm a).1) - center n (e.symm a).1) / Real.sqrt (h n))).card
    let p (n : ℕ) (c : Fin (k * r) → ℕ) :=
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real {w | count n w = c}
    let X := Fin k × ℝ
    let μ : Measure X := Measure.count.prod volume
    let K (z : Fin (k * r) → ℝ) (x x' : X) := physicalAirySpectralKernel (y x'.1-y x.1)
      (x.2+(y x.1)^2) (x'.2+(y x'.1)^2) *
        (1 - ∏ j : Fin r, if u x'.1 j < x'.2 then z (e (x'.1, j)) else 1)
    ∃ q : (Fin (k * r) → ℕ) → ℝ, (∀ c, 0 ≤ q c) ∧ Summable q ∧
      (∑' c, q c = 1) ∧ (∀ c, Tendsto (fun n => p n c) atTop (𝓝 (q c))) ∧
      ∀ z : Fin (k * r) → ℝ, (∀ a, 0 < z a) → (∀ a, z a ≤ 1) →
        (∀ m, Integrable (fun v : Fin m → X => (Matrix.of fun i j => K z (v i) (v j)).det)
          (Measure.pi fun _ => μ)) ∧
        (∑' c, q c * ∏ a, z a ^ c a) =
          ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
            ∫ v : Fin m → X, (Matrix.of fun i j => K z (v i) (v j)).det ∂(Measure.pi fun _ => μ)
              := by
  classical
  intro e h t center count p X μ K
  let D (z : Fin (k * r) → ℝ) (m : ℕ) (v : Fin m → X) :=
    (Matrix.of fun i j => K z (v i) (v j)).det
  let G (z : Fin (k * r) → ℝ) :=
    ∑' m : ℕ, (-1 : ℝ)^m / m.factorial * ∫ v, D z m v ∂(Measure.pi fun _ => μ)
  cases k with
  | zero =>
    let : IsEmpty (Fin (0 * r)) := ⟨fun a => Fin.elim0 (Fin.cast (Nat.zero_mul r) a)⟩
    let : Unique (Fin (0 * r) → ℕ) := ⟨⟨fun a => isEmptyElim a⟩, fun _ => Subsingleton.elim _ _⟩
    -- The empty observation has one count vector and its atom has mass one.
    have hc (n : ℕ) (c : Fin (0 * r) → ℕ) : p n c = 1 := by
      have he : {w | count n w = c} = Set.univ := Set.eq_univ_of_forall fun _ =>
        Subsingleton.elim _ _
      simp [p, he, measureReal_def]
    refine ⟨fun _ => 1, fun _ => zero_le_one, summable_of_hasFiniteSupport (Set.toFinite _),
      by simp, ?_, ?_⟩
    · intro c
      simpa only [hc] using tendsto_const_nhds
    · intro z _ _
      -- Only the measure-one degree-zero coefficient survives on the empty clock space.
      have hD (m : ℕ) : Integrable (D z m) (Measure.pi fun _ => μ) := by
        cases m with
        | zero => simpa only [D, Matrix.det_isEmpty] using
            (integrable_const (μ := Measure.pi (fun _ : Fin 0 => μ)) (1 : ℝ))
        | succ m =>
          let : IsEmpty (Fin (m + 1) → X) := ⟨fun v => Fin.elim0 (v 0).1⟩
          rw [(Measure.pi (fun _ : Fin (m + 1) => μ)).eq_zero_of_isEmpty]
          exact integrable_zero_measure
      refine ⟨hD, ?_⟩
      change (∑' c : Fin (0 * r) → ℕ, (1 : ℝ) * ∏ a, z a ^ c a) = G z
      rw [show G z = 1 by
        dsimp [G]
        rw [tsum_eq_single 0]
        · simp [D, Matrix.det_isEmpty, measureReal_def, Measure.pi_empty_univ]
        · intro m hm
          let : IsEmpty (Fin m → X) := ⟨fun v => Fin.elim0 (v ⟨0, Nat.pos_of_ne_zero hm⟩).1⟩
          rw [integral_of_isEmpty, mul_zero]]
      simp
  | succ k =>
    -- Push forward the actual melon probability by its measurable count vector.
    have hcount (n : ℕ) : Measurable (count n) := by
      apply Measurable.of_eval
      intro a
      let weight (l : Fin n) (w : Fin n → NonnegativePath) : ℕ :=
        if u (e.symm a).1 (e.symm a).2 <
          (w l (t n (e.symm a).1) - center n (e.symm a).1) / Real.sqrt (h n) then 1 else 0
      have hw (l : Fin n) : Measurable (weight l) := by
        have he : Measurable (fun w : Fin n → NonnegativePath => w l (t n (e.symm a).1)) :=
          (ContinuousMap.measurable_eval _).comp (measurable_pi_apply l)
        exact measurable_const.ite (measurableSet_lt measurable_const
          ((he.sub_const _).div_const _)) measurable_const
      convert Finset.measurable_sum Finset.univ (fun l _ => hw l) using 1
      funext w
      exact (Finset.sum_boole (R := ℕ) _ _).symm
    let ν (n : ℕ) := ProbabilityMeasure.map (brownianMelonLaw n) (count n)
    have hp (n : ℕ) (c : Fin ((k + 1) * r) → ℕ) :
        p n c = (ν n : Measure _).real {c} := by
      rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (hcount n) (measurableSet_singleton c)]
      rfl
    have hm (n : ℕ) : (∑' c : Fin ((k + 1) * r) → ℕ, (ν n : Measure _) {c}) = 1 := by
      have he := tsum_measure_preimage_singleton
        (μ := (ν n).toMeasure) Set.countable_univ (f := id)
        (fun c _ => measurableSet_singleton c)
      rw [← tsum_univ]
      simpa only [Set.preimage_id, measure_univ] using he
    have hpgf (z : Fin ((k + 1) * r) → ℝ) (hz : ∀ a, 0 < z a) (hz₁ : ∀ a, z a ≤ 1) :
        (∀ m, Integrable (D z m) (Measure.pi fun _ => μ)) ∧
        Tendsto (fun n => ∑' c, p n c * ∏ a, z a ^ c a) atTop (𝓝 (G z)) := by
      obtain ⟨hD, hI, hlim⟩ := tendsto_brownianMelonLaw_edge_count_pgf y hy u
        (fun i j => z (e (i, j))) (fun _ _ => (hz _).le) (fun _ _ => hz₁ _)
      -- Rewrite the expectation as the weighted sum of the count atoms.
      refine ⟨hD, hlim.congr' ?_⟩
      filter_upwards [hI] with n hn
      let F (c : Fin ((k + 1) * r) → ℕ) := ∏ a, z a ^ c a
      have hF : Measurable F := measurable_of_countable F
      have hprod (w : Fin n → NonnegativePath) :
          (∏ i : Fin (k + 1), ∏ j : Fin r, z (e (i, j)) ^ count n w (e (i, j))) =
            F (count n w) := by
        rw [← Finset.prod_product']
        exact Fintype.prod_equiv e _ _ fun _ => rfl
      simp only [count, Equiv.symm_apply_apply, h, t, center] at hprod
      simp_rw [hprod] at hn ⊢
      change (∫ w, F (count n w) ∂(brownianMelonLaw n : Measure _)) =
        ∑' c, p n c * F c
      have hIF : Integrable F (ν n : Measure _) :=
        (integrable_map_measure hF.aestronglyMeasurable (hcount n).aemeasurable).2 hn
      rw [← integral_map (hcount n).aemeasurable hF.aestronglyMeasurable]
      change (∫ c, F c ∂(ν n : Measure _)) = _
      rw [integral_countable hIF]
      simp only [hp, smul_eq_mul]
    -- The diagonal Fredholm coefficients normalize the candidate limiting mass.
    have hnear (ε : ℝ) (hε : 0 < ε) :
        ∃ z : ℝ, 0 < z ∧ z < 1 ∧ 1 - ε < G (fun _ => z) := by
      have hl := (airy_count_diagonal_one y u).2
      have he : ∀ᶠ n : ℕ in atTop, 1 - ε < G (fun _ => 1 - 1 / ((n : ℝ) + 2)) :=
        hl.eventually_const_lt (by linarith only [hε] : 1 - ε < 1)
      obtain ⟨n, hn⟩ := he.exists
      have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨_, sub_pos.mpr ((div_lt_one (by positivity)).2 hd),
        sub_lt_self _ (by positivity), hn⟩
    obtain ⟨q, hq, hqs, hqm, hconv, hqpgf⟩ :=
      exists_probability_of_multicount_pgf ((k + 1) * r) p G
        (fun n c => by rw [hp]; exact ENNReal.toReal_nonneg)
        (fun n => by
          change Summable (fun c => p n c)
          simp only [hp, measureReal_def]
          exact ENNReal.summable_toReal (by rw [hm]; simp))
        (fun n => by
          change (∑' c, p n c) = 1
          simp only [hp, measureReal_def]
          rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hm, ENNReal.toReal_one])
        (fun z hz hz₁ => (hpgf z hz hz₁).2) hnear
    exact ⟨q, hq, hqs, hqm, hconv, fun z hz hz₁ =>
      ⟨(hpgf z hz hz₁).1, (hqpgf z hz hz₁).symm⟩⟩

end PathLaws.DL
