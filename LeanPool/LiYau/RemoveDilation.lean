/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ChainStep

/-!
# Lemma `remove-dilation`: the main estimate
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [SecondCountableTopology α] {μ : Measure α} [SFinite μ]

/-- Sum the geometric radii used by the dilation chain. -/
private theorem tsum_geometric_radii {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hεle : ε ≤ 1) :
    (∑' j : ℕ, ENNReal.ofReal (r * (1 - ε) ^ j)) = ENNReal.ofReal (r / ε) := by
  calc
    (∑' j : ℕ, ENNReal.ofReal (r * (1 - ε) ^ j)) =
        ∑' j : ℕ, ENNReal.ofReal r * ENNReal.ofReal (1 - ε) ^ j := by
      congr 1
      funext j
      rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_pow (sub_nonneg.mpr hεle)]
    _ = ENNReal.ofReal r * (1 - ENNReal.ofReal (1 - ε))⁻¹ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (r / ε) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hεle),
        sub_sub_cancel, ENNReal.ofReal_div_of_pos hε, div_eq_mul_inv]

/-- **Lemma remove-dilation** (abstract form). Let `B = B(o,r)`, `0 < ε`, `1 ≤ λ`,
`4 λ ε ≤ 1`. Assume
* `hgeo`: geodesic steps;
* `hV`: `μ(B(z,3ρ)) ≤ M μ(B(z,ερ))` for `0 < ρ ≤ r`;
* `hD`: `μ(B(z,ρ)) ≤ D μ(B(x,ρ))` for `d(x,z) < ρ ≤ 2r`;
* `hPI`: the dilated Poincaré inequality `∫_U |f-f_U|^p ≤ (C s)^p ∫_{λU} g^p` for balls `U`
  of radius `s ≤ 2εr` with `\bar B(c, λ s) ⊆ B`;
* `hLeb`: Lebesgue differentiation along closed balls `\bar B(w_j, δ_j) ⊆ B`, `δ_j → 0`,
  `d(w_j,x) ≤ δ_j/ε`, at a.e. `x ∈ B`.
Then `∫_B |f - f_B|^p ≤ (8 C r)^p M D ∫_B g^p`. -/
theorem remove_dilation
    (hgeo : ∀ y x : α, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {o : α} {r : ℝ} (hr : 0 < r) {ε lam C : ℝ} (hε : 0 < ε) (hlam : 1 ≤ lam)
    (hel : 4 * lam * ε ≤ 1) (_hC : 0 ≤ C) {M D : ℝ≥0∞}
    (hpos : ∀ z ρ, 0 < ρ → μ (ball z ρ) ≠ 0) (hfin : ∀ z ρ, μ (ball z ρ) ≠ ⊤)
    (hV : ∀ z ρ, 0 < ρ → ρ ≤ r → μ (ball z (3 * ρ)) ≤ M * μ (ball z (ε * ρ)))
    (hD : ∀ x z ρ, 0 < ρ → ρ ≤ 2 * r → dist x z < ρ → μ (ball z ρ) ≤ D * μ (ball x ρ))
    {f : α → ℝ} (hf : IntegrableOn f (ball o r) μ) {g : α → ℝ≥0∞} (hg : Measurable g)
    {p : ℝ} (hp : 1 ≤ p)
    (hPI : ∀ c s, 0 < s → s ≤ 2 * ε * r → closedBall c (lam * s) ⊆ ball o r →
      ∫⁻ x in ball c s, ENNReal.ofReal |f x - ⨍ y in ball c s, f y ∂μ| ^ p ∂μ ≤
        ENNReal.ofReal (C * s) ^ p * ∫⁻ z in ball c (lam * s), g z ^ p ∂μ)
    (hLeb : ∀ᵐ x ∂μ, x ∈ ball o r → ∀ (w : ℕ → α) (δ : ℕ → ℝ), (∀ j, 0 < δ j) →
      Tendsto δ atTop (𝓝 0) → (∀ j, dist (w j) x ≤ δ j / ε) →
      (∀ j, closedBall (w j) (δ j) ⊆ ball o r) →
      Tendsto (fun j => ⨍ y in closedBall (w j) (δ j), f y ∂μ) atTop (𝓝 (f x))) :
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ p ∂μ ≤
      ENNReal.ofReal (8 * C * r) ^ p * (M * D) * ∫⁻ z in ball o r, g z ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hε4 : ε ≤ 1 / 4 := by nlinarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℝ, ∀ j, ρ j = r * (1 - ε) ^ j := ⟨_, fun _ => rfl⟩
  have hρpos : ∀ j, 0 < ρ j := fun j => by rw [hρdef]; exact mul_pos hr (pow_pos (by linarith) j)
  have hρle : ∀ j, ρ j ≤ r := fun j => by
    rw [hρdef]; exact mul_le_of_le_one_right hr.le (pow_le_one₀ (by linarith) (by linarith))
  have hρs : ∀ j, ρ (j + 1) = ρ j - ε * ρ j := fun j => by simp only [hρdef]; ring
  obtain ⟨F, hF⟩ : ∃ F : ℕ → α → ℝ≥0∞, ∀ j x, F j x = (μ (ball x (2 * ρ (j + 1))))⁻¹ *
      ∫⁻ z in ball o r, (ball x (2 * ρ (j + 1))).indicator (fun z => g z ^ p) z ∂μ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ≥0∞, ∀ j, c j = ENNReal.ofReal (ρ j) := ⟨_, fun _ => rfl⟩
  set K : ℝ≥0∞ := ENNReal.ofReal (4 * C * ε) ^ p * M with hK
  set S : ℝ≥0∞ := ∑' j, c j with hS
  set a0 : ℝ := ⨍ y in closedBall o (ε * r), f y ∂μ with ha0
  have h2p : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg (x := 2) (p - 1) 1 (by linarith) zero_le_one, ENNReal.rpow_one]
  ------------------------------------------------------------------
  -- Step A: the pointwise chain estimate
  have hA : ∀ᵐ x ∂μ, x ∈ ball o r →
      ENNReal.ofReal |f x - a0| ^ p ≤ S ^ (p - 1) * ∑' j, c j * (K * F j x) := by
    filter_upwards [hLeb] with x hx hxB
    have hxd : dist o x < r := by rw [dist_comm]; exact hxB
    obtain ⟨w, hw0, hw⟩ := exists_chain hgeo hr hε (by linarith) hxd
    have hw' : ∀ j, dist o (w j) ≤ r - ρ j ∧ dist (w j) x ≤ ρ j ∧
        dist (w j) (w (j + 1)) ≤ ε * ρ j := fun j => by rw [hρdef]; exact hw j
    obtain ⟨av, hav⟩ : ∃ av : ℕ → ℝ, ∀ j, av j = ⨍ y in closedBall (w j) (ε * ρ j), f y ∂μ :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ≥0∞, ∀ j, e j = ENNReal.ofReal |av j - av (j + 1)| :=
      ⟨_, fun _ => rfl⟩
    have hstep : ∀ j, e j ^ p ≤ c j ^ p * (K * F j x) := by
      intro j
      obtain ⟨h1, h2, h3⟩ := hw' j
      obtain ⟨-, h2', -⟩ := hw' (j + 1)
      have hρj := hρpos j
      have hρj1 := hρpos (j + 1)
      have hsj := hρs j
      have hρjr := hρle j
      have hερ : 0 < ε * ρ j := mul_pos hε hρj
      have ht1 : 4 * (lam * (ε * ρ j)) ≤ ρ j := by
        have := mul_le_mul_of_nonneg_right hel hρj.le; linarith
      have ht2 : ε * ρ j ≤ lam * (ε * ρ j) := by
        have := mul_le_mul_of_nonneg_right hlam hερ.le; linarith
      have hε1 : ε * ρ (j + 1) ≤ ε * ρ j := mul_le_mul_of_nonneg_left (by linarith) hε.le
      have hs0 : 0 < 2 * (ε * ρ j) := by linarith
      have hsr : 2 * (ε * ρ j) ≤ 2 * ε * r := by
        have := mul_le_mul_of_nonneg_left hρjr hε.le; linarith
      have hWB : closedBall (w j) (lam * (2 * (ε * ρ j))) ⊆ ball o r := by
        intro z hz
        rw [mem_closedBall] at hz; rw [mem_ball]
        calc dist z o ≤ dist z (w j) + dist (w j) o := dist_triangle _ _ _
          _ < r := by rw [dist_comm (w j) o]; linarith
      have hWV : ball (w j) (lam * (2 * (ε * ρ j))) ⊆ ball x (2 * ρ (j + 1)) := by
        intro z hz
        rw [mem_ball] at hz ⊢
        calc dist z x ≤ dist z (w j) + dist (w j) x := dist_triangle _ _ _
          _ < 2 * ρ (j + 1) := by linarith
      have T1 := term_bound (μ := μ) (o := o) (x := x) (c := w j) (w := w j) (ρ := ρ j)
        (ρ' := ρ (j + 1)) (s := 2 * (ε * ρ j)) hp hlam hpos hfin hV hf hPI hε hρj hρjr h2 hρj1
        (by linarith) hs0 hsr (closedBall_subset_ball (by linarith)) hWB hWV
      have hUW : closedBall (w (j + 1)) (ε * ρ (j + 1)) ⊆ ball (w j) (2 * (ε * ρ j)) := by
        have hε1' : ε * ρ (j + 1) < ε * ρ j := by
          have : ε * ρ (j + 1) = ε * ρ j - ε * (ε * ρ j) := by rw [hsj]; ring
          rw [this]; nlinarith
        intro z hz
        rw [mem_closedBall] at hz; rw [mem_ball]
        calc dist z (w j) ≤ dist z (w (j + 1)) + dist (w (j + 1)) (w j) := dist_triangle _ _ _
          _ < 2 * (ε * ρ j) := by rw [dist_comm (w (j + 1)) (w j)]; linarith
      have T2 := term_bound (μ := μ) (o := o) (x := x) (c := w (j + 1)) (w := w j)
        (ρ := ρ (j + 1)) (ρ' := ρ (j + 1)) (s := 2 * (ε * ρ j)) hp hlam hpos hfin hV hf hPI hε
        hρj1 (hρle _) h2' hρj1 le_rfl hs0 hsr hUW hWB hWV
      rw [← hF] at T1 T2
      rw [← hav] at T1
      rw [← hav] at T2
      set A := ⨍ y in ball (w j) (2 * (ε * ρ j)), f y ∂μ with hA
      set Q := ENNReal.ofReal (C * (2 * (ε * ρ j))) ^ p * (M * F j x) with hQ
      have hsum : e j ≤ ENNReal.ofReal |av j - A| + ENNReal.ofReal |av (j + 1) - A| := by
        rw [he, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := abs_sub_le (av j) A (av (j + 1))
        rw [abs_sub_comm A (av (j + 1))] at this; exact this
      have hq : (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (C * (2 * (ε * ρ j))) ^ p =
          c j ^ p * ENNReal.ofReal (4 * C * ε) ^ p := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hc]
        congr 1
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (p := 2) (by norm_num), ← ENNReal.ofReal_mul (p := ρ j) hρj.le]
        congr 1; ring
      calc e j ^ p ≤ (ENNReal.ofReal |av j - A| + ENNReal.ofReal |av (j + 1) - A|) ^ p :=
            ENNReal.rpow_le_rpow hsum hp0.le
        _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal |av j - A| ^ p + ENNReal.ofReal |av (j + 1) - A| ^ p) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
        _ ≤ 2 ^ (p - 1) * (Q + Q) := mul_le_mul' le_rfl (add_le_add T1 T2)
        _ = (2 ^ p * ENNReal.ofReal (C * (2 * (ε * ρ j))) ^ p) * (M * F j x) := by
            rw [← two_mul, ← mul_assoc, h2p, hQ]; ring
        _ = c j ^ p * (K * F j x) := by rw [hq, hK]; ring
    -- telescoping
    have htel : ∀ J, ENNReal.ofReal |av J - av 0| ≤ ∑' j, e j := by
      intro J
      refine le_trans ?_ (sum_le_tsum (Finset.range J))
      have hab : |av J - av 0| ≤ ∑ j ∈ Finset.range J, |av j - av (j + 1)| := by
        rw [abs_sub_comm (av J) (av 0)]
        simpa only [Real.dist_eq] using dist_le_range_sum_dist av J
      calc ENNReal.ofReal |av J - av 0|
          ≤ ENNReal.ofReal (∑ j ∈ Finset.range J, |av j - av (j + 1)|) :=
            ENNReal.ofReal_le_ofReal hab
        _ = ∑ j ∈ Finset.range J, e j := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
            exact Finset.sum_congr rfl fun j _ => (he j).symm
    -- Lebesgue point
    have hδ : Tendsto (fun j => ε * ρ j) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - ε) (by linarith)
        (by linarith)).const_mul r).const_mul ε
      simp only [mul_zero] at this
      simp only [hρdef]; exact this
    have hLim : Tendsto av atTop (𝓝 (f x)) := by
      have := hx hxB w (fun j => ε * ρ j) (fun j => mul_pos hε (hρpos j)) hδ
        (fun j => by
          rw [mul_div_cancel_left₀ _ hε.ne']; exact (hw' j).2.1)
        (fun j => by
          intro z hz
          rw [mem_closedBall] at hz; rw [mem_ball]
          have h1 := (hw' j).1
          have : ε * ρ j < ρ j := by nlinarith [hρpos j]
          calc dist z o ≤ dist z (w j) + dist (w j) o := dist_triangle _ _ _
            _ < r := by rw [dist_comm (w j) o]; linarith)
      refine this.congr fun j => (hav j).symm
    have hav0 : av 0 = a0 := by rw [hav, hw0, hρdef, pow_zero, mul_one]
    have hconv : Tendsto (fun J => ENNReal.ofReal |av J - av 0|) atTop
        (𝓝 (ENNReal.ofReal |f x - av 0|)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((continuous_abs.tendsto _).comp (hLim.sub_const _))
    have hfx : ENNReal.ofReal |f x - a0| ≤ ∑' j, e j := by
      rw [← hav0]; exact le_of_tendsto' hconv htel
    calc ENNReal.ofReal |f x - a0| ^ p ≤ (∑' j, e j) ^ p := ENNReal.rpow_le_rpow hfx hp0.le
      _ ≤ S ^ (p - 1) * ∑' j, c j * (K * F j x) := weighted_holder_tsum e c _ hp hstep
  ------------------------------------------------------------------
  -- Step B: integration
  have hFm : ∀ j, Measurable (F j) := by
    intro j
    have : F j = fun x => (μ (ball x (2 * ρ (j + 1))))⁻¹ *
        ∫⁻ z in ball o r, (ball x (2 * ρ (j + 1))).indicator (fun z => g z ^ p) z ∂μ :=
      funext (hF j)
    rw [this]; exact measurable_F _ _ (hg.pow_const p)
  have hFi : ∀ j, ∫⁻ x in ball o r, F j x ∂μ ≤ D * ∫⁻ z in ball o r, g z ^ p ∂μ := by
    intro j
    simp only [hF]
    exact lintegral_F_le (hg.pow_const p)
      (fun x z hxz => hD x z _ (by linarith [hρpos (j + 1)])
        (by linarith [hρle (j + 1)]) hxz)
      (fun x => hpos x _ (by linarith [hρpos (j + 1)])) (fun x => hfin x _)
  have hSv : S = ENNReal.ofReal (r / ε) := by
    simpa only [hS, hc, hρdef] using tsum_geometric_radii hr.le hε (by linarith)
  set I := ∫⁻ z in ball o r, g z ^ p ∂μ with hI
  have hB : ∫⁻ x in ball o r, ENNReal.ofReal |f x - a0| ^ p ∂μ ≤ S ^ p * K * D * I := by
    calc ∫⁻ x in ball o r, ENNReal.ofReal |f x - a0| ^ p ∂μ
        ≤ ∫⁻ x in ball o r, S ^ (p - 1) * ∑' j, c j * (K * F j x) ∂μ :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr hA)
      _ = S ^ (p - 1) * ∑' j, c j * (K * ∫⁻ x in ball o r, F j x ∂μ) := by
          rw [lintegral_const_mul _ (Measurable.tsum fun j =>
            ((hFm j).const_mul K).const_mul (c j))]
          rw [lintegral_tsum fun j => (((hFm j).const_mul K).const_mul (c j)).aemeasurable]
          congr 1; congr 1; funext j
          rw [lintegral_const_mul _ ((hFm j).const_mul K), lintegral_const_mul _ (hFm j)]
      _ ≤ S ^ (p - 1) * ∑' j, c j * (K * (D * I)) :=
          mul_le_mul' le_rfl (tsum_le_tsum fun j =>
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (hFi j)))
      _ = S ^ (p - 1) * S * K * D * I := by
          rw [ENNReal.tsum_mul_right, hS]; ring
      _ = S ^ p * K * D * I := by
          congr 3
          conv_rhs => rw [show p = (p - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg (p - 1) 1 (by linarith) zero_le_one, ENNReal.rpow_one]
  ------------------------------------------------------------------
  -- Step C: replace `a0` by `f_B`
  have hC1 := lintegral_sub_avg_le (μ := μ) (hpos o r hr) (hfin o r) hf a0 hp
  have hfin' : (2 : ℝ≥0∞) ^ p * (S ^ p * K) = ENNReal.ofReal (8 * C * r) ^ p * M := by
    rw [hSv, hK, ← mul_assoc, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    congr 2
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (p := 2) (by norm_num),
      ← ENNReal.ofReal_mul (p := 2 * (r / ε)) (by positivity)]
    congr 1; field_simp; ring
  calc ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ p ∂μ
      ≤ 2 ^ p * ∫⁻ x in ball o r, ENNReal.ofReal |f x - a0| ^ p ∂μ := hC1
    _ ≤ 2 ^ p * (S ^ p * K * D * I) := mul_le_mul' le_rfl hB
    _ = (2 ^ p * (S ^ p * K)) * D * I := by ring
    _ = ENNReal.ofReal (8 * C * r) ^ p * (M * D) * I := by rw [hfin']; ring

end LiYau
