/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryCountLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryCountMoments

/-! # DV airy ray coefficient limit -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators NNReal

namespace PathLaws.DL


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
/-- Coefficientwise version of `tendsto_brownian_edge_count_fredholm`, using
`brownian_edge_count_cutoff_uniform_bound` and
`tendsto_fredholm_determinant_integral` at each fixed degree. -/
theorem tendsto_brownian_edge_count_coefficient {k r : ℕ}
    (y : Fin (k + 1) → ℝ) (u z : Fin (k + 1) → Fin r → ℝ)
    (hz₀ : ∀ i j, 0 ≤ z i j) (hz₁ : ∀ i j, z i j ≤ 1) (m : ℕ) :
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
    Integrable (D K m) (Measure.pi fun _ => μ) ∧
    (∀ᶠ n in atTop, Integrable (D (Kn n) m) (Measure.pi fun _ => μ)) ∧
    Tendsto (fun n => ∫ p, D (Kn n) m p ∂(Measure.pi fun _ => μ)) atTop
      (𝓝 (∫ p, D K m p ∂(Measure.pi fun _ => μ))) := by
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
  have H := tendsto_fredholm_determinant_integral μ (fun n => cut (Kn n)) (cut K)
    (fun n => hcut _ (hKn n)) (hcut _ hK) _ hwpos hwμ C hC.le hbnd hlim m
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
/-- The singleton upper-ray coefficients converge by
`tendsto_brownian_edge_count_coefficient`, with threshold
(-a-s^2) in DOV's physical edge coordinates. -/
theorem tendsto_brownian_edge_ray_coefficient (s a : ℝ) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
    let t (n : ℕ) := 1 + 2*s*h n
    let φ (n : ℕ) (v : ℝ) :=
      (2*Real.sqrt n + 2*s*(n : ℝ)^(1/6 : ℝ) + Real.sqrt (h n)*v) / Real.sqrt (t n)
    let Kn (n : ℕ) (x y : X) := (Real.sqrt (h n) / Real.sqrt (t n)) *
      hermiteExtendedFiniteKernel n 0 (φ n x.2) (φ n y.2) *
      (if -a-s^2 < y.2 then 1 else 0)
    let K (x y : X) := physicalAirySpectralKernel 0 (x.2+s^2) (y.2+s^2) *
      (if -a-s^2 < y.2 then 1 else 0)
    let D (L : X → X → ℝ) (p : Fin m → X) := (Matrix.of fun i j => L (p i) (p j)).det
    Integrable (D K) (Measure.pi fun _ => μ) ∧
    (∀ᶠ n in atTop, Integrable (D (Kn n)) (Measure.pi fun _ => μ)) ∧
    Tendsto (fun n => ∫ p, D (Kn n) p ∂(Measure.pi fun _ => μ)) atTop
      (𝓝 (∫ p, D K p ∂(Measure.pi fun _ => μ))) := by
  classical
  have H := tendsto_brownian_edge_count_coefficient (k := 0) (r := 1)
    (fun _ => s) (fun _ _ => -a-s^2) (fun _ _ => 0)
    (by intros; norm_num) (by intros; norm_num) m
  simpa only [Fin.prod_univ_one, sub_self, mul_zero, Real.exp_zero, one_mul,
    sub_ite, sub_zero, sub_self] using H

open Classical in
/-- The first two normalized upper-ray moments follow from
`brownianChamberEntranceHistoryLaw_interval_count_moments` via
`brownianMelonLaw_reversed_history`. -/
theorem brownianMelonLaw_ray_count_moments_normalized (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (b : ℝ) :
    let B := Set.Ioi b
    letI : DecidablePred (· ∈ B) := Classical.decPred _
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      w i (t 0) / Real.sqrt (t 0 : ℝ) ∈ Set.Ioi b)).card
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 else 0)).det
    (∀ m, Integrable (D m) (Measure.pi fun _ => μ)) ∧
    Integrable (fun w => (C w : ℝ)) (brownianMelonLaw N : Measure _) ∧
    Integrable (fun w => (C w : ℝ) * ((C w : ℝ) - 1))
      (brownianMelonLaw N : Measure _) ∧
    (∫ w, (C w : ℝ) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin 1 → X, D 1 x ∂(Measure.pi fun _ => μ) ∧
    (∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin 2 → X, D 2 x ∂(Measure.pi fun _ => μ) := by
  classical
  intro B C X μ D
  let : DecidablePred (fun v : ℝ => v ∈ B) := Classical.decPred _
  let E (w : Fin N → NonnegativePath) (l : Fin 1) (i : Fin N) :=
    w (Fin.rev i) (t l)
  let V (Y : Fin 1 → BrownianChamber N) (l : Fin 1) := (Y l).val
  let Q (v : Fin 1 → Fin N → ℝ) := (Finset.univ.filter (fun i : Fin N =>
    v 0 i / Real.sqrt (t 0 : ℝ) ∈ B)).card
  let R (Y : Fin 1 → BrownianChamber N) := Q (V Y)
  have hE : Measurable E := Measurable.of_eval fun _ => Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply (Fin.rev i))
  have hV : Measurable V := Measurable.of_eval fun l =>
    measurable_subtypeVal.comp (measurable_pi_apply l)
  -- The ray count is a finite sum of measurable indicators on the common carrier.
  have hQ : Measurable Q := by
    have hi (i : Fin N) : MeasurableSet {v : Fin 1 → Fin N → ℝ |
        v 0 i / Real.sqrt (t 0 : ℝ) ∈ B} := by
      have hm : Measurable (fun v : Fin 1 → Fin N → ℝ => v 0 i / Real.sqrt (t 0 : ℝ)) :=
        ((measurable_pi_apply i).comp (measurable_pi_apply (0 : Fin 1))).div_const _
      exact measurableSet_Ioi.preimage hm
    have he : Q = fun v => ∑ i : Fin N,
        if v 0 i / Real.sqrt (t 0 : ℝ) ∈ B then 1 else 0 := by
      funext v
      simp only [Q, Finset.card_filter]
    rw [he]
    exact Finset.measurable_sum _ (fun i _ => measurable_const.piecewise (hi i) measurable_const)
  have hs : StrictMono (fun l : Fin 1 => t l) := by
    intro i j hij
    have : i = j := Subsingleton.elim i j
    subst j
    exact (lt_irrefl i hij).elim
  have hobs := brownianMelonLaw_reversed_history N 0 t (fun l => by
    have hl : (l : ℕ) = 0 := by omega
    simpa [hl] using ht) hs
  change Measure.map E _ = Measure.map V _ at hobs
  -- Reversal permutes the particles and preserves the upper-ray count.
  have hcount : Q ∘ E = C := by
    funext w
    dsimp only [Q, Function.comp_apply, E, C, Fin.val_zero]
    apply Finset.card_equiv (Fin.revPerm : Fin N ≃ Fin N)
    intro i
    simp [Fin.revPerm, B]
  let f (n : ℕ) : ℝ := n
  let g (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  have hf : Measurable (fun v => f (Q v)) := (measurable_of_countable f).comp hQ
  have hg : Measurable (fun v => g (Q v)) := hf.mul (hf.sub measurable_const)
  obtain ⟨hD, hI₁, hI₂, hM₁, hM₂⟩ :=
    brownianChamberEntranceHistoryLaw_interval_count_moments N t ht B measurableSet_Ioi
  have hI₁' : Integrable (fun Y => f (R Y)) (brownianChamberEntranceHistoryLaw N t 1) := by
    simpa only [f, R, Q, V, Fin.val_zero, Finset.card_filter] using hI₁
  have hI₂' : Integrable (fun Y => g (R Y)) (brownianChamberEntranceHistoryLaw N t 1) := by
    simpa only [g, R, Q, V, Fin.val_zero, Finset.card_filter] using hI₂
  -- Transfer both integrabilities and both moment integrals through the common law.
  have htransfer (u : ℕ → ℝ) (hu : Measurable (fun v => u (Q v)))
      (hI : Integrable (fun Y => u (R Y)) (brownianChamberEntranceHistoryLaw N t 1)) :
      Integrable (fun w => u (C w)) (brownianMelonLaw N : Measure _) ∧
      (∫ w, u (C w) ∂(brownianMelonLaw N : Measure _)) =
        ∫ Y, u (R Y) ∂(brownianChamberEntranceHistoryLaw N t 1) := by
    have hmap : Integrable (fun v => u (Q v))
        ((brownianChamberEntranceHistoryLaw N t 1).map V) :=
      (integrable_map_measure hu.aestronglyMeasurable hV.aemeasurable).2 hI
    constructor
    · have h := (integrable_map_measure hu.aestronglyMeasurable hE.aemeasurable).1
        (hobs.symm ▸ hmap)
      have hw : ∀ w, Q (E w) = C w := congrFun hcount
      simp only [Function.comp_def, hw] at h
      exact h
    · have he := integral_map (μ := (brownianMelonLaw N : Measure _))
        hE.aemeasurable hu.aestronglyMeasurable
      have hv := integral_map (μ := brownianChamberEntranceHistoryLaw N t 1) hV.aemeasurable
        hu.aestronglyMeasurable
      rw [hobs] at he
      have hw : ∀ w, Q (E w) = C w := congrFun hcount
      simpa only [Function.comp_def, hw, R] using he.symm.trans hv
  obtain ⟨hfI, hfM⟩ := htransfer f hf hI₁'
  obtain ⟨hgI, hgM⟩ := htransfer g hg hI₂'
  refine ⟨?_, hfI, hgI, ?_, ?_⟩
  · simpa only [D, μ, X] using hD
  · rw [hfM]
    simpa only [f, R, Q, V, Fin.val_zero, Finset.card_filter, D, μ, X] using hM₁
  · rw [hgM]
    simpa only [g, R, Q, V, Fin.val_zero, Finset.card_filter, D, μ, X] using hM₂


open Classical in
/-- Positive affine transport of `brownianMelonLaw_ray_count_moments_normalized`
uses `affine_count_product_integral` for the singleton ray determinants. -/
theorem brownianMelonLaw_ray_count_moments_scaled (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (center scale b : ℝ) (hscale : 0 < scale) :
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      (w i (t 0) - center) / scale ∈ Set.Ioi b)).card
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let φ (x : ℝ) := (center + scale * x) / Real.sqrt (t 0 : ℝ)
    let K (x y : X) := (scale / Real.sqrt (t 0 : ℝ)) *
      hermiteExtendedFiniteKernel N 0 (φ x.2) (φ y.2) *
        (if y.2 ∈ Set.Ioi b then 1 else 0)
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j => K (x i) (x j)).det
    (∀ m, Integrable (D m) (Measure.pi fun _ => μ)) ∧
    Integrable (fun w => (C w : ℝ)) (brownianMelonLaw N : Measure _) ∧
    Integrable (fun w => (C w : ℝ) * ((C w : ℝ) - 1)) (brownianMelonLaw N : Measure _) ∧
    (∫ w, (C w : ℝ) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin 1 → X, D 1 x ∂(Measure.pi fun _ => μ) ∧
    (∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin 2 → X, D 2 x ∂(Measure.pi fun _ => μ) := by
  classical
  intro C X μ φ K D
  let p := scale / Real.sqrt (t 0 : ℝ)
  let q := center / Real.sqrt (t 0 : ℝ)
  let B := Set.Ioi (φ b)
  let : DecidablePred (fun x : ℝ => x ∈ B) := Classical.decPred _
  let F (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
    hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
      (if (x j).2 ∈ B then 1 else 0)).det
  have hp : 0 < p := div_pos hscale (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hφ (x : ℝ) : p * x + q = φ x := by
    dsimp [p, q, φ]
    ring
  -- The positive affine map preserves the interval's strict and weak endpoints.
  have hmask (x : ℝ) : φ x ∈ B ↔ x ∈ Set.Ioi b := by
    simp only [B, Set.mem_Ioi, ← hφ, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hp]
  obtain ⟨hF, hC₁, hC₂, hM₁, hM₂⟩ :=
    brownianMelonLaw_ray_count_moments_normalized N t ht (φ b)
  have hcount (w : Fin N → NonnegativePath) :
      (Finset.univ.filter (fun i : Fin N =>
        w i (t 0) / Real.sqrt (t 0 : ℝ) ∈ B)).card = C w := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, Set.mem_Ioi]
    have htpos : 0 < Real.sqrt (t 0 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
    dsimp only [φ]
    rw [div_lt_div_iff_of_pos_right htpos, lt_div_iff₀ hscale]
    constructor <;> intro hh <;> linarith
  have hFI (m : ℕ) : Integrable (F m) (Measure.pi fun _ => μ) := by
    simpa only [F, B, φ, μ, X] using hF m
  -- Extract the Jacobian from every determinant column and transport its integral.
  have hcoef (m : ℕ) : Integrable (D m) (Measure.pi fun _ => μ) ∧
      (∫ x : Fin m → X, D m x ∂(Measure.pi fun _ => μ)) =
        ∫ x : Fin m → X, F m x ∂(Measure.pi fun _ => μ) := by
    apply affine_count_product_integral m (fun _ : Fin 1 => p) (fun _ => q)
      (fun _ => hp) (F m) (D m) (hFI m)
    intro x
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (φ (x i).2) (φ (x j).2) *
        (if (x j).2 ∈ Set.Ioi b then 1 else 0)
    have hentry : (Matrix.of fun i j => K (x i) (x j)) =
        Matrix.of fun i j => (1 : ℝ)⁻¹ * (1 * p * A i j) := by
      ext i j
      simp only [Matrix.of_apply, K, A, p, inv_one, one_mul]
      ring
    dsimp only [D]
    rw [hentry, fredholm_det_column_conjugation _ _ _ _ (fun _ => one_ne_zero)]
    simp only [hφ, F, A, hmask]
  simp only [B] at hcount
  simp only [hcount] at hC₁ hC₂ hM₁ hM₂
  refine ⟨fun m => (hcoef m).1, ?_, ?_, ?_, ?_⟩
  · simpa only [C] using hC₁
  · simpa only [C] using hC₂
  · rw [(hcoef 1).2]
    simpa only [C, F, B, φ, μ, X] using hM₁
  · rw [(hcoef 2).2]
    simpa only [C, F, B, φ, μ, X] using hM₂


open Classical in
/-- The actual scaled melon ray factorial moments converge to the singleton
coefficients of `tendsto_brownian_edge_ray_coefficient), using
`brownianMelonLaw_ray_count_moments_scaled`. -/
theorem tendsto_brownian_edge_ray_count_coefficients (s a : ℝ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
    let t (n : ℕ) : ℝ≥0 := Real.toNNReal (1 + 2*s*h n)
    let center (n : ℕ) := 2*Real.sqrt n + 2*s*(n : ℝ)^(1/6 : ℝ)
    let C (n : ℕ) (w : Fin n → NonnegativePath) :=
      (Finset.univ.filter (fun i : Fin n =>
        -a-s^2 < (w i (t n) - center n) / Real.sqrt (h n))).card
    let K (x y : X) := physicalAirySpectralKernel 0 (x.2+s^2) (y.2+s^2) *
      (if -a-s^2 < y.2 then 1 else 0)
    let D (m : ℕ) (p : Fin m → X) := (Matrix.of fun i j => K (p i) (p j)).det
    (∀ᶠ n in atTop, Integrable (fun w => (C n w : ℝ)) (brownianMelonLaw n : Measure _) ∧
      Integrable (fun w => (C n w : ℝ) * ((C n w : ℝ)-1)) (brownianMelonLaw n : Measure _)) ∧
    Tendsto (fun n => ∫ w, (C n w : ℝ) ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ p, D 1 p ∂(Measure.pi fun _ => μ))) ∧
    Tendsto (fun n => ∫ w, (C n w : ℝ) * ((C n w : ℝ)-1) ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ p, D 2 p ∂(Measure.pi fun _ => μ))) := by
  classical
  intro X μ h t center C K D
  have hhlim : Tendsto h atTop (𝓝 0) := by
    simpa only [h, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have htlim : Tendsto (fun n => 1 + 2*s*h n) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hhlim.const_mul (2*s))
  have ht : ∀ᶠ n in atTop, 0 < 1 + 2*s*h n := htlim.eventually (Ioi_mem_nhds (by norm_num))
  have hm : ∀ᶠ n in atTop,
      Integrable (fun w => (C n w : ℝ)) (brownianMelonLaw n : Measure _) ∧
      Integrable (fun w => (C n w : ℝ) * ((C n w : ℝ)-1)) (brownianMelonLaw n : Measure _) ∧
      (∫ w, (C n w : ℝ) ∂(brownianMelonLaw n : Measure _)) =
        ∫ p : Fin 1 → X, (Matrix.of fun i j =>
          (Real.sqrt (h n) / Real.sqrt (1 + 2*s*h n)) *
          hermiteExtendedFiniteKernel n 0
            ((center n + Real.sqrt (h n) * (p i).2) / Real.sqrt (1 + 2*s*h n))
            ((center n + Real.sqrt (h n) * (p j).2) / Real.sqrt (1 + 2*s*h n)) *
          (if -a-s^2 < (p j).2 then 1 else 0)).det ∂(Measure.pi fun _ => μ) ∧
      (∫ w, (C n w : ℝ) * ((C n w : ℝ)-1) ∂(brownianMelonLaw n : Measure _)) =
        ∫ p : Fin 2 → X, (Matrix.of fun i j =>
          (Real.sqrt (h n) / Real.sqrt (1 + 2*s*h n)) *
          hermiteExtendedFiniteKernel n 0
            ((center n + Real.sqrt (h n) * (p i).2) / Real.sqrt (1 + 2*s*h n))
            ((center n + Real.sqrt (h n) * (p j).2) / Real.sqrt (1 + 2*s*h n)) *
          (if -a-s^2 < (p j).2 then 1 else 0)).det ∂(Measure.pi fun _ => μ) := by
    filter_upwards [ht, eventually_gt_atTop 0] with n htn hn
    have hh : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn)
      _)
    have htn' : 0 < t n := Real.toNNReal_pos.mpr htn
    have H := brownianMelonLaw_ray_count_moments_scaled n (fun _ => t n) htn'
      (center n) (Real.sqrt (h n)) (-a-s^2) hh
    simpa only [t, Real.coe_toNNReal _ htn.le, Set.mem_Ioi, C, X, μ] using H.2
  have H₁ := tendsto_brownian_edge_ray_coefficient s a 1
  have H₂ := tendsto_brownian_edge_ray_coefficient s a 2
  refine ⟨hm.mono (fun _ hn => ⟨hn.1, hn.2.1⟩), ?_, ?_⟩
  · apply (H₁.2.2).congr'
    filter_upwards [hm] with n hn
    simpa only [h, center, K, D, X, μ] using hn.2.2.1.symm
  · apply (H₂.2.2).congr'
    filter_upwards [hm] with n hn
    simpa only [h, center, K, D, X, μ] using hn.2.2.2.symm

open Classical in
/-- The singleton coefficients in `tendsto_brownian_edge_ray_coefficient`
are invariant under detrending by `s²), by `affine_count_product_integral`. -/
theorem brownian_edge_ray_detrend_coefficient (s a : ℝ) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let K (x y : X) := physicalAirySpectralKernel 0 (x.2+s^2) (y.2+s^2) *
      (if -a-s^2 < y.2 then 1 else 0)
    let L (x y : X) := physicalAirySpectralKernel 0 x.2 y.2 *
      (if -a < y.2 then 1 else 0)
    let D (T : X → X → ℝ) (p : Fin m → X) := (Matrix.of fun i j => T (p i) (p j)).det
    Integrable (D L) (Measure.pi fun _ => μ) ∧
      (∫ p, D L p ∂(Measure.pi fun _ => μ)) =
      ∫ p, D K p ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ K L D
  have hK : Integrable (D K) (Measure.pi fun _ => μ) :=
    (tendsto_brownian_edge_ray_coefficient s a m).1
  apply affine_count_product_integral m (fun _ : Fin 1 => 1) (fun _ => -s^2)
    (fun _ => by norm_num) (D K) (D L) hK
  intro x
  simp only [Finset.prod_const_one, one_mul]
  dsimp only [D]
  congr 1
  ext i j
  simp only [Matrix.of_apply, K, L]
  have ha (v : ℝ) : -a-s^2 < v + -s^2 ↔ -a < v := by constructor <;> intro hv <;> linarith
  simp only [ha, neg_add_cancel_right]

open Classical in
/-- The actual ray factorial moments converge to the zero-clock physical
kernel determinants, by `tendsto_brownian_edge_ray_count_coefficients` and
`brownian_edge_ray_detrend_coefficient`. -/
theorem tendsto_brownian_edge_ray_factorial_moments_determinants (s a : ℝ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
    let t (n : ℕ) : ℝ≥0 := Real.toNNReal (1 + 2*s*h n)
    let center (n : ℕ) := 2*Real.sqrt n + 2*s*(n : ℝ)^(1/6 : ℝ)
    let C (n : ℕ) (w : Fin n → NonnegativePath) :=
      (Finset.univ.filter (fun i : Fin n =>
        -a-s^2 < (w i (t n) - center n) / Real.sqrt (h n))).card
    let L (x y : X) := physicalAirySpectralKernel 0 x.2 y.2 *
      (if -a < y.2 then 1 else 0)
    let D (m : ℕ) (p : Fin m → X) := (Matrix.of fun i j => L (p i) (p j)).det
    (∀ m, Integrable (D m) (Measure.pi fun _ => μ)) ∧
    (∀ᶠ n in atTop, Integrable (fun w => (C n w : ℝ)) (brownianMelonLaw n : Measure _) ∧
      Integrable (fun w => (C n w : ℝ) * ((C n w : ℝ)-1)) (brownianMelonLaw n : Measure _)) ∧
    Tendsto (fun n => ∫ w, (C n w : ℝ) ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ p, D 1 p ∂(Measure.pi fun _ => μ))) ∧
    Tendsto (fun n => ∫ w, (C n w : ℝ) * ((C n w : ℝ)-1) ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ p, D 2 p ∂(Measure.pi fun _ => μ))) := by
  classical
  intro X μ h t center C L D
  have H := tendsto_brownian_edge_ray_count_coefficients s a
  have h₁ := brownian_edge_ray_detrend_coefficient s a 1
  have h₂ := brownian_edge_ray_detrend_coefficient s a 2
  refine ⟨fun m => (brownian_edge_ray_detrend_coefficient s a m).1, H.1, ?_, ?_⟩
  · rw [h₁.2]
    exact H.2.1
  · rw [h₂.2]
    exact H.2.2

open Classical in
private theorem ray_tuple_pullback (m : ℕ) (F : (Fin m → Fin 1 × ℝ) → ℝ)
    (hF : Integrable F (Measure.pi fun _ => Measure.count.prod volume)) :
    Integrable (fun z : Fin m → ℝ => F (fun i => (0, z i)))
        (Measure.pi fun _ => volume) ∧
      (∫ z : Fin m → ℝ, F (fun i => (0, z i)) ∂(Measure.pi fun _ => volume)) =
        ∫ z, F z ∂(Measure.pi fun _ => Measure.count.prod volume) := by
  -- The singleton counting measure is the pushforward of Lebesgue measure.
  let f (x : ℝ) : Fin 1 × ℝ := (0, x)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have hμ : volume.map f = (Measure.count : Measure (Fin 1)).prod volume := by
    rw [Subsingleton.count_eq_dirac (0 : Fin 1), Measure.dirac_prod]
  let : SigmaFinite (volume.map f) := by rw [hμ]; infer_instance
  have hmap : (Measure.pi fun _ : Fin m => volume).map (fun x i => f (x i)) =
      Measure.pi (fun _ : Fin m => Measure.count.prod volume) := by
    rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
    simp only [hμ]
  have hmeas : Measurable (fun x : Fin m → ℝ => fun i => f (x i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hFm : Integrable F ((Measure.pi fun _ : Fin m => volume).map (fun x i => f (x i)))
    := hmap.symm ▸ hF
  have hI := (integrable_map_measure hFm.aestronglyMeasurable hmeas.aemeasurable).1 hFm
  have hEq := integral_map hmeas.aemeasurable hFm.aestronglyMeasurable
  rw [hmap] at hEq
  exact ⟨hI, hEq.symm⟩

open Classical in
/-- The degree-one and degree-two coefficients in
`brownian_edge_ray_detrend_coefficient` are the physical ray integrals. -/
theorem physical_airy_ray_coefficient_integrals (a : ℝ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let K := physicalAirySpectralKernel 0
    let L (x y : X) := K x.2 y.2 * (if -a < y.2 then 1 else 0)
    let D (m : ℕ) (p : Fin m → X) := (Matrix.of fun i j => L (p i) (p j)).det
    let B := Set.Ici (-a)
    IntegrableOn (fun x => K x x) B ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.1 * K p.2 p.2 - (K p.1 p.2)^2)
      (B ×ˢ B) (volume.prod volume) ∧
    (∫ p, D 1 p ∂(Measure.pi fun _ => μ)) = ∫ x in B, K x x ∧
    (∫ p, D 2 p ∂(Measure.pi fun _ => μ)) =
      ∫ p in B ×ˢ B, (K p.1 p.1 * K p.2 p.2 - (K p.1 p.2)^2) ∂(volume.prod volume) := by
  classical
  intro X μ K L D B
  let S := Set.Ioi (-a)
  let f (x : ℝ) := K x x
  let g (p : ℝ × ℝ) := K p.1 p.1 * K p.2 p.2 - (K p.1 p.2)^2
  -- Equal-time symmetry follows from symmetry of the spectral integrand.
  have hsym (x y : ℝ) : K x y = K y x := by
    simp only [K, physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
      Real.exp_zero, one_mul]
    congr 1
    funext z
    ring
  -- Evaluate one and two coordinates using their product-measure equivalences.
  let e₁ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e₂ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hp₁ : MeasurePreserving e₁ (Measure.pi fun _ => volume) volume :=
    measurePreserving_funUnique volume (Fin 1)
  have hp₂ : MeasurePreserving e₂ (Measure.pi fun _ => volume) (volume.prod volume) :=
    measurePreserving_finTwoArrow volume
  have hD₁ := ray_tuple_pullback 1 (D 1) (brownian_edge_ray_detrend_coefficient 0 a 1).1
  have hD₂ := ray_tuple_pullback 2 (D 2) (brownian_edge_ray_detrend_coefficient 0 a 2).1
  have hfun₁ (x : ℝ) : D 1 (fun i => (0, e₁.symm x i)) = S.indicator f x := by
    simp [D, L, e₁, MeasurableEquiv.funUnique, S, f, Set.indicator]
  have hfun₂ (p : ℝ × ℝ) : D 2 (fun i => (0, e₂.symm p i)) = (S ×ˢ S).indicator g p := by
    simp only [D, L, e₂, MeasurableEquiv.finTwoArrow, Matrix.det_fin_two, Matrix.of_apply]
    change (K p.1 p.1 * (if -a < p.1 then 1 else 0)) *
      (K p.2 p.2 * (if -a < p.2 then 1 else 0)) -
      (K p.1 p.2 * (if -a < p.2 then 1 else 0)) *
      (K p.2 p.1 * (if -a < p.1 then 1 else 0)) = _
    simp only [Set.indicator_apply, Set.mem_prod, Set.mem_Ioi, S, g]
    rw [hsym p.2 p.1]
    by_cases h₁ : -a < p.1 <;> by_cases h₂ : -a < p.2 <;>
      simp only [h₁, h₂, and_self, and_true, and_false, ite_true, ite_false] <;> ring
  have hi₁ : Integrable (S.indicator f) volume := by
    simpa only [Function.comp_def, hfun₁] using (hp₁.symm e₁).integrable_comp_of_integrable hD₁.1
  have hi₂ : Integrable ((S ×ˢ S).indicator g) (volume.prod volume) := by
    simpa only [Function.comp_def, hfun₂] using (hp₂.symm e₂).integrable_comp_of_integrable hD₂.1
  -- Both boundary hyperplanes are null for Lebesgue product measure.
  have hr : volume.restrict S = volume.restrict B := Measure.restrict_congr_set Ioi_ae_eq_Ici
  have hr₂ : (volume.prod volume).restrict (S ×ˢ S) =
      (volume.prod volume).restrict (B ×ˢ B) :=
    Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioi_ae_eq_Ici Ioi_ae_eq_Ici)
  have hi₁' : IntegrableOn f S := (integrable_indicator_iff measurableSet_Ioi).1 hi₁
  have hi₂' : IntegrableOn g (S ×ˢ S) (volume.prod volume) :=
    (integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioi)).1 hi₂
  rw [IntegrableOn, hr] at hi₁'
  rw [IntegrableOn, hr₂] at hi₂'
  have he₁ := (hp₁.symm e₁).integral_comp e₁.symm.measurableEmbedding
    (fun z => D 1 (fun i => (0, z i)))
  have he₂ := (hp₂.symm e₂).integral_comp e₂.symm.measurableEmbedding
    (fun z => D 2 (fun i => (0, z i)))
  simp only [hfun₁] at he₁
  simp only [hfun₂] at he₂
  rw [integral_indicator (show MeasurableSet S from measurableSet_Ioi), hr] at he₁
  rw [integral_indicator (show MeasurableSet (S ×ˢ S) from measurableSet_Ioi.prod
    measurableSet_Ioi), hr₂] at he₂
  exact ⟨hi₁', hi₂', hD₁.2.symm.trans he₁.symm, hD₂.2.symm.trans he₂.symm⟩

open Classical in
/-- The first two factorial moments of the scaled melon upper-ray count
converge to the physical Airy ray integrals, by
`tendsto_brownian_edge_ray_factorial_moments_determinants` and
`physical_airy_ray_coefficient_integrals`. -/
theorem tendsto_brownian_edge_ray_factorial_moments (s a : ℝ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
    let t (n : ℕ) : ℝ≥0 := Real.toNNReal (1 + 2*s*h n)
    let center (n : ℕ) := 2*Real.sqrt n + 2*s*(n : ℝ)^(1/6 : ℝ)
    let C (n : ℕ) (w : Fin n → NonnegativePath) :=
      (Finset.univ.filter (fun i : Fin n =>
        -a-s^2 < (w i (t n) - center n) / Real.sqrt (h n))).card
    let K := physicalAirySpectralKernel 0
    let L (x y : X) := K x.2 y.2 * (if -a < y.2 then 1 else 0)
    let D (m : ℕ) (p : Fin m → X) := (Matrix.of fun i j => L (p i) (p j)).det
    let B := Set.Ici (-a)
    (∀ m, Integrable (D m) (Measure.pi fun _ => μ)) ∧
    IntegrableOn (fun x => K x x) B ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.1 * K p.2 p.2 - (K p.1 p.2)^2)
      (B ×ˢ B) (volume.prod volume) ∧
    (∀ᶠ n in atTop, Integrable (fun w => (C n w : ℝ)) (brownianMelonLaw n : Measure _) ∧
      Integrable (fun w => (C n w : ℝ) * ((C n w : ℝ)-1)) (brownianMelonLaw n : Measure _)) ∧
    Tendsto (fun n => ∫ w, (C n w : ℝ) ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ x in B, K x x)) ∧
    Tendsto (fun n => ∫ w, (C n w : ℝ) * ((C n w : ℝ)-1) ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ p in B ×ˢ B, (K p.1 p.1 * K p.2 p.2 - (K p.1 p.2)^2) ∂(volume.prod volume))) := by
  have H := tendsto_brownian_edge_ray_factorial_moments_determinants s a
  have J := physical_airy_ray_coefficient_integrals a
  refine ⟨H.1, J.1, J.2.1, H.2.1, ?_, ?_⟩
  · rw [← J.2.2.1]
    exact H.2.2.1
  · rw [← J.2.2.2]
    exact H.2.2.2

end PathLaws.DL
