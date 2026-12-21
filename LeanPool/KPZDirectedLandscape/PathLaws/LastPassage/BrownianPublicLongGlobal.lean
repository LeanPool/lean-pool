/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicLongGlobalEstimates

/-! Global centered long-slice estimates. -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The fixed-level global long-slice estimate, using
`brownian_slice_reference_bounds` and `long_slice_combine_levels`. -/
theorem brownian_public_long_slice_fixed_level (b : ℝ) (hb : 0 < b) :
    ∃ K c L : ℝ, 0 < K ∧ 0 < c ∧ 0 < L ∧
    ∀ (n H x y : ℝ), 1 ≤ n → 1 / b ≤ H → H ≤ 2 * b →
      |x| ≤ b → |y| ≤ b →
      2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b) →
    ∀ (p : ℕ+), (p.val : ℝ) = n * H + 1 →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (ℓ : ℤ) (A : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel p.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
    ∀ m : ℝ, 1 ≤ m →
      ∃ E : Set Ω, NullMeasurableSet E μ ∧
        μ.real E ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) ∧
        ∀ ω ∉ E, ∀ T : ℝ≥0, (T : ℝ) ≤ 6 * b →
          n ^ ((1 : ℝ) / 6) *
            (prefixSliceValue B p ℓ A T ω - Real.sqrt n * (H + (T : ℝ))) -
          n ^ ((1 : ℝ) / 6) *
            (prefixSliceValue B p ℓ A
              (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)).toNNReal ω -
              Real.sqrt n * (H + (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)))) ≤
          L * (1 + m) := by
  obtain ⟨K, c, B₀, hK, hc, hB₀, href⟩ := brownian_slice_reference_bounds
  let C := 2 + 2 * b
  let S := 1 + b * (2 * b + 1 / (2 * b))
  let D := 2 * b * (4 * b + 1) ^ 2
  let M := 1 + 6 * b ^ 2
  let K₀ := 3 * B₀ + (B₀ * M) * (1 + 32 * (B₀ * M))
  let L := 1 + D + C * (M + K₀ + S)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [sq_nonneg b]
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨2 * K, c, L, by positivity, hc, hL, ?_⟩
  intro n H x y hn hHlo hHhi hx hy hsmall p hp Ω _ μ _ B hB hind ℓ A P _ hP hPi m hm
  have hn0 : 0 < n := by linarith
  let ρ := H + 1 / n
  let V := H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  have hρ : 0 < ρ := by dsimp [ρ]; have : 0 < H := lt_of_lt_of_le (by positivity) hHlo; positivity
  have hV : 0 < V := by
    have h := long_slice_anchor_bounds b H x y _ n hb hHlo hx hy
      (Real.rpow_nonneg hn0.le _) hn0 hsmall
    dsimp [V]; exact lt_of_lt_of_le (by positivity) h.1
  have hpρ : (p.val : ℝ) = n * ρ := by dsimp [ρ]; rw [hp]; field_simp
  have hextra : ∀ i : Fin p.val, ℓ + 1 ≠ ℓ - (i.val : ℤ) := by
    intro i
    have hi := Int.natCast_nonneg i.val
    omega
  -- Use the same reference theorem and level for the uniform and anchor events.
  obtain ⟨G, hG, hGmass, hGbound⟩ :=
    (href p ρ.toNNReal (by exact_mod_cast (Real.toNNReal_pos.mpr hρ)) μ B hB hind
      ℓ 0 (ℓ + 1) A 0 P hP hPi m hm).1 hextra
  obtain ⟨F, hF, hFmass, hFbound⟩ :=
    (href p V.toNNReal (by exact_mod_cast (Real.toNNReal_pos.mpr hV)) μ B hB hind
      ℓ 0 (ℓ + 1) A 0 P hP hPi m hm).1 hextra
  refine ⟨Gᶜ ∪ Fᶜ, hG.compl.union hF.compl, ?_, ?_⟩
  · calc
      μ.real (Gᶜ ∪ Fᶜ) ≤ μ.real Gᶜ + μ.real Fᶜ := measureReal_union_le _ _
      _ ≤ 2 * K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by linarith
  · intro ω hω T hT
    have hωG : ω ∈ G := by by_contra h; exact hω (Set.mem_union_left _ h)
    have hωF : ω ∈ F := by by_contra h; exact hω (Set.mem_union_right _ h)
    have hρcoe : ((ρ.toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal ρ hρ.le
    have hVcoe : ((V.toNNReal : ℝ≥0) : ℝ) = V := Real.coe_toNNReal V hV.le
    have hscales := long_slice_uniform_scales b H x y n hb hn hHlo hHhi hx hy hsmall
    have hpen := long_slice_anchor_penalty b H x y n hb hn hHlo hx hy hsmall
    have hs : n ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
    have hlow := (hFbound ω hωF).1
    rw [hVcoe, hpρ] at hlow
    have hanchor := long_slice_centered_lower n H ρ V _ m hn0 hρ hV.le rfl hlow
    have hupper : n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B p ℓ A T ω - Real.sqrt n * (H + (T : ℝ))) ≤
        ρ ^ ((1 : ℝ) / 3) * (M * m + K₀) + n ^ (-(1 : ℝ) / 3) := by
      by_cases hT0 : T = 0
      · subst T
        have hz := long_slice_centered_zero B p ℓ A n H hn0.le (le_trans (by positivity) hHlo) ω
        have hnneg : 0 ≤ ρ ^ ((1 : ℝ) / 3) * (M * m + K₀) + n ^ (-(1 : ℝ) / 3) := by positivity
        exact hz.trans hnneg
      · have hTp : 0 < T := pos_iff_ne_zero.mpr hT0
        have hTr : 0 < (T : ℝ) := by exact_mod_cast hTp
        have hratio := (long_slice_reference_bounds b H n T hb hn hHlo hHhi T.coe_nonneg hT).2.2
        have hu := (hGbound ω hωG).2 T hTp
        rw [hρcoe, hpρ] at hu
        simpa only [K₀, add_assoc] using long_slice_centered_upper n H ρ T _ B₀ m M hn0 hρ hTr rfl
          hB₀.le
          (by linarith) hM hratio hu
    -- Combine the deterministic envelope and the anchor penalty.
    have hc := long_slice_combine_levels (ρ ^ ((1 : ℝ) / 3)) (Real.sqrt (V / ρ))
      (n ^ ((2 : ℝ) / 3) * (Real.sqrt V - Real.sqrt ρ) ^ 2)
      (n ^ (-(1 : ℝ) / 3)) M K₀ C S D m _ _
      (Real.rpow_nonneg hρ.le _) hscales.1 (Real.sqrt_nonneg _) hscales.2
      (by positivity) hpen hs (by linarith) hK₀ hm hupper (by simpa only [neg_mul] using hanchor)
    exact hc

/-- The global centered long-slice tail, using `brownian_slice_reference_bounds`
and `long_slice_combine_levels`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_public_long_slice_global_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n H x y : ℝ), 1 ≤ n → 1 / b ≤ H → H ≤ 2 * b →
      |x| ≤ b → |y| ≤ b →
      2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b) →
    ∀ (p : ℕ+), (p.val : ℝ) = n * H + 1 →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (ℓ : ℤ) (A : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel p.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
    ∀ u : ℝ, 0 < u →
      ∃ E : Set Ω, NullMeasurableSet E μ ∧
        μ.real E ≤ K * Real.exp (-c * u ^ ((3 : ℝ) / 2)) ∧
        ∀ ω ∉ E, ∀ T : ℝ≥0, (T : ℝ) ≤ 6 * b →
          n ^ ((1 : ℝ) / 6) *
            (prefixSliceValue B p ℓ A T ω - Real.sqrt n * (H + (T : ℝ))) -
          n ^ ((1 : ℝ) / 6) *
            (prefixSliceValue B p ℓ A
              (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)).toNNReal ω -
              Real.sqrt n * (H + (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)))) ≤
          u := by
  obtain ⟨K, c, L, hK, hc, hL, hfixed⟩ := brownian_public_long_slice_fixed_level b hb
  let d := (2 * L) ^ ((3 : ℝ) / 2)
  have hd : 0 < d := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨max K (Real.exp c), c / d, lt_of_lt_of_le hK (le_max_left _ _),
    div_pos hc hd, ?_⟩
  intro n H x y hn hHlo hHhi hx hy hsmall p hp Ω _ μ _ B hB hind ℓ A P _ hP hPi u hu
  by_cases huL : 2 * L ≤ u
  · -- At large levels the fixed-level estimate gives the requested threshold.
    let m := u / (2 * L)
    have hm : 1 ≤ m := (le_div_iff₀ (by positivity : 0 < 2 * L)).2 (by linarith)
    obtain ⟨E, hE, hmass, hbound⟩ := hfixed n H x y hn hHlo hHhi hx hy hsmall
      p hp μ B hB hind ℓ A P hP hPi m hm
    have hpow : m ^ ((3 : ℝ) / 2) = u ^ ((3 : ℝ) / 2) / d := by
      dsimp [m, d]
      exact Real.div_rpow hu.le (by positivity) _
    refine ⟨E, hE, ?_, ?_⟩
    · rw [hpow] at hmass
      have heq : -c * (u ^ ((3 : ℝ) / 2) / d) = -(c / d) * u ^ ((3 : ℝ) / 2) := by ring
      rw [heq] at hmass
      exact hmass.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · intro ω hω T hT
      have h := hbound ω hω T hT
      have hmval : L * (1 + m) ≤ u := by
        dsimp [m]
        have h2 : 2 * L ≠ 0 := by positivity
        field_simp
        nlinarith
      exact h.trans hmval
  · -- For small levels the whole space is covered by the enlarged prefactor.
    refine ⟨Set.univ, MeasurableSet.univ.nullMeasurableSet, ?_, ?_⟩
    · have hu2 : u / (2 * L) ≤ 1 := (div_le_one (by positivity)).2 (le_of_not_ge huL)
      have hp : (u / (2 * L)) ^ ((3 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (by positivity) hu2 (by norm_num)
      have hpow : u ^ ((3 : ℝ) / 2) / d ≤ 1 := by
        simpa only [d, Real.div_rpow hu.le (by positivity : (0 : ℝ) ≤ 2 * L)] using hp
      have he : -c ≤ -(c / d) * u ^ ((3 : ℝ) / 2) := by
        have hh := mul_le_mul_of_nonneg_left hpow hc.le
        have heq : c * (u ^ ((3 : ℝ) / 2) / d) = (c / d) * u ^ ((3 : ℝ) / 2) := by ring
        rw [heq] at hh
        linarith
      have hexp := Real.exp_le_exp.mpr he
      have hprod : 1 ≤ Real.exp c * Real.exp (-(c / d) * u ^ ((3 : ℝ) / 2)) := by
        have := mul_le_mul_of_nonneg_left hexp (Real.exp_pos c).le
        simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using this
      have hmax := mul_le_mul_of_nonneg_right (le_max_right K (Real.exp c))
        (Real.exp_pos (-(c / d) * u ^ ((3 : ℝ) / 2))).le
      simpa [measureReal_def] using hprod.trans hmax
    · intro ω hω
      exact (hω (Set.mem_univ ω)).elim

end PathLaws.DL
end
