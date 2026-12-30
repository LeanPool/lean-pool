/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.Crowd.Cuts
import LeanPool.FPPFluctuations.Curvature.Profile.Crowd.Partitions
import LeanPool.FPPFluctuations.Curvature.Profile.Crowd.Scales
import LeanPool.FPPFluctuations.Curvature.Profile.Crowd.Sum
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The crowd estimate for disjoint strip crossings, conditional on the crossing
exponential moment and the scale growth estimate. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem crowd_initial_height {μ : PtNorm 1} {t s l δ h : ℝ} {a : ℤ} {m : ℕ}
    (hδ : 0 < δ) (hw : 0 < scaleW μ l t)
    (hW : scaleW μ s t ≤ 2 * m * scaleW μ l t) (x : Vertex 1) (hx : x.1 = a)
    (hlo : h ≤ x.2 0) (hhi : (x.2 0 : ℝ) ≤ h + scaleW μ s t) :
    |(crowdHeight t (h - t * a) (δ * scaleW μ l t) x : ℝ)| ≤ (2 / δ) * m := by
  let w := δ * scaleW μ l t
  have hw' : 0 < w := mul_pos hδ hw
  have he : lineOffset t (h - t * a) x = (x.2 0 : ℝ) - h := by
    unfold lineOffset
    rw [hx]
    ring
  have hL : 0 ≤ crowdHeight t (h - t * a) w x := by
    unfold crowdHeight
    rw [he]
    exact Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hlo) hw'.le)
  rw [abs_of_nonneg (show 0 ≤ (crowdHeight t (h - t * a) w x : ℝ) by exact_mod_cast hL)]
  refine (Int.floor_le _).trans ((div_le_iff₀ hw').2 ?_)
  rw [he, show (2 / δ) * (m : ℝ) * w = 2 * m * scaleW μ l t by dsimp [w]; field_simp]
  exact (sub_le_iff_le_add.mpr (by linarith only [hhi])).trans hW

private theorem crowd_ordered_heights {k m : ℕ} (t base w : ℝ) (hw : 0 < w)
    (z : Fin k → Fin (m + 1) → Vertex 1) (cut : ℕ → ℤ)
    (hz : ∀ i j, (z i j).1 = cut j) (hm : ∀ j, Monotone fun i => (z i j).2 0) :
    ∀ j, Monotone fun i => crowdHeight t base w (z i j) := by
  intro j i i' hii
  apply Int.floor_mono
  apply div_le_div_of_nonneg_right _ hw.le
  unfold lineOffset
  rw [hz i j, hz i' j]
  have h := hm j hii
  have hh : ((z i j).2 0 : ℝ) ≤ (z i' j).2 0 := by exact_mod_cast h
  linarith only [hh]

private theorem crowd_cell_from_positive (P : Measure (Config 1)) (μ : PtNorm 1)
    (t l η lam b δ base : ℝ) (a : ℤ) (l' : ℕ) (d : ℤ)
    (hpos :
      (∫⁻ ω, ⨆ (x : Vertex 1) (y : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (_ : x.1 = a ∧ base + d * (δ * scaleW μ l t) + t * a ≤ x.2 0 ∧
            (x.2 0 : ℝ) ≤ base + d * (δ * scaleW μ l t) + t * a + δ * scaleW μ l t ∧
            y.1 = a + l'),
          ENNReal.ofReal (Real.exp (-(lam * (reducedCost μ t (deriv (slopeCost μ) t) ω π /
            scaleR μ l t - η * |lineOffset t 0 (y - x)| / scaleW μ l t)))) ∂P) ≤
        ENNReal.ofReal (Real.exp (-b))) :
    (∫⁻ ω, ⨆ p : VariationWalk, ⨆ (_ : p ∈ crowdStartCell t base (δ * scaleW μ l t) a (a + l') d),
        ENNReal.ofReal (Real.exp (-(lam * (reducedCost μ t (deriv (slopeCost μ) t) ω p.2.2 /
          scaleR μ l t - η * |lineOffset t 0 (p.2.1 - p.1)| / scaleW μ l t)))) ∂P) ≤
        ENNReal.ofReal (Real.exp (-b)) := by
  refine (lintegral_mono ?_).trans hpos
  intro ω
  apply iSup_le
  rintro ⟨x, y, π⟩
  apply iSup_le
  rintro ⟨hx, h₁, h₂, hy⟩
  have hoff : lineOffset t 0 x = (x.2 0 : ℝ) - t * a := by
    unfold lineOffset
    rw [hx, sub_zero]
  have h₁' : base + d * (δ * scaleW μ l t) + t * a ≤ x.2 0 := by linarith only [hoff, h₁]
  have h₂' : (x.2 0 : ℝ) ≤ base + d * (δ * scaleW μ l t) + t * a + δ * scaleW μ l t := by
    linarith only [hoff, h₂]
  exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le π
    (le_iSup_of_le ⟨hx, h₁', h₂', hy⟩ le_rfl)))

private theorem crowd_final_exponent {b C θ D u c : ℝ} {k m : ℕ}
    (huθ : u * ((m : ℝ) + 1) = θ)
    (hD : θ * D ≤ b / 8)
    (hlog : ((m : ℝ) + 1) * Real.log ((k : ℝ) + 1) ≤ b / 8 * (k * m))
    (hpart : ((m : ℝ) + 1) * (C / u) ≤ b / 8 * (k * m))
    (hc : c * (k : ℝ) ^ 2 ≤ b / 8 * (k * m)) :
    Real.exp (-(b / 2) * (k * m) + u * ((m : ℝ) + 1) * (D * (k * m))) *
      ((k + 1) * Real.exp (C / u)) ^ (m + 1) ≤ Real.exp (-(c * k ^ 2)) := by
  have hpos : (0 : ℝ) < k + 1 := by positivity
  have hexp : ((k : ℝ) + 1) * Real.exp (C / u) =
      Real.exp (Real.log ((k : ℝ) + 1) + C / u) := by rw [Real.exp_add, Real.exp_log hpos]
  rw [hexp, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [huθ]
  push_cast
  have hθD := mul_le_mul_of_nonneg_right hD (show 0 ≤ (k : ℝ) * m by positivity)
  have he : θ * (D * ((k : ℝ) * m)) = (θ * D) * ((k : ℝ) * m) := by ring
  rw [he]
  linarith only [hθD, hlog, hpart, hc]

/-- k:crowd / k:sum (pl:2601–2609), with the two pending estimates as inputs. -/
theorem disjoint_crossings_crowd_of_useful_of_inputs
    (h_crossing_positive_exponential_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ δ η lam b : ℝ, 0 < δ ∧ 0 < η ∧ 0 < lam ∧ 0 < b ∧ ∃ l₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, (l' = l ∨ l' = l + 1) → ∀ a : ℤ, ∀ h δ' : ℝ, 0 < δ' → δ' ≤ δ →
        ∫⁻ ω, ⨆ (x : Vertex 1) (y : Vertex 1) (π : (latticeGraph 1).Walk x y)
            (_ : x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + δ' * scaleW μ l t ∧ y.1 = a + l'),
            ENNReal.ofReal (Real.exp (-(lam * (reducedCost μ t (deriv (slopeCost μ) t) ω π /
              scaleR μ l t - η * |lineOffset t 0 (y - x)| / scaleW μ l t)))) ∂P ≤
          ENNReal.ofReal (Real.exp (-b)))
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∃ k₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s k : ℕ, k₀ ≤ k →
      (k : ℝ) ≤ ε * s → ∀ a : ℤ, ∀ h : ℝ,
      P {ω | ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
          (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ h ≤ (x i).2 0 ∧
            ((x i).2 0 : ℝ) ≤ h + scaleW μ s t ∧ (y i).1 = a + s) ∧
          Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
          ∑ i, reducedCost μ t (deriv (slopeCost μ) t) ω (π i) ≤
            c * k ^ 2 * scaleR μ ((s : ℝ) / k) t} ≤
        ENNReal.ofReal (Real.exp (-(c * k ^ 2))) := by
  obtain ⟨δ₀, η, lam, b, hδ₀, hη, hlam, hb, l₀, hpos⟩ :=
    h_crossing_positive_exponential_of_useful F hU P hP μ hμ
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨C, hC, hCcol⟩ := crowd_weighted_columns
  let δ := min δ₀ (b / (4 * (lam * η)))
  let A := lam * η * δ
  let D := 2 / δ
  let θ := min A (b / (8 * D))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hθ : 0 < θ := lt_min hA (by positivity)
  have hAb : A ≤ b / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * (lam * η) by positivity)).mp
      (show δ ≤ b / (4 * (lam * η)) from min_le_right _ _)
    dsimp only [A]
    nlinarith only [hh]
  have hθD : θ * D ≤ b / 8 := by
    have hh := (le_div_iff₀ (show 0 < 8 * D by positivity)).mp
      (show θ ≤ b / (8 * D) from min_le_right _ _)
    nlinarith only [hh]
  obtain ⟨M, k₀, hM, hcuts⟩ := crowd_choose_cut_count hb hC hθ
  let c := min (b / (16 * M)) (b * g / (8 * lam * M))
  let N := max 1 l₀
  let ε := (N : ℝ)⁻¹
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le Nat.zero_lt_one
    (le_max_left _ _))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, ε, hc, inv_pos.mpr hN, k₀, ?_⟩
  intro t ht s k hk hks a h
  let m := k / M
  obtain ⟨hm, hmk, hkm, hlog, hpart⟩ := hcuts k hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hNs : (N : ℝ) ≤ (s : ℝ) / k := by
    apply (le_div_iff₀ hkpos).2
    have hh := (le_div_iff₀ hN).mp (show (k : ℝ) ≤ (s : ℝ) / N by
      simpa only [ε, div_eq_mul_inv, mul_comm] using hks)
    rwa [mul_comm] at hh
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_max_left _ _)
  have hr : 1 ≤ (s : ℝ) / k := hN1.trans hNs
  have hks' : k ≤ s := by
    have hh : (k : ℝ) ≤ s := by simpa only [one_mul] using (le_div_iff₀ hkpos).mp hr
    exact_mod_cast hh
  let l := s / m
  obtain ⟨hl, hrl, hls, hsl⟩ := crowd_spacing_bounds hm hmk hks'
  have hl₀ : l₀ ≤ l := by
    exact_mod_cast (show (l₀ : ℝ) ≤ N by exact_mod_cast (le_max_right 1 l₀)).trans (hNs.trans hrl)
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hq := (FPPLattice.Provider.scaleR_spec μ hl' t).1
  have hw := scaleW_pos μ hl' t
  obtain ⟨hgR, hWs⟩ := crowd_scale_comparison μ t g ((s : ℝ) / k) l s m hg hr hrl
    (by exact_mod_cast hls) hsl (hgrowth t ht)
  let w := δ * scaleW μ l t
  let base : ℝ := h - t * a
  let budget : ℝ := b / (4 * lam) * (k * m) * scaleR μ l t
  let cut := crowdCut a s m
  let u := θ / ((m : ℝ) + 1)
  have hu : 0 < u := by dsimp [u]; positivity
  have huθ : u * ((m : ℝ) + 1) = θ := div_mul_cancel₀ _ (by positivity)
  have hcu : u * ((m : ℝ) + 1) ≤ A := huθ.trans_le (min_le_left _ _)
  have hcut₀ : cut 0 = a := crowdCut_zero _ _ _
  have hcutₘ : cut m = a + s := crowdCut_end a s hm
  have hstep (j : ℕ) : cut (j + 1) = cut j + (l : ℤ) ∨ cut (j + 1) = cut j + (l + 1 : ℤ) :=
    crowdCut_step a s m j
  have hmono (j : ℕ) (_hj : j < m) : cut j < cut (j + 1) := by
    have hlZ : (0 : ℤ) < l := by exact_mod_cast hl
    rcases hstep j with hh | hh
    · rw [hh]
      exact lt_add_of_pos_right _ hlZ
    · rw [hh]
      exact lt_add_of_pos_right _ (by omega)
  have hcoin : c * (k : ℝ) ^ 2 ≤ b / 8 * (k * m) := by
    have hlc := (le_div_iff₀ (show 0 < 16 * (M : ℝ) by positivity)).mp
      (show c ≤ b / (16 * M) from min_le_left _ _)
    have h₁ := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * M * m from hkm)
      (show 0 ≤ c * k by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hlc (show 0 ≤ (k : ℝ) * m by positivity)
    nlinarith only [h₁, h₂]
  have hbudget : c * k ^ 2 * scaleR μ ((s : ℝ) / k) t ≤ budget := by
    have hold := (FPPLattice.Provider.scaleR_spec μ (show 0 < (s : ℝ) / k by linarith only [hr])
      t).1
    have hcc : c * (k : ℝ)^2 ≤ b / (4 * lam) * (k * m) * g := by
      have hlc := (le_div_iff₀ (show 0 < 8 * lam * (M : ℝ) by positivity)).mp
        (show c ≤ b * g / (8 * lam * M) from min_le_right _ _)
      have h₁ := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * M * m from hkm)
        (show 0 ≤ c * 4 * lam * k by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hlc (show 0 ≤ (k : ℝ) * m by positivity)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (le_div_iff₀ (show 0 < 4 * lam by positivity)).2
      nlinarith only [h₁, h₂]
    exact (mul_le_mul_of_nonneg_right hcc hold.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hgR (by positivity))
  let E := crowdArrayEvent μ t base w budget cut (k := k) (m := m)
  have hE (H : Fin k → Fin (m + 1) → ℤ) :
      P (E H) ≤ ENNReal.ofReal (Real.exp (-(b / 2) * (k * m) - A * crowdVariation H)) := by
    refine (crowd_array_measure_le F hU P hP μ hμ t l η lam b δ base budget
      hq hw hη hlam hδ cut H ?_).trans ?_
    · intro v
      have hh : ∃ l' : ℕ, (l' = l ∨ l' = l + 1) ∧ cut ((v.2 : ℕ) + 1) = cut v.2 + l' := by
        rcases hstep v.2 with he | he
        · exact ⟨l, Or.inl rfl, he⟩
        · exact ⟨l + 1, Or.inr rfl, by simpa only [Nat.cast_add, Nat.cast_one] using he⟩
      obtain ⟨l', hh, he⟩ := hh
      rw [he]
      exact crowd_cell_from_positive P μ t l η lam b δ base (cut v.2) l' (H v.1 v.2.castSucc)
        (hpos t ht l hl₀ l' hh _ _ δ hδ (min_le_left _ _))
    · apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hB : lam * (budget / scaleR μ l t) = b / 4 * (k * m) := by
        dsimp only [budget]
        field_simp
      rw [hB]
      change -b * ((k : ℝ) * m) + b / 4 * (k * m) - A * (crowdVariation H - (k * m)) ≤ _
      have hh := mul_le_mul_of_nonneg_right hAb (show 0 ≤ (k : ℝ) * m by positivity)
      linarith only [hh]
  refine (crowd_sum_arrays P _ E (D := D) hu hcu (hCcol k u hu) ?_ hE).trans ?_
  · rintro ω ⟨x, y, π, hp, hd, hc⟩
    have hstrip (i) : IsStripWalk (cut 0) (cut m) (π i) := by
      rw [hcut₀, hcutₘ]
      exact (hp i).2.1
    obtain ⟨e, z, p, hz₀, hz, hzmon, hpends, hpdisj, hpcost⟩ :=
      crowd_ordered_pieces hm cut hmono x y π (fun i => (hp i).1) hstrip
        (fun i => (hp i).2.2.1.trans hcut₀.symm) (fun i => (hp i).2.2.2.2.2.trans hcutₘ.symm) hd
    let H (i : Fin k) (j : Fin (m + 1)) := crowdHeight t base w (z i j)
    refine ⟨H, crowd_ordered_heights t base w (mul_pos hδ hw) z cut hz hzmon, ?_, ?_⟩
    · intro i
      change |(crowdHeight t base w (z i 0) : ℝ)| ≤ D * m
      rw [hz₀]
      exact crowd_initial_height hδ hw hWs _ (hp (e i)).2.2.1
        (hp (e i)).2.2.2.1 (hp (e i)).2.2.2.2.1
    · refine ⟨p, ?_, hpdisj, (hpcost μ t _ ω).trans_le (hc.trans hbudget)⟩
      rintro ⟨i, j⟩
      obtain ⟨hstart, hend⟩ := hpends i j
      exact ⟨(congrArg Prod.fst hstart).trans (hz i j.castSucc),
        (congrArg Prod.fst hend).trans (hz i j.succ), congrArg (crowdHeight t base w) hstart,
        congrArg (crowdHeight t base w) hend⟩
  · exact ENNReal.ofReal_le_ofReal (crowd_final_exponent huθ hθD hlog hpart hcoin)

end FPPCurvature
