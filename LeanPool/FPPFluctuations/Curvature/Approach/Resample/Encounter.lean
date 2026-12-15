/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Center
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Indexed
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! The two-sided center estimate controls the encounter walk on the full resampling window
(pl:4151–4152). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An indexed cost bound on all pairs of visits in a window bounds the cost of every
subwalk supported there. -/
theorem resample_walkControlled_of_indexed (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    (lo hi : ℤ) (z : Vertex 1) (W Q : ℝ) {a b : Vertex 1} (π : (latticeGraph 1).Walk a b)
    (hW : ∀ v ∈ π.support, lo ≤ v.1 → v.1 ≤ hi → |lineOffset t 0 (v - z)| ≤ W)
    (hQ : ∀ m n : ℕ, m ≤ n → n ≤ π.length →
      lo ≤ (π.getVert m).1 → (π.getVert m).1 ≤ hi → lo ≤ (π.getVert n).1 → (π.getVert n).1 ≤ hi →
      |segmentReduced μ t ω π m n| ≤ Q) :
    WalkControlled μ t ω lo hi z W Q π := by
  refine ⟨hW, ?_⟩
  rintro u v p q s rfl hs
  have hm : (p.append (q.append s)).getVert p.length = u := by
    rw [Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]
  have hn : (p.append (q.append s)).getVert (p.length + q.length) = v := by
    rw [Walk.getVert_append, ite_eq_right (by omega), Nat.add_sub_cancel_left, Walk.getVert_append',
      ite_eq_left le_rfl, Walk.getVert_length]
  have he : segmentReduced μ t ω (p.append (q.append s)) p.length (p.length + q.length) =
      reducedCost μ t (deriv (slopeCost μ) t) ω q := by
    rw [segmentReduced, hm, hn, reducedCost]
    congr 1
    simp only [segmentCost, Walk.darts_append, ← Walk.length_darts, Nat.add_sub_cancel_left,
      List.drop_left, List.take_left, walkCost]
    induction q.darts with
    | nil => rfl
    | cons d ds ih => simp only [List.map_cons, List.sum_cons, NNReal.coe_add, ih]
  rw [← he]
  obtain ⟨hlo, hhi⟩ := hs _ q.start_mem_support
  obtain ⟨hlo', hhi'⟩ := hs _ q.end_mem_support
  exact hQ _ _ (by omega) (by simp only [Walk.length_append]; omega)
    (hm.symm ▸ hlo) (hm.symm ▸ hhi) (hn.symm ▸ hlo') (hn.symm ▸ hhi')

/-- Passing from time measured at the grid cut to time at the fine location costs at most
half a radius. -/
theorem resample_abs_time_of_grid_window {L ρ : ℕ} (hρ : 1 ≤ ρ) (i h : ℤ) (A : ℤ)
    (v : Vertex 1)
    (hlo : (gridCut ρ i - A * ρ) * L ≤ v.1) (hhi : v.1 ≤ (gridCut ρ i + A * ρ) * L) :
    |((v.1 - (cutSite L i h).1 : ℤ) : ℝ)| ≤ ((A : ℝ) + 1 / 2) * ((ρ : ℝ) * L) := by
  have hL : (0 : ℝ) ≤ L := by positivity
  have hκ : |((gridCut ρ i : ℝ) - i)| ≤ (ρ : ℝ) / 2 := by
    simpa only [Int.cast_sub] using abs_gridCut_sub_le ρ hρ i
  have hl : ((gridCut ρ i : ℝ) - A * ρ) * L ≤ v.1 := by exact_mod_cast hlo
  have hh : (v.1 : ℝ) ≤ ((gridCut ρ i : ℝ) + A * ρ) * L := by exact_mod_cast hhi
  simp only [cutSite, vtx, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [hl, mul_le_mul_of_nonneg_right (abs_le.mp hκ).1 hL],
    by linarith only [hh, mul_le_mul_of_nonneg_right (abs_le.mp hκ).2 hL]⟩

/-- Apply the center estimate on both sides of the canonical encounter transition, using
its absolute segment costs also for subwalks that cross that transition. -/
theorem resample_encounter_controlled (μ : PtNorm 1) (t : ℝ) {L ρ T : ℕ} (hL : 1 ≤ L)
    (hρ : 1 ≤ ρ) (i h a b : ℤ) (ha : a ≤ i) (hb : i ≤ b) (f g : ℤ → EReal) (ω : Config 1)
    {Pstar Rstar s B G C M : ℝ}
    (hs : 0 < s) (hLs : (L : ℝ) ≤ s) (hR : 2 * s ≤ Rstar)
    (hB : (30 * T : ℝ) + 1 ≤ B) (hB' : 1 ≤ B) (hC : 0 < C) (hM : 2 * C + 1 ≤ M)
    (hPstar : 0 ≤ Pstar) (hamp : (1 + B) * Pstar ≤ G)
    (hcomp : ∀ l : ℝ, (L : ℝ) ≤ l → scaleW μ L t ≤ B * scaleW μ l t)
    (hleft : Rstar ≤ (((i - a) * L : ℤ) : ℝ)) (hright : Rstar ≤ (((b - i) * L : ℤ) : ℝ))
    (hQ : 0 < scaleR μ (ρ * L) t) (hW : 1 ≤ scaleW μ (ρ * L) t)
    (hsmallQ : Pstar * scaleR μ L t ≤ scaleR μ (ρ * L) t)
    (hsmallW : Pstar * scaleW μ L t ≤ scaleW μ (ρ * L) t)
    {y w : ℤ} (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hπ : IsEncounterWalk μ t L a b f g Pstar Rstar i h ω π)
    (hcenter :
      let o := cutSite L i h
      let r : ℝ := ρ * L
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ cutReduced μ t L ω a b y w +
        ((B * scaleR μ r t : ℝ) : EReal) →
      ∀ m₀ : ℕ, m₀ ≤ π.length → (π.getVert m₀).1 = i * L →
        |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ 1 →
        ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        2 * s ≤ (σ * ((if σ = 1 then b else a) - i) * L : ℝ) →
        (∀ c : ℤ, s ≤ (σ * (c - i) * L : ℝ) → (σ * (c - i) * L : ℝ) ≤ 2 * s →
          |lineOffset t 0 (cutSite L c (walkCutHeight L c π) - π.getVert m₀)| ≤
            G * scaleW μ (σ * (c - i) * L : ℝ) t) →
        let Side := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
          (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ B * r
        (∀ m, Side m → |scaledY μ t o r (π.getVert m)| ≤ C) ∧
        ∀ m n, Side m → Side n → m ≤ n → |segmentReduced μ t ω π m n| ≤ C * scaleR μ r t) :
    WalkControlled μ t ω ((gridCut ρ i - 30 * T * ρ) * L) ((gridCut ρ i + 30 * T * ρ) * L)
      (cutSite L (gridCut ρ i) (gridHeight μ t L ρ i h))
      (M * scaleW μ (ρ * L) t) (M * scaleR μ (ρ * L) t) π := by
  let r : ℝ := ρ * L
  let o := cutSite L i h
  let z := cutSite L (gridCut ρ i) (gridHeight μ t L ρ i h)
  let lo : ℤ := (gridCut ρ i - 30 * T * ρ) * L
  let hi : ℤ := (gridCut ρ i + 30 * T * ρ) * L
  have hL' : 0 < L := by omega
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL'
  have hr : 0 < r := mul_pos (by exact_mod_cast (show 0 < ρ by omega)) hL₀
  have hWp : 0 < scaleW μ r t := zero_lt_one.trans_le hW
  obtain ⟨hlay, ht, hbot, hprice, hn, hf⟩ := hπ
  obtain ⟨p, q, hsplit, _hp, _hq⟩ := exists_append_walkCutHeight hL ha hb π hlay
  have hfix := encounter_reducedCost_le_cutReduced_add μ t L a b f g ω π _ ⟨ht, hbot⟩ hprice
  have hfix' : (reducedCost μ t (deriv (slopeCost μ) t) ω π : EReal) ≤
      cutReduced μ t L ω a b y w + ((B * scaleR μ r t : ℝ) : EReal) :=
    hfix.trans (add_le_add_right
      (EReal.coe_le_coe_iff.mpr (hsmallQ.trans (le_mul_of_one_le_left hQ.le hB'))) _)
  have hm : π.getVert p.length = cutSite L i (walkCutHeight L i π) := by
    calc
      _ = (p.append q).getVert p.length := congrArg (fun w => w.getVert p.length) hsplit
      _ = _ := by rw [Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]
  have hlen : p.length ≤ π.length := by
    conv_rhs => rw [hsplit, Walk.length_append]
    omega
  have hmk : (π.getVert p.length).1 = i * L := congrArg Prod.fst hm
  have hlo : |scaledU o r (π.getVert p.length)| ≤ 1 := by
    rw [scaledU, hmk]
    simp [o, cutSite, vtx]
  have hyo : |scaledY μ t o r (π.getVert p.length)| ≤ 1 := by
    rw [scaledY, hm, abs_div, abs_of_pos hWp, div_le_iff₀ hWp, one_mul]
    exact hn.trans hsmallW
  have hg (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
      2 * s ≤ (σ * ((if σ = 1 then b else a) - i) * L : ℝ) := hR.trans (by
    rcases hσ with rfl | rfl
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, ite_true, one_mul]
        using hright
    · push_cast at hleft ⊢
      linarith only [hleft])
  have hcent (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :=
    hcenter hfix' p.length hlen hmk hlo hyo σ hσ (hg σ hσ)
      (fun c hc hc' => by
        have hfar := encounter_center_displacement μ t L p q hn
          (by simpa only [← hsplit] using hf) hL₀ hs hLs hR
          hPstar hcomp hσ (hg σ hσ) ha hb c hc hc'
        rw [← hsplit] at hfar
        exact hfar.trans (mul_le_mul_of_nonneg_right hamp (sq_nonneg _)))
  have htbound (v : Vertex 1) (hl : lo ≤ v.1) (hh : v.1 ≤ hi) :
      |((v.1 - o.1 : ℤ) : ℝ)| ≤ B * r :=
    (resample_abs_time_of_grid_window hρ i h (30 * T) v hl hh).trans
      (mul_le_mul_of_nonneg_right (by push_cast; linarith only [hB]) hr.le)
  let Side (σ : ℤ) (m : ℕ) := m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - p.length) ∧
    (σ * ((π.getVert m).1 - (π.getVert p.length).1) : ℝ) ≤ B * r
  have hside (m : ℕ) (hm : m ≤ π.length) (hl : lo ≤ (π.getVert m).1) (hh : (π.getVert m).1 ≤ hi) :
      (p.length ≤ m → Side 1 m) ∧ (m ≤ p.length → Side (-1) m) := by
    have ht := htbound _ hl hh
    constructor
    · intro hmp
      refine ⟨hm, by omega, ?_⟩
      rw [Int.cast_one, one_mul, hmk]
      simpa only [o, cutSite, vtx, Int.cast_sub] using (abs_le.mp ht).2
    · intro hmp
      refine ⟨hm, by omega, ?_⟩
      rw [Int.cast_neg, Int.cast_one, neg_one_mul, hmk]
      exact neg_le.mp (by simpa only [o, cutSite, vtx, Int.cast_sub] using (abs_le.mp ht).1)
  have hmid (σ : ℤ) : Side σ p.length := by
    refine ⟨hlen, by simp, ?_⟩
    simp only [sub_self, mul_zero]
    positivity
  refine resample_walkControlled_of_indexed μ t ω lo hi z _ _ π ?_ ?_
  · intro v hv hvl hvr
    obtain ⟨m, hm, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hvC : |scaledY μ t o r v| ≤ C := by
      by_cases h : p.length ≤ m
      · exact hm ▸ (hcent 1 (Or.inl rfl)).1 m ((hside m hlen (hm.symm ▸ hvl) (hm.symm ▸ hvr)).1 h)
      · exact hm ▸ (hcent (-1) (Or.inr rfl)).1 m
          ((hside m hlen (hm.symm ▸ hvl) (hm.symm ▸ hvr)).2 (by omega))
    rw [scaledY, abs_div, abs_of_pos hWp, div_le_iff₀ hWp] at hvC
    have hshift := abs_lineOffset_sub_gridHeight_le μ t L ρ hρ i h hW
    refine (encounter_abs_lineOffset_le t hvC hshift).trans ?_
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC, hM]) hWp.le
  · intro m n hmn hlen hml hmr hnl hnr
    have hm := hside m (hmn.trans hlen) hml hmr
    have hn := hside n hlen hnl hnr
    have hseg : |segmentReduced μ t ω π m n| ≤ 2 * C * scaleR μ r t := by
      by_cases hn' : n ≤ p.length
      · exact ((hcent (-1) (Or.inr rfl)).2 m n (hm.2 (hmn.trans hn')) (hn.2 hn') hmn).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hC]) hQ.le)
      by_cases hm' : p.length ≤ m
      · exact ((hcent 1 (Or.inl rfl)).2 m n (hm.1 hm') (hn.1 (hm'.trans hmn)) hmn).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hC]) hQ.le)
      have hml' : m ≤ p.length := by omega
      have hnr' : p.length ≤ n := by omega
      rw [← center_indexed_split μ t ω π hml' hnr']
      refine (abs_add_le ..).trans ?_
      have hseg₁ := (hcent (-1) (Or.inr rfl)).2 m p.length (hm.2 hml') (hmid _) hml'
      have hseg₂ := (hcent 1 (Or.inl rfl)).2 p.length n (hmid _) (hn.1 hnr') hnr'
      exact (add_le_add hseg₁ hseg₂).trans_eq (by ring)
    exact hseg.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) hQ.le)

end FPPCurvature
