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
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Connections
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import Mathlib.Algebra.Order.Round

/-! Compactness and the one-layer end estimates supply the cylinder connections and lower
bounds in pl:4155–4163. The compactness square is centered at the fixed fine location. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem resample_round_offset (t : ℝ) (L : ℕ) (l : ℤ) (v : Vertex 1) :
    |lineOffset t 0
      (cutSite L l (round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))) - v)| ≤ 1 / 2 := by
  let x : ℝ := (v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1)
  have he : lineOffset t 0 (cutSite L l (round x) - v) = (round x : ℝ) - x := by
    simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_zero, x]
    ring
  rw [he, abs_sub_comm]
  exact abs_sub_round x

/-- A fixed square about the fine location contains the cylinder, its two exterior cuts in
the relevant transverse range, and the rounded endpoints of the one-layer connections. -/
theorem resample_cylinder_estimates (μ : PtNorm 1) (t : ℝ) {L ρ T : ℕ}
    (hL : 0 < L) (hρ : 1 ≤ ρ) (hT : 1 ≤ T) (D Creg : ℝ) (i h : ℤ)
    (ω : Config 1) (hQ : 0 < scaleR μ (ρ * L) t) (hW : 1 ≤ scaleW μ (ρ * L) t)
    {B Cc Cw : ℝ} (hB : 2 ≤ B) (hBt : 2 * T + 1 ≤ B)
    (hBD : D + 2 ≤ B) (hBC : Creg + 1 ≤ B)
    (hcut :
      let o := cutSite L i h
      let r : ℝ := ρ * L
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ a b y w : ℤ, InSq (cutSite L a y) → InSq (cutSite L b w) →
        1 / B ≤ ((b - a) * L : ℝ) / r →
        ∃ s : ℝ, cutReduced μ t L ω a b y w = (s : EReal) ∧ |s| ≤ Cc * scaleR μ r t)
    (hwalk :
      let o := cutSite L i h
      let r : ℝ := ρ * L
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ a b : ℤ, ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (Cc + 1) * scaleR μ r t →
        ∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cw)
    (hlower :
      let o := cutSite L i h
      let r : ℝ := ρ * L
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ a b : ℤ, ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
        InSq x → InSq y → -(Cc * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π)
    (hend :
      let κ := gridCut ρ i
      let y := gridHeight μ t L ρ i h
      let r : ℝ := ρ * L
      ∀ (v : Vertex 1) (l : ℤ), v ∈ resampleCylinder μ t L ρ T D κ y →
        κ - T * ρ ≤ l → l < κ + T * ρ → l * L ≤ v.1 → v.1 ≤ (l + 1) * L →
        let lo := round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))
        let hi := round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))
        (∃ p : (latticeGraph 1).Walk (cutSite L l lo) v,
          IsLayeredWalk L l (l + 1) p ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ scaleR μ r t ∧
          ∀ x ∈ p.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t) ∧
        ∃ q : (latticeGraph 1).Walk v (cutSite L (l + 1) hi),
          IsLayeredWalk L l (l + 1) q ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ scaleR μ r t ∧
          ∀ x ∈ q.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t) :
    let CD := max (Cc + 2) (max (Cw + 1) (D + 1))
    let κ := gridCut ρ i
    let y := gridHeight μ t L ρ i h
    CylinderConnections μ t L ρ T D Creg CD κ y ω ∧ CylinderLowerBounds μ t L ρ T D Creg CD κ y ω :=
    by
  dsimp only at hcut hwalk hlower hend ⊢
  let CD := max (Cc + 2) (max (Cw + 1) (D + 1))
  let κ := gridCut ρ i
  let y := gridHeight μ t L ρ i h
  let o := cutSite L i h
  let z := cutSite L κ y
  let r : ℝ := ρ * L
  let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hρ₀ : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hT₀ : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hr : 0 < r := mul_pos (by linarith only [hρ₀]) hL₀
  have hWp : 0 < scaleW μ r t := zero_lt_one.trans_le hW
  have hκ : |((κ : ℝ) - i)| ≤ (ρ : ℝ) / 2 := by
    simpa only [Int.cast_sub] using abs_gridCut_sub_le ρ hρ i
  have ho : |lineOffset t 0 (o - z)| ≤ scaleW μ r t :=
    abs_lineOffset_sub_gridHeight_le μ t L ρ hρ i h hW
  have hz : |lineOffset t 0 (z - o)| ≤ scaleW μ r t :=
    (encounter_abs_lineOffset_comm t z o).trans_le ho
  have htime (v : Vertex 1) (hlo : (κ - 2 * T * ρ) * L ≤ v.1)
      (hhi : v.1 ≤ (κ + 2 * T * ρ) * L) : |scaledU o r v| ≤ B := by
    have hl := (show ((κ - 2 * T * ρ) * L : ℤ) ≤ v.1 from hlo)
    have hh := (show v.1 ≤ ((κ + 2 * T * ρ) * L : ℤ) from hhi)
    have hl' : ((κ : ℝ) - 2 * T * ρ) * L ≤ v.1 := by exact_mod_cast hl
    have hh' : (v.1 : ℝ) ≤ ((κ : ℝ) + 2 * T * ρ) * L := by exact_mod_cast hh
    obtain ⟨hok, hko⟩ := abs_le.mp hκ
    have hm := mul_le_mul_of_nonneg_right hok hL₀.le
    have hm' := mul_le_mul_of_nonneg_right hko hL₀.le
    have hbr := mul_le_mul_of_nonneg_right hBt hr.le
    simp only [scaledU, o, cutSite, vtx, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact abs_le.mpr ⟨by dsimp only [r] at hbr; nlinarith only [hl', hm, hbr, hr],
      by dsimp only [r] at hbr; nlinarith only [hh', hm', hbr, hr]⟩
  have hcast (v : Vertex 1) {M : ℝ} (hv : |lineOffset t 0 (v - z)| ≤ M * scaleW μ r t)
      (hMB : M + 1 ≤ B) : |scaledY μ t o r v| ≤ B := by
    rw [scaledY, abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
    calc
      _ ≤ M * scaleW μ r t + scaleW μ r t := encounter_abs_lineOffset_le t hv hz
      _ = (M + 1) * scaleW μ r t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMB hWp.le
  let a : ℤ := κ - 2 * T * ρ
  let b : ℤ := κ + 2 * T * ρ
  have hTρ : (0 : ℤ) ≤ T * ρ := by positivity
  have hab : a ≤ b := by dsimp [a, b]; rw [mul_assoc]; omega
  have hlo (x : ℤ) (hx : |lineOffset t 0 (cutSite L a x - z)| ≤ Creg * scaleW μ r t) :
      InSq (cutSite L a x) :=
    ⟨htime _ le_rfl (mul_le_mul_of_nonneg_right hab (by positivity)), hcast _ hx hBC⟩
  have hhi (x : ℤ) (hx : |lineOffset t 0 (cutSite L b x - z)| ≤ Creg * scaleW μ r t) :
      InSq (cutSite L b x) :=
    ⟨htime _ (mul_le_mul_of_nonneg_right hab (by positivity)) le_rfl, hcast _ hx hBC⟩
  have hvc (v : Vertex 1) (hv : v ∈ resampleCylinder μ t L ρ T D κ y) : InSq v := by
    obtain ⟨hvl, hvr, hvw⟩ := hv
    refine ⟨htime _ ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hvl)
      (hvr.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))), hcast _ hvw (by linarith)⟩
    · change a ≤ κ - T * ρ
      dsimp [a]
      rw [mul_assoc]
      omega
    · change κ + T * ρ ≤ b
      dsimp [b]
      rw [mul_assoc]
      omega
  have hround (v : Vertex 1) (hv : v ∈ resampleCylinder μ t L ρ T D κ y) {l : ℤ}
      (hl : a ≤ l) (hl' : l ≤ b) :
      InSq (cutSite L l (round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1)))) := by
    refine ⟨htime _ (mul_le_mul_of_nonneg_right hl (by positivity))
      (mul_le_mul_of_nonneg_right hl' (by positivity)), hcast _ (M := D + 1) ?_ (by linarith only
      [hBD])⟩
    have he := encounter_abs_lineOffset_le t (resample_round_offset t L l v) hv.2.2
    rw [add_one_mul]
    exact he.trans (by linarith only [hW])
  have hsep {l l' : ℤ} (hl : (T : ℤ) * ρ ≤ l' - l) : 1 / B ≤ ((l' - l) * L : ℝ) / r := by
    have hh : (T : ℝ) * ρ ≤ (l' : ℝ) - l := by exact_mod_cast hl
    have hg := mul_le_mul_of_nonneg_right hh hL₀.le
    refine (div_le_one_of_le₀ (by linarith only [hB]) (by linarith only [hB])).trans ?_
    apply (le_div_iff₀ hr).mpr
    have hm := le_mul_of_one_le_left hr.le hT₀
    dsimp only [r] at hm ⊢
    linarith only [hg, hm]
  have hpath {l l' x x' : ℤ} (hx : InSq (cutSite L l x)) (hx' : InSq (cutSite L l' x'))
      (hl : (T : ℤ) * ρ ≤ l' - l) :
      ∃ p : (latticeGraph 1).Walk (cutSite L l x) (cutSite L l' x'),
        IsLayeredWalk L l l' p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ (Cc + 1) * scaleR μ r
        t ∧
        ∀ v ∈ p.support, |lineOffset t 0 (v - z)| ≤ (Cw + 1) * scaleW μ r t := by
    obtain ⟨p, hp, hp', hpw⟩ := encounter_cut_connection μ t r Cc Cw hQ ω o
      (hcut _ _ _ _ hx hx' (hsep hl)) (fun p hp hc => hwalk _ _ p hp hx hx' hc)
    refine ⟨p, hp, hp', fun v hv => ?_⟩
    exact (encounter_abs_lineOffset_le t (hpw v hv) ho).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · intro x x' v l hx hx' hv hl hl' hvl hvr
    let lo := round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))
    let hi := round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))
    have ha : (T : ℤ) * ρ ≤ l - a := by dsimp [a]; rw [mul_assoc]; omega
    have hb : (T : ℤ) * ρ ≤ b - (l + 1) := by dsimp [b]; rw [mul_assoc]; omega
    have ha' : a ≤ l := by omega
    have hb' : l + 1 ≤ b := by omega
    have hlos : InSq (cutSite L l lo) := hround v hv ha' (by omega)
    have hhis : InSq (cutSite L (l + 1) hi) := hround v hv (by omega) hb'
    obtain ⟨p, hp, hp', hpw⟩ := hpath (hlo x hx) hlos ha
    obtain ⟨q, hq, hq', hqw⟩ := hpath hhis (hhi x' hx') hb
    obtain ⟨⟨u, hu, hu', huw⟩, w, hw, hw', hww⟩ := hend v l hv hl hl' hvl hvr
    have hshift (s : Vertex 1) (hs : |lineOffset t 0 (s - v)| ≤ scaleW μ r t) :
        |lineOffset t 0 (s - z)| ≤ (D + 1) * scaleW μ r t :=
      (encounter_abs_lineOffset_le t hs hv.2.2).trans_eq (by ring)
    have H₁ := encounter_append_connection μ t ω z ha' (by omega : l ≤ l + 1) p u hp hu hp' hu'
      hpw fun s hs => hshift s (huw s hs)
    have H₂ := encounter_append_connection μ t ω z (by omega : l ≤ l + 1) hb' w q hw hq hw' hq'
      (fun s hs => hshift s (hww s hs)) hqw
    have hcost : (Cc + 1) * scaleR μ r t + scaleR μ r t ≤ CD * scaleR μ r t := by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (show Cc + 1 + 1 ≤ CD by
        rw [show Cc + 1 + 1 = Cc + 2 by ring]
        exact le_max_left _ _) hQ.le
    have hwrange : (Cw + 1) * scaleW μ r t ≤ CD * scaleW μ r t :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hWp.le
    have hdrange : (D + 1) * scaleW μ r t ≤ CD * scaleW μ r t :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hWp.le
    exact ⟨⟨p.append u, H₁.1, H₁.2.1.trans hcost,
      fun s hs => (H₁.2.2 s hs).trans (max_le hwrange hdrange)⟩,
      w.append q, H₂.1, H₂.2.1.trans ((add_comm _ _).trans_le hcost),
      fun s hs => (H₂.2.2 s hs).trans (max_le hdrange hwrange)⟩
  · have hc : ∀ s : ℝ, -(Cc * scaleR μ r t) ≤ s → -(CD * scaleR μ r t) ≤ s := by
      intro s hs
      refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hQ.le)) hs
      exact (by linarith : Cc ≤ Cc + 2).trans (le_max_left _ _)
    exact ⟨fun u v π hπ hu hv => hc _ (hlower _ _ π hπ (hvc u hu) (hvc v hv)),
      fun x x' π hπ hx hx' => hc _ (hlower _ _ π hπ (hlo x hx) (hhi x' hx'))⟩

end FPPCurvature
