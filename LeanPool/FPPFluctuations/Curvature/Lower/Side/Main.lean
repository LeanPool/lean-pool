/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Approach
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Arrival
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Face
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Forward
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Placement
import LeanPool.FPPFluctuations.Curvature.Lower.Side.RouteSide
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The band at a switch has strict type two (pl:1469–1516). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

/-- `s:band`, the side of `π₂` and the strict type of the band (pl:1469–1516): for a supporting
`q` with the conclusions of `exists_common_support_at_switch` (forward bound only when the terminal
face is within `Λ S`), some `v` minimizing `ν_q · v` on the `2θ`-approximate face
`{q · v = 1, μ v ≤ 1 + 2θ}` (the finite-scale form of the extreme vector of the limiting face,
pl:1475) has its band in the strip and of strict type 2. -/
theorem detourBand_strictSecond (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (K : ℕ) (A₀ a κ β : ℝ) (hA₀ : 0 < A₀) (ha : 0 < a) (_hκ : 0 < κ) (hβ : 0 < β) :
    ∃ R Λ : ℝ, 1 ≤ R ∧ 2 ≤ Λ ∧ ∀ Cr : ℝ, 0 < Cr → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ A₁ : ℝ, 2 ≤ A₁ ∧ ∀ A : ℝ, A₁ ≤ A →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∃ η S₀ D₀ : ℝ, 0 < η ∧ 1 ≤ S₀ ∧ 1 ≤ D₀ ∧ ∀ S : ℝ, S₀ ≤ S →
    ∀ (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p lag : ℝ) (ψ : ℤ → ℝ),
      2 ≤ n → |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∀ (ω : Config 1) (i j y : ℤ) (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ)
        (γ : (latticeGraph 1).Walk (vtx 0 i) (Q.getVert (r + 1)))
        (γ' : (latticeGraph 1).Walk (Q.getVert (r + 1)) (vtx n y)),
      IsSwitchConfig n I₁ I₂ g₁ g₂ f lag ω i j y Q r γ γ' →
      let z := Q.getVert r
      D₀ * S ≤ (z.1 : ℝ) →
      (∀ x ∈ stripCompareBox z 1, PowRegularFrom μ n x K A₀ a (Real.sqrt S) ω) →
      ∀ q : Pt 1, (∀ v : Pt 1, inner ℝ q v ≤ μ.val v) →
      ((n : ℝ) - (z.1 : ℝ) ≤ Λ * S → β ≤ q.fst) → ‖q‖ ≤ 1 / β →
      (∀ k : ℕ, k ≤ r → ‖point (Q.getVert k) - point z‖ ≤ A * S →
        μ.val (point z - point (Q.getVert k)) - inner ℝ q (point z - point (Q.getVert k)) ≤
          θ * S) →
      (∀ k : ℕ, k ≤ γ'.length → ‖point (γ'.getVert k) - point z‖ ≤ A * S →
        μ.val (point (γ'.getVert k) - point z) - inner ℝ q (point (γ'.getVert k) - point z) ≤
          θ * S) →
      (∃ k₂ : ℕ, k₂ ≤ r ∧ (A - 1) * S ≤ ‖point (Q.getVert k₂) - point z‖ ∧
        (∀ k : ℕ, k₂ ≤ k → k ≤ r → ‖point (Q.getVert k) - point z‖ ≤ (A + 1) * S) ∧
        ∀ x : Vertex 1, InStrip 0 n x → ‖point x - point z‖ ≤ R * S →
          (stripTime 0 n ω (Q.getVert k₂) x).toReal ≤
            (stripTime 0 n ω (Q.getVert k₂) z).toReal + inner ℝ q (point x - point z) +
              (Cr * A ^ (-(1 : ℝ) / 4) + θ) * S) →
      ∃ v : Pt 1, μ.val v ≤ 1 + 2 * θ ∧ inner ℝ q v = 1 ∧
        (∀ v' : Pt 1, μ.val v' ≤ 1 + 2 * θ → inner ℝ q v' = 1 →
          inner ℝ (ccwNormal q) v ≤ inner ℝ (ccwNormal q) v') ∧
        ∀ x ∈ detourBand z q v S δ, InStrip 0 n x ∧ PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x := by
  obtain ⟨lo, L, hlo, hL, hμ⟩ := PtNorm.exists_bounds μ
  obtain ⟨b, θF, hb, hθF, hforward⟩ := side_exists_fst_pos_of_approximate_support μ hC1 hrefl hβ
  let B := max 1 (3 / lo)
  let C := 1 / β
  have hB : 1 ≤ B := le_max_left _ _
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hBlo : 3 ≤ B * lo := (div_le_iff₀ hlo).mp (le_max_right 1 _)
  have hC : 0 < C := by dsimp only [C]; positivity
  let R := 5 * B
  let Λ := 20 * B
  refine ⟨R, Λ, by dsimp only [R]; linarith only [hB],
    by dsimp only [Λ]; linarith only [hB], ?_⟩
  intro Cr hCr
  let δ₀ := min 1 (b / 4)
  refine ⟨δ₀, lt_min one_pos (by positivity), ?_⟩
  intro δ hδ hδ₀
  have hδ₁ := hδ₀.trans (min_le_left 1 (b / 4))
  have hδb := hδ₀.trans (min_le_right 1 (b / 4))
  have hdecay : Tendsto (fun A : ℝ => Cr * A ^ (-(1 : ℝ) / 4)) atTop (𝓝 (Cr * 0)) := by
    refine tendsto_const_nhds.mul ?_
    simpa only [neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨MCr, hMCr⟩ := eventually_atTop.mp
    (hdecay.eventually (gt_mem_nhds (by norm_num : Cr * 0 < 1 / 8)))
  let A₁ := max (60 * B) (max (1 + 4 / lo) (max ((4 * (L * (20 * B) + 4) / lo + 5) / 3) MCr))
  refine ⟨A₁, (show (2 : ℝ) ≤ 60 * B by linarith only [hB]).trans (le_max_left _ _), ?_⟩
  intro A hA₁
  have hA : 60 * B ≤ A := (le_max_left _ _).trans hA₁
  have hA₂ : 2 ≤ A := (show (2 : ℝ) ≤ 60 * B by linarith only [hB]).trans hA
  have hAlo : 4 ≤ lo * (A - 1) := by
    have hh := (le_max_right (60 * B) _).trans hA₁
    have ha' := (le_max_left (1 + 4 / lo) _).trans hh
    have ha'' : 4 / lo ≤ A - 1 := by linarith only [ha']
    linarith only [(div_le_iff₀ hlo).mp ha'']
  have hfar : L * (20 * B) + 4 ≤ lo * (3 * A - 5) / 4 := by
    have hh := (le_max_right (60 * B) _).trans hA₁
    have hh' := (le_max_right (1 + 4 / lo) _).trans hh
    have ha' := (le_max_left ((4 * (L * (20 * B) + 4) / lo + 5) / 3) MCr).trans hh'
    have hbound : 4 * (L * (20 * B) + 4) / lo ≤ 3 * A - 5 := by linarith only [ha']
    linarith only [(div_le_iff₀ hlo).mp hbound]
  have hCrA : Cr * A ^ (-(1 : ℝ) / 4) ≤ 1 / 8 :=
    (hMCr A ((le_max_right _ MCr).trans ((le_max_right (1 + 4 / lo) _).trans
      ((le_max_right (60 * B) _).trans hA₁)))).le
  obtain ⟨M, _, hnoearly⟩ := side_exists_no_early_visit μ hA₀ ha hlo hL hμ
    (by positivity : 0 < 20 * B) (by linarith only [hA, hB] : 20 * B ≤ A) hfar
  let θ₀ := min θF (1 / 8)
  refine ⟨θ₀, lt_min hθF (by norm_num), ?_⟩
  intro θ hθ hθ₀
  have hθ₁ : θ ≤ 1 / 8 := hθ₀.trans (min_le_right θF _)
  let S₀ := max 7 (max M (max (8 * C) (32 * C * B / δ)))
  let D₀ := A + 1
  refine ⟨1, S₀, D₀, one_pos, (by norm_num : (1 : ℝ) ≤ 7).trans (le_max_left _ _),
    by dsimp only [D₀]; linarith only [hA₂], ?_⟩
  intro S hS₀ n I₁ I₂ g₁ g₂ p lag ψ hn _ _ f hord ω i j y Q r γ γ' hswitch z hzleft
    hbox q hq hqface hqmax hincoming houtgoing hreach
  have hS₇ : 7 ≤ S := (le_max_left _ _).trans hS₀
  have hS : 1 ≤ S := (by norm_num : (1 : ℝ) ≤ 7).trans hS₇
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hSaux := (le_max_right 7 _).trans hS₀
  have hMS : M ≤ S := (le_max_left _ _).trans hSaux
  have hCs : 8 * C ≤ S := (le_max_left _ _).trans ((le_max_right M _).trans hSaux)
  have hδS : 16 * C * B < δ * S := by
    have hh := (div_le_iff₀ hδ).mp ((le_max_right (8 * C) _).trans ((le_max_right M _).trans hSaux))
    linarith only [hh, mul_pos (mul_pos hC (by norm_num : (0 : ℝ) < 16)) hBp]
  have hdata := hswitch
  obtain ⟨hr, _, _, hj, hpath, hQ, _, hQcost, _, _, _, _, _, _, _, _, hverts, hlength, _⟩ := hdata
  have hz : InStrip 0 n z := contact_support_inStrip Q hQ
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support Q r)
  have hnS : (A + 1) * S ≤ (n : ℝ) := hzleft.trans (by exact_mod_cast hz.2)
  have hleft : 20 * B * S ≤ (z.1 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show 20 * B ≤ A + 1 by linarith only [hA, hB]) hSp.le
    exact h.trans hzleft
  have hreg := hbox z (stripCompare_mem_box (by simp : ‖point z - point z‖ ≤ (1 : ℕ)))
  have hQnear : PowNearTerminal n ω f j y Q 3 := powPatch_nearTerminal_of_le_famMin
    (g := fun w => g₂ w + lag) hj hQ
    (hQcost.trans (add_le_add_left (min_le_right _ _) (3 : EReal)))
  obtain ⟨k₂, hk₂, hk₂far, _, hreach⟩ := hreach
  obtain ⟨k, _, hkr, hkfar, hknear, hklast⟩ := side_exists_last_approach Q hr.le hk₂
    (mul_pos (by linarith only [hA₂] : 0 < A - 1) hSp) hk₂far
  have hkA : ‖point (Q.getVert k) - point z‖ ≤ A * S := hknear.trans
    (by linarith only [hS])
  have hθS : θ * S ≤ S / 8 := by
    linarith only [mul_le_mul_of_nonneg_right hθ₁ hSp.le]
  have hkgap := hincoming k hkr hkA
  have hqk : 3 * S ≤ inner ℝ q (point z - point (Q.getVert k)) := by
    have hlow := (hμ (point z - point (Q.getVert k))).1
    rw [norm_sub_rev (point z)] at hlow
    have hh := mul_le_mul_of_nonneg_left hkfar hlo.le
    have hh' := mul_le_mul_of_nonneg_right hAlo hSp.le
    nlinarith only [hkgap, hθS, hlow, hh, hh', hS]
  obtain ⟨v, hμv, hv, hmin⟩ := side_exists_extreme_of_chord μ hθ.le hSp
    (show S / 2 ≤ inner ℝ q (point z - point (Q.getVert k)) by linarith only [hqk, hS]) hkgap
  have hvB : ‖v‖ ≤ B := by
    apply le_of_mul_le_mul_left _ hlo
    nlinarith only [(hμ v).1, hμv, hθ₁, hBlo]
  have hqmin : 1 / B ≤ ‖q‖ := by
    apply (div_le_iff₀ hBp).mpr
    have hh := abs_real_inner_le_norm q v
    rw [hv, abs_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hvB (norm_nonneg q))
  have hq₀ : q ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 1 / B).trans_le hqmin)
  have hvforward (h : (n : ℝ) - z.1 ≤ Λ * S) : b ≤ v.fst :=
    hforward (hqface h) hqmax hq hv hμv (hθ₀.trans (min_le_left _ _))
  have hg (m : ℕ) (hm : r < m) (hm' : m ≤ Q.length)
      (hmA : ‖point (Q.getVert m) - point z‖ ≤ A * S) :
      -(θ * S) ≤ inner ℝ q (point (Q.getVert m) - point z) := by
    have hidx : m - (r + 1) ≤ γ'.length := by rw [hlength]; omega
    have he := hverts (m - (r + 1)) hidx
    rw [Nat.add_sub_of_le (by omega : r + 1 ≤ m)] at he
    have hh := houtgoing _ hidx (he.symm ▸ hmA)
    rw [he] at hh
    linarith only [hh, apply_nonneg μ.val (point (Q.getVert m) - point z)]
  have hearly : ∀ m < k, 20 * B * S < ‖point (Q.getVert m) - point z‖ :=
    hnoearly hMS hnS hkr hreg hQnear hkfar hkA
  refine ⟨v, hμv, hv, hmin, ?_⟩
  intro x hx
  obtain ⟨hxB, hξx, hdx⟩ := side_band_bounds hq₀ hv hB hvB hSp.le hδ hδ₁ hx
  have hsx := side_band_inStrip hz hSp hb hδ hδb hq₀ hxB
    ((mul_le_mul_of_nonneg_right (by linarith only [hB] : 5 * B ≤ 20 * B) hSp.le).trans hleft)
    (by dsimp only [Λ]; linarith only [hB]) hvforward hx
  have hstart : inner ℝ q (point (Q.getVert k) - point z) < inner ℝ q (point x - point z) := by
    have he : point (Q.getVert k) - point z = -(point z - point (Q.getVert k)) := by abel
    rw [he, inner_neg_right]
    linarith only [hqk, hξx.1, hS]
  have hprefix (m : ℕ) (hm : k ≤ m) (hmr : m ≤ r)
      (hξ : |inner ℝ q (point (Q.getVert m) - point z) - inner ℝ q (point x - point z)| ≤ 2 * C) :
      ‖point (Q.getVert m) - point z‖ ≤ B * S ∧
        inner ℝ (ccwNormal q) (point (Q.getVert m) - point z) ≤
          inner ℝ q (point (Q.getVert m) - point z) * inner ℝ (ccwNormal q) v := by
    have hmA : ‖point (Q.getVert m) - point z‖ ≤ A * S := by
      rcases hm.eq_or_lt with he | hlt
      · rwa [← he]
      · exact (hklast m hlt hmr).le.trans (by linarith only [hSp])
    let W := point (Q.getVert m) - point z
    have hgap : μ.val (-W) - inner ℝ q (-W) ≤ θ * S := by
      rw [show -W = point z - point (Q.getVert m) by dsimp only [W]; abel]
      exact hincoming m hmr hmA
    have hξ₁ : inner ℝ q W ≤ -(S / 2) := by
      change |inner ℝ q W - inner ℝ q (point x - point z)| ≤ 2 * C at hξ
      linarith only [(abs_le.mp hξ).2, hξx.2, hCs]
    have hξ₂ : -(5 / 2) * S ≤ inner ℝ q W := by
      change |inner ℝ q W - inner ℝ q (point x - point z)| ≤ 2 * C at hξ
      linarith only [(abs_le.mp hξ).1, hξx.1, hCs]
    have hμW : μ.val W ≤ 3 * S := by
      rw [inner_neg_right, map_neg_eq_map] at hgap
      linarith only [hgap, hθS, hξ₂, hS]
    refine ⟨le_of_mul_le_mul_left ?_ hlo, side_incoming_below hθ.le hSp hξ₁ hgap hmin⟩
    exact ((hμ W).1.trans hμW).trans (by nlinarith only [mul_le_mul_of_nonneg_right hBlo hSp.le])
  have hmeet := side_band_lower_prefix_meets Q hpath hQ hkr hr hB hC hS hCs hδ hδS
    (le_refl Λ) hA hθ₁ hqmin hqmax hv hvB hxB hξx hdx hstart hleft
    (fun h => hβ.le.trans (hqface h)) hearly hg hprefix
  have hshort : (stripTime 0 n ω (Q.getVert k₂) x).toReal + 3 <
      (stripTime 0 n ω (Q.getVert k₂) z).toReal := by
    have hh := hreach x hsx hxB
    have herr := mul_le_mul_of_nonneg_right (add_le_add hCrA hθ₁) hSp.le
    linarith only [hh, herr, hξx.2, hS₇]
  exact ⟨hsx, side_strictSecond_of_prefix_meets hswitch hord hn hA₀ ha hreg hk₂ hsx hshort hmeet⟩

end FPPCurvature
