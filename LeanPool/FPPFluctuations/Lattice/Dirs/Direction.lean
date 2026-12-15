/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import LeanPool.FPPFluctuations.Lattice.Dirs.Estimates
import LeanPool.FPPFluctuations.Lattice.Dirs.Chord
import LeanPool.FPPFluctuations.Lattice.Dirs.Geometry
import LeanPool.FPPFluctuations.Lattice.Dirs.Induction
import LeanPool.FPPFluctuations.Lattice.Dirs.Terminal
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.ApLarge.Cuts
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton

/-! Directions of terminal minimizers and of free geodesics at their regular endpoints. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP InnerProductGeometry SimpleGraph

private theorem dirs_prefix_cost_le {p y : Vertex 1} (γ : (latticeGraph 1).Walk p y)
    (ω : Config 1) {j : ℕ} {a b : ℝ}
    (hmin : (walkCost ω γ : ℝ) ≤ a + b) (hb : b ≤ (walkCost ω (γ.drop j) : ℝ)) :
    (walkCost ω (γ.take j) : ℝ) ≤ a := by
  have hh : (walkCost ω (γ.take j) : ℝ) + walkCost ω (γ.drop j) = walkCost ω γ := by
    exact_mod_cast walkCost_take_add_drop ω γ j
  linarith only [hh, hmin, hb]

private theorem dirs_free_times_le_prefix {p y : Vertex 1} (γ : (latticeGraph 1).Walk p y)
    (ω : Config 1) {i j : ℕ} (hij : i ≤ j) :
    (passageTime ω p (γ.getVert i) : ℝ) + passageTime ω (γ.getVert i) (γ.getVert j) ≤
      (walkCost ω (γ.take j) : ℝ) := by
  have hh (k : ℕ) : (walkCost ω (γ.take k) : ℝ) + walkCost ω (γ.drop k) = walkCost ω γ := by
    exact_mod_cast walkCost_take_add_drop ω γ k
  have hp := NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (γ.take i))
  have hm := NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (apertureWalkPiece γ i j hij))
  linarith only [hp, hm, hh i, hh j, apertureWalkPiece_cost_add γ ω hij]

private theorem dirs_endpoint_angle {N a₀ i j : ℤ} {t₀ L α β F : ℝ}
    (hN : 2 ≤ N) (ht₀ : |t₀| ≤ 1) (hL : 0 ≤ L) (hα : 0 < α)
    (hβ : 0 < β) (hβα : 2 * β ≤ α)
    (hs : |((j : ℝ) - i) / N - t₀| ≤ L * (N : ℝ) ^ (-α)) :
    let p := vtx a₀ i
    let y := vtx (a₀ + N) j
    let s := ‖point y - point p‖
    let F' := max F (L * (2 + L) ^ β)
    (N : ℝ) ≤ s ∧ angle (point y - point p) (pt2 1 t₀) ≤ F' * s ^ (-β) := by
  intro p y s F'
  let t := ((j : ℝ) - i) / N
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hw : point y - point p = pt2 (N : ℝ) ((j : ℝ) - i) := by
    rw [dirs_point_sub_pt2]
    simp [p, y, vtx]
  have hNs : (N : ℝ) ≤ s := by
    rw [show s = ‖point y - point p‖ from rfl, hw]
    exact (le_abs_self (N : ℝ)).trans (stripCompare_abs_fst_le_norm (pt2 (N : ℝ) ((j : ℝ) - i)))
  have ht : |t| ≤ 1 + L := by
    have h₁ := (abs_sub_abs_le_abs_sub t t₀).trans hs
    have h₂ := Real.rpow_le_rpow_of_exponent_le hN₁ (show -α ≤ 0 by linarith only [hα])
    rw [Real.rpow_zero] at h₂
    linarith only [h₁, ht₀, mul_le_mul_of_nonneg_left h₂ hL]
  have hsN : s ≤ (2 + L) * (N : ℝ) := by
    have hm := div_mul_cancel₀ ((j : ℝ) - i) hN₀.ne'
    have ht' := mul_le_mul_of_nonneg_right ht hN₀.le
    rw [← abs_of_pos hN₀, ← abs_mul, hm, abs_of_pos hN₀] at ht'
    change ‖point y - point p‖ ≤ _
    rw [hw]
    have hh := dirs_norm_pt2_le (N : ℝ) ((j : ℝ) - i)
    rw [abs_of_pos hN₀] at hh
    linarith only [hh, ht']
  have hθ : angle (point y - point p) (pt2 1 t₀) ≤ F' * s ^ (-β) := by
    have hh := apGeom_angle_le_abs_sub t t₀
    have hchart : point y - point p = (N : ℝ) • pt2 1 t := by
      rw [hw, apGeom_pt2_smul, mul_one, mul_comm (N : ℝ), div_mul_cancel₀ _ hN₀.ne']
    rw [← angle_smul_left_of_pos _ _ hN₀, ← hchart] at hh
    have hpow := Real.rpow_le_rpow_of_exponent_le hN₁ (show -α ≤ -β by linarith)
    have hh' := Real.rpow_le_rpow_of_nonpos (hN₀.trans_le hNs) hsN (show -β ≤ 0 by linarith)
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 + L) hN₀.le,
      Real.rpow_neg (by positivity : 0 ≤ 2 + L), inv_mul_eq_div, div_le_iff₀ (show 0 < (2 + L) ^
        β by positivity)] at hh'
    calc
      _ ≤ L * (N : ℝ) ^ (-α) := hh.trans hs
      _ ≤ L * (N : ℝ) ^ (-β) := mul_le_mul_of_nonneg_left hpow hL
      _ ≤ (L * (2 + L) ^ β) * s ^ (-β) := by
        rw [mul_assoc, mul_comm ((2 + L) ^ β)]
        exact mul_le_mul_of_nonneg_left hh' hL
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact ⟨hNs, hθ⟩

/-- Aperture Lemma dirs, for the terminal minimum and for both ends of a free chord. -/
theorem exists_angle_le_of_regAbove_of_bounds (μ : PtNorm 1) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (α L : ℝ) (hα : 0 < α) (hL : 0 < L)
    (v : ℝ≥0) (θ aS C c₁ Cs : ℝ) (hθ : 0 < θ) (haS : 1 / 2 < aS)
    (haS₁ : aS < 0.6) (haSδ : aS < δ) (hC : 0 < C) (hc₁ : 0 < c₁) (hCs : 0 < Cs) :
    ∃ A η l₀ : ℝ, 0 < A ∧ 0 < η ∧ η < 1 / 10 ∧ 1 ≤ l₀ ∧
      (∀ (N : ℤ), 2 ≤ N → ∀ (p : Vertex 1), InStrip 0 N p →
        ∀ l : ℝ, l₀ ≤ l → 4 * l ≤ ((N - p.1 : ℤ) : ℝ) →
        ∀ (ω : Config 1), RegAbove μ v θ aS C c₁ Cs N p l ω →
        ∀ f : ℤ → ℝ,
          (∀ i j : ℤ, |(f i + b₀ * i) - (f j + b₀ * j)| ≤ L * (N : ℝ) ^ (-α) * |(i : ℝ) - j|) →
          ∀ (j : ℤ) (γ : (latticeGraph 1).Walk p (vtx N j)),
            IsStripWalk 0 N γ → γ.IsPath →
            (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) = termCost N ω f p →
            ∀ z ∈ γ.support, l ≤ ‖point z - point p‖ →
              InnerProductGeometry.angle (point z - point p) (pt2 1 t₀) ≤
                A * ‖point z - point p‖ ^ (-η)) ∧
      (∀ (N : ℤ), 2 ≤ N → ∀ a i j : ℤ,
        |((j : ℝ) - i) / N - t₀| ≤ L * (N : ℝ) ^ (-α) →
        ∀ l : ℝ, l₀ ≤ l → 4 * l ≤ N → ∀ ω : Config 1,
        RegAbove μ v θ aS C c₁ Cs N (vtx a i) l ω →
        RegAbove μ v θ aS C c₁ Cs N (vtx (a + N) j) l ω →
        ∀ γ : (latticeGraph 1).Walk (vtx a i) (vtx (a + N) j), γ.IsPath →
          walkCost ω γ = passageTime ω (vtx a i) (vtx (a + N) j) →
          ∀ z ∈ γ.support,
            (l ≤ ‖point z - point (vtx a i)‖ →
              InnerProductGeometry.angle (point z - point (vtx a i)) (pt2 1 t₀) ≤
                A * ‖point z - point (vtx a i)‖ ^ (-η)) ∧
            (l ≤ ‖point (vtx (a + N) j) - point z‖ →
              InnerProductGeometry.angle (point (vtx (a + N) j) - point z) (pt2 1 t₀) ≤
                A * ‖point (vtx (a + N) j) - point z‖ ^ (-η))) := by
  let a := (aS + δ) / 2
  have ha : aS < a := by dsimp [a]; linarith
  have haδ : a < δ := by dsimp [a]; linarith
  let β := min α (1 - a) / 2
  have hβ : 0 < β := div_pos (lt_min hα (by linarith)) (by norm_num)
  have hβa : a ≤ 1 - 2 * β := by dsimp [β]; linarith only [min_le_right α (1 - a)]
  have hβα : 2 * β ≤ α := by dsimp [β]; linarith only [min_le_left α (1 - a)]
  obtain ⟨A, T₁, hA, hT₁, hloc⟩ :=
    exists_regAbove_estimates μ v θ aS C c₁ Cs hθ haS haS₁ hC hc₁ hCs
  obtain ⟨H, T₂, hH, _, hchord⟩ :=
    dirs_exists_strip_chord_upper μ v θ aS C c₁ Cs a hθ haS haS₁ hC hc₁ hCs ha
  obtain ⟨M, F, T₃, hM, hF, _, hterminal⟩ :=
    dirs_exists_terminal_bounds μ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG α L hα hL
      v θ aS C c₁ Cs a β hθ haS haS₁ hC hc₁ hCs ha hβ hβa hβα
  obtain ⟨B, ε, hB, hε, hgeom⟩ :=
    dirs_exists_angle_triangle_bound μ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  let M' := max M (2 * A)
  let F' := max F (L * (2 + L) ^ β)
  let K := 3 * A + H
  have hK : 0 < K := by positivity
  obtain ⟨η, T₄, hη, hη', _, hiter⟩ :=
    dirs_exists_induction_cutoff t₀ a δ β K M' F' ε B (by linarith) haδ hδ₁ hβ hK
      (hM.trans (le_max_left _ _)) (hF.trans_le (le_max_left _ _)) hε hB
  let T := max T₁ (max T₂ (max T₃ T₄))
  have hT : 1 ≤ T := hT₁.trans (le_max_left _ _)
  have hTT₂ : T₂ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTT₃ : T₃ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hTT₄ : T₄ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hwalk {N : ℤ} (hN : 2 ≤ N) {p y : Vertex 1} {l : ℝ} (hl : T ≤ l)
      {ω : Config 1} (hreg : RegAbove μ v θ aS C c₁ Cs N p l ω)
      (γ : (latticeGraph 1).Walk p y) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (hend : l ≤ ‖point y - point p‖)
      (hconf : ∀ z ∈ γ.support, ‖point z - point p‖ ≤ M' * ‖point y - point p‖)
      (hfin : angle (σ • (point y - point p)) (pt2 1 t₀) ≤ F' * ‖point y - point p‖ ^ (-β))
      (hup : ∀ j ≤ γ.length, ∀ R : ℝ, l ≤ R → ‖point (γ.getVert j) - point p‖ ≤ R →
        |(point (γ.getVert j) - point p).snd 0| ≤ 2 * |(point (γ.getVert j) - point p).fst| →
        (walkCost ω (γ.take j) : ℝ) ≤ μ.1 (point (γ.getVert j) - point p) + (A + H) * R ^ a)
      (z : Vertex 1) (hz : z ∈ γ.support) (hzl : l ≤ ‖point z - point p‖) :
      angle (σ • (point z - point p)) (pt2 1 t₀) ≤ ‖point z - point p‖ ^ (-η) := by
    have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hn (w : Pt 1) : ‖σ • w‖ = ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    have hμ (w : Pt 1) : μ.1 (σ • w) = μ.1 w := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, hs, one_mul]
    let x (i : ℕ) := σ • (point (γ.getVert i) - point p)
    have hrad (i : ℕ) : ‖x i‖ = ‖point (γ.getVert i) - point p‖ := hn _
    have hlast : x γ.length = σ • (point y - point p) := by simp [x]
    have hlastR : ‖x γ.length‖ = ‖point y - point p‖ := by rw [hlast, hn]
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [← hrad i] at hzl ⊢
    refine hiter x γ.length l (hTT₄.trans hl) (by simpa only [hlastR] using hend) ?_ ?_ ?_ ?_ i hi
      hzl
    · intro k hk
      dsimp [x]
      rw [← smul_sub, hn, sub_sub_sub_cancel_right, norm_sub_rev]
      exact (norm_point_sub_point_of_adj (γ.adj_getVert_succ hk)).le
    · intro k _
      rw [hrad, hlastR]
      exact hconf _ (γ.getVert_mem_support k)
    · rwa [hlastR, hlast]
    · intro i j hij hj hiR hjR hsmall
      let R := max ‖x i‖ ‖x j‖
      have hR : l ≤ R := hiR.trans (le_max_left _ _)
      have hR₁ : 1 ≤ R := hT.trans (hl.trans hR)
      have hx (k : ℕ) (hk : ‖x k‖ ≤ R) : ‖point (γ.getVert k) - point p‖ ≤ R := by rwa [← hrad]
      have hzero : ‖point p - point p‖ ≤ R := by simpa using (show 0 ≤ R by linarith)
      have hloc' := hloc N hN p l ((le_max_left _ _).trans hl) ω hreg R hR
      have h₁ := (abs_le.mp (hloc' p (γ.getVert i) hzero (hx i (le_max_left _ _))).1).1
      have h₂ := (abs_le.mp (hloc' (γ.getVert i) (γ.getVert j) (hx i (le_max_left _ _))
        (hx j (le_max_right _ _))).1).1
      have h₃ := dirs_free_times_le_prefix γ ω hij.le
      have hxn {k : ℕ} (hk : l ≤ ‖x k‖) : x k ≠ 0 := by
        intro he
        rw [he, norm_zero] at hk
        linarith only [hT, hl, hk]
      obtain ⟨hslope, hstep⟩ := hgeom (x i) (x j) (hxn hiR) (hxn hjR) hsmall
      have hslope' : |(point (γ.getVert j) - point p).snd 0| ≤
          2 * |(point (γ.getVert j) - point p).fst| := by
        change |σ * (point (γ.getVert j) - point p).snd 0| ≤
          2 * |σ * (point (γ.getVert j) - point p).fst| at hslope
        simpa only [abs_mul, hs, one_mul] using hslope
      have h₄ := hup j hj R hR (hx j (le_max_right _ _)) hslope'
      have hpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁ ha.le)
        (show 0 ≤ 2 * A by positivity)
      apply hstep _ (by positivity)
      have he : x j - x i = σ • (point (γ.getVert j) - point (γ.getVert i)) := by
        dsimp [x]
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [he, hμ, show x i = _ from rfl, hμ, show x j = _ from rfl, hμ]
      dsimp [K]
      linarith only [h₁, h₂, h₃, h₄, hpow]
  refine ⟨1, η, T, one_pos, hη, hη', hT, ?_, ?_⟩
  · intro N hN p hp l hl hD ω hreg f hf j γ hstrip hpath hmin z hz hzl
    obtain ⟨hconf, hfin⟩ := hterminal N hN p hp l (hTT₃.trans hl) hD ω hreg f hf j γ hpath hmin
    have hy := crude_inStrip_vtx_right (by omega : 0 ≤ N) j
    have hend : l ≤ ‖point (vtx N j) - point p‖ := by
      have hh := stripCompare_abs_fst_le_norm (point (vtx N j) - point p)
      change |(N : ℝ) - p.1| ≤ _ at hh
      rw [← Int.cast_sub] at hh
      linarith only [hh, le_abs_self ((N - p.1 : ℤ) : ℝ), hD, hT, hl]
    have hgeod : (walkCost ω γ : ℝ) ≤ contactDist N ω p (vtx N j) := by
      linarith only [dirs_term_compare hN ω f hp γ hmin j]
    rw [one_mul]
    conv_lhs => rw [← one_smul ℝ (point z - point p)]
    refine hwalk hN hl hreg γ 1 (Or.inl rfl) hend
      (fun z hz => (hconf z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg
        _)))
      ?_ ?_ z hz hzl
    · rw [one_smul]
      exact hfin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro k _ R hR hk hs
      have hks := contact_support_inStrip γ hstrip hp (γ.getVert_mem_support k)
      have hd : IsStripWalk 0 N (γ.drop k) := by
        intro d h
        apply hstrip d
        rw [Walk.darts_drop] at h
        exact (List.drop_sublist _ _).subset h
      have hle : contactDist N ω (γ.getVert k) (vtx N j) ≤ (walkCost ω (γ.drop k) : ℝ) := by
        have h := ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 N ω _ hd)
        simpa only [ENNReal.coe_toReal, contactDist] using h
      have hcost := dirs_prefix_cost_le γ ω (hgeod.trans (contactDist_triangle hN ω hp hks hy)) hle
      have hupper := hchord N hN p l (hTT₂.trans hl) ω hreg R hR p (γ.getVert k)
        (by simpa using (show 0 ≤ R by linarith only [hT, hl, hR])) hk hp hks
        (by
          change |((γ.getVert k).2 0 : ℝ) - p.2 0| ≤ 2 * |((γ.getVert k).1 : ℝ) - p.1| at hs
          simpa only [Int.cast_sub] using hs)
      exact hcost.trans (hupper.trans (by
        have hR₀ : 0 ≤ R := by linarith only [hT, hl, hR]
        linarith only [mul_nonneg (show 0 ≤ A by positivity) (Real.rpow_nonneg hR₀ a)]))
  · intro N hN a₀ i j hs l hl hN' ω hreg₁ hreg₂ γ hp he z hz
    let p := vtx a₀ i
    let y := vtx (a₀ + N) j
    let s := ‖point y - point p‖
    have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    obtain ⟨hNs, hθ⟩ := dirs_endpoint_angle (a₀ := a₀) (F := F) hN ht₀ hL.le hα hβ hβα hs
    have hls : l ≤ s := by linarith only [hT, hl, hN', hNs]
    have hfree {u w : Vertex 1} (q : (latticeGraph 1).Walk u w) (hq : q.IsPath)
        (heq : walkCost ω q = passageTime ω u w) (hreg : RegAbove μ v θ aS C c₁ Cs N u l ω)
        (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
        (hs' : ‖point w - point u‖ = s)
        (hθ' : angle (σ • (point w - point u)) (pt2 1 t₀) ≤ F' * s ^ (-β))
        (z : Vertex 1) (hz : z ∈ q.support) (hzl : l ≤ ‖point z - point u‖) :
        angle (σ • (point z - point u)) (pt2 1 t₀) ≤ ‖point z - point u‖ ^ (-η) := by
      have htest := hloc N hN u l ((le_max_left _ _).trans hl) ω hreg
      have hzero {R : ℝ} (hR : l ≤ R) : ‖point u - point u‖ ≤ R := by
        simpa using (show 0 ≤ R by linarith only [hT, hl, hR])
      have hlen := (htest s hls u w (hzero hls) hs'.le).2.1 q hq heq
      have hpow := Real.rpow_le_rpow_of_exponent_le (hN₁.trans hNs) (show aS ≤ 1 by linarith)
      rw [Real.rpow_one] at hpow
      refine hwalk hN hl hreg q σ hσ (hs' ▸ hls) ?_ (hs'.symm ▸ hθ') ?_ z hz hzl
      · intro w hw
        rw [hs']
        exact (locTest_norm_support_le_length q hw).trans (hlen.trans (by
          rw [hs']
          have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ A by positivity)
          have hh' := mul_le_mul_of_nonneg_right (le_max_right M (2 * A)) (show 0 ≤ s by positivity)
          linarith only [hh, hh']))
      · intro k _ R hR hk _
        have hh := (passageTime_triangle ω u (q.getVert k) w).trans
          (add_le_add_right (passageTime_le_walkCost ω (q.drop k)) _)
        have hraw : (walkCost ω q : ℝ) ≤ (passageTime ω u (q.getVert k) : ℝ) +
            (walkCost ω (q.drop k) : ℝ) := by rw [heq]; exact_mod_cast hh
        have hc := dirs_prefix_cost_le q ω hraw (le_refl _)
        have hf := (abs_le.mp (htest R hR u (q.getVert k) (hzero hR) hk).1).2
        have hR₁ : 1 ≤ R := hT.trans (hl.trans hR)
        have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁ ha.le)
          (show 0 ≤ A by positivity)
        have hR₀ : 0 ≤ R := by linarith
        linarith only [hc, hf, hp, mul_nonneg (show 0 ≤ H by positivity) (Real.rpow_nonneg hR₀ a)]
    constructor
    · intro hz'
      simpa only [one_smul, one_mul] using hfree γ hp he hreg₁ 1 (Or.inl rfl) rfl
        (by simpa only [one_smul] using hθ) z hz hz'
    · intro hz'
      have he' : walkCost ω γ.reverse = passageTime ω y p := by
        rw [walkCost_reverse, passageTime_symm]
        exact he
      have hne (x y : Pt 1) : (-1 : ℝ) • (x - y) = y - x := by rw [neg_one_smul, neg_sub]
      have hs' : ‖point p - point y‖ = s := norm_sub_rev _ _
      have hh := hfree γ.reverse hp.reverse he' hreg₂ (-1) (Or.inr rfl) hs'
        (by rwa [hne]) z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz)
        ((norm_sub_rev _ _).le.trans' hz')
      rw [hne, norm_sub_rev (point z) (point y)] at hh
      simpa only [one_mul] using hh

end FPPLattice
