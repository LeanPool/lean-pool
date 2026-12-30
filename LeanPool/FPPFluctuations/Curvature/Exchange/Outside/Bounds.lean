/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Connect
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Estimates
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Scale
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Lattice.RegInputs.Scale
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The two comparisons with the original field outside the four prescribed rows (pl:4828–4840). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem outside_scaleW_le_linear (μ : PtNorm 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s → scaleW μ s t ≤ D * s := by
  obtain ⟨C, hC, hshift⟩ := reg_scaleR_shift μ
  have hR₁ : 0 < scaleR μ 1 0 := (FPPLattice.Provider.scaleR_spec μ one_pos 0).1
  let D := (C * (scaleR μ 1 0 + Real.sqrt (5 / 4))) ^ 2
  refine ⟨D, by dsimp [D]; positivity, fun t ht s hs => ?_⟩
  have hscale : scaleR μ 1 t ≤ C * (scaleR μ 1 0 + Real.sqrt (5 / 4)) := by
    have h := hshift 0 t (by norm_num) (ht.trans (by norm_num)) 1 le_rfl
    simp only [sub_zero, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt ht) _) hC.le)
  have hpos : 0 < scaleR μ s t := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1
  have h := (scaleR_le_sqrt_mul μ one_pos hs t).trans
    (mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _))
  have hh := pow_le_pow_left₀ hpos.le h 2
  rwa [div_one, mul_pow, Real.sq_sqrt (zero_le_one.trans hs), mul_comm s] at hh

private theorem outside_end_cut_times {r ε : ℝ} {L : ℕ} (hR : 0 < r) (o v₀ v₃ : Vertex 1)
    (b₀ b₃ : ℤ)
    (hface₀a : b₀ * L ≤ v₀.1) (hface₀b : v₀.1 ≤ (b₀ + 1) * L)
    (hface₃a : b₃ * L ≤ v₃.1) (hface₃b : v₃.1 ≤ (b₃ + 1) * L) :
    let U := scaledU o r
    (-2 ≤ U v₀) → U v₀ ≤ -2 + ε → 2 - ε ≤ U v₃ → U v₃ ≤ 2 →
    -2 ≤ U (cutSite L (b₀ + 1) 0) ∧ U (cutSite L (b₀ + 1) 0) ≤ -2 + (ε + (L : ℝ) / r) ∧
      2 - (ε + (L : ℝ) / r) ≤ U (cutSite L b₃ 0) ∧ U (cutSite L b₃ 0) ≤ 2 := by
  intro U ht₀a ht₀b ht₃a ht₃b
  have hface_time (j : ℤ) (v : Vertex 1) :
      U (cutSite L j 0) - U v = (↑(j * L : ℤ) - (v.1 : ℝ)) / r := by
    dsimp only [U, scaledU, cutSite, vtx]
    push_cast
    ring
  have hb₀lo : -2 ≤ U (cutSite L (b₀ + 1) 0) := by
    have hh : (v₀.1 : ℝ) ≤ (((b₀ + 1) * L : ℤ) : ℝ) := by exact_mod_cast hface₀b
    have := div_nonneg (sub_nonneg.mpr hh) hR.le
    rw [← hface_time] at this
    linarith only [this, ht₀a]
  have hb₀hi : U (cutSite L (b₀ + 1) 0) ≤ -2 + (ε + (L : ℝ) / r) := by
    have hh : (((b₀ + 1) * L : ℤ) : ℝ) ≤ (v₀.1 : ℝ) + L := by
      exact_mod_cast (show (b₀ + 1) * L ≤ v₀.1 + (L : ℤ) by
        rw [add_mul, one_mul]; exact add_le_add_left hface₀a _)
    have hh' : (↑((b₀ + 1) * L : ℤ) - (v₀.1 : ℝ)) / r ≤ (L : ℝ) / r :=
      div_le_div_of_nonneg_right (by linarith only [hh]) hR.le
    rw [← hface_time] at hh'
    linarith only [hh', ht₀b]
  have hb₃lo : 2 - (ε + (L : ℝ) / r) ≤ U (cutSite L b₃ 0) := by
    have hh : (v₃.1 : ℝ) ≤ ((b₃ * L : ℤ) : ℝ) + L := by
      exact_mod_cast (show v₃.1 ≤ b₃ * L + (L : ℤ) by
        rwa [add_mul, one_mul] at hface₃b)
    have hh' : -(L : ℝ) / r ≤ (↑(b₃ * L : ℤ) - (v₃.1 : ℝ)) / r :=
      div_le_div_of_nonneg_right (by linarith only [hh]) hR.le
    rw [← hface_time, neg_div] at hh'
    linarith only [hh', ht₃a]
  have hb₃hi : U (cutSite L b₃ 0) ≤ 2 := by
    have hh : ((b₃ * L : ℤ) : ℝ) ≤ (v₃.1 : ℝ) := by exact_mod_cast hface₃a
    have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hR.le
    rw [← hface_time] at this
    linarith only [this, ht₃b]
  exact ⟨hb₀lo, hb₀hi, hb₃lo, hb₃hi⟩

private theorem outside_prefix_gap {L d ρ r m : ℕ} (μ : PtNorm 1) (t D₁ D₀ ξ h A B : ℝ)
    (pe : LayerProblem) (oe : Site) (ze : RSample) (π : Cls → FullWalk L pe.m)
    (I J : Cls) (V₀ : FullWalk L pe.m)
    (hD₀ : D₁ ≤ D₀) (hξ' : ξ ≤ 1) (hhξ : h ≤ ξ) (hr₀ : 0 < (r : ℝ))
    (hρ : (r : ℝ) = (ρ : ℝ) * L) (hrc : (r : ℝ) = 8 * (m : ℝ) * L) (hm₀ : 0 < m)
    (hcenter : CenterBound μ t L d pe oe r D₁ ze)
    (hshares : RadiusSharesEdges μ t L 0 pe.m (problemInitPrice μ t pe)
      (problemFinalPrice μ t pe) ξ D₀ (1 / 16) 4 ρ (siteVertex L d oe) (primaryField ze))
    (hπ : IsApproachWitness μ t L d pe oe A B ze π)
    (hV₀mem : V₀.y₀ ∈ pe.grp J) (hπstarts : ∀ I, (π I).y₀ ∈ pe.grp I) :
    let φ := primaryField ze
    let U := scaledU (siteVertex L d oe) r
    let Y := scaledY μ t (siteVertex L d oe) r
    let Q := scaleR μ r t
    let c (a : ℤ) : ℤ := oe.1 + a * m
    (0 < Q) → (0 < scaleW μ r t) →
    (∀ V : FullWalk L pe.m, U (cutPoint L oe.1 V.walk) = 0) →
    (∀ I, |Y (cutPoint L oe.1 (π I).walk)| ≤ 1) →
    (∀ I, fullValue μ t L pe I φ (π I) ≤ levelMin μ t L pe I φ + (↑(h * Q) : EReal)) →
    (∀ x ∈ walkEdgeSet V₀.walk, c (-12) ≤ layerOf L x → x ∈ walkEdgeSet (π I).walk) →
    (∀ j : ℤ, c (-12) ≤ j → cutPoint L j V₀.walk = cutPoint L j (π I).walk) →
    (∀ j' (U : FullWalk L pe.m),
      pricedCost μ t L 0 pe.m (problemInitPrice μ t pe j') (problemFinalPrice μ t pe j')
        φ U.walk = fullValue μ t L pe (problemCls j') φ U) →
    (∀ j', layeredValue μ t L 0 pe.m (problemInitPrice μ t pe j')
      (problemFinalPrice μ t pe j') φ = levelMin μ t L pe (problemCls j') φ) →
    (levelMin μ t L pe J φ ≠ ⊥) → (levelMin μ t L pe J φ ≠ ⊤) →
    (0 ≤ sepRealValue μ t pe J φ V₀ - (levelMin μ t L pe J φ).toReal) →
    (if I = J then 0 else ξ) * Q ≤
      sepRealValue μ t pe J φ V₀ - (levelMin μ t L pe J φ).toReal := by
  intro φ U Y Q c hQ hT hu0 hπvis hπcost hV₀edges hV₀cut hprice hid hbot htop hlower₀
  split
  · simpa only [zero_mul] using hlower₀
  · rename_i hne
    let j' : Fin 2 := if J = .A then 0 else 1
    have hj' : problemCls j' = J := by cases J <;> simp [j', problemCls]
    have hcross : ∀ x ∈ walkEdgeSet V₀.walk, x ∈ walkEdgeSet (π J).walk →
        c (-10) ≤ layerOf L x → layerOf L x < c (-8) → False := by
      intro x hx₀ hxJ hxlo hxhi
      have hI := hV₀edges x hx₀ (le_trans (by dsimp [c]; omega) hxlo)
      have hmem {V : FullWalk L pe.m} (hx : x ∈ walkEdgeSet V.walk) :
          ∃ d ∈ V.walk.darts, d.edge = x.val := by
        simpa only [walkEdgeSet, mem_ofPred_eq, Walk.edges_eq_map_darts, List.mem_map] using hx
      obtain ⟨dI, hdI, heI⟩ := hmem hI
      obtain ⟨dJ, hdJ, heJ⟩ := hmem hxJ
      have hh : (oe.1 : ℤ) ≤ layerOf L x := by
        cases hIc : I <;> rw [hIc] at hdI hne <;> cases J
        · exact (hne rfl).elim
        · have hh := hπ.2 dI hdI dJ hdJ (heI.trans heJ.symm)
          exact (Subtype.ext heI : (⟨dI.edge, dI.edge_mem⟩ : Edge 1) = x) ▸ hh
        · have hh := hπ.2 dJ hdJ dI hdI (heJ.trans heI.symm)
          exact (Subtype.ext heJ : (⟨dJ.edge, dJ.edge_mem⟩ : Edge 1) = x) ▸ hh
        · exact (hne rfl).elim
      dsimp [c] at hxhi
      omega
    have hVcut : cutPoint L oe.1 V₀.walk = cutPoint L oe.1 (π I).walk :=
      hV₀cut _ (by dsimp [c]; omega)
    have hWtest : fullValue μ t L pe J φ (π J) ≤
        levelMin μ t L pe J φ + (↑(ξ * Q) : EReal) :=
      (hπcost J).trans (add_le_add_right
        (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hhξ hQ.le)) _)
    have hgap' := outside_gap_of_disjoint μ t pe oe ze j' V₀ (π J)
      hξ' hD₀ (hρ ▸ hr₀) (hρ ▸ hT) (hρ ▸ hQ.le) (hρ ▸ hcenter)
      (by intro V hV; rw [mem_insert_iff, mem_singleton_iff] at hV
          rcases hV with rfl | rfl
          · exact hρ ▸ ⟨by change |U _| ≤ _; rw [hu0]; norm_num, hVcut ▸ hπvis I⟩
          · exact hρ ▸ ⟨by change |U _| ≤ _; rw [hu0]; norm_num, hπvis J⟩)
      (hprice j') (hid j') (by simpa only [hj'] using And.intro hV₀mem (hπstarts J))
      (by rw [hj', ← hρ]; exact hWtest) hshares
      (a := c (-10)) (b := c (-8)) (by
        simp only [siteVertex, cutSite, vtx, c]
        push_cast
        rw [← hρ, hrc]
        nlinarith only [show 0 ≤ (m : ℝ) * L by positivity])
      (by
        simp only [siteVertex, cutSite, vtx, c]
        push_cast
        rw [← hρ, hrc]
        nlinarith only [show 0 ≤ (m : ℝ) * L by positivity])
      (by
        dsimp only [c]
        push_cast
        rw [← hρ, hrc]
        nlinarith only [show 0 ≤ (m : ℝ) * L by positivity]) hcross
    rw [hj', ← hρ, sep_fullValue_coe _ _ _ _ _ _ hV₀mem,
      ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hgap'
    linarith only [hgap']

private theorem outside_grid_coordinates {L m : ℕ} {r : ℝ} (o : Site) (d : ℕ)
    (hL : 0 < (L : ℝ)) (hr : 0 < r) (hrc : r = 8 * (m : ℝ) * L) :
    let c (a : ℤ) : ℤ := o.1 + a * m
    let U := scaledU (siteVertex L d o) r
    (∀ j y : ℤ, U (cutSite L j y) = (↑(j - o.1 : ℤ) * L) / r) ∧
    (∀ a : ℤ, scaledCut L r o ((a : ℝ) / 8) = c a) ∧
    (∀ a y : ℤ, U (cutSite L (c a) y) = (a : ℝ) / 8) ∧
    (∀ {a b : ℤ}, U (cutSite L a 0) ≤ U (cutSite L b 0) → a ≤ b) ∧
    (∀ a b y w : ℤ, U (cutSite L b w) - U (cutSite L a y) = (↑(b - a : ℤ) * L) / r) := by
  intro c U
  have hUcut (j y : ℤ) : U (cutSite L j y) = (↑(j - o.1 : ℤ) * L) / r :=
    sep_scaledU_cutSite o r j y
  refine ⟨hUcut, ?_, ?_, ?_, ?_⟩
  · intro a
    have htmp : (a : ℝ) / 8 * r / L = ((a * (m : ℤ) : ℤ) : ℝ) := by
      rw [hrc]
      push_cast
      field_simp
    simp only [scaledCut, htmp, Int.floor_intCast, c]
  · intro a y
    rw [hUcut]
    dsimp only [c]
    rw [add_sub_cancel_left, hrc]
    push_cast
    have hm : (m : ℝ) ≠ 0 := by
      intro hm
      rw [hm, mul_zero, zero_mul] at hrc
      exact hr.ne' hrc
    field_simp
  · intro a b hab
    simp only [hUcut, div_le_div_iff_of_pos_right hr] at hab
    have hh := le_of_mul_le_mul_right hab hL
    simpa only [Int.cast_le, sub_le_sub_iff_right] using hh
  · intro a b y w
    rw [hUcut, hUcut]
    push_cast
    ring

private theorem outside_cut_intervals (U : ℤ → ℝ) (c : ℤ → ℤ) {b₀ b₃ : ℤ} {τ B : ℝ}
    (htime : ∀ a, U (c a) = (a : ℝ) / 8) (hmono : ∀ {a b}, U a ≤ U b → a ≤ b)
    (hτ : 0 ≤ τ) (hsmall : τ ≤ 1 / 8) (hB : 8 ≤ B)
    (h₀ : -2 ≤ U b₀) (h₁ : U b₀ ≤ -2 + τ) (h₂ : 2 - τ ≤ U b₃) (h₃ : U b₃ ≤ 2) :
    c (-16) ≤ b₀ ∧ b₀ ≤ c (-12) ∧ c 12 ≤ b₃ ∧ b₃ ≤ c 16 ∧
    |U b₀| ≤ 8 ∧ |U b₃| ≤ 8 ∧ |U b₀ - U (c (-16))| ≤ τ ∧ |U b₃ - U (c 16)| ≤ τ ∧
    1 / B ≤ U (c (-12)) - U b₀ ∧ 1 / B ≤ U b₃ - U (c 12) := by
  have hB_inv : B⁻¹ ≤ 1 / 8 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hB
  refine ⟨hmono ?_, hmono ?_, hmono ?_, hmono ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htime]
    norm_num
    exact h₀
  · rw [htime]
    norm_num
    linarith only [h₁, hsmall]
  · rw [htime]
    norm_num
    linarith only [h₂, hsmall]
  · rw [htime]
    norm_num
    exact h₃
  · exact abs_le.mpr ⟨by linarith only [h₀], by linarith only [h₁, hsmall]⟩
  · exact abs_le.mpr ⟨by linarith only [h₂, hsmall], by linarith only [h₃]⟩
  · rw [htime]
    norm_num
    exact abs_le.mpr ⟨by linarith only [h₀, hτ], by linarith only [h₁]⟩
  · rw [htime]
    norm_num
    exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₃, hτ]⟩
  · rw [htime, one_div]
    norm_num
    linarith only [hB_inv, h₁, hsmall]
  · rw [htime, one_div]
    norm_num
    linarith only [hB_inv, h₂, hsmall]

private theorem outside_site_interior (μ : PtNorm 1) (t h₀ : ℝ) {k r : ℕ}
    (hL₁ : (1 : ℝ) ≤ (k ^ 19 : ℕ))
    (pr : LayerProblem) (o ō : Site) (e : Bool)
    (ho : o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m)
    (hō : ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k))
    (hsites : ∀ m d o, o ∈ siteSet h₀ (k ^ 20) (k ^ 19) d m →
      8 * (r : ℝ) ≤ (o.1 : ℝ) * (k : ℝ) ^ 19 ∧
        (o.1 : ℝ) * (k : ℝ) ^ 19 + 8 * (r : ℝ) ≤ (m : ℝ) * (k : ℝ) ^ 19) :
    let L : ℕ := k ^ 19
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let oe := pairSite o ō e
    (8 * (r : ℝ) ≤ (oe.1 : ℝ) * L ∧ (oe.1 : ℝ) * L + 8 * r ≤ (pe.m : ℝ) * L) ∧
      oe.1 ≤ pe.m := by
  intro L pe oe
  let d := respShift μ k t
  have hsite₁ : 8 * (r : ℝ) ≤ (oe.1 : ℝ) * L ∧
      (oe.1 : ℝ) * L + 8 * (r : ℝ) ≤ (pe.m : ℝ) * L := by
    cases e
    · simpa only [oe, pe, pairSite, pairProblem, Bool.false_eq_true, ite_false, L, Nat.cast_pow]
        using hsites pr.m d o ho
    · simpa only [oe, pe, pairSite, pairProblem, ite_true, refProblem, L, Nat.cast_pow]
        using hsites (respLayers (h₀ / 100) k) d ō hō
  have hoe : oe.1 ≤ pe.m := by
    apply_mod_cast (show (oe.1 : ℝ) ≤ pe.m from ?_)
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    exact le_of_mul_le_mul_right (by linarith only [hsite₁.2, hr]) (zero_lt_one.trans_le hL₁)
  exact ⟨hsite₁, hoe⟩

private theorem outside_smallness {h ε Lr η K : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (hLr : Lr ≤ h) (hhη : h ≤ η) (hεη : ε ≤ η) (hη : η ≤ 1 / 128)
    (hK : 0 ≤ K) (hpow : K * (3 * η) ^ (1 / 20 : ℝ) ≤ 1 / 2)
    (hLr₀ : 0 ≤ Lr) :
    let s := h + ε + Lr
    0 < s ∧ s ≤ 1 ∧ K * s ^ (1 / 20 : ℝ) ≤ 1 / 2 ∧ ε + Lr ≤ 1 / 8 := by
  intro s
  have hs : 0 < s := by dsimp [s]; positivity
  have hsize : s ≤ 3 * η := by dsimp [s]; linarith only [hLr, hhη, hεη]
  exact ⟨hs, by linarith only [hsize, hη],
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hsize (by norm_num)) hK).trans hpow,
    by dsimp [s] at hsize; linarith only [hsize, hη, hh]⟩

private theorem outside_quarter_length {L r : ℝ} (hr : 0 < r) (hL : L / r ≤ 1 / 128) :
    L ≤ r / 4 := by
  have h := (div_le_iff₀ hr).mp (hL.trans (by norm_num : (1 / 128 : ℝ) ≤ 1 / 4))
  linarith only [h]

private theorem outside_small_powers {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    s ≤ s ^ (1 / 20 : ℝ) ∧ s ^ (1 / 20 : ℝ) ≤ s ^ (1 / 400 : ℝ) := by
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num)⟩
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num : (1 / 20 : ℝ) ≤ 1)

private theorem outside_witness_traces (μ : PtNorm 1) (t : ℝ) {L d : ℕ} {r h ρQ ρW : ℝ}
    (pe : LayerProblem) (oe : Site) (ze : RSample) (π : Cls → FullWalk L pe.m)
    (hoe : oe.1 ≤ pe.m) (hL : 1 ≤ L) (hh : h ≤ 1)
    (hQ : 0 ≤ scaleR μ r t) (hT : 0 < scaleW μ r t)
    (hsmallQ : ρQ ≤ h * scaleR μ r t) (hsmallW : ρW ≤ h * scaleW μ r t)
    (hπ : IsApproachWitness μ t L d pe oe ρQ ρW ze π)
    (hM : ∀ I, levelMin μ t L pe I (primaryField ze) ≠ ⊥ ∧
      levelMin μ t L pe I (primaryField ze) ≠ ⊤) :
    let φ := primaryField ze
    let Q := scaleR μ r t
    let δ := h * Q
    let O := siteVertex L d oe
    let U := scaledU O r
    let Y := scaledY μ t O r
    (∀ V : FullWalk L pe.m, U (cutPoint L oe.1 V.walk) = 0) ∧
    (∀ I, |Y (cutPoint L oe.1 (π I).walk)| ≤ 1) ∧
    (∀ I, fullValue μ t L pe I φ (π I) ≤ levelMin μ t L pe I φ + (δ : EReal)) ∧
    (∀ I, fullValue μ t L pe I φ (π I) ≤ levelMin μ t L pe I φ + (Q : EReal)) ∧
    (∀ I, (π I).y₀ ∈ pe.grp I) ∧
    (∀ I, sepRealValue μ t pe I φ (π I) - (levelMin μ t L pe I φ).toReal ≤ δ) := by
  intro φ Q δ O U Y
  have hu0 (V : FullWalk L pe.m) : U (cutPoint L oe.1 V.walk) = 0 := by
    dsimp only [U, O]
    rw [sep_cutPoint_eq hL V (Int.natCast_nonneg _) (by exact_mod_cast hoe), sep_scaledU_cutSite]
    simp
  have hπvis (I : Cls) : |Y (cutPoint L oe.1 (π I).walk)| ≤ 1 :=
    (sep_center_height μ t oe hT ((hπ.1 I).2.trans hsmallW)).trans hh
  have hπcost (I : Cls) : fullValue μ t L pe I φ (π I) ≤ levelMin μ t L pe I φ + (δ : EReal) :=
    (hπ.1 I).1.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hsmallQ) _)
  have hπcost₁ (I : Cls) : fullValue μ t L pe I φ (π I) ≤ levelMin μ t L pe I φ + (Q : EReal) :=
    (hπcost I).trans (add_le_add_right
      (EReal.coe_le_coe_iff.mpr (mul_le_of_le_one_left hQ hh)) _)
  have hπstarts (I : Cls) : (π I).y₀ ∈ pe.grp I :=
    sep_start_mem_of_slack μ t pe I φ (π I) δ (hM I).2 (hπcost I)
  have hπreal (I : Cls) :=
    ((sep_real_slack hL μ t pe I φ (π I) (hπstarts I) (hM I).1 (hM I).2).2 δ).mp (hπcost I)
  exact ⟨hu0, hπvis, hπcost, hπcost₁, hπstarts, hπreal⟩

private theorem outside_witness_cut_height (μ : PtNorm 1) (t : ℝ) {L d : ℕ}
    {pe : LayerProblem} {oe : Site} {r D : ℝ} (hL : 1 ≤ L) (V : FullWalk L pe.m) {a : ℤ}
    (ha : 0 ≤ a ∧ a ≤ pe.m) :
    let U := scaledU (siteVertex L d oe) r
    let Y := scaledY μ t (siteVertex L d oe) r
    (∀ a y : ℤ, U (cutSite L a y) = (↑(a - oe.1 : ℤ) * L) / r) →
    (∀ i : ℕ, i ≤ V.walk.length → |U (V.walk.getVert i)| ≤ 8 → |Y (V.walk.getVert i)| ≤ D) →
    |U (cutSite L a 0)| ≤ 8 → |Y (cutSite L a (walkCutHeight L a V.walk))| ≤ D := by
  intro U Y hUcut hbound htime
  have hcut := sep_cutPoint_eq hL V ha.1 ha.2
  rw [← hcut]
  exact hbound _ (sep_cutIndex_le_length _ _) (by
    change |U (cutPoint L a V.walk)| ≤ _
    rw [hcut, hUcut]
    simpa only [hUcut] using htime)

private theorem outside_witness_end_height (μ : PtNorm 1) (t : ℝ) {L d : ℕ}
    {pe : LayerProblem} {oe : Site} {r D : ℝ} {a b : ℤ}
    (hL : 1 ≤ L) (V : FullWalk L pe.m) (hab : a = b) (hb : 0 ≤ b ∧ b ≤ pe.m) :
    let Y := scaledY μ t (siteVertex L d oe) r
    |Y (cutSite L b (walkCutHeight L b V.walk))| ≤ D →
      |Y (cutPoint L a V.walk)| ≤ D := by
  intro Y h
  rwa [hab, sep_cutPoint_eq hL V hb.1 hb.2]

private theorem outside_witness_grid (μ : PtNorm 1) (t : ℝ) {L d m : ℕ} {r D₁ : ℝ}
    (pe : LayerProblem) (oe : Site) (π : Cls → FullWalk L pe.m) (I : Cls)
    (hL : 1 ≤ L) (hL₁ : (1 : ℝ) ≤ L) (hr₀ : 0 < r) (hrc : r = 8 * (m : ℝ) * L)
    (hsite₁ : 8 * r ≤ (oe.1 : ℝ) * L ∧ (oe.1 : ℝ) * L + 8 * r ≤ (pe.m : ℝ) * L) :
    let c (a : ℤ) : ℤ := oe.1 + a * m
    let U := scaledU (siteVertex L d oe) r
    let Y := scaledY μ t (siteVertex L d oe) r
    (∀ I i, i ≤ (π I).walk.length → |U ((π I).walk.getVert i)| ≤ 8 →
      |Y ((π I).walk.getVert i)| ≤ D₁) →
    (∀ j y : ℤ, U (cutSite L j y) = (↑(j - oe.1 : ℤ) * L) / r) ∧
    (∀ a y : ℤ, U (cutSite L (c a) y) = (a : ℝ) / 8) ∧
    (∀ {a b : ℤ}, U (cutSite L a 0) ≤ U (cutSite L b 0) → a ≤ b) ∧
    (∀ a b y w : ℤ, U (cutSite L b w) - U (cutSite L a y) = (↑(b - a : ℤ) * L) / r) ∧
    (∀ j : ℤ, |(↑(j - oe.1 : ℤ) : ℝ) * L / r| ≤ 8 → 0 ≤ j ∧ j ≤ pe.m) ∧
    (∀ a : ℤ, |(a : ℝ) / 8| ≤ 8 → 0 ≤ c a ∧ c a ≤ pe.m) ∧
    (∀ (I : Cls) (a : ℤ), 0 ≤ a ∧ a ≤ pe.m →
      cutPoint L a (π I).walk = cutSite L a (walkCutHeight L a (π I).walk)) ∧
    (∀ (I : Cls) (a : ℤ), 0 ≤ a ∧ a ≤ pe.m → |U (cutSite L a 0)| ≤ 8 →
      |Y (cutSite L a (walkCutHeight L a (π I).walk))| ≤ D₁) ∧
    scaledCut L r oe (-2) = c (-16) ∧ scaledCut L r oe 2 = c 16 ∧
    |witY μ t L d pe oe r π I (scaledCut L r oe (-2))| ≤ D₁ ∧
    |witY μ t L d pe oe r π .A (scaledCut L r oe 2)| ≤ D₁ := by
  intro c U Y hπbounds
  obtain ⟨hUcut, hcut, htime, hcut_mono, hUdist⟩ :
      (∀ j y : ℤ, U (cutSite L j y) = (↑(j - oe.1 : ℤ) * L) / r) ∧
      (∀ a : ℤ, scaledCut L r oe ((a : ℝ) / 8) = c a) ∧
      (∀ a y : ℤ, U (cutSite L (c a) y) = (a : ℝ) / 8) ∧
      (∀ {a b : ℤ}, U (cutSite L a 0) ≤ U (cutSite L b 0) → a ≤ b) ∧
      (∀ a b y w : ℤ, U (cutSite L b w) - U (cutSite L a y) = (↑(b - a : ℤ) * L) / r) :=
    outside_grid_coordinates oe d (zero_lt_one.trans_le hL₁) hr₀ hrc
  have hcut_mem (j : ℤ) (hj : |(↑(j - oe.1 : ℤ) : ℝ) * L / r| ≤ 8) : 0 ≤ j ∧ j ≤ pe.m :=
    sep_cut_in_problem hL oe hr₀ hsite₁.1 hsite₁.2 hj
  have hca (a : ℤ) (ha : |(a : ℝ) / 8| ≤ 8) : 0 ≤ c a ∧ c a ≤ pe.m :=
    hcut_mem (c a) (by rwa [← hUcut (c a) 0, htime])
  have hπcut (I : Cls) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ pe.m) :
      cutPoint L a (π I).walk = cutSite L a (walkCutHeight L a (π I).walk) :=
    sep_cutPoint_eq hL (π I) ha.1 ha.2
  have hYcut (I : Cls) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ pe.m) (htime : |U (cutSite L a 0)| ≤ 8) :=
    outside_witness_cut_height μ t hL (π I) ha hUcut (hπbounds I) htime
  have haEq : scaledCut L r oe (-2) = c (-16) := by convert hcut (-16) using 2; norm_num
  have hcEq : scaledCut L r oe 2 = c 16 := by convert hcut 16 using 2; norm_num
  have hYa : |witY μ t L d pe oe r π I (scaledCut L r oe (-2))| ≤ D₁ :=
    outside_witness_end_height μ t hL (π I) haEq (hca (-16) (by norm_num))
      (hYcut _ _ (hca (-16) (by norm_num)) (by rw [htime]; norm_num))
  have hYc : |witY μ t L d pe oe r π .A (scaledCut L r oe 2)| ≤ D₁ :=
    outside_witness_end_height μ t hL (π .A) hcEq (hca 16 (by norm_num))
      (hYcut _ _ (hca 16 (by norm_num)) (by rw [htime]; norm_num))
  exact ⟨hUcut, htime, hcut_mono, hUdist, hcut_mem, hca, hπcut, hYcut, haEq, hcEq, hYa, hYc⟩

private theorem outside_respLayers_le {k : ℕ} (hk : 1 ≤ k) {ζ : ℝ} (hζ : ζ ≤ 1 / 100) :
    respLayers ζ k ≤ k ^ 20 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hkR
  unfold respLayers
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul hkpos.le,
    ← Real.rpow_natCast (k : ℝ) 19, ← Real.rpow_sub hkpos]
  apply Real.rpow_le_rpow_of_exponent_le hkR
  norm_num
  linarith

private theorem outside_site_envelope (μ : PtNorm 1) (t h₀ : ℝ) {k r : ℕ}
    (pr : LayerProblem) (o ō : Site) (e : Bool) (hk₂ : 2 ≤ k) (hh₀ : 0 < h₀)
    (hh₀' : h₀ < 1 / 10000) (hr : r ∈ markRadii h₀ k)
    (hm₂ : pr.m < 2 * respLayers (h₀ / 100) k)
    (ho : o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m)
    (hō : ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)) :
    let L : ℕ := k ^ 19
    let n : ℝ := (k : ℝ) ^ 20
    let d := respShift μ k t
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let oe := pairSite o ō e
    let O := siteVertex L d oe
    oe.1 ≤ pe.m → 2 ≤ n ∧ (r : ℝ) ≤ n ∧
      |(O.1 : ℝ)| ≤ 2 * n ^ 2 ∧ |(O.2 0 : ℝ)| ≤ n ^ 3 / 2 := by
  intro L n d pe oe O hoe
  have hn₂ : 2 ≤ n := by
    dsimp [n]
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
    exact hkR.trans (le_self_pow₀ (by linarith only [hkR]) (by decide : 20 ≠ 0))
  have hL_n : (L : ℝ) ≤ n := by
    dsimp [L, n]
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (by decide)
  have hr_n : (r : ℝ) ≤ n := by
    obtain ⟨_, _, _, _, hupper⟩ := (mem_markRadii_iff h₀ k r).mp hr
    exact hupper.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hn₂])
      (by linarith only [hh₀] : 1 - h₀ / 8 ≤ 1)).trans_eq (Real.rpow_one _))
  have hm_bound : pe.m ≤ 2 * k ^ 20 := by
    have hh := outside_respLayers_le (show 1 ≤ k by omega) (by linarith only [hh₀'] :
      h₀ / 100 ≤ 1 / 100)
    cases e
    · exact hm₂.le.trans (Nat.mul_le_mul_left 2 hh)
    · exact hh.trans (by omega)
  have ho_height : |(O.2 0 : ℝ)| ≤ n ^ 3 / 2 := by
    cases e
    · simpa only [O, oe, pairSite, Bool.false_eq_true, ite_false, siteVertex, cutSite, vtx,
        Int.cast_mul, Int.cast_natCast, Nat.cast_pow, n] using (Finset.mem_filter.mp ho).2.2.2
    · simpa only [O, oe, pairSite, ite_true, siteVertex, cutSite, vtx,
        Int.cast_mul, Int.cast_natCast, Nat.cast_pow, n] using (Finset.mem_filter.mp hō).2.2.2
  have ho_col : |(O.1 : ℝ)| ≤ 2 * n ^ 2 := by
    have hmo : (oe.1 : ℝ) ≤ 2 * n := by dsimp [n]; exact_mod_cast hoe.trans hm_bound
    simp only [O, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast, abs_of_nonneg (by
      positivity :
      0 ≤ (oe.1 : ℝ) * L)]
    nlinarith only [mul_le_mul hmo hL_n (by positivity : 0 ≤ (L : ℝ)) (by positivity : 0 ≤ 2 * n)]
  exact ⟨hn₂, hr_n, ho_col, ho_height⟩

private theorem outside_end_abs {u v ε : ℝ} (hε : ε ≤ 1 / 8)
    (h₀ : -2 ≤ u) (h₁ : u ≤ -2 + ε) (h₂ : 2 - ε ≤ v) (h₃ : v ≤ 2) :
    |u| ≤ 2 ∧ |v| ≤ 2 := by
  exact ⟨abs_le.mpr ⟨h₀, by linarith only [h₁, hε]⟩,
    abs_le.mpr ⟨by linarith only [h₂, hε], h₃⟩⟩

private theorem outside_height_close {a b D : ℝ} (hab : |a - b| ≤ 1) (hb : |b| ≤ D) :
    |a| ≤ D + 1 := by
  have h := abs_sub_le a b 0
  rw [sub_zero, sub_zero] at h
  exact h.trans ((add_le_add hab hb).trans_eq (add_comm _ _))

private theorem outside_endpoints_fit {D K ε s u u₀ u₃ y₀ y₃ z₀ z₃ : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hDK : D + 2 ≤ K) (hεs : ε ≤ s) (hsu : s ≤ u)
    (hKu : K * u ≤ 1 / 2) (hεsmall : ε ≤ 1 / 8)
    (ht₀a : -2 ≤ u₀) (ht₀b : u₀ ≤ -2 + ε) (ht₃a : 2 - ε ≤ u₃) (ht₃b : u₃ ≤ 2)
    (hy₀ : |y₀ - z₀| ≤ (D + 2) * ε) (hy₃ : |y₃ - z₃| ≤ (D + 2) * ε)
    (hz₀ : |z₀| ≤ D) (hz₃ : |z₃| ≤ D) :
    |u₀| ≤ 2 ∧ |u₃| ≤ 2 ∧ |y₀| ≤ D + 1 ∧ |y₃| ≤ D + 1 := by
  have hsmall : (D + 2) * ε ≤ 1 :=
    (mul_le_mul hDK (hεs.trans hsu) hε hK).trans (hKu.trans (by norm_num))
  obtain ⟨hu₀, hu₃⟩ := outside_end_abs hεsmall ht₀a ht₀b ht₃a ht₃b
  exact ⟨hu₀, hu₃, outside_height_close (hy₀.trans hsmall) hz₀,
    outside_height_close (hy₃.trans hsmall) hz₃⟩

private theorem outside_location_bound (μ : PtNorm 1) (t r n D₁ DW : ℝ) (O v : Vertex 1)
    (ht : |t| ≤ 1) (hr : 0 < r) (hT : 0 < scaleW μ r t) (hn : 2 ≤ n) (hrn : r ≤ n)
    (hDW : 0 ≤ DW) (hD₁ : 1 ≤ D₁) (hwidth : scaleW μ r t ≤ DW * r)
    (hsize : 4 + (D₁ + 2) * DW ≤ n)
    (hoCol : |(O.1 : ℝ)| ≤ 2 * n ^ 2) (hoHeight : |(O.2 0 : ℝ)| ≤ n ^ 3 / 2)
    (hU : |scaledU O r v| ≤ 2) (hY : |scaledY μ t O r v| ≤ D₁ + 1) :
    |(v.1 : ℝ)| ≤ n ^ 4 ∧ |(v.2 0 : ℝ)| ≤ n ^ 4 := by
  have hU' : |(v.1 : ℝ) - O.1| ≤ 2 * r := by
    simpa only [scaledU, Int.cast_sub, abs_div, abs_of_pos hr, div_le_iff₀ hr] using hU
  have hY' : |(v.2 0 : ℝ) - O.2 0 - t * ((v.1 : ℝ) - O.1)| ≤ (D₁ + 1) * scaleW μ r t := by
    simpa only [scaledY, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
      sub_zero, abs_div, abs_of_pos hT, div_le_iff₀ hT] using hY
  have hpart : |t * ((v.1 : ℝ) - O.1)| ≤ 2 * r := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ht hU' (abs_nonneg _) zero_le_one
  have hTn := hwidth.trans (mul_le_mul_of_nonneg_left hrn hDW)
  have hn0 : 0 ≤ n := by linarith
  have hnn : 2 * n ≤ n ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hn hn0]
  have hn4 : 4 * n ^ 2 ≤ n ^ 4 := by
    have hh : 4 ≤ n ^ 2 := by linarith only [hnn, hn]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg n)]
  have hn3 : 2 * n ^ 3 ≤ n ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hn0 3)]
  constructor
  · have hh := abs_sub_le (v.1 : ℝ) (O.1 : ℝ) 0
    simp only [sub_zero] at hh
    linarith only [hh, hU', hoCol, hrn, hnn, hn4, sq_nonneg n]
  · have hΔ := abs_sub_le ((v.2 0 : ℝ) - O.2 0) (t * ((v.1 : ℝ) - O.1)) 0
    have hv := abs_sub_le (v.2 0 : ℝ) (O.2 0 : ℝ) 0
    simp only [sub_zero] at hΔ hv
    have hheight : (D₁ + 1) * scaleW μ r t + 2 * r ≤ n ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hTn (show 0 ≤ D₁ + 1 by linarith)
      nlinarith only [hh, hrn, mul_le_mul_of_nonneg_right hsize hn0, mul_nonneg hDW hn0, hn0]
    linarith only [hΔ, hv, hY', hpart, hheight, hoHeight, hn3, hn4, pow_nonneg hn0 3]

private theorem outside_reducedCost_copy (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u = u') (hv : v = v') :
    reducedCost μ t (deriv (slopeCost μ) t) ω (p.copy hu hv) =
      reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  subst u'
  subst v'
  rfl

private theorem outside_layer_end_patches (μ : PtNorm 1) (t : ℝ) (φ : Config 1)
    {L : ℕ} {R ρQ ρW δ : ℝ} (hends : LayerEndsAt μ t L R ρQ ρW φ)
    (v₀ v₃ : Vertex 1) (b₀' b₃' : ℤ)
    (hloc₀ : |(v₀.1 : ℝ)| ≤ R ∧ |(v₀.2 0 : ℝ)| ≤ R)
    (hloc₃ : |(v₃.1 : ℝ)| ≤ R ∧ |(v₃.2 0 : ℝ)| ≤ R)
    (hface₀a : b₀' * L ≤ v₀.1) (hface₀b : v₀.1 ≤ (b₀' + 1) * L)
    (hface₃a : b₃' * L ≤ v₃.1) (hface₃b : v₃.1 ≤ (b₃' + 1) * L)
    (hsmallQ : ρQ ≤ δ)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    let y (j : ℤ) (v : Vertex 1) := round ((v.2 0 : ℝ) + t * (((j * L : ℤ) : ℝ) - v.1))
    let b₀c := b₀' + 1
    let b₃c := b₃'
    ∃ (p₀ : (latticeGraph 1).Walk v₀ (cutSite L b₀c (y b₀c v₀))),
      IsLayeredWalk L b₀' b₀c p₀ ∧ kernelCost μ t φ p₀ ≤ δ ∧
      ∃ (p₃ : (latticeGraph 1).Walk (cutSite L b₃c (y b₃c v₃)) v₃),
        IsLayeredWalk L b₃c (b₃c + 1) p₃ ∧ kernelCost μ t φ p₃ ≤ δ := by
  intro y b₀c b₃c
  obtain ⟨p₀, hp₀, hp₀cost, _⟩ := (hends b₀' v₀ hloc₀.1 hloc₀.2 hface₀a hface₀b).2
  obtain ⟨p₃, hp₃, hp₃cost, _⟩ := (hends b₃' v₃ hloc₃.1 hloc₃.2 hface₃a hface₃b).1
  have hp₀coord :
      round ((v₀.2 0 : ℝ) + t * (((b₀' : ℝ) + 1) * L - v₀.1)) = y b₀c v₀ := by
    dsimp only [y, b₀c]
    congr 1
    push_cast
    ring
  have hp₃coord : round ((v₃.2 0 : ℝ) - t * (v₃.1 - b₃' * L)) = y b₃c v₃ := by
    dsimp only [y, b₃c]
    congr 1
    push_cast
    ring
  let p₀' := p₀.copy rfl (by rw [hp₀coord])
  let p₃' := p₃.copy (by rw [hp₃coord]) rfl
  have hp₀' : IsLayeredWalk L b₀' b₀c p₀' := by
    simpa only [p₀', IsLayeredWalk, Walk.darts_copy] using hp₀
  have hp₃' : IsLayeredWalk L b₃c (b₃c + 1) p₃' := by
    simpa only [p₃', IsLayeredWalk, Walk.darts_copy] using hp₃
  have hpc₀ : kernelCost μ t φ p₀' ≤ δ := by
    rw [sep_kernelCost_eq_reducedCost _ _ _ _ htangent]
    dsimp only [p₀']
    rw [outside_reducedCost_copy]
    exact hp₀cost.trans hsmallQ
  have hpc₃ : kernelCost μ t φ p₃' ≤ δ := by
    rw [sep_kernelCost_eq_reducedCost _ _ _ _ htangent]
    dsimp only [p₃']
    rw [outside_reducedCost_copy]
    exact hp₃cost.trans hsmallQ
  exact ⟨p₀', hp₀', hpc₀, p₃', hp₃', hpc₃⟩

private theorem outside_rounding_margin (μ : PtNorm 1) (t : ℝ) {r L h cg : ℝ}
    (hr₀ : 0 < r) (hL : 0 ≤ L) (hLr : L ≤ r) (hh : 0 < h) (hcg : 0 < cg)
    (hT : 0 < scaleW μ r t) (hlow : cg * r ^ (1 / 4 : ℝ) ≤ scaleR μ r t)
    (hbig : 1 / (2 * h * cg ^ 2) ≤ L ^ (1 / 2 : ℝ)) :
    (1 / 2) / scaleW μ r t ≤ h := by
  let T := scaleW μ r t
  have hWlow : cg ^ 2 * (r : ℝ) ^ (1 / 2 : ℝ) ≤ T := by
    change cg ^ 2 * (r : ℝ) ^ (1 / 2 : ℝ) ≤ scaleR μ r t ^ 2
    have he : (((r : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ)) = (r : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le]
      norm_num
    simpa only [mul_pow, he] using pow_le_pow_left₀ (by positivity) hlow 2
  have hcmp : 1 / (2 * h * cg ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) :=
    hbig.trans (Real.rpow_le_rpow hL hLr (by norm_num))
  have hcalc := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 2 * h * cg ^ 2 by positivity)
  rw [mul_one_div_cancel (by positivity : 2 * h * cg ^ 2 ≠ 0)] at hcalc
  apply (div_le_iff₀ hT).2
  nlinarith only [hcalc, mul_le_mul_of_nonneg_left hWlow hh.le]

private theorem outside_scale_schedule (μ : PtNorm 1) (h₀ B h cg Cpl Bpl D₁ DW : ℝ)
    (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (hB : 0 < B) (hh : 0 < h)
    (hcg : 0 < cg) (hCpl : 0 < Cpl)
    (hg : ∀ t : ℝ, |t| ≤ 1 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      cg * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
      cg * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    ∃ ks : ℕ, ∀ k ≥ ks, ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      let L : ℕ := k ^ 19
      let n : ℝ := (k : ℝ) ^ 20
      let Q := scaleR μ r t
      let T := scaleW μ r t
      2 ≤ k ∧ 1 ≤ L ∧ 4 + (D₁ + 2) * DW ≤ n ∧ (k : ℝ) ^ 19 ≤ r ∧
      (L : ℝ) / r ≤ h ∧ (1 : ℝ) ≤ r ∧ (0 : ℝ) < r ∧
      r ≤ (4 * n ^ (101 / 100 : ℝ)) / (2 * B) ∧
      (∀ (m d : ℕ) (o : Site), o ∈ siteSet h₀ (k ^ 20) L d m →
        8 * r ≤ (o.1 : ℝ) * ((k : ℝ) ^ 19) ∧
        (o.1 : ℝ) * ((k : ℝ) ^ 19) + 8 * r ≤ (m : ℝ) * ((k : ℝ) ^ 19)) ∧
      0 < Q ∧ 0 < T ∧ Cpl * Real.log n ^ Bpl * scaleR μ L t ≤ h * Q ∧
      Cpl * Real.log n ^ Bpl * scaleW μ L t ≤ h * T ∧ (1 / 2) / T ≤ h ∧
      (∀ j : ℕ, (r : ℝ) = ((2 ^ j : ℕ) : ℝ) * L →
        ∃ m : ℕ, 0 < m ∧ (r : ℝ) = 2 * ((4 * m : ℕ) : ℝ) * L) := by
  obtain ⟨kg, hpoly⟩ := eventually_atTop.1
    (sep_mark_polylog μ h₀ Cpl Bpl h cg hh₀ hh₀' hCpl hh hcg hg)
  obtain ⟨kw, hwindow⟩ := eventually_atTop.1 (sep_mark_window h₀ B h hh₀ hh₀' hB hh)
  obtain ⟨kd, hdvd⟩ := pow_dvd_of_mem_markRadii h₀ hh₀ hh₀' 3
  have hround_event : ∀ᶠ k : ℕ in atTop, 1 / (2 * h * cg ^ 2) ≤ ((k : ℝ) ^ 19) ^ (1 / 2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      ((tendsto_pow_atTop (by decide : 19 ≠ 0)).comp
        tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  obtain ⟨kr, hround_large⟩ := eventually_atTop.1 hround_event
  have hsize_event : ∀ᶠ k : ℕ in atTop, 4 + (D₁ + 2) * DW ≤ (k : ℝ) ^ 20 :=
    ((tendsto_pow_atTop (by decide : 20 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨ks, hsize_large⟩ := eventually_atTop.1 hsize_event
  refine ⟨max kg (max kw (max kd (max kr ks))), ?_⟩
  intro k hk t ht r hr L n Q T
  obtain ⟨hk₂, hw⟩ := hwindow k (by omega)
  obtain ⟨hLr, hratio, hrN, hsites⟩ := hw r hr
  obtain ⟨hQ, hT, hsmallQ, hsmallW⟩ := hpoly k (by omega) t ht r hr
  have hL : 1 ≤ L := by dsimp [L]; exact Nat.one_le_pow _ _ (by omega)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hr₁ : (1 : ℝ) ≤ r := hL₁.trans (by exact_mod_cast hLr)
  have hr₀ : (0 : ℝ) < r := zero_lt_one.trans_le hr₁
  have hround : (1 / 2) / T ≤ h :=
    outside_rounding_margin μ t hr₀ (by positivity) hLr hh hcg hT
      (hg t ht r r hr₁ le_rfl).2 (hround_large k (by omega))
  refine ⟨hk₂, hL, hsize_large k (by omega), hLr, ?_, hr₁, hr₀, hrN, hsites, hQ, hT,
    hsmallQ, hsmallW, hround, ?_⟩
  · exact_mod_cast hratio
  · intro j hρ
    let ρ : ℕ := 2 ^ j
    obtain ⟨m, hm⟩ := hdvd k (by omega) r hr 1 (Or.inl rfl) ρ
      (by simpa only [one_mul] using hρ.symm)
    have hm₀ : 0 < m := by
      have hh : 0 < ρ := by dsimp [ρ]; positivity
      omega
    exact ⟨m, hm₀, by rw [hρ, show 2 ^ j = ρ from rfl, hm]; push_cast; ring⟩

private theorem outside_error_budget {Q Cst K h u w : ℝ}
    (hQ : 0 ≤ Q) (hCst : 0 ≤ Cst) (huw : u ≤ w) (hhw : h ≤ w) :
    2 * Cst * u * Q + Cst * (K + 1) * w * Q + 3 * (h * Q) ≤
      ((K + 3) * Cst + 3) * w * Q := by
  nlinarith only [mul_le_mul_of_nonneg_right hhw hQ,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huw hCst) hQ]

private theorem outside_gap_half {I J : Cls} {Q ξ : ℝ} (hξ : 0 ≤ ξ) (hQ : 0 ≤ Q) :
    (if I = J then 0 else ξ / 2) * Q ≤ (if I = J then 0 else ξ) * Q := by
  by_cases hI : I = J
  · simp only [hI, ite_true, le_refl]
  · simp only [hI, ite_false]
    exact mul_le_mul_of_nonneg_right (by linarith only [hξ]) hQ

/-- The statement assumed as `hjoin` in `outside_connectors`. -/
private abbrev OutsideConnectorsHjoin (μ : PtNorm 1) (t r : ℝ) (L : ℕ) (φ : Config 1)
    (U Y : Vertex 1 → ℝ) (B Cst : ℝ) : Prop :=
    ∀ a b y w : ℤ, |U (cutSite L a y)| ≤ B ∧ |Y (cutSite L a y)| ≤ B →
      |U (cutSite L b w)| ≤ B ∧ |Y (cutSite L b w)| ≤ B →
      1 / B ≤ ((b : ℝ) - a) * L / r →
      (∃ S : ℝ, cutReduced μ t L φ a b y w = (S : EReal) ∧ |S| ≤ Cst * scaleR μ r t) ∧
      (∀ y' w' : ℤ, |U (cutSite L a y')| ≤ B ∧ |Y (cutSite L a y')| ≤ B →
        |U (cutSite L b w')| ≤ B ∧ |Y (cutSite L b w')| ≤ B →
        ∀ v : ℝ, v ≤ 1 → |Y (cutSite L a y') - Y (cutSite L a y)| ≤ v →
          |Y (cutSite L b w') - Y (cutSite L b w)| ≤ v →
          ∀ S S' : ℝ, cutReduced μ t L φ a b y w = (S : EReal) →
            cutReduced μ t L φ a b y' w' = (S' : EReal) →
            |S' - S| ≤ Cst * (v + L / r) ^ (1 / 20 : ℝ) * scaleR μ r t)

/-- The conclusion of `outside_connectors`. -/
private abbrev OutsideConnectorsConclusion (μ : PtNorm 1) (t r : ℝ) (L : ℕ)
    (pr : LayerProblem) (φ : Config 1) (π : Cls → FullWalk L pr.m) (I : Cls)
    (U : Vertex 1 → ℝ) (v₀ v₃ : Vertex 1) (a₀ b₀c c₀ a₃ b₃c c₃ : ℤ) (B D₁ Cst h εv : ℝ) : Prop :=
    let τ := εv + (L : ℝ) / r
    let s := h + τ
    let u := s ^ (1 / 20 : ℝ)
    let K := 3 * D₁ + 4
    let Q := scaleR μ r t
    let A := 2 * Cst * u * Q
    let E := Cst * (K + 1) * s ^ (1 / 400 : ℝ) * Q
    let δ := h * Q
    let y (j : ℤ) (v : Vertex 1) := round ((v.2 0 : ℝ) + t * (((j * L : ℤ) : ℝ) - v.1))
    s ≤ 1 → K * u ≤ 1 / 2 → τ ≤ 1 / 8 →
    |U (cutSite L b₀c 0) - U (cutSite L a₀ 0)| ≤ τ →
    |U (cutSite L b₃c 0) - U (cutSite L c₃ 0)| ≤ τ →
    1 / B ≤ U (cutSite L c₀ 0) - U (cutSite L b₀c 0) →
    1 / B ≤ U (cutSite L b₃c 0) - U (cutSite L a₃ 0) →
    ∃ (q₀ : (latticeGraph 1).Walk (cutSite L b₀c (y b₀c v₀))
      (cutSite L c₀ (walkCutHeight L c₀ (π I).walk))),
      IsLayeredWalk L b₀c c₀ q₀ ∧
      kernelCost μ t φ q₀ + witSuffix μ t L pr φ (π I) c₀ ≤
        witSuffix μ t L pr φ (π I) a₀ + (A + E + δ) ∧
    ∃ (q₃ : (latticeGraph 1).Walk (cutSite L a₃ (walkCutHeight L a₃ (π .A).walk))
      (cutSite L b₃c (y b₃c v₃))),
      IsLayeredWalk L a₃ b₃c q₃ ∧
      witPrefix μ t L pr .A φ (π .A) a₃ + kernelCost μ t φ q₃ ≤
        witPrefix μ t L pr .A φ (π .A) c₃ + (A + E + δ)

/-- The proof of `outside_connectors`, stated with names for its long hypotheses and its
conclusion. -/
private theorem outside_connectors_core (μ : PtNorm 1) (t r : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (O : Vertex 1) (pr : LayerProblem) (φ : Config 1) (π : Cls → FullWalk L pr.m) (I : Cls)
    (o₁ : ℤ) (U Y : Vertex 1 → ℝ) (hY : Y = scaledY μ t O r)
    (hUcut : ∀ a y : ℤ, U (cutSite L a y) = (↑(a - o₁ : ℤ) * L) / r)
    (hUdist : ∀ a b y w : ℤ, U (cutSite L b w) - U (cutSite L a y) = (↑(b - a : ℤ) * L) / r)
    (v₀ v₃ : Vertex 1) (a₀ b₀c c₀ a₃ b₃c c₃ : ℤ) (ha₀ : 0 ≤ a₀ ∧ a₀ ≤ pr.m)
    (hc₀ : 0 ≤ c₀ ∧ c₀ ≤ pr.m) (ha₃ : 0 ≤ a₃ ∧ a₃ ≤ pr.m) (hc₃ : 0 ≤ c₃ ∧ c₃ ≤ pr.m)
    (hcb₀ : 0 ≤ b₀c ∧ b₀c ≤ pr.m) (hcb₃ : 0 ≤ b₃c ∧ b₃c ≤ pr.m) (hUa₀ : |U (cutSite L a₀ 0)| ≤ 8)
    (hUc₀ : |U (cutSite L c₀ 0)| ≤ 8) (hUa₃ : |U (cutSite L a₃ 0)| ≤ 8)
    (hUc₃ : |U (cutSite L c₃ 0)| ≤ 8) (hU₀ : |U (cutSite L b₀c 0)| ≤ 8)
    (hU₃ : |U (cutSite L b₃c 0)| ≤ 8) (hleftA : a₀ ≤ b₀c) (hleftC : b₀c ≤ c₀) (hrightA : a₃ ≤ b₃c)
    (hrightC : b₃c ≤ c₃) (B D₁ Cst h εv : ℝ) (hB : D₁ + 8 ≤ B) (hD₁ : 1 ≤ D₁) (hCst : 0 < Cst)
    (hh : 0 < h) (hεv : 0 < εv) (hr₀ : 0 < r) (hQ : 0 < scaleR μ r t) (hT : 0 < scaleW μ r t)
    (hround : (1 / 2) / scaleW μ r t ≤ h)
    (hYcut : ∀ (I : Cls) (a : ℤ), (0 ≤ a ∧ a ≤ pr.m) → |U (cutSite L a 0)| ≤ 8 →
      |Y (cutSite L a (walkCutHeight L a (π I).walk))| ≤ D₁)
    (hmotion : ∀ I i j, i ≤ (π I).walk.length → j ≤ (π I).walk.length →
      |U ((π I).walk.getVert i)| ≤ 8 → |U ((π I).walk.getVert j)| ≤ 8 → ∀ v : ℝ, v ≤ 1 →
      |U ((π I).walk.getVert j) - U ((π I).walk.getVert i)| ≤ v →
        |Y ((π I).walk.getVert j) - Y ((π I).walk.getVert i)| ≤ D₁ * (v + (L : ℝ) / r) ^ (1 / 20 :
          ℝ)) (hy₀ : |Y v₀ - Y (cutSite L a₀ (walkCutHeight L a₀ (π I).walk))| ≤ (D₁ + 2) * εv)
    (hy₃ : |Y v₃ - Y (cutSite L c₃ (walkCutHeight L c₃ (π .A).walk))| ≤ (D₁ + 2) * εv)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hjoin : OutsideConnectorsHjoin μ t r L φ U Y B Cst)
    (hshort : ∀ (a b : ℤ) (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
      IsLayeredWalk L a b p → |U x| ≤ B ∧ |Y x| ≤ B → |U y| ≤ B ∧ |Y y| ≤ B →
      -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) φ p ∧
      ∀ v : ℝ, v ≤ 1 → |U y - U x| ≤ v →
        -(Cst * (v + L / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
          reducedCost μ t (deriv (slopeCost μ) t) φ p) :
    OutsideConnectorsConclusion μ t r L pr φ π I U v₀ v₃ a₀ b₀c c₀ a₃ b₃c c₃ B D₁ Cst h εv := by
  unfold OutsideConnectorsConclusion
  intro τ s u K Q A E δ y hs₁ hKu hshort_time htime₀ htime₃ hjoin₀_time hjoin₃_time
  let InSq := fun v : Vertex 1 => |U v| ≤ B ∧ |Y v| ≤ B
  have hs : 0 < s := by dsimp [s, τ]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hK : 0 < K := by dsimp [K]; linarith only [hD₁]
  have hδ : 0 < δ := by dsimp [δ, Q]; positivity
  have hbox (I : Cls) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ pr.m) (hu : |U (cutSite L a 0)| ≤ 8) :
      InSq (cutSite L a (walkCutHeight L a (π I).walk)) := by
    refine ⟨?_, (hYcut I a ha hu).trans (by linarith only [hB])⟩
    rw [hUcut]
    exact (show |(↑(a - o₁ : ℤ) : ℝ) * L / r| ≤ 8 by simpa only [hUcut] using hu).trans
      (by linarith only [hB, hD₁])
  have hπcut (I : Cls) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ pr.m) :
      cutPoint L a (π I).walk = cutSite L a (walkCutHeight L a (π I).walk) :=
    sep_cutPoint_eq hL (π I) ha.1 ha.2
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 := hshort_time.trans (by norm_num)
  have hpows : (τ + (L : ℝ) / r) ^ (1 / 20 : ℝ) ≤ 2 * u := by
    have hh : τ + (L : ℝ) / r ≤ 2 * s := by dsimp [τ, s]; linarith only [hh, hεv]
    refine (Real.rpow_le_rpow (by positivity) hh (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le]
    exact mul_le_mul_of_nonneg_right (by norm_num [show (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 from
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 20 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)]) hu.le
  have hmoving (I : Cls) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ pr.m) (hb : 0 ≤ b ∧ b ≤ pr.m)
      (hua : |U (cutSite L a 0)| ≤ 8) (hub : |U (cutSite L b 0)| ≤ 8)
      (htime' : |U (cutSite L b 0) - U (cutSite L a 0)| ≤ τ) :
      |Y (cutSite L b (walkCutHeight L b (π I).walk)) -
        Y (cutSite L a (walkCutHeight L a (π I).walk))| ≤ 2 * D₁ * u := by
    have htpart := (hmotion I) (cutIndex L a (π I).walk) (cutIndex L b (π I).walk)
      (sep_cutIndex_le_length _ _) (sep_cutIndex_le_length _ _)
    change |U (cutPoint L a (π I).walk)| ≤ 8 →
      |U (cutPoint L b (π I).walk)| ≤ 8 →
      ∀ v : ℝ, v ≤ 1 → |U (cutPoint L b (π I).walk) - U (cutPoint L a (π I).walk)| ≤ v → _ at htpart
    rw [hπcut I a ha, hπcut I b hb] at htpart
    have hf := htpart (by simpa only [hUcut] using hua) (by simpa only [hUcut] using hub)
      τ hτ₁ (by simpa only [hUcut] using htime')
    change |Y (cutPoint L b (π I).walk) - Y (cutPoint L a (π I).walk)| ≤ _ at hf
    rw [hπcut I a ha, hπcut I b hb] at hf
    calc
      _ ≤ _ := hf
      _ ≤ D₁ * (2 * u) := mul_le_mul_of_nonneg_left hpows (by linarith only [hD₁])
      _ = _ := by ring
  have hs_pow : s ≤ u := by
    dsimp [u]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num : (1 / 20 : ℝ) ≤ 1)
  have hu_pow : u ≤ s ^ (1 / 400 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num)
  have hJ₀ := hmoving I a₀ b₀c ha₀ hcb₀ hUa₀ hU₀ htime₀
  have hJ₃ := hmoving .A c₃ b₃c hc₃ hcb₃ hUc₃ hU₃ htime₃
  have hnear (I : Cls) (v : Vertex 1) (a b : ℤ)
      (hya : |Y v - Y (cutSite L a (walkCutHeight L a (π I).walk))| ≤ (D₁ + 2) * εv)
      (hyb : |Y (cutSite L b (walkCutHeight L b (π I).walk)) -
        Y (cutSite L a (walkCutHeight L a (π I).walk))| ≤ 2 * D₁ * u) :
      |Y (cutSite L b (y b v)) - Y (cutSite L b (walkCutHeight L b (π I).walk))| ≤ K * u := by
    have hr' : |Y (cutSite L b (y b v)) - Y v| ≤ h := by
      rw [hY]
      exact (outside_round_height μ t r (L := L) O v b hT).trans hround
    have heps : εv ≤ u := (by dsimp [s]; linarith only [hh, show 0 ≤ (L : ℝ) / r by positivity] :
      εv ≤ s).trans hs_pow
    have hh_u : h ≤ u := (by dsimp [s]; linarith only [hεv, show 0 ≤ (L : ℝ) / r by positivity] :
      h ≤ s).trans hs_pow
    calc
      _ ≤ |Y (cutSite L b (y b v)) - Y v| +
          (|Y v - Y (cutSite L a (walkCutHeight L a (π I).walk))| +
          |Y (cutSite L a (walkCutHeight L a (π I).walk)) -
            Y (cutSite L b (walkCutHeight L b (π I).walk))|) :=
        (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
      _ ≤ h + ((D₁ + 2) * εv + 2 * D₁ * u) :=
        add_le_add hr' (add_le_add hya (by rwa [abs_sub_comm]))
      _ ≤ K * u := by
        dsimp [K]
        nlinarith only [hu, hh_u, mul_le_mul_of_nonneg_left heps (by linarith only [hD₁] : 0 ≤
          D₁ + 2)]
  have hn₀ := hnear I v₀ a₀ b₀c hy₀ hJ₀
  have hn₃ := hnear .A v₃ c₃ b₃c hy₃ hJ₃
  have hsq_of_near (I : Cls) (b : ℤ) (w : ℤ)
      (hb : 0 ≤ b ∧ b ≤ pr.m) (hU' : |U (cutSite L b 0)| ≤ 8)
      (hY' : |Y (cutSite L b w) - Y (cutSite L b (walkCutHeight L b (π I).walk))| ≤ K * u) :
      InSq (cutSite L b w) := by
    refine ⟨?_, ?_⟩
    · rw [hUcut]
      exact (show |(↑(b - o₁ : ℤ) : ℝ) * L / r| ≤ 8 by simpa only [hUcut] using hU').trans (by
        linarith only [hB, hD₁])
    · have hp := hYcut I b hb hU'
      have ht := abs_sub_le (Y (cutSite L b w))
        (Y (cutSite L b (walkCutHeight L b (π I).walk))) 0
      simp only [sub_zero] at ht
      exact ht.trans ((add_le_add hY' hp).trans (by linarith only [hB, hKu]))
  have habscore : Cst * (K * u + (L : ℝ) / r) ^ (1 / 20 : ℝ) * Q ≤ E := by
    have hLu : (L : ℝ) / r ≤ u :=
      (by dsimp [s]; linarith only [hh, hεv] : (L : ℝ) / r ≤ s).trans hs_pow
    have hterm : (K * u + (L : ℝ) / r) ^ (1 / 20 : ℝ) ≤
        (K + 1) * s ^ (1 / 400 : ℝ) := calc
      _ ≤ ((K + 1) * u) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hLu]) (by norm_num)
      _ = (K + 1) ^ (1 / 20 : ℝ) * s ^ (1 / 400 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hu.le]
        dsimp only [u]
        rw [← Real.rpow_mul hs.le]
        norm_num
      _ ≤ _ := by
        gcongr
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by linarith only [hK] : 1 ≤ K + 1) (by norm_num : (1 / 20 : ℝ) ≤ 1)
    dsimp [E]
    calc
      _ ≤ Cst * ((K + 1) * s ^ (1 / 400 : ℝ)) * Q := by gcongr
      _ = _ := by ring
  have hshort' (I : Cls) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ pr.m) (hb : 0 ≤ b ∧ b ≤ pr.m)
      (hua : |U (cutSite L a 0)| ≤ 8) (hub : |U (cutSite L b 0)| ≤ 8)
      (htime' : |U (cutSite L b 0) - U (cutSite L a 0)| ≤ τ)
      (p : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a (π I).walk))
        (cutSite L b (walkCutHeight L b (π I).walk))) (hp : IsLayeredWalk L a b p) :
      -A ≤ kernelCost μ t φ p := by
    rw [sep_kernelCost_eq_reducedCost _ _ _ _ htangent]
    refine le_trans ?_ ((hshort a b _ _ p hp (hbox I a ha hua) (hbox I b hb hub)).2
      τ hτ₁ (by simpa only [hUcut] using htime'))
    have hh : -(2 * Cst * u * Q) ≤ -(Cst * (τ + (L : ℝ) / r) ^ (1 / 20 : ℝ) * Q) := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpows hCst.le) hQ.le
      linarith only [hh]
    exact hh
  have hjoin' (I : Cls) (a b : ℤ) (y' w' : ℤ)
      (ha : 0 ≤ a ∧ a ≤ pr.m) (hb : 0 ≤ b ∧ b ≤ pr.m)
      (hua : |U (cutSite L a 0)| ≤ 8) (hub : |U (cutSite L b 0)| ≤ 8)
      (htime' : 1 / B ≤ U (cutSite L b 0) - U (cutSite L a 0))
      (hsq₀ : InSq (cutSite L a y')) (hsq₁ : InSq (cutSite L b w'))
      (hy' : |Y (cutSite L a y') - Y (cutSite L a (walkCutHeight L a (π I).walk))| ≤ K * u)
      (hw' : |Y (cutSite L b w') - Y (cutSite L b (walkCutHeight L b (π I).walk))| ≤ K * u) :
      ∃ S₀ S₁ : ℝ,
        cutReduced μ t L φ a b (walkCutHeight L a (π I).walk) (walkCutHeight L b (π I).walk) =
          (S₀ : EReal) ∧ cutReduced μ t L φ a b y' w' = (S₁ : EReal) ∧ |S₁ - S₀| ≤ E := by
    have hΔ : 1 / B ≤ ((b : ℝ) - (a : ℝ)) * L / r := by
      simpa only [hUdist, Int.cast_sub] using htime'
    obtain ⟨⟨S₀, hS₀, _⟩, hcontinuity⟩ := hjoin a b _ _ (hbox I a ha hua) (hbox I b hb hub) hΔ
    obtain ⟨S₁, hS₁, _⟩ := (hjoin a b y' w' hsq₀ hsq₁ hΔ).1
    exact ⟨S₀, S₁, hS₀, hS₁, (hcontinuity y' w' hsq₀ hsq₁ (K * u)
      (hKu.trans (by norm_num)) hy' hw' S₀ S₁ hS₀ hS₁).trans
      habscore⟩
  obtain ⟨S₀, S₁, hS₀, hS₁, hSnear⟩ := hjoin' I b₀c c₀ (y b₀c v₀) _ hcb₀
    (by assumption) hU₀ (by assumption) hjoin₀_time
    (hsq_of_near _ _ _ hcb₀ hU₀ hn₀) (hbox _ _ (by assumption) (by assumption))
    hn₀ (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨S₂, S₃, hS₂, hS₃, hSnear'⟩ := hjoin' .A a₃ b₃c _ (y b₃c v₃)
    (by assumption) hcb₃ (by assumption) hU₃ hjoin₃_time
    (hbox _ _ (by assumption) (by assumption)) (hsq_of_near _ _ _ hcb₃ hU₃ hn₃)
    (by rw [sub_self, abs_zero]; positivity) hn₃
  obtain ⟨q₀, hq₀, hq₀cost⟩ := outside_connect_to_witness hL μ t pr φ (π I)
    ha₀.1 hleftA hleftC hc₀.2 htangent hδ
    (hshort' I a₀ b₀c ha₀ hcb₀ hUa₀ hU₀ htime₀)
    hS₀ hS₁ hSnear
  obtain ⟨q₃, hq₃, hq₃cost⟩ := outside_connect_from_witness hL μ t pr .A φ (π .A)
    ha₃.1 hrightA hrightC hc₃.2 htangent hδ
    (hshort' .A b₃c c₃ hcb₃ hc₃ hU₃ hUc₃
      (by rwa [abs_sub_comm])) hS₂ hS₃ hSnear'
  exact ⟨q₀, hq₀, hq₀cost, q₃, hq₃, hq₃cost⟩

private theorem outside_connectors (μ : PtNorm 1) (t r : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (O : Vertex 1) (pr : LayerProblem) (φ : Config 1) (π : Cls → FullWalk L pr.m) (I : Cls)
    (o₁ : ℤ) (U Y : Vertex 1 → ℝ) (hY : Y = scaledY μ t O r)
    (hUcut : ∀ a y : ℤ, U (cutSite L a y) = (↑(a - o₁ : ℤ) * L) / r)
    (hUdist : ∀ a b y w : ℤ, U (cutSite L b w) - U (cutSite L a y) = (↑(b - a : ℤ) * L) / r)
    (v₀ v₃ : Vertex 1) (a₀ b₀c c₀ a₃ b₃c c₃ : ℤ)
    (ha₀ : 0 ≤ a₀ ∧ a₀ ≤ pr.m) (hc₀ : 0 ≤ c₀ ∧ c₀ ≤ pr.m)
    (ha₃ : 0 ≤ a₃ ∧ a₃ ≤ pr.m) (hc₃ : 0 ≤ c₃ ∧ c₃ ≤ pr.m)
    (hcb₀ : 0 ≤ b₀c ∧ b₀c ≤ pr.m) (hcb₃ : 0 ≤ b₃c ∧ b₃c ≤ pr.m)
    (hUa₀ : |U (cutSite L a₀ 0)| ≤ 8) (hUc₀ : |U (cutSite L c₀ 0)| ≤ 8)
    (hUa₃ : |U (cutSite L a₃ 0)| ≤ 8) (hUc₃ : |U (cutSite L c₃ 0)| ≤ 8)
    (hU₀ : |U (cutSite L b₀c 0)| ≤ 8) (hU₃ : |U (cutSite L b₃c 0)| ≤ 8)
    (hleftA : a₀ ≤ b₀c) (hleftC : b₀c ≤ c₀) (hrightA : a₃ ≤ b₃c) (hrightC : b₃c ≤ c₃)
    (B D₁ Cst h εv : ℝ) (hB : D₁ + 8 ≤ B) (hD₁ : 1 ≤ D₁) (hCst : 0 < Cst)
    (hh : 0 < h) (hεv : 0 < εv) (hr₀ : 0 < r)
    (hQ : 0 < scaleR μ r t) (hT : 0 < scaleW μ r t) (hround : (1 / 2) / scaleW μ r t ≤ h)
    (hYcut : ∀ (I : Cls) (a : ℤ), (0 ≤ a ∧ a ≤ pr.m) → |U (cutSite L a 0)| ≤ 8 →
      |Y (cutSite L a (walkCutHeight L a (π I).walk))| ≤ D₁)
    (hmotion : ∀ I i j, i ≤ (π I).walk.length → j ≤ (π I).walk.length →
      |U ((π I).walk.getVert i)| ≤ 8 → |U ((π I).walk.getVert j)| ≤ 8 → ∀ v : ℝ, v ≤ 1 →
      |U ((π I).walk.getVert j) - U ((π I).walk.getVert i)| ≤ v →
        |Y ((π I).walk.getVert j) - Y ((π I).walk.getVert i)| ≤ D₁ * (v + (L : ℝ) / r) ^ (1 / 20 :
          ℝ))
    (hy₀ : |Y v₀ - Y (cutSite L a₀ (walkCutHeight L a₀ (π I).walk))| ≤ (D₁ + 2) * εv)
    (hy₃ : |Y v₃ - Y (cutSite L c₃ (walkCutHeight L c₃ (π .A).walk))| ≤ (D₁ + 2) * εv)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hjoin : ∀ a b y w : ℤ, |U (cutSite L a y)| ≤ B ∧ |Y (cutSite L a y)| ≤ B →
      |U (cutSite L b w)| ≤ B ∧ |Y (cutSite L b w)| ≤ B →
      1 / B ≤ ((b : ℝ) - a) * L / r →
      (∃ S : ℝ, cutReduced μ t L φ a b y w = (S : EReal) ∧ |S| ≤ Cst * scaleR μ r t) ∧
      (∀ y' w' : ℤ, |U (cutSite L a y')| ≤ B ∧ |Y (cutSite L a y')| ≤ B →
        |U (cutSite L b w')| ≤ B ∧ |Y (cutSite L b w')| ≤ B →
        ∀ v : ℝ, v ≤ 1 → |Y (cutSite L a y') - Y (cutSite L a y)| ≤ v →
          |Y (cutSite L b w') - Y (cutSite L b w)| ≤ v →
          ∀ S S' : ℝ, cutReduced μ t L φ a b y w = (S : EReal) →
            cutReduced μ t L φ a b y' w' = (S' : EReal) →
            |S' - S| ≤ Cst * (v + L / r) ^ (1 / 20 : ℝ) * scaleR μ r t))
    (hshort : ∀ (a b : ℤ) (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
      IsLayeredWalk L a b p → |U x| ≤ B ∧ |Y x| ≤ B → |U y| ≤ B ∧ |Y y| ≤ B →
      -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) φ p ∧
      ∀ v : ℝ, v ≤ 1 → |U y - U x| ≤ v →
        -(Cst * (v + L / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
          reducedCost μ t (deriv (slopeCost μ) t) φ p) :
    let τ := εv + (L : ℝ) / r
    let s := h + τ
    let u := s ^ (1 / 20 : ℝ)
    let K := 3 * D₁ + 4
    let Q := scaleR μ r t
    let A := 2 * Cst * u * Q
    let E := Cst * (K + 1) * s ^ (1 / 400 : ℝ) * Q
    let δ := h * Q
    let y (j : ℤ) (v : Vertex 1) := round ((v.2 0 : ℝ) + t * (((j * L : ℤ) : ℝ) - v.1))
    s ≤ 1 → K * u ≤ 1 / 2 → τ ≤ 1 / 8 →
    |U (cutSite L b₀c 0) - U (cutSite L a₀ 0)| ≤ τ →
    |U (cutSite L b₃c 0) - U (cutSite L c₃ 0)| ≤ τ →
    1 / B ≤ U (cutSite L c₀ 0) - U (cutSite L b₀c 0) →
    1 / B ≤ U (cutSite L b₃c 0) - U (cutSite L a₃ 0) →
    ∃ (q₀ : (latticeGraph 1).Walk (cutSite L b₀c (y b₀c v₀))
      (cutSite L c₀ (walkCutHeight L c₀ (π I).walk))),
      IsLayeredWalk L b₀c c₀ q₀ ∧
      kernelCost μ t φ q₀ + witSuffix μ t L pr φ (π I) c₀ ≤
        witSuffix μ t L pr φ (π I) a₀ + (A + E + δ) ∧
    ∃ (q₃ : (latticeGraph 1).Walk (cutSite L a₃ (walkCutHeight L a₃ (π .A).walk))
      (cutSite L b₃c (y b₃c v₃))),
      IsLayeredWalk L a₃ b₃c q₃ ∧
      witPrefix μ t L pr .A φ (π .A) a₃ + kernelCost μ t φ q₃ ≤
        witPrefix μ t L pr .A φ (π .A) c₃ + (A + E + δ) :=
  outside_connectors_core μ t r hL O pr φ π I o₁ U Y hY hUcut hUdist v₀ v₃ a₀ b₀c c₀ a₃ b₃c c₃ ha₀
    hc₀ ha₃ hc₃ hcb₀ hcb₃ hUa₀ hUc₀ hUa₃ hUc₃ hU₀ hU₃ hleftA hleftC hrightA hrightC B D₁ Cst h εv
    hB hD₁ hCst hh hεv hr₀ hQ hT hround hYcut hmotion hy₀ hy₃ htangent hjoin hshort

private theorem outside_assemble_bounds (μ : PtNorm 1) (t r : ℝ) {L d : ℕ} (hL : 1 ≤ L)
    (pe : LayerProblem) (oe : Site) (ze : RSample) (π : Cls → FullWalk L pe.m)
    (I J : Cls) (ω : Config 1) {κ : OptionKind} (W : OptionWalk L d pe.m oe.1 κ) (a₀ b₃ : ℕ)
    (c : ℤ → ℤ) {u v : Vertex 1}
    (p₀' : (latticeGraph 1).Walk (W.pre.getVert a₀) u)
    (p₃' : (latticeGraph 1).Walk v (W.post.getVert b₃))
    (q₀ : (latticeGraph 1).Walk u (cutSite L (c (-12)) (walkCutHeight L (c (-12)) (π I).walk)))
    (q₃ : (latticeGraph 1).Walk (cutSite L (c 12) (walkCutHeight L (c 12) (π .A).walk)) v)
    (hpre' : IsLayeredWalk L 0 (c (-12)) (((W.pre.take a₀).append p₀').append q₀))
    (hpost' : IsLayeredWalk L (c 12) pe.m (q₃.append (p₃'.append (W.post.drop b₃))))
    (hca₀ : 0 ≤ c (-12) ∧ c (-12) ≤ pe.m) (hca₃ : 0 ≤ c 12 ∧ c 12 ≤ pe.m)
    (haEq : scaledCut L r oe (-2) = c (-16)) (hcEq : scaledCut L r oe 2 = c 16)
    (hWstart : W.y₀ ∈ pe.grp J) (hπstart : (π .A).y₀ ∈ pe.grp .A)
    (ξ Q δ err Rerr : ℝ) (hQ : 0 ≤ Q) (hξ : 0 ≤ ξ) (hbudget : Rerr + 2 * δ ≤ err) :
    let φ := primaryField ze
    (∀ V₀ : FullWalk L pe.m, V₀.y₀ ∈ pe.grp J →
      (∀ j : ℤ, c (-12) ≤ j → cutPoint L j V₀.walk = cutPoint L j (π I).walk) →
      (∀ x ∈ walkEdgeSet V₀.walk, c (-12) ≤ layerOf L x → x ∈ walkEdgeSet (π I).walk) →
      (if I = J then 0 else ξ) * Q ≤ sepRealValue μ t pe J φ V₀ - (levelMin μ t L pe J φ).toReal) →
    (levelMin μ t L pe .A φ ≠ ⊥) → (levelMin μ t L pe .A φ ≠ ⊤) →
    (∀ I, sepRealValue μ t pe I φ (π I) - (levelMin μ t L pe I φ).toReal ≤ δ) →
    (kernelCost μ t ω (W.pre.take a₀) = kernelCost μ t φ (W.pre.take a₀)) →
    (kernelCost μ t ω (W.post.drop b₃) = kernelCost μ t φ (W.post.drop b₃)) →
    (kernelCost μ t φ p₀' ≤ δ) → (kernelCost μ t φ p₃' ≤ δ) →
    (kernelCost μ t φ q₀ + witSuffix μ t L pe φ (π I) (c (-12)) ≤
      witSuffix μ t L pe φ (π I) (c (-16)) + Rerr) →
    (witPrefix μ t L pe .A φ (π .A) (c 12) + kernelCost μ t φ q₃ ≤
      witPrefix μ t L pe .A φ (π .A) (c 16) + Rerr) →
    witX μ t L pe oe ze π I (scaledCut L r oe (-2)) + (if I = J then 0 else ξ / 2) * Q - err ≤
      optPrefix μ t L d pe J ω W a₀ - ((levelMin μ t L pe J φ).toReal - witC0 μ t L pe oe ze π) ∧
    witZ μ t L pe oe ze π .A (scaledCut L r oe 2) - err ≤
      optSuffix μ t L d pe ω W b₃ - witC0 μ t L pe oe ze π := by
  intro φ hgapOf hbot htop hπreal hfield₀ hfield₃ hpc₀ hpc₃ hq₀cost hq₃cost
  let pre := ((W.pre.take a₀).append p₀').append q₀
  let post := q₃.append (p₃'.append (W.post.drop b₃))
  obtain ⟨V₀, hV₀start, hV₀cut, hV₀edges, hV₀price⟩ :=
    outside_extend_prefix hL μ t pe J φ (π I) hca₀.1 hca₀.2 pre hpre'
  obtain ⟨V₃, hV₃start, hV₃price⟩ :=
    outside_extend_suffix hL μ t pe .A φ (π .A) hca₃.1 hca₃.2 post hpost'
  have hV₀mem : V₀.y₀ ∈ pe.grp J := by rw [hV₀start]; exact hWstart
  have hV₃mem : V₃.y₀ ∈ pe.grp .A := by rw [hV₃start]; exact hπstart
  have hlower₃ := (sep_real_slack hL μ t pe .A φ V₃ hV₃mem hbot htop).1
  have hgap := hgapOf V₀ hV₀mem hV₀cut hV₀edges
  have hgap_half := outside_gap_half (I := I) (J := J) hξ hQ
  constructor
  · have hsum := sep_wit_sum μ t pe oe ze π I (c (-16))
    rw [← haEq] at hsum hq₀cost
    simp only [pre, sep_kernelCost_append] at hV₀price
    unfold witZ at hsum
    change witX μ t L pe oe ze π I (scaledCut L r oe (-2)) + _ - err ≤ _
    unfold optPrefix
    rw [hfield₀]
    linarith only [hV₀price, hgap, hgap_half, hq₀cost, hpc₀, hbudget, hsum, hπreal I]
  · have hv := outside_realValue_eq μ t pe .A φ (π .A) (c 16)
    rw [← hcEq] at hv hq₃cost
    simp only [post, sep_kernelCost_append] at hV₃price
    change witZ μ t L pe oe ze π .A (scaledCut L r oe 2) - err ≤ _
    unfold witZ optSuffix
    rw [hfield₃]
    linarith only [hV₃price, hlower₃, hq₃cost, hpc₃, hbudget, hv, hπreal .A]

/-- The statement assumed as `h_compact_and_short_of_shellZ_le` in
`outside_bounds_of_useful_of_inputs`. -/
private abbrev CompactAndShortOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
        ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
          r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z :
            ℝ), 0 ≤ Z →
          shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
            c₁ uStar ε Cε lam i₀ r ω ≤
            ENNReal.ofReal Z →
          let o := cutSite ((k ^ 19)) i₀ y₀
          let Cst := CB * (1 + Z) ^ CB
          let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
          -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
          (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
            1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
              (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
                |S| ≤ Cst * scaleR μ r t) ∧
              (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
                ∀ v : ℝ, v ≤ 1 →
                  |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19))
                    i y)| ≤ v →
                  |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19))
                    j w)| ≤ v →
                  ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                    cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                    |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
          -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
          (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a
            b π →
            InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
              (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
              (∀ i j : ℕ, i ≤ j → j ≤ π.length →
                |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
              (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
                  |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                    Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
          -- (l:short) lower bounds on walks between sites of the square
          (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a
            b π →
            InSq x → InSq y →
              -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
              ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
                -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
                  reducedCost μ t (deriv (slopeCost μ) t) ω π)

/-- The statement assumed as `h_scaleR_growth` in `outside_bounds_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_pricedCost_eq_fullValue` in `outside_bounds_of_useful_of_inputs`.
-/
private abbrev PricedCostEqFullValueInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (L : ℕ)
        (pr : LayerProblem) (J : Fin 2) (ω : Config 1) (W : FullWalk L pr.m),
        pricedCost μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω W.walk =
          fullValue μ t L pr (problemCls J) ω W

/-- The statement assumed as `h_layeredValue_eq_levelMin` in `outside_bounds_of_useful_of_inputs`.
-/
private abbrev LayeredValueEqLevelMinInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (L : ℕ) (_hL : 1 ≤ L)
        (pr : LayerProblem) (J : Fin 2) (_hJ : (pr.grp (problemCls J)).Nonempty) (ω : Config 1),
        layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω =
          levelMin μ t L pr (problemCls J) ω

/-- The conclusion of `outside_bounds_of_useful_of_inputs`. -/
private abbrev OutsideBoundsOfUsefulOfInputsConclusion (μ : PtNorm 1) : Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ,
      k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
      (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
      (z z' ζ : PairSample) (e f : Bool),
      (∀ i, 10 * Hs ≤ S i ∧ S i ≤ Smax) →
      MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw z z'
        ζ
        e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let _pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let _of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ)
      let err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) →
      ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ,
        optionValue μ t (k ^ 19) (respShift μ k t) pe J (primaryField ω) (auxField ω) W ≤
          levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) +
            (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) →
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S
          Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          witX μ t (k ^ 19) pe oe (sampleOf e z) (πw e) (clsOf l)
              (scaledCut (k ^ 19) r oe (-2)) +
              (if clsOf l = J then 0 else ξ / 2) * scaleR μ r t - err ≤
            optPrefix μ t (k ^ 19) (respShift μ k t) pe J (primaryField ω) W a₀ -
              ((levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z))).toReal -
                witC0 μ t (k ^ 19) pe oe (sampleOf e z) (πw e)) ∧
          witZ μ t (k ^ 19) pe oe (sampleOf e z) (πw e) .A (scaledCut (k ^ 19) r oe 2) - err ≤
            optSuffix μ t (k ^ 19) (respShift μ k t) pe (primaryField ω) W b₃ -
              witC0 μ t (k ^ 19) pe oe (sampleOf e z) (πw e)

/-- The proof of `outside_bounds_of_useful_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem outside_bounds_of_useful_of_inputs_core
    (h_compact_and_short_of_shellZ_le : CompactAndShortOfShellZLeInput)
    (h_scaleR_growth : ScaleRGrowthInput) (h_pricedCost_eq_fullValue : PricedCostEqFullValueInput)
    (h_layeredValue_eq_levelMin : LayeredValueEqLevelMinInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    OutsideBoundsOfUsefulOfInputsConclusion μ := by
  unfold OutsideBoundsOfUsefulOfInputsConclusion
  classical
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨ε₀, hε₀, hcompact⟩ :=
    h_compact_and_short_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, hcompact⟩ := hcompact ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' h₀ hh₀ hh₀' Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  let B := D₁ + 16
  have hB : 2 ≤ B := by dsimp [B]; linarith
  obtain ⟨CB, hCB, kc, hcompact⟩ := hcompact lam hlam hlam' B hB
  let Cst := CB * (1 + Z) ^ CB
  let K := 3 * D₁ + 4
  let C := (K + 3) * Cst + 3
  have hCst : 0 < Cst := by dsimp [Cst]; positivity
  have hK : 0 < K := by dsimp [K]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, 1 / 400, hC, by norm_num, D₁, fun D₀ _ hD₀ => ?_⟩
  refine ⟨D₀ + 2, fun D _ _ => ⟨0, fun Hs _ ξ hξ hξ' => ?_⟩⟩
  refine ⟨1 / 8, by norm_num, fun b _ _ _ ξ' _ _ => ?_⟩
  obtain ⟨η, hη, hη', hηpow⟩ := sep_small_power hK (show (0 : ℝ) < 1 / 2 by norm_num)
  let hbar := min η ξ
  have hhbar : 0 < hbar := lt_min hη hξ
  refine ⟨hbar, hhbar, ?_⟩
  intro h εv hh hh' hh16 _ hεv hεv' Smax
  have hhη := hh'.trans (min_le_left η ξ)
  have heη := hεv'.trans (min_le_left η ξ)
  have hhξ := hh'.trans (min_le_right η ξ)
  obtain ⟨cg, hcg, hg⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨DW, hDW, hWle⟩ := outside_scaleW_le_linear μ
  obtain ⟨ks, hschedule⟩ := outside_scale_schedule μ h₀ B h cg Cpl Bpl D₁ DW
    hh₀ hh₀' (by dsimp [B]; linarith) hh hcg hCpl
    (fun t ht l s hl hls => ⟨(hg t ht l s hl hls).1, (hg t ht l s hl hls).2.2⟩)
  refine ⟨max kc ks, ?_⟩
  intro k hk t ht r hr x hx pr hq hm₁ hm₂ hgroups hheight hspacing hprices hzeros
    o ho ō hō S box πw z z' ζ e f hS hF
  dsimp only
  intro J κ hκ W hcomp l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hdecomp
  let L : ℕ := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let d := respShift μ k t
  let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  let oe := pairSite o ō e
  let ze := sampleOf e z
  let φ := primaryField ze
  let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex L d o)) (siteShift L d o ō) e f
    (completion (scaledBox t r (scaleW μ r t) h D (siteVertex L d o)) (siteShift L d o ō) z' ζ)
  let π := πw e
  let Q := scaleR μ r t
  let T := scaleW μ r t
  have hkc : kc ≤ k := (le_max_left _ _).trans hk
  obtain ⟨hk₂, hL, hsize, hLr, hratio', hr₁, hr₀, hrN, hsites,
    hQ, hT, hsmallQ, hsmallW, hround, hdyadic⟩ :=
    hschedule k ((le_max_right _ _).trans hk) t ht r hr
  have hL₀ : 0 < L := hL
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  obtain ⟨hsite₁, hoe⟩ := outside_site_interior μ t h₀ hL₁ pr o ō e ho hō hsites
  have he := hF.1.1 e
  obtain ⟨hshell, hM, _, hends, _, hcenter, _, j, hj, hshares, _⟩ := he
  have hπ := hF.2.1 e
  let ρ : ℕ := 2 ^ j
  have hρ : (r : ℝ) = (ρ : ℝ) * L := by exact_mod_cast hj
  obtain ⟨m, hm₀, hrad⟩ := hdyadic j hρ
  let s := h + εv + (L : ℝ) / r
  let u := s ^ (1 / 20 : ℝ)
  let E := Cst * (K + 1) * s ^ (1 / 400 : ℝ) * Q
  let A := 2 * Cst * u * Q
  let δ := h * Q
  obtain ⟨hs, hs₁, hKu, hshort_time⟩ :=
    outside_smallness hh hεv.le hratio' hhη heη hη' hK.le hηpow (by positivity)
  let O := siteVertex L d oe
  let U := scaledU O r
  let Y := scaledY μ t O r
  have hsh := sep_shellZ_le hL₀ hr₀ μ t (4 * n ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam Z oe ze hshell
  obtain ⟨hjoin, _, hshort⟩ := hcompact k hkc t ht' r hLr hrN oe.1 (oe.2 * d) φ
    Z (zero_le_one.trans hZ) (by simpa only [L, Nat.cast_pow, Int.cast_natCast, n] using hsh)
  have htangent := kernelPrice_eq_tangentLine F hU P hP μ hμ t ht'
  obtain ⟨hu0, hπvis, hπcost, hπcost₁, hπstarts, hπreal⟩ :=
    outside_witness_traces μ t pe oe ze π hoe hL (hhη.trans (by linarith)) hQ.le hT
      hsmallQ hsmallW hπ (fun I => ⟨(hM I).2.1, (hM I).2.2⟩)
  have hπbounds (I : Cls) := hcenter I (π I) (hπcost₁ I) ⟨oe.1, by rw [hu0]; norm_num, hπvis I⟩
  have hWstart : W.y₀ ∈ pe.grp J := outside_option_start_mem μ t pe J (primaryField ω) (auxField ω)
    W (ne_top_of_lt (EReal.add_lt_top (hM J).2.2 (EReal.coe_ne_top _))) hcomp
  have hLr' := outside_quarter_length hr₀ (hratio'.trans (hhη.trans hη'))
  have hfield := outside_kernelCosts_of_decomposition hF (hh16.le.trans (by norm_num))
    (heη.trans (hη'.trans (by norm_num))) (by omega : 0 < k)
    hLr' hrad W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hdecomp
  let c (a : ℤ) : ℤ := oe.1 + a * m
  have hrc : (r : ℝ) = 8 * (m : ℝ) * L := by rw [hrad]; dsimp only [L]; push_cast; ring
  obtain ⟨hUcut, htime, hcut_mono, hUdist, hcut_mem, hca, hπcut, hYcut, haEq, hcEq, hYa, hYc⟩ :=
    outside_witness_grid μ t pe oe π (clsOf l) hL hL₁ hr₀ hrc hsite₁ (fun I => (hπbounds I).1)
  change ∀ j y : ℤ, U (cutSite L j y) = (↑(j - oe.1 : ℤ) * L) / r at hUcut
  change ∀ a y : ℤ, U (cutSite L (c a) y) = (a : ℝ) / 8 at htime
  unfold IsFrameDecomposition IsRowDecomposition at hdecomp
  obtain ⟨_, _, hrow₀, _, _, hrow₃⟩ := hdecomp
  have hEnd₀ := outside_first_endpoint μ t (d := d) hL (show 0 < 4 * m by omega) oe
    (Si := S 0) (Hs := Hs) (εv := εv) hYa (clsOf l) (box 0) (primaryField ω)
    (-witX μ t L pe oe ze π (clsOf l) (scaledCut L r oe (-2)) / Q) W.pre a₀ b₀
  have hEnd₃ := outside_last_endpoint μ t (d := d) hL (show 0 < 4 * m by omega) oe
    (Si := S 3) (Hs := Hs) (εv := εv) hYc (box 3) (primaryField ω)
    (-witZ μ t L pe oe ze π .A (scaledCut L r oe 2) / Q) W.post a₃ b₃
  rw [← hrad] at hEnd₀ hEnd₃
  obtain ⟨ht₀a, ht₀b, hy₀⟩ := hEnd₀ hrow₀
  obtain ⟨ht₃a, ht₃b, hy₃⟩ := hEnd₃ hrow₃
  obtain ⟨b₀', hb₀a, hb₀b, hpre, hface₀a, hface₀b⟩ :=
    outside_prefix_layer hL W.pre W.pre_layered (hrow₀.1.trans_le hrow₀.2.1)
  obtain ⟨b₃', hb₃a, hb₃b, hpost, hface₃a, hface₃b⟩ :=
    outside_suffix_layer hL W.post W.post_layered (by have := hrow₃.1; omega) hrow₃.2.1
  let v₀ := W.pre.getVert a₀
  let v₃ := W.post.getVert b₃
  let b₀c := b₀' + 1
  let b₃c := b₃'
  obtain ⟨hb₀lo, hb₀hi, hb₃lo, hb₃hi⟩ :=
    outside_end_cut_times hr₀ O v₀ v₃ b₀' b₃' hface₀a hface₀b hface₃a hface₃b ht₀a ht₀b ht₃a ht₃b
  let τ := εv + (L : ℝ) / r
  obtain ⟨hleftA, hleftC, hrightA, hrightC, hU₀, hU₃, htime₀, htime₃, hjoin₀_time, hjoin₃_time⟩ :=
    outside_cut_intervals (fun a => U (cutSite L a 0)) c (τ := τ) (B := B)
      (fun a => htime a 0) hcut_mono (by dsimp only [τ]; positivity) hshort_time
      (by dsimp [B]; linarith) hb₀lo hb₀hi hb₃lo hb₃hi
  have hcb₀ := hcut_mem b₀c (by simpa only [hUcut, b₀c] using hU₀)
  have hcb₃ := hcut_mem b₃c (by simpa only [hUcut, b₃c] using hU₃)
  obtain ⟨hs_pow, hu_pow⟩ := outside_small_powers hs hs₁
  let y (j : ℤ) (v : Vertex 1) := round ((v.2 0 : ℝ) + t * (((j * L : ℤ) : ℝ) - v.1))
  change |Y v₀ - Y (cutPoint L (scaledCut L r oe (-2)) (π (clsOf l)).walk)| ≤ _ at hy₀
  change |Y v₃ - Y (cutPoint L (scaledCut L r oe 2) (π .A).walk)| ≤ _ at hy₃
  rw [haEq, hπcut _ _ (hca _ (by norm_num))] at hy₀
  rw [hcEq, hπcut _ _ (hca _ (by norm_num))] at hy₃
  let I := clsOf l
  have hu₀' : |U (cutSite L (c (-16)) 0)| ≤ 8 := by rw [htime]; norm_num
  have hu₃' : |U (cutSite L (c 16) 0)| ≤ 8 := by rw [htime]; norm_num
  have hsumS : h + τ = s := by dsimp [τ, s]; ring
  obtain ⟨q₀, hq₀, hq₀cost, q₃, hq₃, hq₃cost⟩ := outside_connectors μ t r hL O pe φ π I oe.1 U Y
    rfl hUcut hUdist v₀ v₃ (c (-16)) b₀c (c (-12)) (c 12) b₃c (c 16) (hca _ (by norm_num))
    (hca _ (by norm_num)) (hca _ (by norm_num)) (hca _ (by norm_num)) hcb₀ hcb₃
    (by rw [htime]; norm_num) (by rw [htime]; norm_num) (by rw [htime]; norm_num)
    (by rw [htime]; norm_num) hU₀ hU₃ hleftA hleftC hrightA hrightC B D₁ Cst h εv
    (by dsimp [B]; linarith) hD₁ hCst hh hεv hr₀ hQ hT hround hYcut (fun I => (hπbounds I).2.2)
    hy₀ hy₃ htangent (by simpa only [L, Nat.cast_pow, U, Y, O, siteVertex, Cst] using hjoin)
    (by simpa only [L, Nat.cast_pow, U, Y, O, siteVertex, Cst] using hshort)
    (by change h + τ ≤ 1; rwa [hsumS]) (by change K * (h + τ) ^ (1 / 20 : ℝ) ≤ _; rwa [hsumS])
    hshort_time htime₀ htime₃ hjoin₀_time hjoin₃_time
  change kernelCost μ t φ q₀ + witSuffix μ t L pe φ (π I) (c (-12)) ≤
    witSuffix μ t L pe φ (π I) (c (-16)) + (2 * Cst * (h + τ) ^ (1 / 20 : ℝ) * Q +
        Cst * (K + 1) * (h + τ) ^ (1 / 400 : ℝ) * Q + δ) at hq₀cost
  change witPrefix μ t L pe .A φ (π .A) (c 12) + kernelCost μ t φ q₃ ≤
    witPrefix μ t L pe .A φ (π .A) (c 16) + (2 * Cst * (h + τ) ^ (1 / 20 : ℝ) * Q +
        Cst * (K + 1) * (h + τ) ^ (1 / 400 : ℝ) * Q + δ) at hq₃cost
  rw [hsumS] at hq₀cost hq₃cost
  obtain ⟨hn₂, hr_n, ho_col, ho_height⟩ :=
    outside_site_envelope μ t h₀ pr o ō e hk₂ hh₀ hh₀' hr hm₂ ho hō hoe
  have hloc v := outside_location_bound μ t r n D₁ DW O v ht hr₀ hT hn₂ hr_n hDW.le
    hD₁ (hWle t ht' r hr₁) hsize ho_col ho_height
  obtain ⟨huv₀, huv₃, hyv₀, hyv₃⟩ := outside_endpoints_fit hK.le hεv.le
    (by dsimp [K]; linarith only [hD₁])
    (show εv ≤ s by dsimp [s]; linarith only [hh, show 0 ≤ (L : ℝ) / r by positivity])
    hs_pow hKu (hshort_time.trans' (le_add_of_nonneg_right (by positivity)))
    ht₀a ht₀b ht₃a ht₃b hy₀ hy₃ (hYcut I _ (hca (-16) (by norm_num)) hu₀')
    (hYcut .A _ (hca 16 (by norm_num)) hu₃')
  have hloc₀ := hloc v₀ huv₀ hyv₀
  have hloc₃ := hloc v₃ huv₃ hyv₃
  obtain ⟨p₀', hp₀', hpc₀, p₃', hp₃', hpc₃⟩ :=
    outside_layer_end_patches μ t φ hends v₀ v₃ b₀' b₃' hloc₀ hloc₃
      hface₀a hface₀b hface₃a hface₃b hsmallQ htangent
  have hgroups' (j' : Fin 2) : (pe.grp (problemCls j')).Nonempty := by
    cases e
    · exact hgroups (problemCls j')
    · cases hJ : problemCls j' <;> simp [pe, pairProblem, refProblem]
  have hh_le : h ≤ s := by dsimp only [s]; linarith only [hεv, show 0 ≤ (L : ℝ) / r by positivity]
  have hbudget : A + E + 3 * δ ≤ C * s ^ (1 / 400 : ℝ) * Q :=
    outside_error_budget hQ.le hCst.le hu_pow (hh_le.trans (hs_pow.trans hu_pow))
  have hpre := IsLayeredWalk.append hcb₀.1 hleftC
    (outside_append_overlap hb₀a (lt_add_one _) hpre hp₀') hq₀
  have hpost := IsLayeredWalk.append hrightA hcb₃.2 hq₃
    (outside_append_overlap le_rfl hb₃b hp₃' hpost)
  refine outside_assemble_bounds μ t r hL pe oe ze π I J (primaryField ω) W a₀ b₃ c
    p₀' p₃' q₀ q₃ hpre hpost (hca (-12) (by norm_num)) (hca 12 (by norm_num))
    haEq hcEq hWstart (hπstarts .A) ξ Q δ (C * s ^ (1 / 400 : ℝ) * Q) (A + E + δ)
    hQ.le hξ.le (by linarith only [hbudget]) ?_ (hM .A).2.1 (hM .A).2.2
    hπreal hfield.1 hfield.2 hpc₀ hpc₃ hq₀cost hq₃cost
  intro V₀ hV₀mem hV₀cut hV₀edges
  have hlower₀ := (sep_real_slack hL μ t pe J φ V₀ hV₀mem (hM J).2.1 (hM J).2.2).1
  exact outside_prefix_gap μ t D₁ D₀ ξ h _ _ pe oe ze π I J V₀ hD₀ hξ' hhξ hr₀ hρ hrc hm₀
    hcenter hshares hπ hV₀mem hπstarts hQ hT hu0 hπvis hπcost hV₀edges hV₀cut
    (fun j' => h_pricedCost_eq_fullValue F hU P hP μ hμ t ht' L pe j' φ)
    (fun j' => h_layeredValue_eq_levelMin F hU P hP μ hμ t ht' L hL pe j' (hgroups' j') φ)
    (hM J).2.1 (hM J).2.2 hlower₀

/-- The outside bounds of y:outside, using the pending deterministic shell bound and scale growth.
-/
theorem outside_bounds_of_useful_of_inputs
    (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
        ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
          r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z :
            ℝ), 0 ≤ Z →
          shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
            c₁ uStar ε Cε lam i₀ r ω ≤
            ENNReal.ofReal Z →
          let o := cutSite ((k ^ 19)) i₀ y₀
          let Cst := CB * (1 + Z) ^ CB
          let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
          -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
          (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
            1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
              (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
                |S| ≤ Cst * scaleR μ r t) ∧
              (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
                ∀ v : ℝ, v ≤ 1 →
                  |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19))
                    i y)| ≤ v →
                  |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19))
                    j w)| ≤ v →
                  ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                    cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                    |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
          -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
          (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a
            b π →
            InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
              (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
              (∀ i j : ℕ, i ≤ j → j ≤ π.length →
                |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
              (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
                  |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                    Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
          -- (l:short) lower bounds on walks between sites of the square
          (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a
            b π →
            InSq x → InSq y →
              -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
              ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
                -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
                  reducedCost μ t (deriv (slopeCost μ) t) ω π))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_pricedCost_eq_fullValue : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (L : ℕ)
        (pr : LayerProblem) (J : Fin 2) (ω : Config 1) (W : FullWalk L pr.m),
        pricedCost μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω W.walk =
          fullValue μ t L pr (problemCls J) ω W)
    (h_layeredValue_eq_levelMin : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (L : ℕ) (_hL : 1 ≤ L)
        (pr : LayerProblem) (J : Fin 2) (_hJ : (pr.grp (problemCls J)).Nonempty) (ω : Config 1),
        layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω =
          levelMin μ t L pr (problemCls J) ω)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ,
      k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
      (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
      (z z' ζ : PairSample) (e f : Bool),
      (∀ i, 10 * Hs ≤ S i ∧ S i ≤ Smax) →
      MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw z z'
        ζ
        e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let _pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let _of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ)
      let err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) →
      ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ,
        optionValue μ t (k ^ 19) (respShift μ k t) pe J (primaryField ω) (auxField ω) W ≤
          levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) +
            (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) →
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S
          Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          witX μ t (k ^ 19) pe oe (sampleOf e z) (πw e) (clsOf l)
              (scaledCut (k ^ 19) r oe (-2)) +
              (if clsOf l = J then 0 else ξ / 2) * scaleR μ r t - err ≤
            optPrefix μ t (k ^ 19) (respShift μ k t) pe J (primaryField ω) W a₀ -
              ((levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z))).toReal -
                witC0 μ t (k ^ 19) pe oe (sampleOf e z) (πw e)) ∧
          witZ μ t (k ^ 19) pe oe (sampleOf e z) (πw e) .A (scaledCut (k ^ 19) r oe 2) - err ≤
            optSuffix μ t (k ^ 19) (respShift μ k t) pe (primaryField ω) W b₃ -
              witC0 μ t (k ^ 19) pe oe (sampleOf e z) (πw e) :=
  outside_bounds_of_useful_of_inputs_core h_compact_and_short_of_shellZ_le h_scaleR_growth
    h_pricedCost_eq_fullValue h_layeredValue_eq_levelMin F hU P hP μ hμ

end FPPCurvature
