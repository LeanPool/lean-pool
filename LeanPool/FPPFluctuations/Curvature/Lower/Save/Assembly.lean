/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Route
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Save.Cost
public import LeanPool.FPPFluctuations.Curvature.Lower.Save.Exceptional
import LeanPool.FPPFluctuations.Curvature.Lower.Save.Ray
import LeanPool.FPPFluctuations.Lattice.PowSave.Detour
import LeanPool.FPPFluctuations.Lattice.PowSave.Switch
import LeanPool.FPPFluctuations.Lattice.PowSave.Winner
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.Exploration.Offers
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPFluctuations.Lattice.Crude.Radius
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Assembly of the transferred route and the fresh detour at a switch
(pl:1420–1448, 1527–1529), shared by the two movement schedules. -/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

/-- The probability of a fresh-edge constraint with a strictly positive tolerance. -/
theorem planarSave_probability_pos (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (e : ℝ) (he : 0 < e) (N : ℕ) :
    0 < (F (Iic (minWeight F + Real.toNNReal e)) ^ N).toReal ∧
    ENNReal.ofReal (F (Iic (minWeight F + Real.toNNReal e)) ^ N).toReal =
      F (Iic (minWeight F + Real.toNNReal e)) ^ N := by
  let b := minWeight F + Real.toNNReal e
  have hb := reg_measure_Iic_pos_of_minWeight_lt F
    (show minWeight F < b from lt_add_of_pos_right _ (Real.toNNReal_pos.mpr he))
  have hfin : F (Iic b) ^ N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (by simpa only [one_pow] using pow_le_pow_left' (prob_le_one : F (Iic b) ≤ 1) N)
  have hne : F (Iic b) ≠ 0 := by
    intro hz
    exact hb.ne' (by simp only [Measure.real, hz, ENNReal.toReal_zero])
  exact ⟨ENNReal.toReal_pos (pow_ne_zero _ hne) hfin, ENNReal.ofReal_toReal hfin⟩

/-- At fixed scales, splice the minimizing first-family prefix onto the switch route and
replace its terminal segment by the three short paths. -/
theorem planarSave_at_fixed_scale (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {κ : ℝ} (hκ : 0 < κ)
    {n m K : ℕ} (hn₂ : 2 ≤ n) {A a l H S D D₀ cstar β ε e : ℝ} {N : ℕ}
    (hm : 1 ≤ (m : ℝ)) (hβ : 0 ≤ β) (hml : l ≤ (m : ℝ) / 100)
    (hleft : D₀ * S + 1 ≤ β * (m : ℝ)) (hmR : 2 * (D * S + 1) ≤ (m : ℝ))
    (hcol : D * S + 1 < β * ((m : ℝ) / 4))
    (hls : l ≤ Real.sqrt S)
    (hlenN : 3 * (2 * ⌈D * S⌉₊ + 1) ^ 2 ≤ N)
    (he : 0 ≤ e) (heN : e * N ≤ 1) (hsaveS : 6 ≤ cstar * S)
    {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} (hord : PowOrderedOffers μ κ I J g₁ g₂ f)
    {G : Set (Config 1)} (hG : MeasurableSet G) (hGmass : P Gᶜ ≤ ENNReal.ofReal (ε / 2))
    (hε : 0 < ε)
    (hlocal : MeasurableSet (powSaveExceptional μ n K A a l H (powCompetition n I J g₁ g₂ f) univ) ∧
      (volume.prod P) (powSaveExceptional μ n K A a l H (powCompetition n I J g₁ g₂ f) univ) ≤
        ENNReal.ofReal (ε / 2))
    (hdir : ∀ ω ∈ G, ∀ k ∈ I ∪ J, ∀ (y : ℤ) (q : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
      PowNearTerminal n ω f k y q 3 → ∀ j ≤ q.length,
      PowRegularFrom μ n (q.getVert j) K A a ((m : ℝ) / 100) ω → ForwardAt q j m β)
    (hdetour : ∀ (lag : ℝ) (ω : Config 1) (i j y : ℤ)
      (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ)
      (γ : (latticeGraph 1).Walk (vtx 0 i) (Q.getVert (r + 1)))
      (γ' : (latticeGraph 1).Walk (Q.getVert (r + 1)) (vtx n y)),
      IsSwitchConfig n I J g₁ g₂ f lag ω i j y Q r γ γ' →
      let z := Q.getVert r
      let z' := Q.getVert (r + 1)
      D₀ * S ≤ (z.1 : ℝ) →
      (∀ x ∈ stripCompareBox z 1, PowRegularFrom μ n x K A a (Real.sqrt S) ω) →
      ∃ (k₁ : ℕ) (u w : Vertex 1) (σ₁ : (latticeGraph 1).Walk (γ.getVert k₁) u)
        (σ₂ : (latticeGraph 1).Walk u w) (σ₃ : (latticeGraph 1).Walk w z'),
        k₁ ≤ γ.length ∧
        σ₁.IsPath ∧ σ₂.IsPath ∧ σ₃.IsPath ∧
        IsStripWalk 0 n σ₁ ∧ IsStripWalk 0 n σ₂ ∧ IsStripWalk 0 n σ₃ ∧
        (∀ x ∈ σ₁.support ++ σ₂.support ++ σ₃.support, ‖point x - point z‖ ≤ D * S) ∧
        (∀ x ∈ σ₂.support, PowStrictSecond n I J g₁ g₂ lag ω x) ∧
        ENNReal.ofReal ((walkCost ω σ₁ : ℝ) + (minWeight F : ℝ) * σ₂.length +
            (walkCost ω σ₃ : ℝ) + cstar * S) ≤
          stripTime 0 n ω (γ.getVert k₁) z')
    (L : ℝ × Config 1 → ℝ≥0∞)
    (hcopyL : ∀ᵐ lag : ℝ ∂volume,
      ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
        (∀ᵐ ω ∂P, PowCopyTrace n m I J g₁ g₂ lag ω (copy ω)) ∧
        Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
        (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
        (∀ᵐ ω ∂P, ∀ ξ : Config 1,
          ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
            i ∈ (if move then I else J) → IsStripWalk 0 n γ →
            (∀ x : Vertex 1, γ.support.count x ≤ 2) →
            (∀ x ∈ γ.support, if move then PowStrictFirst n I J g₁ g₂ lag ω x
              else PowStrictSecond n I J g₁ g₂ lag ω x) →
            (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
              (powCompetition n I J g₁ g₂ f).U ω lag + 3 →
            (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
              (γ.getVert j) (γ.getVert (j + 1))) ≤ L (lag, ω))) :
    ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
      (volume.prod P) B ≤ ENNReal.ofReal ε ∧
      (∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I J g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
          (∀ᵐ ω ∂P, (∀ ξ : Config 1,
            powShiftedTwoMin n m (powFill (copy ω) ω ξ) I J g₁ g₂ f lag ≤
              (powCompetition n I J g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
            ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I J g₁ g₂ f lag →
              F (Iic (minWeight F + Real.toNNReal e)) ^ N ≤ P {ξ |
                powShiftedTwoMin n m (powFill (copy ω) ω ξ) I J g₁ g₂ f lag + 2 ≤
                  (powCompetition n I J g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))) := by
  classical
  let B₀ := powSaveExceptional μ n K A a l H (powCompetition n I J g₁ g₂ f) univ
  let W := {z : ℝ × Config 1 | PowSwitch n (4 * m : ℝ) z.2 I J g₁ g₂ f z.1 ∧ z.2 ∉ G}
  obtain ⟨hW, hWmass⟩ := planarSave_switch_bad_mass P n (4 * m : ℝ) I J g₁ g₂ f G hG
  refine ⟨B₀ ∪ W, hlocal.1.union hW, ?_, ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add hlocal.2 (hWmass.trans hGmass)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hIJ : I.Nonempty ∧ J.Nonempty := by
    rcases hord.2 with ⟨i, j, _, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, _, _, _⟩
    · exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩
    · exact ⟨⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩, ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩⟩
  have hnZ : (0 : ℤ) + 2 ≤ n := by exact_mod_cast hn₂
  have hsrc (T : Finset ℤ) : ∀ x ∈ T.image (vtx 0), InStrip 0 n x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨le_rfl, Int.natCast_nonneg n⟩
  have hnt := ae_ae_offerNoTies P hnZ (I.image (vtx 0)) (J.image (vtx 0))
    (hIJ.1.image _) (hIJ.2.image _) (hsrc I) (hsrc J) (fun x => g₁ (x.2 0)) (fun x => g₂ (x.2 0))
  have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hU.assumptionW.2 P hP
  have hmin := ae_exists_famMin_eq_of_vertical_gap F hU.exp_moment hU.assumptionW.2 P hP μ hμ κ hκ
  filter_upwards [hcopyL, hnt] with lag hcl hntl
  obtain ⟨copy, htrace, hmeas, hlaw, hcost⟩ := hcl
  refine ⟨copy, htrace, hmeas, hlaw, ?_⟩
  filter_upwards [htrace, hcost, hntl, hgeo, hmin, ae_minWeight_le_config hP]
    with ω htr hexc hntω hgω hminω hwω
  refine ⟨fun ξ => powSave_nonincrease hn₂ lag ω (powFill (copy ω) ω ξ) (L (lag, ω))
    hIJ.1 hIJ.2 hntω (hminω n (by omega) I hIJ.1 g₁ f hord.1)
    (hminω n (by omega) J hIJ.2 (fun i => g₂ i + lag) f hord.1) (hexc ξ), ?_⟩
  intro hBω hswitch
  have hBω₀ : (lag, ω) ∉ B₀ := fun h => hBω (Or.inl h)
  have hωG : ω ∈ G := not_not.mp fun h => hBω (Or.inr ⟨hswitch, h⟩)
  obtain ⟨hu₁, hu₂, i, j, y, q, r, hi, hj, hsep, hr, hq, hqp, hqc, hqnear, hfam, hbefore,
    hafter, hip⟩ := hswitch
  let z := q.getVert r
  let z' := q.getVert (r + 1)
  have hs₀ (k : ℤ) : InStrip 0 n (vtx 0 k) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hz' : InStrip 0 n z' := contact_support_inStrip q hq (hs₀ j) (q.getVert_mem_support (r + 1))
  obtain ⟨γ, hγ, hγp, hγc⟩ := hgω 0 n hnZ (vtx 0 i) z' (hs₀ i) hz'
  let γ' := q.drop (r + 1)
  let route := γ.append γ'
  have hqNear := powSave_second_near q hu₁ hu₂ hqnear
  obtain ⟨hroute, hcount, htyp, hactive, hrouteNear⟩ :=
    powSave_splice q hr hj hq hqp hqc hafter γ hi hγ hγp hγc hip hqNear
  have hcon := powSave_switch_contact hn₂ q hr hj hq (hbefore _ le_rfl) (hafter _ (by omega) (by
  omega)) hqNear
  have hreg := (powSave_regular_of_notMem_exceptional hBω₀ hcon).2
  have hel (x : Vertex 1) (hx : x ∈ stripCompareBox z 1) (R : ℝ) (hR : l ≤ R) :
      PowRegularFrom μ n x K A a R ω := fun r hr hRr => hreg x hx r hr (hR.trans hRr)
  have hstep : ‖point z' - point z‖ ≤ 1 := (norm_point_sub_point_of_adj (q.adj_getVert_succ
  hr).symm).le
  have hzbox : z ∈ stripCompareBox z 1 := stripCompare_mem_box (by simp)
  have hz'box : z' ∈ stripCompareBox z 1 := stripCompare_mem_box (by simpa only [Nat.cast_one]
  using hstep)
  have hnearq := powTransfer_nearTerminal (I := I) (g₁ := g₁) false q hj hq hqNear
  have hnearp := powTransfer_nearTerminal (J := J) (g₂ := g₂) true route hi hroute hrouteNear
  have hsRoute : γ.length ≤ route.length := by dsimp only [route]; rw [Walk.length_append]; omega
  have hsVert : route.getVert γ.length = z' := by
    rw [show route = γ.append γ' from rfl, Walk.getVert_append, ite_eq_right (Nat.lt_irrefl _),
      Nat.sub_self, Walk.getVert_zero]
  have hfq : ForwardAt q r m β :=
    hdir ω hωG j (Finset.mem_union_right _ hj) y q hnearq r hr.le (hel z hzbox _ hml)
  have hfp : ForwardAt route γ.length m β :=
    hdir ω hωG i (Finset.mem_union_left _ hi) y route hnearp γ.length hsRoute
      (by rw [hsVert]; exact hel z' hz'box _ hml)
  have hzleft := planarSave_switch_left q route hr hsVert hfq hfp hsep hm hβ hleft
  have hswitchConfig : IsSwitchConfig n I J g₁ g₂ f lag ω i j y q r γ γ' :=
    ⟨hr, hntω, hi, hj, hqp, hq, hqc, hqNear, hfam, hbefore, hafter, hγp, hγ, hγc, hip,
      fun x hx => htyp x (Walk.support_subset_support_append_left _ _ hx),
      fun k _ => Walk.drop_getVert q (r + 1) k, Walk.drop_length _ _, hrouteNear⟩
  obtain ⟨k, u, w, p₁, p₂, p₃, hk, hp₁, hp₂, hp₃, hstrip₁, hstrip₂, hstrip₃, hbox, hmid, hsave⟩ :=
    hdetour lag ω i j y q r γ γ' hswitchConfig hzleft (fun x hx => hel x hx _ hls)
  let detour := p₁.append (p₂.append p₃)
  have hds : IsStripWalk 0 n detour := hstrip₁.append (hstrip₂.append hstrip₃)
  have hdist (x : Vertex 1) (hx : x ∈ detour.support) : ‖point x - point z‖ ≤ D * S := by
    apply hbox x
    simpa only [detour, Walk.mem_support_append_iff, List.mem_append, or_assoc] using hx
  have hkv : route.getVert k = γ.getVert k :=
    by rw [show route = γ.append γ' from rfl, Walk.getVert_append', ite_eq_left hk]
  have hkstrip := contact_support_inStrip route hroute (hs₀ i) (route.getVert_mem_support k)
  rw [hkv] at hkstrip
  have hshift (x : Vertex 1) (hx : x ∈ detour.support) :
      PowStrictFirst n I J g₁ g₂ lag ω (x + vtx 0 (-(m : ℤ))) := by
    have hxs := contact_support_inStrip detour hds hkstrip hx
    have htriangle := norm_sub_le_norm_sub_add_norm_sub (point x) (point z) (point z')
    rw [norm_sub_rev (point z)] at htriangle
    exact planarSave_shift_strictFirst hn₂ hβ hmR hcol hord hIJ.2 hi route hroute hfp
      hactive htyp hxs (by rw [hsVert]; exact htriangle.trans (add_le_add (hdist x hx) hstep))
      hntω (fun u w hu hw => by
        obtain ⟨γ, hg, _, hc⟩ := hgω 0 n hnZ u w hu hw
        exact ⟨γ, hg, hc⟩)
  let R := ⌈D * S⌉₊
  let b := minWeight F + Real.toNNReal e
  have hbounding (x : Vertex 1) (hx : x ∈ p₁.support ++ p₂.support ++ p₃.support) :
      ‖point x - point z‖ ≤ (R : ℝ) := (hbox x hx).trans (Nat.le_ceil _)
  have hl₁ := planarSave_length_le_box p₁ hp₁ (fun x hx =>
    hbounding x (List.mem_append_left _ (List.mem_append_left _ hx)))
  have hl₂ := planarSave_length_le_box p₂ hp₂ (fun x hx =>
    hbounding x (List.mem_append_left _ (List.mem_append_right _ hx)))
  have hl₃ := planarSave_length_le_box p₃ hp₃ (fun x hx =>
    hbounding x (List.mem_append_right _ hx))
  have hlen : p₁.length + p₂.length + p₃.length ≤ N := by
    change 3 * (2 * R + 1) ^ 2 ≤ N at hlenN
    omega
  have hb : (b : ℝ) = (minWeight F : ℝ) + e := by
    simp only [b, NNReal.coe_add, Real.coe_toNNReal _ he]
  have hbω (d : Edge 1) : (b : ℝ) ≤ ω d + e := by
    rw [hb]
    exact add_le_add_left (NNReal.coe_le_coe.mpr (hwω d)) _
  have hprob := powSave_fresh_detour_probability F P hP htr p₁ p₂ p₃ hlen hmid hshift b e he hbω
  refine hprob.trans (measure_mono ?_)
  intro ξ hcheap
  let ρ := powFill (copy ω) ω ξ
  have hc : (walkCost (translate (vtx 0 (-(m : ℤ))) ρ) detour : ℝ) ≤
      (walkCost ω p₁ : ℝ) + walkCost ω p₃ + e * (p₁.length + p₃.length) + (b : ℝ) * p₂.length :=
      hcheap
  have hfinite := stripTime_lt_top hnZ ω hkstrip hz'
  have hnonneg : 0 ≤ (walkCost ω p₁ : ℝ) + (minWeight F : ℝ) * p₂.length +
      (walkCost ω p₃ : ℝ) + cstar * S := by
    have hproduct : 0 ≤ cstar * S := by linarith only [hsaveS]
    positivity
  have hcostOld := ENNReal.toReal_mono hfinite.ne hsave
  rw [ENNReal.toReal_ofReal hnonneg] at hcostOld
  have hlenReal : (p₁.length : ℝ) + p₂.length + p₃.length ≤ N := by exact_mod_cast hlen
  have hbudget := (mul_le_mul_of_nonneg_left hlenReal he).trans heN
  rw [hb] at hc
  have hsaveReal : (walkCost (translate (vtx 0 (-(m : ℤ))) ρ) detour : ℝ) + 5 ≤
      (stripTime 0 n ω (γ.getVert k) z').toReal := by
    nlinarith only [hcostOld, hc, hbudget, hsaveS]
  let hdet := detour.copy hkv.symm hsVert.symm
  have hdetStrip : IsStripWalk 0 n hdet := fun d hd =>
    hds d (by simpa only [hdet, Walk.darts_copy] using hd)
  have hdetCost : (walkCost (translate (vtx 0 (-(m : ℤ))) ρ) hdet : ℝ) + 5 ≤
      (stripTime 0 n ω (route.getVert k) (route.getVert γ.length)).toReal := by
    simpa only [hdet, CurvatureVariance.Infra.Geodesics.walkCost_copy, hkv, hsVert] using hsaveReal
  exact planarSave_replacement_le lag ω ρ route hroute hi hk hdet hdetStrip hdetCost hrouteNear
    (hexc ξ true i y route hi hroute hcount htyp hrouteNear)

end FPPCurvature
