/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Combining the two one-sided centre estimates at the visit cut (pl:4681–4683). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem typA_segment_split (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) {i m j : ℕ} (hi : i ≤ m) (hj : m ≤ j) :
    segmentReduced μ t ω π i j =
      segmentReduced μ t ω π i m + segmentReduced μ t ω π m j := by
  have split {a b : ℕ} (hab : a ≤ b) :
      reducedCost μ t (deriv (slopeCost μ) t) ω (π.drop a) =
        segmentReduced μ t ω π a b + reducedCost μ t (deriv (slopeCost μ) t) ω (π.drop b) := by
    have H := compact_reducedCost_split μ t ω π hab
    have h := compact_reducedCost_split μ t ω π (Nat.le_refl a)
    have hz : segmentReduced μ t ω π a a = 0 := by
      simp [segmentReduced, segmentCost, tangentLine]
    rw [hz, add_zero] at h
    linarith only [H, h]
  linarith only [split hi, split hj, split (hi.trans hj)]

/-- A two-sided estimate follows from the one-sided estimates by splitting across the visit cut.
The temporal order across that cut ensures that each of the two increments is at most the total. -/
theorem typA_center_join (μ : PtNorm 1) (t r C : ℝ) (L : ℕ) (o : Vertex 1) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (m : ℕ)
    (hr : 0 < r) (hC : 0 < C) (hm : m ≤ π.length)
    (hmU : |scaledU o r (π.getVert m)| ≤ 1)
    (hleft : ∀ i ≤ m, scaledU o r (π.getVert i) ≤ scaledU o r (π.getVert m))
    (hright : ∀ j, m ≤ j → j ≤ π.length → scaledU o r (π.getVert m) ≤ scaledU o r (π.getVert j))
    (hSide : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      let S := fun i : ℕ => i ≤ π.length ∧ 0 ≤ σ * ((i : ℤ) - m) ∧
        (σ * ((π.getVert i).1 - (π.getVert m).1) : ℝ) ≤ 10 * r
      (∀ i, S i → |scaledY μ t o r (π.getVert i)| ≤ C) ∧
      (∀ i j, S i → S j → i ≤ j → |segmentReduced μ t ω π i j| ≤ C * scaleR μ r t) ∧
      (∀ i j, S i → S j → ∀ v : ℝ, v ≤ 1 →
        |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
        |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
          C * (v + L / r) ^ (1 / 20 : ℝ))) :
    (∀ i : ℕ, i ≤ π.length → |scaledU o r (π.getVert i)| ≤ 8 →
      |scaledY μ t o r (π.getVert i)| ≤ 2 * C) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ π.length →
      |scaledU o r (π.getVert i)| ≤ 8 → |scaledU o r (π.getVert j)| ≤ 8 →
      |segmentReduced μ t ω π i j| ≤ (2 * C) * scaleR μ r t) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ π.length →
      |scaledU o r (π.getVert i)| ≤ 8 → |scaledU o r (π.getVert j)| ≤ 8 → ∀ v : ℝ, v ≤ 1 →
      |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
      |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
        (2 * C) * (v + L / r) ^ (1 / 20 : ℝ)) := by
  let U (i : ℕ) := scaledU o r (π.getVert i)
  let Y (i : ℕ) := scaledY μ t o r (π.getVert i)
  let S (σ : ℤ) (i : ℕ) := i ≤ π.length ∧ 0 ≤ σ * ((i : ℤ) - m) ∧
        (σ * ((π.getVert i).1 - (π.getVert m).1) : ℝ) ≤ 10 * r
  have hs (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (i : ℕ) (hi : i ≤ π.length) (hU : |U i| ≤ 8)
      (ho : 0 ≤ σ * ((i : ℤ) - m)) : S σ i := by
    refine ⟨hi, ho, ?_⟩
    have hdiff : ((π.getVert i).1 : ℝ) - (π.getVert m).1 = (U i - U m) * r := by
      simp only [U, scaledU, Int.cast_sub, ← sub_div, div_mul_cancel₀ _ hr.ne']
      ring
    change |U m| ≤ 1 at hmU
    rw [hdiff]
    rcases hσ with rfl | rfl
    · simp only [Int.cast_one, one_mul]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [(abs_le.mp hU).2, (abs_le.mp hmU).1]) hr.le
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [(abs_le.mp hU).1, (abs_le.mp hmU).2]) hr.le
  have hmU8 : |U m| ≤ 8 := hmU.trans (by norm_num)
  have hl i (hi : i ≤ m) (hU : |U i| ≤ 8) : S (-1) i :=
    hs _ (Or.inr rfl) i (hi.trans hm) hU (by omega)
  have hh i (hi : m ≤ i) (hi' : i ≤ π.length) (hU : |U i| ≤ 8) : S 1 i :=
    hs _ (Or.inl rfl) i hi' hU (by omega)
  obtain ⟨hYL, hQL, hML⟩ := hSide (-1) (Or.inr rfl)
  obtain ⟨hYR, hQR, hMR⟩ := hSide 1 (Or.inl rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hu
    by_cases h : i ≤ m
    · exact (hYL i (hl i h hu)).trans (by linarith)
    · exact (hYR i (hh i (by omega) hi hu)).trans (by linarith)
  · intro i j hij hj hiU hjU
    have hQ : 0 ≤ scaleR μ r t := (FPPLattice.Provider.scaleR_spec μ hr t).1.le
    have hsmall : C * scaleR μ r t ≤ (2 * C) * scaleR μ r t :=
      mul_le_mul_of_nonneg_right (by linarith) hQ
    by_cases hmj : j ≤ m
    · exact (hQL i j (hl i (hij.trans hmj) hiU) (hl j hmj hjU) hij).trans hsmall
    by_cases hmi : m ≤ i
    · exact (hQR i j (hh i hmi (hij.trans hj) hiU) (hh j (hmi.trans hij) hj hjU) hij).trans hsmall
    have him : i ≤ m := by omega
    have hmj' : m ≤ j := by omega
    rw [typA_segment_split μ t ω π him hmj']
    calc
      _ ≤ |segmentReduced μ t ω π i m| + |segmentReduced μ t ω π m j| := abs_add_le _ _
      _ ≤ _ := by
        have h₁ := hQL i m (hl i him hiU) (hl m le_rfl hmU8) him
        have h₂ := hQR m j (hh m le_rfl hm hmU8) (hh j hmj' hj hjU) hmj'
        linarith only [h₁, h₂]
  · intro i j hij hj hiU hjU v hv huv
    have hv₀ := (abs_nonneg _).trans huv
    have hsmall : C * (v + L / r) ^ (1 / 20 : ℝ) ≤ (2 * C) * (v + L / r) ^ (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)
    by_cases hmj : j ≤ m
    · exact (hML i j (hl i (hij.trans hmj) hiU) (hl j hmj hjU) v hv huv).trans hsmall
    by_cases hmi : m ≤ i
    · exact
        (hMR i j (hh i hmi (hij.trans hj) hiU) (hh j (hmi.trans hij) hj hjU) v hv huv).trans hsmall
    have him : i ≤ m := by omega
    have hmj' : m ≤ j := by omega
    have hu₁ : |U m - U i| ≤ v := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hleft i him))]
      linarith only [le_abs_self (U j - U i), huv, hright j hmj' hj]
    have hu₂ : |U j - U m| ≤ v := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hright j hmj' hj))]
      linarith only [le_abs_self (U j - U i), huv, hleft i him]
    have hb₁ := hML i m (hl i him hiU) (hl m le_rfl hmU8) v hv hu₁
    have hb₂ := hMR m j (hh m le_rfl hm hmU8) (hh j hmj' hj hjU) v hv hu₂
    change |Y j - Y i| ≤ _
    rw [show Y j - Y i = (Y m - Y i) + (Y j - Y m) by ring]
    exact (abs_add_le ..).trans (by linarith only [hb₁, hb₂])

private theorem typA_columns_closed {L : ℕ} (hL : 1 ≤ L) {a b y w : ℤ} (hab : a ≤ b)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (h : IsLayeredWalk L a b p) (i : ℕ) :
    a * L ≤ (p.getVert i).1 ∧ (p.getVert i).1 ≤ b * L := by
  by_cases hn : p.Nil
  · have he := p.getVert_of_length_le (i := i) (by
      rw [Walk.length_eq_zero_iff.mpr hn]
      omega)
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_right hab (by positivity), le_rfl⟩
  · exact compact_walk_columns hL p h hn _ (p.getVert_mem_support i)

/-- The chosen transition occurs on a cut, and vertices before and after the transition
are on their respective sides in the first coordinate. -/
theorem typA_cutIndex_controls {L m : ℕ} (hL : 1 ≤ L) (W : FullWalk L m) (c : ℕ) :
    let q := cutIndex L c W.walk
    q ≤ W.walk.length ∧ (∃ i : ℤ, (W.walk.getVert q).1 = i * L) ∧
    (∀ i ≤ q, (W.walk.getVert i).1 ≤ (W.walk.getVert q).1) ∧
    (∀ i, q ≤ i → i ≤ W.walk.length → (W.walk.getVert q).1 ≤ (W.walk.getVert i).1) := by
  classical
  dsimp only
  by_cases hc : c ≤ m
  · obtain ⟨p, q, he, hp, hq⟩ := exists_append_walkCutHeight hL
      (show (0 : ℤ) ≤ c by positivity) (show (c : ℤ) ≤ m by exact_mod_cast hc) W.walk W.layered
    have hidx : cutIndex L c (p.append q) = p.length := by
      let F := fun d : (latticeGraph 1).Dart => decide ((c : ℤ) ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
      change (p.append q).darts.findIdx F = p.length
      rw [Walk.darts_append, List.findIdx_append]
      have h₁ : p.darts.findIdx F = p.darts.length :=
        List.findIdx_eq_length_of_false fun d hd => decide_eq_false ((hp.1 d hd).2.2.not_ge)
      have h₂ : q.darts.findIdx F = 0 := by
        cases hh : q.darts with
        | nil => rfl
        | cons d ds =>
          have hd : d ∈ q.darts := by rw [hh]; exact List.mem_cons_self
          rw [List.findIdx_cons]
          simp only [F, decide_eq_true (hq.1 d hd).2.1, ite_true]
      simp only [h₁, lt_self_iff_false, h₂, ite_false, zero_add, Walk.length_darts]
    rw [he, hidx, Walk.length_append]
    have heq : ((p.append q).getVert p.length).1 = (c : ℤ) * L := by
      rw [Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]
      rfl
    refine ⟨by omega, ⟨c, heq⟩, ?_, ?_⟩
    · intro i hi
      rw [heq, Walk.getVert_append', ite_eq_left hi]
      exact (typA_columns_closed hL (by positivity) p hp i).2
    · intro i hi _
      rw [heq]
      rcases hi.eq_or_lt with rfl | hi
      · exact heq.ge
      · rw [Walk.getVert_append', ite_eq_right hi.not_ge]
        exact (typA_columns_closed hL (by exact_mod_cast hc) q hq (i - p.length)).1
  · have hidx : cutIndex L c W.walk = W.walk.length := by
      unfold cutIndex
      rw [← Walk.length_darts]
      apply List.findIdx_eq_length_of_false
      intro d hd
      exact decide_eq_false (by have := (W.layered.1 d hd).2.2; omega)
    rw [hidx, Walk.getVert_length]
    refine ⟨le_rfl, ⟨m, rfl⟩, fun i _ => (typA_columns_closed hL (by positivity) W.walk W.layered
    i).2, ?_⟩
    intro i hi hi'
    rw [show i = W.walk.length by omega, Walk.getVert_length]

/-- The uniform centre estimate applies to a class-near-minimizer: each layered competitor with
the same initial vertex has the same initial price, so the priced slack bounds its tilt-cost gap. -/
theorem typA_centerBound_of_sides (μ : PtNorm 1) (t r C : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (ω : RSample) (hL : 1 ≤ L) (hr : 0 < r) (hC : 0 < C)
    (hprice : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hfin : ∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (hside : ∀ (J : Cls) (y w : ℤ)
      (π : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w)),
      y ∈ pr.grp J → IsLayeredWalk L 0 pr.m π →
      (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w')),
        IsLayeredWalk L 0 pr.m π' →
        (walkCost (primaryField ω) π : ℝ) - pr.q * (w - y) ≤
          (walkCost (primaryField ω) π' : ℝ) - pr.q * (w' - y) + 10 * scaleR μ r t) →
      ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * L →
        |scaledU (siteVertex L d o) r (π.getVert m₀)| ≤ 1 →
        |scaledY μ t (siteVertex L d o) r (π.getVert m₀)| ≤ 1 →
        ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
          let S := fun i : ℕ => i ≤ π.length ∧ 0 ≤ σ * ((i : ℤ) - m₀) ∧
            (σ * ((π.getVert i).1 - (π.getVert m₀).1) : ℝ) ≤ 10 * r
          (∀ i, S i → |scaledY μ t (siteVertex L d o) r (π.getVert i)| ≤ C) ∧
          (∀ i j, S i → S j → i ≤ j → |segmentReduced μ t (primaryField ω) π i j| ≤ C * scaleR μ r
          t) ∧
          (∀ i j, S i → S j → ∀ v : ℝ, v ≤ 1 →
            |scaledU (siteVertex L d o) r (π.getVert j) - scaledU (siteVertex L d o) r (π.getVert
            i)| ≤ v →
            |scaledY μ t (siteVertex L d o) r (π.getVert j) -
                scaledY μ t (siteVertex L d o) r (π.getVert i)| ≤
              C * (v + L / r) ^ (1 / 20 : ℝ))) :
    CenterBound μ t L d pr o r (2 * C) ω := by
  intro J W hW hvisit
  have hstart : W.y₀ ∈ pr.grp J := by
    by_contra hn
    simp only [fullValue, arrival, ite_eq_right hn, EReal.top_add_coe] at hW
    exact (EReal.add_lt_top (hfin J) (EReal.coe_ne_top _)).not_ge hW
  obtain ⟨c, hcU, hcY⟩ := hvisit
  obtain ⟨hlen, ⟨i', hcol⟩, hleft, hright⟩ := typA_cutIndex_controls hL W c
  have hl i (hi : i ≤ cutIndex L c W.walk) : scaledU (siteVertex L d o) r (W.walk.getVert i) ≤
      scaledU (siteVertex L d o) r (cutPoint L c W.walk) := by
    apply div_le_div_of_nonneg_right _ hr.le
    rw [Int.cast_le]
    exact sub_le_sub_right (hleft i hi) _
  have hh i (hi : cutIndex L c W.walk ≤ i) (hi' : i ≤ W.walk.length) : scaledU (siteVertex L d o) r
    (cutPoint L c W.walk) ≤
        scaledU (siteVertex L d o) r (W.walk.getVert i) := by
    apply div_le_div_of_nonneg_right _ hr.le
    rw [Int.cast_le]
    exact sub_le_sub_right (hright i hi hi') _
  have hsl : ∀ (w' : ℤ)
      (π' : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m w')),
      IsLayeredWalk L 0 pr.m π' →
      (walkCost (primaryField ω) W.walk : ℝ) - pr.q * (W.y₁ - W.y₀) ≤
        (walkCost (primaryField ω) π' : ℝ) - pr.q * (w' - W.y₀) + 10 * scaleR μ r t := by
    intro w' π' hπ'
    let W' : FullWalk L pr.m := ⟨W.y₀, w', π', hπ'⟩
    have hmin : levelMin μ t L pr J (primaryField ω) ≤ fullValue μ t L pr J (primaryField ω) W' :=
    by
      calc
        _ ≤ arrival μ t L pr J (primaryField ω) 0 W'.y₀ +
              continuation μ t L pr (primaryField ω) 0 W'.y₀ :=
          iInf_le (fun y => arrival μ t L pr J (primaryField ω) 0 y +
            continuation μ t L pr (primaryField ω) 0 y) _
        _ ≤ _ := by
          have hcont : continuation μ t L pr (primaryField ω) 0 W'.y₀ ≤
              (kernelCost μ t (primaryField ω) W'.walk : EReal) +
              ((-((pr.q - deriv (slopeCost μ) t) * W'.y₁) : ℝ) : EReal) := by
            rw [continuation_eq_iInf_layeredWalk μ t L pr _ 0 (Nat.zero_le _)]
            exact (iInf_le _ W'.y₁).trans ((iInf_le _ W'.walk).trans (iInf_le _ W'.layered))
          rw [fullValue, add_assoc]
          exact add_le_add_right hcont _
    have hslack := hW.trans (add_le_add_left hmin (↑(scaleR μ r t) : EReal))
    simp only [fullValue, W', arrival, ite_eq_left hstart, ← EReal.coe_add, EReal.coe_le_coe_iff,
      kernelCost, hprice, tangentLine, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_mul] at hslack
    have hQ := (FPPLattice.Provider.scaleR_spec μ hr t).1
    linear_combination (norm := ring_nf) hslack + 9 * hQ.le
    change (walkCost (primaryField ω) W.walk : ℝ) + (walkCost (primaryField ω) π' : ℝ) -
      (walkCost (primaryField ω) π' : ℝ) - (walkCost (primaryField ω) W.walk : ℝ) ≤ 0
    rw [add_sub_cancel_right, sub_self]
  obtain ⟨hY, hQ, hM⟩ := typA_center_join μ t r C L (siteVertex L d o) (primaryField ω) W.walk
    (cutIndex L c W.walk) hr hC hlen (hcU.trans (by norm_num)) hl hh
    (hside J W.y₀ W.y₁ W.walk hstart W.layered hsl _ i' hlen hcol (hcU.trans (by norm_num)) hcY)
  refine ⟨hY, hQ, ?_⟩
  intro i j hi hj hiU hjU v hv huv
  rcases le_total i j with hij | hji
  · exact hM i j hij hj hiU hjU v hv huv
  · rw [abs_sub_comm] at huv ⊢
    exact hM j i hji hi hjU hiU v hv huv

end FPPCurvature
