/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Portion
import LeanPool.FPPFluctuations.Curvature.Identity.Center.SideGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Offsets
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! Transporting the compactness bounds from an enclosing portion to its original walk indices. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem center_take_drop_getVert {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {i j m : ℕ} (him : i ≤ m) (hmj : m ≤ j) :
    ((π.drop i).take (j - i)).getVert (m - i) = π.getVert m := by
  rw [Walk.take_getVert, min_eq_right (by omega), Walk.drop_getVert, Nat.add_sub_of_le him]

private theorem center_take_drop_segmentReduced (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {i j m m' : ℕ} (him : i ≤ m) (hmm : m ≤ m') (hmj : m' ≤ j) :
    segmentReduced μ t ω ((π.drop i).take (j - i)) (m - i) (m' - i) =
      segmentReduced μ t ω π m m' := by
  rw [segmentReduced, segmentReduced, center_take_drop_getVert π him (hmm.trans hmj),
    center_take_drop_getVert π (him.trans hmm) hmj]
  unfold segmentCost
  rw [Walk.darts_take, Walk.darts_drop, List.drop_take, List.drop_drop, List.take_take]
  rw [show i + (m - i) = m by omega, show m' - i - (m - i) = m' - m by omega,
    min_eq_left (by omega)]

/-- Applying the walk part of l:compact to an enclosing portion gives the three estimates
at any subset of the original walk's indices contained in that portion. -/
theorem center_transfer_compact (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y o : Vertex 1} (π : (latticeGraph 1).Walk x y) (i j : ℕ) (hj : j ≤ π.length)
    (r L C : ℝ) (OnSide : ℕ → Prop) (hinside : ∀ m, OnSide m → i ≤ m ∧ m ≤ j)
    (hcompact :
      let p := (π.drop i).take (j - i)
      (∀ v ∈ p.support, |scaledY μ t o r v| ≤ C) ∧
      (∀ m m' : ℕ, m ≤ m' → m' ≤ p.length →
        |segmentReduced μ t ω p m m'| ≤ C * scaleR μ r t) ∧
      (∀ m m' : ℕ, m ≤ p.length → m' ≤ p.length → ∀ v : ℝ, v ≤ 1 →
        |scaledU o r (p.getVert m') - scaledU o r (p.getVert m)| ≤ v →
          |scaledY μ t o r (p.getVert m') - scaledY μ t o r (p.getVert m)| ≤
            C * (v + L / r) ^ (1 / 20 : ℝ))) :
    (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ C) ∧
    (∀ m m', OnSide m → OnSide m' → m ≤ m' →
      |segmentReduced μ t ω π m m'| ≤ C * scaleR μ r t) ∧
    (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
      |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
        |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
          C * (v + L / r) ^ (1 / 20 : ℝ)) := by
  let p := (π.drop i).take (j - i)
  have hpLen : p.length = j - i := by
    dsimp only [p]
    rw [Walk.take_length, Walk.drop_length, min_eq_left (Nat.sub_le_sub_right hj i)]
  have hpVert (m : ℕ) (hm : OnSide m) : p.getVert (m - i) = π.getVert m :=
    center_take_drop_getVert π (hinside m hm).1 (hinside m hm).2
  obtain ⟨hy, hc, hm⟩ := hcompact
  refine ⟨?_, ?_, ?_⟩
  · intro m h
    rw [← hpVert m h]
    exact hy _ (p.getVert_mem_support _)
  · intro m m' h h' hmm
    have hlen : m' - i ≤ p.length := by
      rw [hpLen]
      exact Nat.sub_le_sub_right (hinside m' h').2 i
    have hc' := hc (m - i) (m' - i) (Nat.sub_le_sub_right hmm i) hlen
    rwa [center_take_drop_segmentReduced μ t ω π (hinside m h).1 hmm (hinside m' h').2] at hc'
  · intro m m' h h' v hv huv
    have hlen (a : ℕ) (ha : OnSide a) : a - i ≤ p.length := by
      rw [hpLen]
      exact Nat.sub_le_sub_right (hinside a ha).2 i
    have hmotion := hm (m - i) (m' - i) (hlen m h) (hlen m' h') v hv
    rw [hpVert m h, hpVert m' h'] at hmotion
    exact hmotion huv

/-- The first dyadic visit encloses the requested side of the walk in a compact subwalk. -/
theorem center_clip_at_base_visit (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {L : ℕ} (hL : 1 ≤ L) {a b y w i' : ℤ} {o : Vertex 1}
    (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hπ : IsLayeredWalk L a b π) {m₀ m₁ : ℕ} (hm₀ : m₀ ≤ π.length)
    (hcol : (π.getVert m₀).1 = i' * L)
    (hv₀ : π.getVert m₀ = cutSite L i' ((π.getVert m₀).2 0))
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {d : ℕ} (hd : 0 < d)
    {r bs V B R Cbox Cfinal : ℝ} (hr : 0 < r) (hbs : 1 ≤ bs) (hV : 0 ≤ V) (hjBase : B < bs)
    (hlBase : (d : ℝ) * L = bs * r) (hLbase : r ≤ (d : ℝ) * L)
    (hTime' : |scaledU o r (π.getVert m₀)| ≤ 1)
    (hHeight' : |scaledY μ t o r (π.getVert m₀)| ≤ R)
    (hX0 : |lineOffset t 0 (cutSite L (i' + σ * (d : ℤ))
      (walkCutHeight L (i' + σ * (d : ℤ)) π) - π.getVert m₀)| / scaleW μ ((d : ℝ) * L) t ≤ V)
    (hCuts : a ≤ i' + σ * (d : ℤ) ∧ i' + σ * (d : ℤ) ≤ b)
    (hm₁ : m₁ ≤ π.length)
    (hv₁ : π.getVert m₁ = cutSite L (i' + σ * (d : ℤ)) (walkCutHeight L (i' + σ * (d : ℤ)) π))
    (hBefore : ∀ m < m₁, (π.getVert m).1 ≤ (i' + σ * (d : ℤ)) * L)
    (hAfter : ∀ m, m₁ ≤ m → m ≤ π.length → (i' + σ * (d : ℤ)) * L ≤ (π.getVert m).1)
    (hSlack' : (reducedCost μ t (deriv (slopeCost μ) t) ω π : EReal) ≤
      cutReduced μ t L ω a b y w + ((B * scaleR μ r t : ℝ) : EReal))
    (hBoxT :
      let Box := max (1 + bs) (R + bs * V)
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ Box ∧ |scaledY μ t o r x| ≤ Box
      ∀ i j y w : ℤ, InSq (cutSite L i y) → InSq (cutSite L j w) →
        1 / Box ≤ ((j : ℝ) - i) * L / r →
          ∃ S : ℝ, cutReduced μ t L ω i j y w = (S : EReal) ∧ |S| ≤ Cbox * scaleR μ r t)
    (hFinalT :
      let Box := max (max (1 + bs) (R + bs * V)) (Cbox + B)
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ Box ∧ |scaledY μ t o r x| ≤ Box
      ∀ (a b : ℤ) (x y : Vertex 1) (p : (latticeGraph 1).Walk x y), IsLayeredWalk L a b p →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ Box * scaleR μ r t →
          (∀ v ∈ p.support, |scaledY μ t o r v| ≤ Cfinal) ∧
          (∀ i j : ℕ, i ≤ j → j ≤ p.length →
            |segmentReduced μ t ω p i j| ≤ Cfinal * scaleR μ r t) ∧
          (∀ i j : ℕ, i ≤ p.length → j ≤ p.length → ∀ v : ℝ, v ≤ 1 →
            |scaledU o r (p.getVert j) - scaledU o r (p.getVert i)| ≤ v →
              |scaledY μ t o r (p.getVert j) - scaledY μ t o r (p.getVert i)| ≤
                Cfinal * (v + L / r) ^ (1 / 20 : ℝ))) :
    let OnSide := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
      (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ B * r
    (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ Cfinal) ∧
    (∀ m m', OnSide m → OnSide m' → m ≤ m' →
      |segmentReduced μ t ω π m m'| ≤ Cfinal * scaleR μ r t) ∧
    (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
      |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
        |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
          Cfinal * (v + L / r) ^ (1 / 20 : ℝ)) := by
  let reverse := decide (σ = -1)
  let cut := i' + σ * (d : ℤ)
  let site := cutSite L cut (walkCutHeight L cut π)
  let baseLength := (d : ℝ) * L
  have hlBase' : baseLength = bs * r := hlBase
  let W := fun s => scaleW μ s t
  let Q := fun s => scaleR μ s t
  let Box := max (1 + bs) (R + bs * V)
  let Box' := max Box (Cbox + B)
  have hBox : 2 ≤ Box := (by linarith [hbs] : 2 ≤ 1 + bs).trans (le_max_left _ _)
  have ha' := (center_visit_cut_bounds hL π hπ hcol).1
  have hb' := (center_visit_cut_bounds hL π hπ hcol).2
  have hSideCut : ((site).1 : ℝ) - (π.getVert m₀).1 = (σ : ℝ) * baseLength := by
    change (((cut * (L : ℤ) : ℤ) : ℝ) - ((π.getVert m₀).1 : ℝ)) = _
    rw [hcol]
    simp only [cut, baseLength, Int.cast_mul, Int.cast_add, Int.cast_natCast]
    ring
  have hOut : |scaledU o r (site) - scaledU o r (π.getVert m₀)| = bs := by
    rw [compact_scaledU_sub, hSideCut, hlBase', abs_div, abs_of_pos hr, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ bs * r)]
    rcases hσ with rfl | rfl <;> norm_num <;> rw [mul_div_cancel_right₀ _ hr.ne']
  have hU₀ : |scaledU o r (π.getVert m₀)| ≤ Box := hTime'.trans (by linarith only [hBox])
  have hU₁ : |scaledU o r (site)| ≤ Box := by
    have hh := abs_add_le (scaledU o r (site) - scaledU o r (π.getVert m₀))
      (scaledU o r (π.getVert m₀))
    rw [sub_add_cancel, hOut] at hh
    exact (hh.trans (by linarith only [hTime'] : _ ≤ 1 + bs)).trans (le_max_left ..)
  have hY₀ : |scaledY μ t o r (π.getVert m₀)| ≤ Box :=
    hHeight'.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ bs * V)).trans (le_max_right ..))
  have hYDiff : |scaledY μ t o r (site) - scaledY μ t o r (π.getVert m₀)| ≤ bs * V := by
    rw [compact_scaledY_sub, abs_div, abs_of_pos (scaleW_pos μ hr t)]
    apply (div_le_iff₀ (scaleW_pos μ hr t)).mpr
    have hXscaled := (div_le_iff₀ (scaleW_pos μ (hr.trans_le hLbase) t)).mp hX0
    have hWcomp := (center_scaleW_compare μ t hr hLbase).2
    rw [hlBase, mul_div_cancel_right₀ _ hr.ne'] at hWcomp
    rw [hlBase] at hXscaled
    exact hXscaled.trans ((mul_le_mul_of_nonneg_left hWcomp hV).trans_eq (by ring))
  have hY₁ : |scaledY μ t o r (site)| ≤ Box := by
    have hh := abs_add_le (scaledY μ t o r (site) - scaledY μ t o r (π.getVert m₀))
      (scaledY μ t o r (π.getVert m₀))
    rw [sub_add_cancel] at hh
    exact (hh.trans (by linarith only [hYDiff, hHeight'] : _ ≤ R + bs * V)).trans (le_max_right ..)
  let i := if reverse then cut else i'
  let j' := if reverse then i' else cut
  let z := if reverse then walkCutHeight L (cut) π else (π.getVert m₀).2 0
  let z' := if reverse then (π.getVert m₀).2 0 else walkCutHeight L (cut) π
  let im := if reverse then m₁ else m₀
  let jm := if reverse then m₀ else m₁
  have hiV : π.getVert im = cutSite L i z := by
    by_cases hrev : reverse = true
    · simpa [im, i, z, hrev, site] using hv₁
    · simpa [im, i, z, hrev] using hv₀
  have hjV : π.getVert jm = cutSite L j' z' := by
    by_cases hrev : reverse = true
    · simpa [jm, j', z', hrev] using hv₀
    · simpa [jm, j', z', hrev, site] using hv₁
  have hiA : a ≤ i := by
    have hh := hCuts.1
    change a ≤ (if reverse then cut else i')
    split <;> assumption
  have hjB : j' ≤ b := by
    have hh := hCuts.2
    change (if reverse then i' else cut) ≤ b
    split <;> assumption
  have hij : i < j' := by
    rcases hσ with rfl | rfl <;> simp [i, j', reverse, cut] <;> omega
  have hSep : ((j' : ℝ) - i) * L / r = bs := by
    have hh : ((j' : ℝ) - i) * L = baseLength := by
      rcases hσ with rfl | rfl <;> simp [j', i, reverse, cut, baseLength]
    rw [hh, hlBase', mul_div_cancel_right₀ _ hr.ne']
  have hSep' : (1 / Box : ℝ) ≤ ((j' : ℝ) - i) * L / r := by
    rw [hSep]
    exact ((div_le_one (by positivity)).mpr (by linarith only [hBox])).trans hbs
  have hSqI : |scaledU o r (cutSite L i z)| ≤ Box ∧ |scaledY μ t o r (cutSite L i z)| ≤ Box := by
    by_cases hrev : reverse = true
    · simpa [i, z, hrev, site] using And.intro hU₁ hY₁
    · simpa [i, z, hrev, ← hv₀] using And.intro hU₀ hY₀
  have hSqJ : |scaledU o r (cutSite L j' z')| ≤ Box ∧ |scaledY μ t o r (cutSite L j' z')| ≤ Box :=
  by
    by_cases hrev : reverse = true
    · simpa [j', z', hrev, ← hv₀] using And.intro hU₀ hY₀
    · simpa [j', z', hrev, site] using And.intro hU₁ hY₁
  obtain ⟨S, hSCut, hS⟩ := hBoxT i j' z z' hSqI hSqJ hSep'
  have himj : im ≤ jm := by
    rcases hσ with rfl | rfl
    · change m₀ ≤ m₁
      by_contra! h
      have hh := hAfter m₀ h.le hm₀
      have hh' : ((site).1 : ℝ) ≤ (π.getVert m₀).1 := by exact_mod_cast hh
      norm_num at hSideCut
      linarith only [hh', hSideCut, hr.trans_le hLbase]
    · change m₁ ≤ m₀
      by_contra! h
      have hh := hBefore m₀ h
      have hh' : ((π.getVert m₀).1 : ℝ) ≤ (site).1 := by exact_mod_cast hh
      norm_num at hSideCut
      linarith only [hh', hSideCut, hr.trans_le hLbase]
  have hjm : jm ≤ π.length := by
    change (if reverse then m₀ else m₁) ≤ π.length
    split <;> assumption
  have hpCost := center_indexed_portion_slack hL hiA hij hjB μ t ω π hπ himj hiV hjV
    (B * Q r) hSlack'
  rw [hSCut, ← EReal.coe_add, EReal.coe_le_coe_iff] at hpCost
  have hBcost : segmentReduced μ t ω π im jm ≤ Box' * Q r := by
    apply hpCost.trans
    have hh := (le_abs_self S).trans hS
    have hb' : Cbox + B ≤ Box' := le_max_right ..
    have hbQ := mul_le_mul_of_nonneg_right hb' (Provider.scaleR_spec μ hr t).1.le
    linarith only [hh, hbQ]
  let pClip := (π.drop im).take (jm - im)
  have heClip : (π.drop im).getVert (jm - im) = π.getVert jm := by
    rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le himj]
  have hpClip : IsLayeredWalk L a b pClip := compact_layered_take_drop π hπ im (jm - im)
  have hCompactP := hFinalT a b (π.getVert im) ((π.drop im).getVert (jm - im)) pClip hpClip
    (by
      rw [hiV]
      exact ⟨hSqI.1.trans (le_max_left ..), hSqI.2.trans (le_max_left ..)⟩)
    (by
      rw [heClip, hjV]
      exact ⟨hSqJ.1.trans (le_max_left ..), hSqJ.2.trans (le_max_left ..)⟩)
    (by
      rw [← compact_segmentReduced_eq μ t ω π himj]
      exact hBcost)
  let OnSide := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
    (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ B * r
  have hinside (m : ℕ) (hm : OnSide m) : im ≤ m ∧ m ≤ jm := by
    have hgap : B * r < baseLength := by
      rw [hlBase']
      exact mul_lt_mul_of_pos_right hjBase hr
    rcases hm with ⟨hmLen, hmSide, hmColumn⟩
    rcases hσ with rfl | rfl
    · change m₀ ≤ m ∧ m ≤ m₁
      norm_num at hmSide hmColumn hSideCut
      refine ⟨by omega, ?_⟩
      by_contra! hm
      have hh := hAfter m hm.le hmLen
      have hh' : ((site).1 : ℝ) ≤ (π.getVert m).1 := by exact_mod_cast hh
      linarith only [hh', hmColumn, hSideCut, hgap]
    · change m₁ ≤ m ∧ m ≤ m₀
      norm_num at hmSide hmColumn hSideCut
      refine ⟨?_, by omega⟩
      by_contra! hm
      have hh := hBefore m hm
      have hh' : ((π.getVert m).1 : ℝ) ≤ (site).1 := by exact_mod_cast hh
      linarith only [hh', hmColumn, hSideCut, hgap]
  exact center_transfer_compact μ t ω π im jm hjm r L Cfinal OnSide hinside hCompactP

end FPPCurvature
