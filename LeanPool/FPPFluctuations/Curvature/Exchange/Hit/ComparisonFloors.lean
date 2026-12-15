/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ExtremalCosts
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ExteriorFloors
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Priced exterior comparisons for competitive options in the changed, completed assignment. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Apply the original comparison floors at the first and last marks and transfer them to the
competitive option. The width of the tested square is a parameter, so the estimate can be used
again with the smaller witness-dependent square after the row caps. -/
theorem hit_extremal_price_floors {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hr : 0 < (r : ℝ)) (hL : 1 ≤ k ^ 19) (s : ℕ) (hs : 1 ≤ s)
    (hR : (r : ℝ) = 2 * s * (k ^ 19 : ℕ)) (hLr : (k ^ 19 : ℝ) / r ≤ 1 / 2)
    (ht : |t| ≤ 1) (hh : h ≤ 1) (hW : 1 ≤ scaleW μ r t)
    (hd : (respShift μ k t : ℝ) ≤ scaleW μ r t)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (B δ A K : ℝ) (hB : 3 ≤ B) (hδ : 0 < δ) :
    let L := k ^ 19
    let d := respShift μ k t
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let oe := pairSite o ō e
    let O := siteVertex L d oe
    let a := siteShift L d o ō
    let X := siteVertex L d o
    let C := scaledBox t r (scaleW μ r t) 1 D X
    let H := scaledBox t r (scaleW μ r t) h D X
    let ω := assignment C a e f (completion H a z' ζ)
    let ωe := sampleOf e z
    let central := fun v : Vertex 1 => |scaledU O r v| ≤ 1 ∧ |scaledY μ t O r v| ≤ D + 2
    let ρ := Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ L t
    let square := fun v : Vertex 1 => |(v.1 : ℝ)| ≤ (((k : ℝ) ^ 20) ^ 4) ∧
      |(v.2 0 : ℝ)| ≤ (((k : ℝ) ^ 20) ^ 4) ∧ |scaledU O r v| ≤ 2 ∧ |scaledY μ t O r v| + 2 ≤ B
    0 ≤ ρ → 0 < oe.1 → oe.1 + 1 < pe.m →
    8 * r ≤ (oe.1 : ℝ) * L → (oe.1 : ℝ) * L + 8 * r ≤ (pe.m : ℝ) * L →
    (∀ a b y w : ℤ,
      (|scaledU O r (cutSite L a y)| ≤ B ∧ |scaledY μ t O r (cutSite L a y)| ≤ B) →
      (|scaledU O r (cutSite L b w)| ≤ B ∧ |scaledY μ t O r (cutSite L b w)| ≤ B) →
      1 / B ≤ ((b - a) * L : ℝ) / r →
      ∃ T : ℝ, cutReduced μ t L (primaryField ωe) a b y w = (T : EReal) ∧ |T| ≤ A) →
    ∀ (J : Cls),
      (∀ c : ℤ, |((c - oe.1 : ℤ) : ℝ) * L| ≤ 3 * r → |witY μ t L d pe oe r (πw e) J c| ≤ B) →
      witX μ t L pe oe ωe (πw e) J (scaledCut L r oe (-3)) ≤ K →
      witZ μ t L pe oe ωe (πw e) J (scaledCut L r oe 3) ≤ K →
      ∀ (κ : OptionKind), κ.IsAdmissible (siteCell d oe.2) →
      ∀ (W : OptionWalk L d pe.m oe.1 κ), W.y₀ ∈ pe.grp J →
      ∀ (p q : HitOptionPosition), p.InSupport W → q.InSupport W →
      square (p.vertex W) → square (q.vertex W) →
      (∀ n, hitOptionMark W box central n → p.index W ≤ n ∧ n ≤ q.index W) →
      let M := (levelMin μ t L pe J (primaryField ωe)).toReal
      let c₀ := witC0 μ t L pe oe ωe (πw e)
      (- (A + ρ + δ + K + ρ) ≤ pe.price J W.y₀ + (pe.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) +
        p.cost μ t W (primaryField ω) (auxField ω) - M + c₀ ∧
      - (A + ρ + δ + K + ρ) ≤
        HitOptionPosition.totalCost μ t W (primaryField ω) (auxField ω) -
          q.cost μ t W (primaryField ω) (auxField ω) -
          (pe.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) - c₀) := by
  intro L d pe oe O a X C H ω ωe central ρ square hρ ho hi hleft hright hcut
    J hY hX hZ κ hκ W hy p q hp hq hpq hqq hext M c₀
  obtain ⟨_, hfinite, hfloor, hends, hendsOpt, _⟩ := hF.1.1 e
  have hwit := (hF.2.1 e).1 J
  have hstart := sep_start_mem_of_slack μ t pe J (primaryField ωe) (πw e J) ρ (hfinite J).2.2 hwit.1
  have hrL : (L : ℝ) / r ≤ 1 / 2 := by simpa only [L, Nat.cast_pow] using hLr
  obtain ⟨hPre, hMid, hPost⟩ :=
    hit_original_exterior_floors μ t r B hL pe oe ωe (πw e) J s hr hR hrL
    hleft hright hB hW hd hκ W hy hstart ho hi (hfinite J).2.1 (hfinite J).2.2
    hδ hρ hfloor hends (hendsOpt κ hκ) hcut hY hX hZ htangent
  obtain ⟨heqPre, heqPost⟩ :=
    HitOptionPosition.costs_eq_at_extremal_marks hF hr hL s hs hR ht hh hW hd
    htangent κ W p q hq hext
  constructor
  · rw [heqPre]
    cases p with
    | pre n => exact (hPre n hp hpq).1
    | mid n =>
      rw [HitOptionPosition.cost]
      linarith only [(hMid n hpq).1]
    | post n =>
      rw [HitOptionPosition.cost]
      linarith only [(hPost n hp hpq).1]
  · rw [heqPost]
    cases q with
    | pre n =>
      rw [(HitOptionPosition.totalCost_sub_cost μ t W (primaryField ωe) (auxField ωe) n).1]
      exact (hPre n hq hqq).2
    | mid n =>
      rw [(HitOptionPosition.totalCost_sub_cost μ t W (primaryField ωe) (auxField ωe) n).2.1]
      exact (hMid n hqq).2
    | post n =>
      rw [(HitOptionPosition.totalCost_sub_cost μ t W (primaryField ωe) (auxField ωe) n).2.2]
      exact (hPost n hq hqq).2

end FPPCurvature
