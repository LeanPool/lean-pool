/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutPathControl
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutPathSpeed
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.EndpointMove
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.EndpointRate
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuity for small transverse endpoint changes on the small-error event. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At small shell error, the angular control and speed estimate bound either endpoint change. -/
theorem compact_small_endpoint_changes
    {μ : PtNorm 1} {t r H c u ε T K CP p γ A D U u₀ gap M η ρ C J : ℝ} {L : ℕ} {a b : ℤ}
    {ω : Config 1} {E : ℝ → Vertex 1 → Vertex 1 → ℝ} {o : Vertex 1}
    (hL : 2 ≤ L) (hr : 0 < r) (hQ : 0 < scaleR μ r t)
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hCP : 0 ≤ CP) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hγp : γ * p ≤ 1 / 20)
    (hη : 0 < η) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hC : 0 < C)
    (hu : u₀ ≤ u) (hgap : 0 < gap) (hsmall : A + 2 * D + U < (1 - ε) * gap * L)
    (hspan : ((b : ℝ) - a) * L ≤ H * r)
    (htest : TestsWithError μ t L a b (H * r) c u ε E ω)
    (hProfile : ∀ l : ℝ, (L : ℝ) ≤ l → ∀ v : ℝ, 0 ≤ profileK μ t l v ∧
      profileK μ t l v ≤ CP * (1 + |v| / scaleW μ l t) ^ p * scaleR μ l t)
    (hAngular : ∀ l v : ℝ, 0 < l → u₀ * l ≤ |v| → gap * l ≤ profileK μ t l v)
    (hE : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ H * r → ∀ x y : Vertex 1,
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
      E l x y ≤ U ∧ E l x y ≤ T * (1 + r / l) ^ γ * scaleR μ l t)
    (hLower : ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
        -D ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π)
    (hqpos : ∀ l : ℝ, (L : ℝ) ≤ l → 0 < scaleR μ l t)
    (hqη : ∀ l : ℝ, (L : ℝ) ≤ l → η ≤ scaleR μ l t)
    (hq2 : ∀ l : ℝ, (L : ℝ) ≤ l → scaleR μ (2 * l) t ≤ 2 * scaleR μ l t)
    (hqup : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ H * r →
      scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t)
    (hWidth : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ r →
      (l / r) * scaleW μ r t ≤ scaleW μ l t ∧ scaleW μ l t ≤ (u - u₀) * l)
    (hiter : ∀ l : ℝ, (L : ℝ) ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ : ℝ,
      0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
      (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
      A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + η →
      |w₁| / scaleW μ l t ≤ ρ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
        C * (1 + (η + E₁ + E₂ + E₃) / scaleR μ l t))
    {i j y w y' w' : ℤ} (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b)
    (hComp : ∀ l : ℝ, (L : ℝ) ≤ l → ((j : ℝ) - i) * L / 2 ≤ l →
      scaleW μ r t ≤ J * scaleW μ l t)
    {v : ℝ}
    (hvsmall : v + L / r < min 1 (((j : ℝ) - i) * L / r))
    (hy : |scaledY μ t o r (cutSite L i y)| ≤ M) (hw : |scaledY μ t o r (cutSite L j w)| ≤ M)
    (hy' : |scaledY μ t o r (cutSite L i y')| ≤ M) (hw' : |scaledY μ t o r (cutSite L j w')| ≤ M)
    (hv₁ : |scaledY μ t o r (cutSite L i y') - scaledY μ t o r (cutSite L i y)| ≤ v)
    (hv₂ : |scaledY μ t o r (cutSite L j w') - scaledY μ t o r (cutSite L j w)| ≤ v)
    {S S₁ S₂ : ℝ} (hS : cutReduced μ t L ω i j y w = (S : EReal))
    (hS₁ : cutReduced μ t L ω i j y' w = (S₁ : EReal))
    (hS₂ : cutReduced μ t L ω i j y w' = (S₂ : EReal))
    (hGood : ∀ π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w), IsLayeredWalk L i j π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ S + η →
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ A ∧
          ∀ x ∈ π.support, |scaledY μ t o r x| ≤ M) :
    let A₀ := 2 * M * J + C * (2 + 4 * T) / (1 - ρ)
    let rate := (((1 + ε) * CP * (2 + A₀) ^ p + 2 * T) * K * (2 : ℝ) ^ (γ * p)) *
      (v + L / r) ^ (1 / 20 : ℝ) * scaleR μ r t
    S₁ - S ≤ rate ∧ S₂ - S ≤ rate := by
  dsimp only
  let A₀ := 2 * M * J + C * (2 + 4 * T) / (1 - ρ)
  let d := (((1 + ε) * CP * (2 + A₀) ^ p + 2 * T) * K * (2 : ℝ) ^ (γ * p))
  let Y := scaledY μ t o r
  let Q := scaleR μ r t
  let Wr := scaleW μ r t
  have hL₁ : 1 ≤ L := by omega
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hWr : 0 < Wr := sq_pos_of_pos hQ
  have hA₀ : 0 ≤ A₀ := by
    have hρ₀ : 0 < 1 - ρ := by linarith
    dsimp [A₀]
    positivity
  have hv : 0 ≤ v := (abs_nonneg _).trans hv₁
  obtain ⟨m, hm, hmv, hml⟩ := compact_replacement_length hL' hr hv
  let l := (m : ℝ) * L
  have hml' : l / r ≤ v + L / r := hml
  have hmr : l ≤ r := (div_le_one hr).mp (hml'.trans ((hvsmall.trans_le (min_le_left ..)).le))
  have hmj : i + (m : ℤ) ≤ j := by
    have hh := (div_lt_div_iff_of_pos_right hr).mp (hml'.trans_lt (hvsmall.trans_le (min_le_right
      ..)))
    have hh' : (m : ℝ) < (j : ℝ) - i := (mul_lt_mul_iff_of_pos_right hL').mp hh
    have hh'' : (i : ℝ) + m < j := by linarith only [hh']
    exact (by exact_mod_cast hh'' : i + (m : ℤ) < j).le
  have hl : (L : ℝ) ≤ l := le_mul_of_one_le_left hL'.le (by exact_mod_cast hm)
  have hlpos : 0 < l := hL'.trans_le hl
  have hlH : l ≤ H * r := by
    refine le_trans (b := ((b : ℝ) - a) * L) ?_ hspan
    apply mul_le_mul_of_nonneg_right _ hL'.le
    have h₁ : (a : ℝ) ≤ i := by exact_mod_cast hai
    have h₂ : (j : ℝ) ≤ b := by exact_mod_cast hjb
    have h₃ : (i : ℝ) + m ≤ j := by exact_mod_cast hmj
    linarith only [h₁, h₂, h₃]
  have hWidth' := hWidth l hl hmr
  have hoff {x y : Vertex 1} (hxy : |Y y - Y x| ≤ v) :
      |lineOffset t 0 (y - x)| ≤ scaleW μ l t := by
    rw [compact_scaledY_sub, abs_div, abs_of_pos hWr] at hxy
    exact ((div_le_iff₀ hWr).mp hxy).trans
      ((mul_le_mul_of_nonneg_right hmv hWr.le).trans hWidth'.1)
  have htolerance := compact_endpoint_move hL hr hQ hA₀ hT hK hCP hε hε' hγ hp hγp hη htest
    hai hjb hm hmj hlH hmr (hqpos l hl) (hqup l hl hlH) (hProfile l hl)
    (fun x y hx hy => by
      have hh := (hE l hl hlH x y hx hy).2
      have he : 1 / (((m : ℝ) * L) / r) = r / l := by
        change 1 / (l / r) = r / l
        field_simp [hlpos.ne', hr.ne']
      simpa only [he] using hh)
    hWidth'.2 hy hw hy' hw' (hoff hv₁) (hoff hv₂) S S₁ S₂ hS hS₁ hS₂
  have hdiff : S₁ - S ≤ d * (l / r) ^ (1 / 20 : ℝ) * Q ∧
      S₂ - S ≤ d * (l / r) ^ (1 / 20 : ℝ) * Q := by
    apply htolerance
    intro π hπ hcost
    let N := (j - i).toNat
    have hN : j = i + N := by omega
    have hmN : m ≤ N := by omega
    obtain ⟨hcost', hheight⟩ := hGood π hπ hcost
    have hTests := compact_cut_path_tests hL hai hjb hspan hu hε' hgap hsmall htest
      hAngular hE hLower π hπ hheight hcost'
    have hbase (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) (hnlarge : N < 2 * n) :
        let z := fun a : ℤ => cutSite L a (walkCutHeight L a π)
        |lineOffset t 0 (z (i + n) - z i)| / scaleW μ ((n : ℝ) * L) t ≤ 2 * M * J ∧
        |lineOffset t 0 (z j - z (j - n))| / scaleW μ ((n : ℝ) * L) t ≤ 2 * M * J := by
      dsimp only
      let z := fun a : ℤ => cutSite L a (walkCutHeight L a π)
      have hlen : (L : ℝ) ≤ (n : ℝ) * L := le_mul_of_one_le_left hL'.le (by exact_mod_cast hn)
      have hhalf : ((j : ℝ) - i) * L / 2 ≤ (n : ℝ) * L := by
        have hnlarge' : (N : ℝ) ≤ 2 * n := by exact_mod_cast (show N ≤ 2 * n by omega)
        have hN' : (j : ℝ) = i + N := by exact_mod_cast hN
        nlinarith only [mul_le_mul_of_nonneg_right hnlarge' hL'.le, hN']
      have hwl : 0 < scaleW μ ((n : ℝ) * L) t := sq_pos_of_pos (hqpos _ hlen)
      have hd {x y : Vertex 1} (hx : |Y x| ≤ M) (hy : |Y y| ≤ M) :
          |lineOffset t 0 (y - x)| / scaleW μ ((n : ℝ) * L) t ≤ 2 * M * J := by
        have hh := abs_sub (Y y) (Y x)
        rw [show Y y - Y x = scaledY μ t o r y - scaledY μ t o r x from rfl,
          compact_scaledY_sub, abs_div, abs_of_pos hWr] at hh
        have hh' := (div_le_iff₀ hWr).mp (hh.trans (show |Y y| + |Y x| ≤ 2 * M by linarith only
          [hx, hy]))
        exact (div_le_iff₀ hwl).mpr (hh'.trans (by
          rw [mul_assoc (2 * M) J]
          exact mul_le_mul_of_nonneg_left (hComp _ hlen hhalf) (by positivity)))
      exact ⟨hd (hheight _ (compact_walkCutHeight_mem_support hL₁ le_rfl hij.le π hπ))
          (hheight _ (compact_walkCutHeight_mem_support hL₁ (by omega) (by omega) π hπ)),
        hd (hheight _ (compact_walkCutHeight_mem_support hL₁ (by omega) (by omega) π hπ))
          (hheight _ (compact_walkCutHeight_mem_support hL₁ hij.le le_rfl π hπ))⟩
    have ⟨hs₁, hs₂⟩ := compact_cut_path_speed hL hN hr hγ hρ hρ' hT
      (show 0 ≤ 2 * M * J by positivity) hC hqpos hqη hq2 hiter π hπ hS hcost hTests hbase
      m hm hmN
    obtain ⟨hy₀, hw₀⟩ := compact_walkCutHeight_endpoints hL₁ π hπ
    have hn₁ := (hTests i (i + m) le_rfl (by omega) hmj).1
    have hn₂ := (hTests (j - m) j (by omega) (by omega) le_rfl).1
    simp only [hy₀, hw₀, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_sub_cancel_left,
      sub_sub_cancel] at hs₁ hs₂ hn₁ hn₂
    have e₁ : r / l = 1 / (l / r) := by field_simp [hr.ne', hlpos.ne']
    rw [← e₁]
    exact ⟨hheight _ (compact_walkCutHeight_mem_support hL₁ (by omega) hmj π hπ),
      hheight _ (compact_walkCutHeight_mem_support hL₁ (by omega) (by omega) π hπ),
      hn₁, hn₂, hs₁, hs₂⟩
  have hrate : d * (l / r) ^ (1 / 20 : ℝ) * Q ≤
      d * (v + L / r) ^ (1 / 20 : ℝ) * Q := by dsimp [d]; gcongr
  exact ⟨hdiff.1.trans hrate, hdiff.2.trans hrate⟩

end FPPCurvature
