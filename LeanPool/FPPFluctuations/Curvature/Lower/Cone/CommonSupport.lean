/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.Interior
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.Reach
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.Support
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.Terminal
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Common support and reach at a switch (pl:1460–1468 and pl:1508–1514). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

/-- `s:coneform` and `s:reach` (pl:1460–1468, 1508–1514): at a switch satisfying the local tests,
a vector `q` supporting `μ` (with `q₁ ≥ β` when the terminal face is within `Λ S`, pl:1468)
approximately supports every bounded incoming
displacement along both prefixes and every bounded outgoing displacement along the common
suffix, and points `a₂ = Q_{k₂}`, `a₁ = γ_{k₁}` on the last approaches from distance `A S` reach
every point `x` within `R S` of `z` at the cost `q·(x − z)` above their cost to the switch. -/
theorem exists_common_support_at_switch (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (K : ℕ) (A₀ a κ : ℝ) (hA₀ : 0 < A₀) (ha : 0 < a) (hκ : 0 < κ) :
    ∃ β : ℝ, 0 < β ∧ ∀ R : ℝ, 1 ≤ R → ∃ Cr : ℝ, 0 < Cr ∧ ∀ A θ Λ : ℝ, 2 ≤ A → 0 < θ → 2 ≤ Λ →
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
      let z' := Q.getVert (r + 1)
      D₀ * S ≤ (z.1 : ℝ) →
      (∀ x ∈ stripCompareBox z 1, PowRegularFrom μ n x K A₀ a (Real.sqrt S) ω) →
      ∃ q : Pt 1, (∀ v : Pt 1, inner ℝ q v ≤ μ.val v) ∧
        ((n : ℝ) - (z.1 : ℝ) ≤ Λ * S → β ≤ q.fst) ∧ ‖q‖ ≤ 1 / β ∧
        (∀ k : ℕ, k ≤ r → ‖point (Q.getVert k) - point z‖ ≤ A * S →
          μ.val (point z - point (Q.getVert k)) - inner ℝ q (point z - point (Q.getVert k)) ≤
            θ * S) ∧
        (∀ k : ℕ, k ≤ γ.length → ‖point (γ.getVert k) - point z‖ ≤ A * S →
          μ.val (point z' - point (γ.getVert k)) - inner ℝ q (point z' - point (γ.getVert k)) ≤
            θ * S) ∧
        (∀ k : ℕ, k ≤ γ'.length → ‖point (γ'.getVert k) - point z‖ ≤ A * S →
          μ.val (point (γ'.getVert k) - point z) - inner ℝ q (point (γ'.getVert k) - point z) ≤
            θ * S) ∧
        (∃ k₂ : ℕ, k₂ ≤ r ∧ (A - 1) * S ≤ ‖point (Q.getVert k₂) - point z‖ ∧
          (∀ k : ℕ, k₂ ≤ k → k ≤ r → ‖point (Q.getVert k) - point z‖ ≤ (A + 1) * S) ∧
          ∀ x : Vertex 1, InStrip 0 n x → ‖point x - point z‖ ≤ R * S →
            (stripTime 0 n ω (Q.getVert k₂) x).toReal ≤
              (stripTime 0 n ω (Q.getVert k₂) z).toReal + inner ℝ q (point x - point z) +
                (Cr * A ^ (-(1 : ℝ) / 4) + θ) * S) ∧
        (∃ k₁ : ℕ, k₁ ≤ γ.length ∧ (A - 1) * S ≤ ‖point (γ.getVert k₁) - point z‖ ∧
          (∀ k : ℕ, k₁ ≤ k → k ≤ γ.length → ‖point (γ.getVert k) - point z‖ ≤ (A + 1) * S) ∧
          ∀ x : Vertex 1, InStrip 0 n x → ‖point x - point z‖ ≤ R * S →
            (stripTime 0 n ω (γ.getVert k₁) x).toReal ≤
              (stripTime 0 n ω (γ.getVert k₁) z').toReal + inner ℝ q (point x - point z) +
                (Cr * A ^ (-(1 : ℝ) / 4) + θ) * S) := by
  obtain ⟨_, L, _, hL, hμ⟩ := PtNorm.exists_bounds μ
  obtain ⟨b, hb, hterminalPos⟩ := cone_exists_terminal_support_lower μ hC1 hrefl hκ
  obtain ⟨T, hT, hslope⟩ := exists_deriv_slopeCost_eq_bounded μ
    (by norm_num : (0 : ℝ) < 1 / 4) hC1 hrefl κ hκ
  let β := min b (1 / L)
  have hβ : 0 < β := lt_min hb (by positivity)
  have hnorm : L ≤ 1 / β := by
    apply (le_div_iff₀ hβ).mpr
    have hh := mul_le_mul_of_nonneg_left (min_le_right b (1 / L)) hL.le
    rwa [mul_one_div_cancel hL.ne'] at hh
  refine ⟨β, hβ, ?_⟩
  intro R hR
  obtain ⟨Cr, hCr, hreach⟩ := cone_exists_reach_bound μ hC1 hA₀ ha hR
  refine ⟨Cr, hCr, ?_⟩
  intro A θ Λ hA hθ hΛ
  obtain ⟨δ, Mr, Nr, hδ, hMr, hNr, hrbound⟩ := hreach hA hθ
  let ε := min θ δ
  have hε : 0 < ε := lt_min hθ hδ
  have hA₁ : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 2).trans hA
  obtain ⟨Mi, Ni, hMi, hNi, hibound⟩ := cone_exists_interior_chord_bounds μ hC1 hA₀ ha hA hε
  obtain ⟨η, Mt, Nt, hη, hMt, hNt, htbound⟩ :=
    cone_exists_terminal_chord_bound μ hC1 hA₀ ha hκ hA₁ hΛ hT hε
  let M := max Mr (max Mi Mt)
  let N := max A (max Nr (max Ni Nt))
  refine ⟨η, M, N, hη, hMr.trans (le_max_left _ _), hA₁.trans (le_max_left _ _), ?_⟩
  intro S hMS n I₁ I₂ g₁ g₂ p lag ψ hn hp hψ f _hord ω i j y Q r γ γ' hswitch z z' hleft hbox
  obtain ⟨hr, _, hi, hj, _, hQ, hQcost, hQadjust, _, _, _, _, hγ, _, _, _,
    hverts, hlength, hPadjust⟩ := hswitch
  let P := γ.append γ'
  let s := γ.length
  have hS : 1 ≤ S := (hMr.trans (le_max_left _ _)).trans hMS
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hz : InStrip 0 n z := contact_support_inStrip Q hQ
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support Q r)
  have hzn : (z.1 : ℝ) ≤ n := by exact_mod_cast hz.2
  have hNS : N * S ≤ (n : ℝ) := hleft.trans hzn
  have hAS : A * S ≤ (z.1 : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hS₀).trans hleft
  have hreg := hbox z (stripCompare_mem_box (by simp : ‖point z - point z‖ ≤ (1 : ℕ)))
  have hγ' : IsStripWalk 0 n γ' := by
    rw [powPatch_suffix_eq_drop Q (r + 1) γ' hverts hlength]
    exact (powPatch_strip_split Q hQ hQcost (r + 1)).2.1
  have hQnear : PowNearTerminal n ω f j y Q 3 := powPatch_nearTerminal_of_le_famMin
    (g := fun k => g₂ k + lag) hj hQ
    (hQadjust.trans (add_le_add_left (min_le_right _ _) (3 : EReal)))
  have hPnear : PowNearTerminal n ω f i y P 3 := powPatch_nearTerminal_of_le_famMin hi (hγ.append
  hγ')
    (hPadjust.trans (add_le_add_left (min_le_left _ _) (3 : EReal)))
  have hPpre (k : ℕ) (hk : k ≤ s) : P.getVert k = γ.getVert k := by
    rw [show P = γ.append γ' from rfl, Walk.getVert_append', ite_eq_left hk]
  have hPcut : P.getVert s = z' := (hPpre s le_rfl).trans γ.getVert_length
  have hstep : ‖point z' - point z‖ ≤ 1 := (norm_point_sub_point_of_adj (Q.adj_getVert_succ
  hr).symm).le
  have hPstep : ‖point (P.getVert s) - point z‖ ≤ 1 := by rwa [hPcut]
  have hshared (m : ℕ) (hm : r < m) (hmQ : m ≤ Q.length) :
      ∃ l, s ≤ l ∧ P.getVert l = Q.getVert m := by
    let k := m - (r + 1)
    have hk : k ≤ γ'.length := by dsimp only [k]; omega
    refine ⟨s + k, Nat.le_add_right _ _, ?_⟩
    rw [show P = γ.append γ' from rfl, Walk.getVert_append, ite_eq_right (by omega : ¬ s + k <
    γ.length),
      show s + k - γ.length = k by exact Nat.add_sub_cancel_left s k, hverts k hk]
    congr 1
    omega
  have hqcut : ‖point (Q.getVert r) - point z‖ ≤ A * S := by
    change ‖point z - point z‖ ≤ _
    rw [sub_self, norm_zero]
    exact mul_nonneg (zero_le_one.trans hA₁) hS₀
  have hpCut : ‖point (P.getVert s) - point z‖ ≤ A * S :=
    hPstep.trans (hS.trans (le_mul_of_one_le_left hS₀ hA₁))
  obtain ⟨w, hw, hwfst, hpreQ, hpreP, hpostQ⟩ :
      ∃ w : Pt 1, w ≠ 0 ∧
        ((n : ℝ) - (z.1 : ℝ) ≤ Λ * S → β ≤
          fderiv ℝ (fun v => μ.val v) w (pt2 1 0)) ∧
        (∀ k, k ≤ r → ‖point (Q.getVert k) - point z‖ ≤ A * S →
          μ.val (point z - point (Q.getVert k)) -
            fderiv ℝ (fun v => μ.val v) w (point z - point (Q.getVert k)) ≤ ε * S) ∧
        (∀ k, k ≤ s → ‖point (P.getVert k) - point z‖ ≤ A * S →
          μ.val (point (P.getVert s) - point (P.getVert k)) -
            fderiv ℝ (fun v => μ.val v) w (point (P.getVert s) - point (P.getVert k)) ≤ ε * S) ∧
        (∀ k, r ≤ k → ‖point (Q.getVert k) - point z‖ ≤ A * S →
          μ.val (point (Q.getVert k) - point z) -
            fderiv ℝ (fun v => μ.val v) w (point (Q.getVert k) - point z) ≤ ε * S) := by
    by_cases hface : (n : ℝ) - (z.1 : ℝ) ≤ Λ * S
    · have hp' : |p| ≤ μ.val (pt2 0 1) - κ := by linarith only [hp, hκ]
      obtain ⟨⟨t, htp⟩, ht⟩ := hslope p hp'
      have hM : Mt ≤ S := ((le_max_right Mi _).trans (le_max_right Mr _)).trans hMS
      have hN : Nt * S ≤ (n : ℝ) := (mul_le_mul_of_nonneg_right
        (((le_max_right Ni _).trans (le_max_right Nr _)).trans (le_max_right A _)) hS₀).trans hNS
      have hchord {i₀ : ℤ} (q : (latticeGraph 1).Walk (vtx 0 i₀) (vtx n y)) {j k : ℕ} :=
        @htbound S n K z ω t p ψ hM hN hn hz hface hreg (ht t htp) htp hp hψ i₀ y q j k
      refine ⟨pt2 1 t, cone_pt2_one_ne_zero t, fun _ => (min_le_left _ _).trans
        (hterminalPos t (by rwa [htp])), ?_, ?_, ?_⟩
      · intro k hk hkA
        exact hchord Q hQnear hk hkA hqcut
      · intro k hk hkA
        exact hchord P hPnear hk hkA hpCut
      · intro k hk hkA
        exact hchord Q hQnear hk hqcut hkA
    · have hM : Mi ≤ S := ((le_max_left Mi _).trans (le_max_right Mr _)).trans hMS
      have hN : Ni * S ≤ (n : ℝ) := (mul_le_mul_of_nonneg_right
        (((le_max_left Ni _).trans (le_max_right Nr _)).trans (le_max_right A _)) hS₀).trans hNS
      have hface' : 2 * S < (n : ℝ) - z.1 :=
        (mul_le_mul_of_nonneg_right hΛ hS₀).trans_lt (lt_of_not_ge hface)
      obtain ⟨w, hw, hpreQ, hpreP, hpostQ⟩ := hibound Q P hM hN hr
        ((le_mul_of_one_le_left hS₀ hA₁).trans hAS) hface' hPstep hshared hreg hQnear hPnear
      exact ⟨w, hw, fun hh => (hface hh).elim, hpreQ, hpreP, hpostQ⟩
  let D := fderiv ℝ (fun v => μ.val v) w
  let q := pt2 (D (pt2 1 0)) (D (pt2 0 1))
  have hD := fderiv_apply_le_norm μ hw (hC1.1 _ hw)
  have he (v : Pt 1) : inner ℝ q v = D v := cone_support_coordinates D v
  have hpreγ (k : ℕ) (hk : k ≤ γ.length) (hkA : ‖point (γ.getVert k) - point z‖ ≤ A * S) :
      μ.val (point z' - point (γ.getVert k)) - D (point z' - point (γ.getVert k)) ≤ ε * S := by
    have hh := hpreP k hk (by rwa [hPpre k hk])
    rwa [hPcut, hPpre k hk] at hh
  have hεθ := mul_le_mul_of_nonneg_right (min_le_left θ δ) hS₀
  have hεδ := mul_le_mul_of_nonneg_right (min_le_right θ δ) hS₀
  refine ⟨q, fun v => (he v).trans_le (hD v), hwfst,
    (cone_support_norm_le μ D hL.le (fun v => (hμ v).2) hD).trans hnorm, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk hkA
    rw [he]
    exact (hpreQ k hk hkA).trans hεθ
  · intro k hk hkA
    rw [he]
    exact (hpreγ k hk hkA).trans hεθ
  · intro k hk hkA
    rw [he, hverts k hk]
    exact (hpostQ (r + 1 + k) (by omega) (by rwa [← hverts k hk])).trans hεθ
  · have hM : Mr ≤ S := (le_max_left _ _).trans hMS
    have hN : Nr * S ≤ (n : ℝ) := (mul_le_mul_of_nonneg_right
      ((le_max_left Nr _).trans (le_max_right A _)) hS₀).trans hNS
    obtain ⟨k, hk, hkL, hlast, hcost⟩ := hrbound Q hM hN hAS hz hreg hQ hr.le hw
      (by simp [z]) (fun k hk hkA => (hpreQ k hk hkA).trans hεδ)
    exact ⟨k, hk, hkL, hlast, fun x hx hxR => by rw [he]; exact hcost x hx hxR⟩
  · have hM : Mr ≤ S := (le_max_left _ _).trans hMS
    have hN : Nr * S ≤ (n : ℝ) := (mul_le_mul_of_nonneg_right
      ((le_max_left Nr _).trans (le_max_right A _)) hS₀).trans hNS
    have hcut : γ.getVert γ.length = z' := γ.getVert_length
    obtain ⟨k, hk, hkL, hlast, hcost⟩ := hrbound γ hM hN hAS hz hreg hγ le_rfl hw
      (by rwa [hcut]) (fun k hk hkA => by rw [hcut]; exact (hpreγ k hk hkA).trans hεδ)
    exact ⟨k, hk, hkL, hlast, fun x hx hxR => by rw [he, ← hcut]; exact hcost x hx hxR⟩

end FPPCurvature
