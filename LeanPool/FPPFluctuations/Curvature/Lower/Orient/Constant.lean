/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.Dual.Support
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowDirect.Localization
import LeanPool.FPPFluctuations.Lattice.PowDirect.LogBudget
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Macroscopic
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Lattice.PowDirect.Propagation
import LeanPool.FPPFluctuations.Lattice.PowDirect.Subpaths
import LeanPool.FPPFluctuations.Lattice.PowDirect.Support
import LeanPool.FPPFluctuations.Lattice.PowDirect.Tests
import LeanPool.FPPFluctuations.Lattice.PowTest.Consequences
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts

/-! Deterministic orientation at a constant movement cutoff (pl:1362–1366, 1378–1385). -/

public section

open Filter
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem pow_direct_log_inv_root {x : ℝ} (hx : 0 < x) :
    (1 / x ^ (20 : ℕ)) ^ (1 / 5 : ℝ) = 1 / x ^ (4 : ℕ) := by
  rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, ← Real.rpow_natCast_mul hx.le]
  norm_num [Real.rpow_natCast]

private theorem pow_direct_constant_test (μ : PtNorm 1) (A B : ℝ) (hA : 0 < A) (hB : 1 ≤ B) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ {n K : ℕ} {l : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)} {j : ℕ},
      PowRegularFrom μ n (γ.getVert j) K A 200 l ω → PowNearTerminal n ω f k y γ 3 →
      ∀ r : ℝ, R₀ ≤ r → l ≤ r → r ≤ B * n →
      ∀ i₁ i₂ i₃ : ℕ, i₁ ≤ i₂ → i₂ ≤ i₃ →
        ‖point (γ.getVert i₁) - point (γ.getVert j)‖ ≤ 3 * r →
        ‖point (γ.getVert i₂) - point (γ.getVert j)‖ ≤ 3 * r →
        ‖point (γ.getVert i₃) - point (γ.getVert j)‖ ≤ 3 * r →
        μ.val (point (γ.getVert i₂) - point (γ.getVert i₁)) +
          μ.val (point (γ.getVert i₃) - point (γ.getVert i₂)) -
          μ.val (point (γ.getVert i₃) - point (γ.getVert i₁)) ≤
            r * ((18 * A + 3) * (1 / Real.log r ^ (20 : ℕ))) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hlim : Tendsto (fun r : ℝ => (Real.log r) ^ (-20 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 20)).comp Real.tendsto_log_atTop
  have he : ∀ᶠ r : ℝ in atTop, (Real.log r) ^ (-20 : ℝ) < 1 / (60 * B) :=
    hlim.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (he.and pow_direct_eventually_inv_le_log_inv_pow)
  refine ⟨max 2 R₀, le_max_left _ _, ?_⟩
  intro n K l ω f k y γ j hreg hnear r hr hl hrB i₁ i₂ i₃ h₁ h₂ hb₁ hb₂ hb₃
  have hr₂ : 2 ≤ r := (le_max_left _ _).trans hr
  have hr₀ : 0 < r := by linarith only [hr₂]
  have hlog : 0 < Real.log r := Real.log_pos (by linarith only [hr₂])
  have hregR := hR₀ r ((le_max_right _ _).trans hr)
  obtain ⟨s, hs, hrs, hsr⟩ := pow_direct_exists_dyadic_ge (s := 3 * r) (by linarith only [hr₂])
  have hrs' : r ≤ (s : ℝ) := by linarith only [hrs, hr₂]
  have hs₀ : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hlogs : 0 < Real.log (s : ℝ) := hlog.trans_le (Real.log_le_log hr₀ hrs')
  have hδr : powDelta 200 s ≤ (Real.log r) ^ (-20 : ℝ) := by
    unfold powDelta
    rw [show -(200 : ℝ) / 10 = -20 by norm_num]
    exact Real.rpow_le_rpow_of_nonpos hlog (Real.log_le_log hr₀ hrs') (by norm_num)
  have hδ₀ : 0 ≤ powDelta 200 s := Real.rpow_nonneg hlogs.le _
  have hwidth : 10 * powDelta 200 s * (s : ℝ) ≤ n := by
    have hh := (le_div_iff₀ (by positivity : 0 < 60 * B)).mp (hδr.trans hregR.1.le)
    have hh' : 60 * powDelta 200 s * B ≤ 1 := by linarith only [hh]
    have hmul := mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hsr' : (s : ℝ) ≤ 6 * (B * n) := by linarith only [hsr, hrB]
    have hmul' := mul_le_mul_of_nonneg_left hsr' (show 0 ≤ 10 * powDelta 200 s by positivity)
    nlinarith only [hmul, hmul']
  let E := A * powDelta 200 s * (s : ℝ)
  let x := γ.getVert j
  have hin (i : ℕ) : InStrip 0 n (γ.getVert i) :=
    contact_support_inStrip γ hnear.1 ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support γ i)
  have hbound {i k : ℕ} (hi : ‖point (γ.getVert i) - point x‖ ≤ 3 * r)
      (hk : ‖point (γ.getVert k) - point x‖ ≤ 3 * r) :=
    powLocalTest_passageTime_bounds (pow_direct_one_le_K_of_regularFrom hreg) hA.le hδ₀
      (hreg s hs (hl.trans hrs')) (pow_direct_mem_box_of_norm_le (hi.trans hrs))
      (pow_direct_mem_box_of_norm_le (hk.trans hrs))
  have he₁ := (abs_le.mp (hbound hb₁ hb₂).1).1
  have he₂ := (abs_le.mp (hbound hb₂ hb₃).1).1
  have he₃ := (abs_le.mp ((hbound hb₁ hb₃).2 (hin i₁) (hin i₃) hwidth)).2
  have htri := pow_direct_triangle_of_passageTime_bounds_at_indices (E := E) μ γ hnear
    i₁ i₂ i₃ h₁ h₂ (by linarith only [he₁]) (by linarith only [he₂]) (by linarith only [he₃])
  apply htri.trans
  have heq : (Real.log r) ^ (-20 : ℝ) = 1 / Real.log r ^ (20 : ℕ) := by
    rw [Real.rpow_neg hlog.le]
    norm_num [Real.rpow_natCast, one_div]
  rw [heq] at hδr
  have hh := mul_le_mul hδr (show (s : ℝ) ≤ 6 * r by linarith only [hsr]) hs₀
    (by positivity : 0 ≤ 1 / Real.log r ^ (20 : ℕ))
  have hhA := mul_le_mul_of_nonneg_left hh hA.le
  have hthree : 3 ≤ r * (3 * (1 / Real.log r ^ (20 : ℕ))) := by
    have hh := mul_le_mul_of_nonneg_left hregR.2 hr₀.le
    rw [mul_one_div_cancel hr₀.ne'] at hh
    linarith only [hh]
  dsimp [E]
  nlinarith only [hhA, hthree]

/-- Constant-cutoff orientation uses the regularity tests centered at the visited vertex
at every scale, including the macroscopic comparison (pl:1378–1385). -/
theorem forwardAt_of_regularFrom (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (K : ℕ) (A : ℝ) (hA : 0 < A) (κ : ℝ) (hκ : 0 < κ) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ p : ℝ, |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      ∀ (ω : Config 1) (k y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
        PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
        ∀ j : ℕ, j ≤ γ.length →
          PowRegularFrom μ n (γ.getVert j) K A 200 ((m : ℝ) / 100) ω →
          ForwardAt γ j m β := by
  obtain ⟨θ, hθ, hforward⟩ :=
    exists_fst_ge_of_fderiv_close μ (by norm_num) hC1 hrefl κ hκ
  obtain ⟨S, hS, hslope⟩ :=
    exists_deriv_slopeCost_eq_bounded μ (by norm_num) hC1 hrefl κ hκ
  obtain ⟨C, hC, hgap⟩ := exists_pow_direct_support_le_of_gap μ hC1
  obtain ⟨D, hD, hcompare⟩ := exists_pow_direct_support_compare μ hC1
  obtain ⟨B, M₁, hB, _, hbox⟩ := pow_direct_exists_localization μ A 200 κ hA (by norm_num) hκ
  let δ := (θ / (2 * C)) ^ (5 : ℕ) / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η₀ := δ / (8 * (18 + 15 * S) * B)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  obtain ⟨M₂, _, hmacro⟩ :=
    orient_exists_macroscopic_gap μ hC1 A 200 B δ S hS.le hA (by norm_num) hB hδ
  let η := min (κ / 2) η₀
  obtain ⟨R₀, hR₀, htest⟩ := pow_direct_constant_test μ A B hA hB
  let Q := D * (18 * A + 3) ^ (1 / 5 : ℝ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨budget, hanti, hzero, hlim, hcharge⟩ := exists_pow_direct_log_budget Q hQ
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_lt_nhds (by positivity : 0 < θ / 4)))
  let m₀ : ℕ := ⌈4 * max R₀ T⌉₊
  have hm₀ := Nat.le_ceil (4 * max R₀ T)
  refine ⟨θ, η, hθ, lt_min (by positivity) hη₀, m₀, ?_, ?_⟩
  · have hh : (1 : ℝ) ≤ m₀ := by linarith only [hm₀, hR₀, le_max_left R₀ T]
    exact_mod_cast hh
  intro m hm
  let n₀ : ℕ := ⌈max 2 (max M₁ (max M₂ (m : ℝ)))⌉₊
  have hn₀ := Nat.le_ceil (max 2 (max M₁ (max M₂ (m : ℝ))))
  have hn₂ : 2 ≤ n₀ := by exact_mod_cast (show (2 : ℝ) ≤ n₀ from (le_max_left _ _).trans hn₀)
  refine ⟨n₀, hn₂, ?_⟩
  intro n hn p hp ψ hψ ω k y γ hnear j hj hreg
  have hp' : |p| ≤ μ.val (pt2 0 1) - κ := by linarith only [hp, hκ]
  obtain ⟨⟨t, htp⟩, ht⟩ := hslope p hp'
  let R := (m : ℝ) / 4
  have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  have hR : R₀ ≤ R := by dsimp [R]; linarith only [hm₀, hm', le_max_left R₀ T]
  have hRT : T ≤ R := by dsimp [R]; linarith only [hm₀, hm', le_max_right R₀ T]
  have hR₁ : 1 ≤ R := by linarith only [hR₀, hR]
  have hn' : max 2 (max M₁ (max M₂ (m : ℝ))) ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hn)
  have hM₁ : M₁ ≤ (n : ℝ) := le_trans (le_max_left _ _) ((le_max_right 2 _).trans hn')
  have hM₂ : M₂ ≤ (n : ℝ) := le_trans (le_max_left _ _)
    ((le_max_right M₁ _).trans ((le_max_right 2 _).trans hn'))
  have hmn : (m : ℝ) ≤ n := (le_max_right M₂ _).trans
    ((le_max_right M₁ _).trans ((le_max_right 2 _).trans hn'))
  have hl : (m : ℝ) / 100 ≤ n := by linarith only [hmn, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hηκ : η ≤ κ := (min_le_left _ _).trans (by linarith only [hκ])
  have hbox' := hbox hM₁ hl hreg (orient_terminal_lipschitz μ hηκ hp ψ hψ) hnear
  have hmacro' := hmacro (hn₂.trans hn) hM₂ hl hreg (ht t htp)
    (fun u v => by
      rw [htp, show -p * (u : ℝ) + ψ u - (-p * v + ψ v) + p * (↑u - ↑v) =
        ψ u - ψ v by ring]
      exact (hψ u v).trans (mul_le_mul_of_nonneg_right
        (by linarith only [min_le_right (κ / 2) η₀, hη₀]) (abs_nonneg _))) hnear hbox'
  let v (i : ℕ) := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
  let L := fderiv ℝ (fun w => μ.val w)
  have ht₀ : pt2 1 t ≠ 0 := by
    intro ht'
    have hh := congrArg (fun w : Pt 1 => w.fst) ht'
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  have hlarge (i : ℕ) (_hi : i ≤ γ.length) (hi' : (n : ℝ) / 4 ≤ ‖v i‖) :
      ‖L (v i) - L (pt2 1 t)‖ ≤ θ / 2 := by
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hv : 0 < ‖v i‖ := by linarith only [hnpos, hi']
    have hupper : (μ.val (v i) - L (pt2 1 t) (v i)) / ‖v i‖ ≤ 4 * δ := by
      apply (div_le_iff₀ hv).mpr
      exact (hmacro' i).trans (by nlinarith only [mul_le_mul_of_nonneg_left hi' hδ.le])
    have hlo := sub_nonneg.mpr (fderiv_apply_le_norm μ ht₀ (hC1.1 _ ht₀) (v i))
    refine (hgap (v i) (pt2 1 t) (norm_pos_iff.mp hv) ht₀).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hlo hv.le) hupper (by norm_num))
        hC.le).trans_eq ?_)
    have heq : 4 * δ = (θ / (2 * C)) ^ (5 : ℕ) := by dsimp [δ]; ring
    rw [heq, show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by positivity : 0 ≤ θ / (2 * C)) (by decide : (5 : ℕ) ≠ 0)]
    field_simp
  have hlocal (r : ℝ) (hr : R ≤ r) (i k : ℕ) (_hi : i ≤ γ.length) (_hk : k ≤ γ.length)
      (hir : r ≤ ‖v i‖) (hri : ‖v i‖ ≤ 3 * r) (hkr : r ≤ ‖v k‖) (hrk : ‖v k‖ ≤ 3 * r) :
      ‖L (v i) - L (v k)‖ ≤ budget r - budget (2 * r) := by
    have hdist (i : ℕ) : ‖point (γ.getVert i) - point (γ.getVert j)‖ = ‖v i‖ := by
      change ‖point (γ.getVert i) - point (γ.getVert j)‖ =
        ‖point (γ.getVert (max i j)) - point (γ.getVert (min i j))‖
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, min_eq_left hij, norm_sub_rev]
      · rw [max_eq_left hji, min_eq_right hji]
    have hrB : r ≤ B * n := hir.trans ((hdist i).ge.trans (hbox' i))
    have hr₂ : 2 ≤ r := hR₀.trans (hR.trans hr)
    have hr₀ : 0 < r := by linarith only [hr₂]
    have hlr : (m : ℝ) / 100 ≤ r := by dsimp [R] at hr; linarith only [hr, (Nat.cast_nonneg m : (0 :
    ℝ) ≤ m)]
    let E := r * ((18 * A + 3) * (1 / Real.log r ^ (20 : ℕ)))
    have htri := htest hreg hnear r (hR.trans hr) hlr hrB
    have hnode (q : ℕ) (hq : q = j ∨ q = i ∨ q = k) :
        ‖point (γ.getVert q) - point (γ.getVert j)‖ ≤ 3 * r := by
      rcases hq with rfl | rfl | rfl
      · rw [sub_self, norm_zero]
        positivity
      · rwa [hdist]
      · rwa [hdist]
    have hdef := pow_direct_compare_at_indices γ μ j i k (E := E)
      (fun a b c hab hbc ha hb hc => htri a b c hab hbc (hnode a ha) (hnode b hb) (hnode c hc))
    have hcmp := hcompare (v i) (v k) r E hr₀ hir hkr hdef
    have hlog : 0 < Real.log r := Real.log_pos (by linarith only [hr₂])
    have hE : E / r = (18 * A + 3) * (1 / Real.log r ^ (20 : ℕ)) := by
      dsimp [E]
      rw [mul_div_cancel_left₀ _ hr₀.ne']
    rw [hE, Real.mul_rpow (by positivity) (by positivity), pow_direct_log_inv_root hlog,
      ← mul_assoc, ← div_eq_mul_one_div] at hcmp
    exact hcmp.trans (hcharge r hr₂)
  change ∀ i ≤ γ.length, R ≤ ‖v i‖ → θ * ‖v i‖ ≤ (v i).fst
  intro i hi hir
  have hclose := pow_direct_propagate_support γ j hj L (L (pt2 1 t)) hR₁ budget hanti
    hzero hlocal hlarge i hi hir
  change ‖L (v i) - L (pt2 1 t)‖ ≤ 2 * budget ‖v i‖ + θ / 2 at hclose
  have hsmall := hT ‖v i‖ (hRT.trans hir)
  refine orient_mul_norm_le_fst μ (by linarith only [hR₁, hir])
    (fun e he hc => hforward t e he (by rwa [htp]) hc) ?_
  exact hclose.trans (by linarith only [hsmall])

end FPPCurvature
