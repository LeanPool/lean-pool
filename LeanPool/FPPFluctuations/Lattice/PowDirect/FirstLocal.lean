/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect.FirstEvent
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowDirect.Propagation
import LeanPool.FPPFluctuations.Lattice.PowDirect.Subpaths
import LeanPool.FPPFluctuations.Lattice.PowDirect.Support
import LeanPool.FPPFluctuations.Lattice.PowDirect.Tests
import LeanPool.FPPFluctuations.Lattice.PowTest.Consequences
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts

/-! Local supporting-functional comparisons at the two accuracy ranges. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance SimpleGraph

private theorem pow_direct_first_test_triangle (μ : PtNorm 1) {n K s : ℕ} {A δ r : ℝ}
    {ω : Config 1} {f : ℤ → ℝ} {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)}
    {j : ℕ} (hK : 1 ≤ K) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hnear : PowNearTerminal n ω f k y γ 3)
    (htest : PowLocalTest μ n (γ.getVert j) s K A δ ω)
    (hwidth : 10 * δ * (s : ℝ) ≤ n) (hrs : 3 * r ≤ (s : ℝ)) :
    ∀ a b c : ℕ, a ≤ b → b ≤ c →
      ‖point (γ.getVert a) - point (γ.getVert j)‖ ≤ 3 * r →
      ‖point (γ.getVert b) - point (γ.getVert j)‖ ≤ 3 * r →
      ‖point (γ.getVert c) - point (γ.getVert j)‖ ≤ 3 * r →
      μ.val (point (γ.getVert b) - point (γ.getVert a)) +
        μ.val (point (γ.getVert c) - point (γ.getVert b)) -
        μ.val (point (γ.getVert c) - point (γ.getVert a)) ≤ 3 * (A * δ * (s : ℝ)) + 3 := by
  intro a b c hab hbc ha hb hc
  have hin (i : ℕ) : InStrip 0 n (γ.getVert i) :=
    contact_support_inStrip γ hnear.1 ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support γ i)
  have hfit {i l : ℕ} (hi : ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ 3 * r)
      (hl : ‖point (γ.getVert l) - point (γ.getVert j)‖ ≤ 3 * r) :=
    powLocalTest_passageTime_bounds hK hA hδ htest (stripCompare_mem_box (hi.trans hrs))
      (stripCompare_mem_box (hl.trans hrs))
  have h₁ := (abs_le.mp (hfit ha hb).1).1
  have h₂ := (abs_le.mp (hfit hb hc).1).1
  have h₃ := (abs_le.mp ((hfit ha hc).2 (hin a) (hin c) hwidth)).2
  exact pow_direct_triangle_of_passageTime_bounds_at_indices μ γ hnear a b c hab hbc
    (by linarith only [h₁]) (by linarith only [h₂]) (by linarith only [h₃])

/-- The selected dyadic test bounds the support change for all comparable displacements. -/
theorem pow_direct_first_local_charge
    (μ : PtNorm 1) {D : ℝ} (hD : 0 ≤ D)
    (hcompare : ∀ (u v : Pt 1) (r E : ℝ), 0 < r → r ≤ ‖u‖ → r ≤ ‖v‖ →
      (μ.val u + μ.val (v - u) - μ.val v ≤ E ∨
       μ.val v + μ.val (u - v) - μ.val u ≤ E ∨ μ.val u + μ.val v - μ.val (u + v) ≤ E) →
      ‖fderiv ℝ (fun z => μ.val z) u - fderiv ℝ (fun z => μ.val z) v‖ ≤
        D * (E / r) ^ (1 / 5 : ℝ))
    {n K K' : ℕ} {A A' a B : ℝ} {ω : Config 1} {f : ℤ → ℝ}
    {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)} {j : ℕ}
    (hA : 0 < A) (hA' : 0 < A') (hK' : 1 ≤ K') (ha : 0 < a) (ha₁ : a < 1)
    (hB : 1 ≤ B) (hL : 1 ≤ Real.log n)
    (hU : 2 ≤ Real.log (Real.log n))
    (hR₂ : 2 ≤ (powFirstMove a n : ℝ) / 4)
    (hlog : Real.log (Real.log n) / 2 ≤ Real.log ((powFirstMove a n : ℝ) / 4))
    (hsmall : (Real.log (Real.log n) / 2) ^ (-(a / 10)) ≤ 1 / (60 * B))
    (hnear : PowNearTerminal n ω f k y γ 3)
    (hreg : PowRegularFrom μ n (γ.getVert j) K A a ((powFirstMove a n : ℝ) / 100) ω)
    (hbox : ∀ i : ℕ, ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ B * n)
    (htest : ∀ s : ℕ, powFirstTestRadius n ≤ s → (s : ℝ) ≤ 6 * B * n →
      powFirstTestDelta n s ≤ 1 / (60 * B) ∧
      PowLocalTest μ n (γ.getVert j) s K' A' (powFirstTestDelta n s) ω)
    (budget : ℝ → ℝ)
    (hbudget₁ : ∀ r, (powFirstMove a n : ℝ) / 4 ≤ r → r ≤ powFirstTestRadius n →
      (D * (18 * A + 3) ^ (1 / 5 : ℝ)) * (Real.log (Real.log n) / 2) ^ (-(a / 50)) ≤
        budget r - budget (2 * r))
    (hbudget₂ : ∀ r, (powFirstMove a n : ℝ) / 4 ≤ r → powFirstTestRadius n ≤ r →
      (D * (18 * A' + 3) ^ (1 / 5 : ℝ)) * (Real.log n / r) ^ (1 / 50 : ℝ) ≤
        budget r - budget (2 * r)) :
    ∀ r : ℝ, (powFirstMove a n : ℝ) / 4 ≤ r → ∀ i l : ℕ,
      let v (k : ℕ) := point (γ.getVert (max k j)) - point (γ.getVert (min k j))
      r ≤ ‖v i‖ → ‖v i‖ ≤ 3 * r → r ≤ ‖v l‖ → ‖v l‖ ≤ 3 * r →
      ‖fderiv ℝ (fun z => μ.val z) (v i) - fderiv ℝ (fun z => μ.val z) (v l)‖ ≤
        budget r - budget (2 * r) := by
  intro r hr i l
  let v (k : ℕ) := point (γ.getVert (max k j)) - point (γ.getVert (min k j))
  change r ≤ ‖v i‖ → ‖v i‖ ≤ 3 * r → r ≤ ‖v l‖ → ‖v l‖ ≤ 3 * r → _
  intro hir hri hlr hrl
  let U := Real.log (Real.log n)
  let L := Real.log n
  let α := U / 2
  have hα : 1 ≤ α := by dsimp [α, U]; linarith only [hU]
  have hα₀ : 0 < α := zero_lt_one.trans_le hα
  have hr₂ : 2 ≤ r := hR₂.trans hr
  have hr₀ : 0 < r := by linarith only [hr₂]
  have hlogr : α ≤ Real.log r := hlog.trans (Real.log_le_log (by linarith only [hR₂]) hr)
  have hdist (k : ℕ) : ‖point (γ.getVert k) - point (γ.getVert j)‖ = ‖v k‖ := by
    change ‖point (γ.getVert k) - point (γ.getVert j)‖ =
      ‖point (γ.getVert (max k j)) - point (γ.getVert (min k j))‖
    rcases le_total k j with h | h
    · rw [max_eq_right h, min_eq_left h, norm_sub_rev]
    · rw [max_eq_left h, min_eq_right h]
  have hrB : r ≤ B * n := hir.trans ((hdist i).ge.trans (hbox i))
  have hnode (q : ℕ) (hq : q = j ∨ q = i ∨ q = l) :
      ‖point (γ.getVert q) - point (γ.getVert j)‖ ≤ 3 * r := by
    rcases hq with rfl | rfl | rfl
    · rw [sub_self, norm_zero]
      positivity
    · rwa [hdist]
    · rwa [hdist]
  obtain ⟨s, hs, hrs, hsr⟩ := pow_direct_exists_dyadic_ge (s := 3 * r) (by linarith only [hr₂])
  have hrs' : r ≤ (s : ℝ) := hrs.trans' (by linarith only [hr₂])
  have hs₀ : 0 < (s : ℝ) := hr₀.trans_le hrs'
  have hsB : (s : ℝ) ≤ 6 * B * n := hsr.trans (by linarith only [hrB])
  have hcharge {N : ℕ} {M δ x : ℝ} (hN : 1 ≤ N) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
      (hx : 0 ≤ x) (hδx : δ ≤ x) (hδB : δ ≤ 1 / (60 * B)) (hinv : 1 / r ≤ x)
      (ht : PowLocalTest μ n (γ.getVert j) s N M δ ω) :
      ‖fderiv ℝ (fun z => μ.val z) (v i) - fderiv ℝ (fun z => μ.val z) (v l)‖ ≤
        (D * (18 * M + 3) ^ (1 / 5 : ℝ)) * x ^ (1 / 5 : ℝ) := by
    have hwidth : 10 * δ * (s : ℝ) ≤ n := by
      have hh := (le_div_iff₀ (by positivity : 0 < 60 * B)).mp hδB
      have hh' : 60 * δ * B ≤ 1 := by linarith only [hh]
      have hmul := mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hmul' := mul_le_mul_of_nonneg_left hsB (show 0 ≤ 10 * δ by positivity)
      nlinarith only [hmul, hmul']
    let E := 3 * (M * δ * (s : ℝ)) + 3
    have htri := pow_direct_first_test_triangle μ hN hM hδ hnear ht hwidth hrs
    have hdef := pow_direct_compare_at_indices γ μ j i l (E := E)
      (fun a b c hab hbc ha hb hc => htri a b c hab hbc (hnode a ha) (hnode b hb) (hnode c hc))
    have hEr : E / r ≤ (18 * M + 3) * x := by
      have h₁ : δ * (s : ℝ) ≤ x * (6 * r) := mul_le_mul hδx (by linarith only [hsr]) hs₀.le hx
      have h₂ : 1 ≤ x * r := (div_le_iff₀ hr₀).mp hinv
      apply (div_le_iff₀ hr₀).mpr
      dsimp only [E]
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hM, h₂]
    have hbound := hcompare (v i) (v l) r E hr₀ hir hlr hdef
    refine hbound.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg (by dsimp [E]; positivity) hr₀.le) hEr (by norm_num)) hD).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) hx, mul_assoc]
  by_cases hlow : r ≤ powFirstTestRadius n
  · have hslog : α ≤ Real.log (s : ℝ) := hlogr.trans (Real.log_le_log hr₀ hrs')
    have hδs : powDelta a s ≤ α ^ (-(a / 10)) := by
      rw [powDelta, neg_div]
      exact Real.rpow_le_rpow_of_nonpos hα₀ hslog (by linarith only [ha])
    have hδ₀ : 0 ≤ powDelta a s := Real.rpow_nonneg (hα₀.le.trans hslog) _
    have hlcut : (powFirstMove a n : ℝ) / 100 ≤ (s : ℝ) := by
      linarith only [hr, hrs', (Nat.cast_nonneg (powFirstMove a n) : (0 : ℝ) ≤ powFirstMove a n)]
    have hinv : 1 / r ≤ α ^ (-(a / 10)) := by
      have halr : α ≤ r := hlogr.trans (by linarith only [Real.log_le_sub_one_of_pos hr₀])
      calc
        _ ≤ 1 / α := one_div_le_one_div_of_le hα₀ halr
        _ = α ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hα (by linarith only [ha₁])
    have hc := hcharge (pow_direct_one_le_K_of_regularFrom hreg) hA.le hδ₀
      (Real.rpow_nonneg hα₀.le _) hδs (hδs.trans hsmall) hinv (hreg s hs hlcut)
    rw [← Real.rpow_mul hα₀.le, show -(a / 10) * (1 / 5) = -(a / 50) by ring] at hc
    exact hc.trans (hbudget₁ r hr hlow)
  · have hhigh := le_of_lt (lt_of_not_ge hlow)
    have hδs : powFirstTestDelta n s ≤ (L / r) ^ (1 / 10 : ℝ) := by
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (zero_le_one.trans hL) hr₀
        hrs')
        (by norm_num)
    obtain ⟨hδB, ht⟩ := htest s (hhigh.trans hrs') hsB
    have hinv : 1 / r ≤ (L / r) ^ (1 / 10 : ℝ) := by
      calc
        _ = r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ r ^ (-(1 / 10) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hr₂]) (by
          norm_num)
        _ = (1 / r) ^ (1 / 10 : ℝ) := by
          simpa only [one_div] using (Real.rpow_neg_eq_inv_rpow r (1 / 10))
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hL hr₀.le) (by
          norm_num)
    have hc := hcharge hK' hA'.le (by unfold powFirstTestDelta; positivity)
      (Real.rpow_nonneg (by positivity) _) hδs hδB hinv ht
    rw [← Real.rpow_mul (by positivity : 0 ≤ L / r),
      show (1 / 10 : ℝ) * (1 / 5) = 1 / 50 by norm_num] at hc
    exact hc.trans (hbudget₂ r hr hhigh)

end FPPLattice
