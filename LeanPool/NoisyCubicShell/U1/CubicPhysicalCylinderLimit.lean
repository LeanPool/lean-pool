/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGoodGibbsLaw
public import LeanPool.NoisyCubicShell.U1.CubicSelectedHaarRisk

/-! # Cubic Physical Cylinder Limit -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Discarding an event of mass b alters the expectation of any [0,1]-valued
observable by at most b, including the normalizing effect of conditioning. -/
private theorem dist_conditioned_expect_le {Q : Type*} [Fintype Q] (bad : Q → Prop)
    (μ f : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q) (hμ_total : ∑ q, μ q = 1)
    (hgood : 0 < ∑ q : { q // ¬bad q }, μ q.val) (hf : ∀ q, 0 ≤ f q) (hf' : ∀ q, f q ≤ 1) :
    dist (∑ q, μ q * f q)
        ((∑ q : { q // ¬bad q }, μ q.val * f q.val) / (∑ q : { q // ¬bad q }, μ q.val)) ≤
      ∑ q : { q // bad q }, μ q.val :=
  by
  let p := ∑ q : { q // ¬bad q }, μ q.val
  let b := ∑ q : { q // bad q }, μ q.val
  let g := ∑ q : { q // ¬bad q }, μ q.val * f q.val
  let a := ∑ q : { q // bad q }, μ q.val * f q.val
  let c := g / p
  have hbp : b + p = 1 := (Fintype.sum_subtype_add_sum_subtype bad μ).trans hμ_total
  have hsum : a + g = ∑ q, μ q * f q :=
    Fintype.sum_subtype_add_sum_subtype bad (fun q => μ q * f q)
  have hg₀ : 0 ≤ g := sum_nonneg fun q _ => mul_nonneg (hμ q.val) (hf q.val)
  have hgp : g ≤ p := sum_le_sum fun q _ => mul_le_of_le_one_right (hμ q.val) (hf' q.val)
  have ha₀ : 0 ≤ a := sum_nonneg fun q _ => mul_nonneg (hμ q.val) (hf q.val)
  have hab : a ≤ b := sum_le_sum fun q _ => mul_le_of_le_one_right (hμ q.val) (hf' q.val)
  have hb₀ : 0 ≤ b := sum_nonneg fun q _ => hμ q.val
  have hc₀ : 0 ≤ c := div_nonneg hg₀ hgood.le
  have hc₁ : c ≤ 1 := (div_le_one hgood).2 hgp
  have hbc₀ : 0 ≤ b * c := mul_nonneg hb₀ hc₀
  have hbc₁ : b * c ≤ b := mul_le_of_le_one_right hb₀ hc₁
  have hg : g = p * c := by
    dsimp only [c]
    rw [← mul_div_assoc, mul_comm p g, mul_div_cancel_right₀ _ hgood.ne']
  change dist (∑ q, μ q * f q) c ≤ b
  rw [← hsum, Real.dist_eq, hg, show p = 1 - b by linarith [hbp]]
  rw [show a + (1 - b) * c - c = a - b * c by ring]
  exact abs_le.mpr ⟨by linarith only [ha₀, hbc₁], by linarith only [hab, hbc₀]⟩

private theorem sum_projectedUniform {A B : Type*} [Fintype A] [Fintype B] (r : A → B)
    (f : B → ℝ) :
    (∑ a, (1 / (Fintype.card A : ℝ)) * f (r a)) = ∑ v, projectedUniform r v * f v := by
  classical
  rw [← Fintype.sum_fiberwise' r (fun v => (1 / (Fintype.card A : ℝ)) * f v)]
  apply sum_congr rfl
  intro v _
  simp only [sum_const, card_univ, nsmul_eq_mul, projectedUniform, Nat.card_eq_fintype_card]
  ring

private theorem torusGround_expect_eq_haar (O : Finset Site) (j : ℕ)
    (hj : (∑ S ∈ O.powerset, (groundWitnessPoly S).natDegree) < 2 ^ (j + 4))
    (f : (↥O → Bit) → ℝ) :
    (∑ g : torusGroundSpace (cubicSelectedPeriod j),
        (1 / (Fintype.card (torusGroundSpace (cubicSelectedPeriod j)) : ℝ)) *
          f (torusGroundRead (cubicSelectedPeriod j) O g)) =
      ∑ l : CubicGroundDual O, cubicHaarMass O l * f (haarGroundRead O l) :=
  by
  change
    _ =
      ∑ l : CubicGroundDual O,
        (1 / (Fintype.card (CubicGroundDual O) : ℝ)) * f (haarGroundRead O l)
  rw [sum_projectedUniform, sum_projectedUniform]
  rw [show
      projectedUniform (torusGroundRead (cubicSelectedPeriod j) O) =
        projectedUniform (haarGroundRead O)
      from torusGround_Haar_same_finite_law O (j + 4) (by omega) hj]

/-- The actual Gibbs cylinder on a fixed set of signed lattice sites, with
the spin read at its genuine periodic projection. -/
def torusGibbsCylinder (N : ℕ) [NeZero N] (J β : ℝ) (O : Finset Site) (v : ↥O → Bit) : ℝ :=
  ∑ q : TorusSpin N,
    torusGibbsMass N J β q * (if (fun i : ↥O => q (torusProject N i.val)) = v then 1 else 0)

private def conditionedGibbsCylinder (N : ℕ) [NeZero N] (ell : ℕ) (J β : ℝ) (O : Finset Site)
    (v : ↥O → Bit) : ℝ :=
  (∑ q : TorusGoodSpin N ell,
      torusGibbsMass N J β q.val *
        (if (fun i : ↥O => q.val (torusProject N i.val)) = v then 1 else 0)) /
    (∑ q : TorusGoodSpin N ell, torusGibbsMass N J β q.val)

private theorem conditionedGibbsCylinder_eq_thermal (J β : ℝ) (O : Finset Site) (b : ↥O → Bit)
    (j : ℕ) (hj : (∑ S ∈ O.powerset, (groundWitnessPoly S).natDegree) < 2 ^ (j + 4)) :
    conditionedGibbsCylinder (cubicSelectedPeriod j) (cubicWrapCutoff (cubicSelectedPeriod j))
        J β O b =
      ∑ l : CubicGroundDual O,
        cubicHaarMass O l *
          selectedThermalExpect (Real.exp (-2 * β * J)) Subtype.val
            (fun y => if y = b - haarGroundRead O l then 1 else 0) j :=
  by
  let N := cubicSelectedPeriod j
  let ell := cubicWrapCutoff N
  let hEll : 2 * ell + 1 ≤ N := cubicWrapCutoff_legal (cubicSelectedPeriod_large j)
  let u := Real.exp (-2 * β * J)
  let f (q : TorusSpin N) : ℝ := if (fun i : ↥O => q (torusProject N i.val)) = b then 1 else 0
  let H (v : ↥O → Bit) :=
    selectedThermalExpect u Subtype.val (fun y => if y = b - v then 1 else 0) j
  calc
    _ =
        ∑ g : torusGroundSpace N,
          (1 / (Fintype.card (torusGroundSpace N) : ℝ)) *
            (∑ G, torusNativeGasMass N ell u G * f (g.val + torusGasFill N ell hEll G)) :=
      torusGoodGibbs_expect N ell hEll J β f
    _ =
        ∑ g : torusGroundSpace N,
          (1 / (Fintype.card (torusGroundSpace N) : ℝ)) * H (torusGroundRead N O g) :=
      by
      apply sum_congr rfl
      intro g _
      congr 1
      apply sum_congr rfl
      intro G _
      congr 1
      let y : ↥O → Bit := fun i => torusGasFill N ell hEll G (torusProject N i.val)
      let v := torusGroundRead N O g
      change (if v + y = b then (1 : ℝ) else 0) = (if y = b - v then 1 else 0)
      have hpattern : v + y = b ↔ y = b - v :=
        by
        rw [add_comm v y]
        exact eq_sub_iff_add_eq.symm
      simp only [hpattern]
    _ = _ := torusGround_expect_eq_haar O j hj H

private theorem wrappingMass_eq_subtype (N : ℕ) [NeZero N] (J β : ℝ) :
    finiteEventMass (torusGibbsMass N J β) (hasLargeTorusComponent N (cubicWrapCutoff N)) =
      ∑ q : { q // hasLargeTorusComponent N (cubicWrapCutoff N) q },
        torusGibbsMass N J β q.val :=
  by
  classical
  unfold finiteEventMass
  rw [← sum_filter]
  exact Finset.sum_subtype _ (by simp) _

private theorem wrappingMass_period_congr {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (J β : ℝ) :
    finiteEventMass (torusGibbsMass N J β) (hasLargeTorusComponent N (cubicWrapCutoff N)) =
      finiteEventMass (torusGibbsMass N' J β)
        (hasLargeTorusComponent N' (cubicWrapCutoff N')) :=
  by
  subst N'
  rfl

private theorem selected_wrappingMass_tendsto (J β : ℝ)
    (hs : 2916 * Real.exp (-2 * β * J) < 1) :
    Tendsto
      (fun j =>
        finiteEventMass (torusGibbsMass (cubicSelectedPeriod j) J β)
          (hasLargeTorusComponent (cubicSelectedPeriod j)
            (cubicWrapCutoff (cubicSelectedPeriod j))))
      atTop (𝓝 0) :=
  by
  have hshift : Tendsto (fun j => cubicSelectedPeriod j - 1) atTop atTop :=
    by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [cubicSelectedPeriod_tendsto.eventually (eventually_ge_atTop (n + 1))] with
      j hj
    omega
  refine ((torus_physical_wrapping_probability_tendsto J β hs).comp hshift).congr ?_
  intro j
  change
    finiteEventMass (torusGibbsMass (cubicSelectedPeriod j - 1 + 1) J β)
        (hasLargeTorusComponent _ (cubicWrapCutoff (cubicSelectedPeriod j - 1 + 1))) =
      _
  exact wrappingMass_period_congr (by have := cubicSelectedPeriod_large j; omega) J β

/-- At fixed temperature with the displayed sufficient low-activity condition,
the unconditioned finite Gibbs cylinders on periods 2^(j+4)−1 converge to
the pushforward of the native Haar ground law and the selected native thermal
law by addition of the two binary patterns. -/
theorem torusGibbsCylinder_tendsto (J β : ℝ) (hs : 629856 * Real.exp (-2 * β * J) < 1)
    (O : Finset Site) (b : ↥O → Bit) :
    Tendsto (fun j => torusGibbsCylinder (cubicSelectedPeriod j) J β O b) atTop
      (𝓝
        (∑ l : CubicGroundDual O,
          cubicHaarMass O l *
            selectedThermalAtom (Real.exp (-2 * β * J)) (Real.exp_nonneg _) hs Subtype.val
              (b - haarGroundRead O l))) :=
  by
  let u := Real.exp (-2 * β * J)
  have hu : 0 ≤ u := Real.exp_nonneg _
  have hwrap : 2916 * u < 1 := by linarith only [hu, hs]
  let C (j : ℕ) :=
    conditionedGibbsCylinder (cubicSelectedPeriod j) (cubicWrapCutoff (cubicSelectedPeriod j))
      J β O b
  have hC :
    Tendsto C atTop
      (𝓝
        (∑ l : CubicGroundDual O,
          cubicHaarMass O l *
            selectedThermalAtom u hu hs Subtype.val (b - haarGroundRead O l))) :=
    by
    refine
      (tendsto_finsetSum univ
            (fun l _ =>
              (selectedThermalAtom_tendsto u hu hs Subtype.val
                    (b - haarGroundRead O l)).const_mul
                (cubicHaarMass O l))).congr'
        ?_
    let D := ∑ S ∈ O.powerset, (groundWitnessPoly S).natDegree
    filter_upwards [eventually_ge_atTop D] with j hj
    exact
      (conditionedGibbsCylinder_eq_thermal J β O b j
          (hj.trans_lt
            ((Nat.le_add_right j 4).trans_lt (Nat.lt_two_pow_self (n := j + 4))))).symm
  apply hC.congr_dist
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (selected_wrappingMass_tendsto J β hwrap) (Eventually.of_forall fun _ => dist_nonneg) ?_
  refine Eventually.of_forall fun j => ?_
  let N := cubicSelectedPeriod j
  let ell := cubicWrapCutoff N
  rw [dist_comm]
  rw [wrappingMass_eq_subtype]
  exact
    dist_conditioned_expect_le (hasLargeTorusComponent N ell) (torusGibbsMass N J β)
      (fun q => if (fun i : ↥O => q (torusProject N i.val)) = b then 1 else 0)
      (fun q => (torusGibbsMass_positive N J β q).le) (torusGibbsMass_total N J β)
      (torusGoodGibbsMass_positive N ell (cubicWrapCutoff_legal (cubicSelectedPeriod_large j))
        J β)
      (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)

end
end U1.Chi
