/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.Blocks
public import LeanPool.C19Core.Reversal

/-! LeanPool C19Core coarse-graining module. -/

@[expose] public section

namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

/-- Exported C19Core declaration: SiteVector. -/
abbrev SiteVector := C3 × C3

/-- Exported C19Core declaration: atSite. -/
def atSite {Site : Type} (q : State Site) (i : Site) : SiteVector := (q.psi i, q.chi i)

/-- Exported C19Core declaration: pair. -/
def pair (x y : SiteVector) : ℝ := c3RealPair x.1 y.1 + c3RealPair x.2 y.2

/-- Exported C19Core declaration: realPair_sub_left. -/
theorem realPair_sub_left (x y z : C3) :
    c3RealPair (x - y) z = c3RealPair x z - c3RealPair y z := by
  simp [c3RealPair, sub_mul, Complex.sub_re, Finset.sum_sub_distrib]

/-- Exported C19Core declaration: realPair_sub_right. -/
theorem realPair_sub_right (x y z : C3) :
    c3RealPair x (y - z) = c3RealPair x y - c3RealPair x z := by
  simp [c3RealPair, mul_sub, Complex.sub_re, Finset.sum_sub_distrib]

/-- Exported C19Core declaration: realPair_add_right. -/
theorem realPair_add_right (x y z : C3) :
    c3RealPair x (y + z) = c3RealPair x y + c3RealPair x z := by
  simp [c3RealPair, mul_add, Complex.add_re, Finset.sum_add_distrib]

/-- Exported C19Core declaration: realPair_scale_left. -/
theorem realPair_scale_left (a : ℝ) (x y : C3) :
    c3RealPair (c3ScaleReal a x) y = a * c3RealPair x y := by
  simp [c3RealPair, c3ScaleReal, mul_assoc, Finset.mul_sum]

@[simp] theorem realPair_zero_left (x : C3) : c3RealPair 0 x = 0 := by
  simp [c3RealPair]

@[simp] theorem realPair_zero_right (x : C3) : c3RealPair x 0 = 0 := by
  simp [c3RealPair]

/-- Exported C19Core declaration: difference_eq_sub. -/
theorem difference_eq_sub (x y : C3) : difference x y = y - x := rfl
/-- Exported C19Core declaration: c3Add_eq_add. -/
private theorem c3Add_eq_add (x y : C3) : c3Add x y = x + y := rfl

/-- Exported C19Core declaration: realPair_neg_left. -/
theorem realPair_neg_left (x y : C3) : c3RealPair (-x) y = -c3RealPair x y := by
  simpa using realPair_sub_left 0 x y

/-- Exported C19Core declaration: state_ext. -/
theorem state_ext {Site : Type} {x y : State Site}
    (hp : x.psi = y.psi) (hc : x.chi = y.chi) : x = y := by
  cases x
  cases y
  cases hp
  cases hc
  rfl

/-- Exported C19Core declaration: pairing. -/
def pairing (y : SiteVector) : SiteVector →+ ℝ where
  toFun x := pair x y
  map_zero' := by simp [pair, c3RealPair]
  map_add' x z := by
    simp [pair, c3RealPair, add_mul, Complex.add_re, Finset.sum_add_distrib]
    ring

@[simp] theorem pair_zero_left (y : SiteVector) : pair 0 y = 0 := (pairing y).map_zero

/-- Adjoints are taken in the oriented wedge basis used by C19Core. -/
def wedgeAdjoint (u z : C3) : C3
  | 0 => -star (u 1) * z 0 - star (u 2) * z 1
  | 1 => star (u 0) * z 0 - star (u 2) * z 2
  | _ => star (u 0) * z 1 + star (u 1) * z 2

/-- Exported C19Core declaration: realPair_wedgeAdjoint. -/
theorem realPair_wedgeAdjoint (u z v : C3) :
    c3RealPair (wedgeAdjoint u z) v = c3RealPair z (wedge u v) := by
  simp [c3RealPair, wedgeAdjoint, wedge, Fin.sum_univ_three,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- Exported C19Core declaration: realPair_neg_wedgeAdjoint. -/
theorem realPair_neg_wedgeAdjoint (u z v : C3) :
    c3RealPair (-wedgeAdjoint u z) v = c3RealPair z (wedge v u) := by
  simp [c3RealPair, wedgeAdjoint, wedge, Fin.sum_univ_three,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

variable {Site Edge Block : Type}

/-- Exported C19Core declaration: mean_wedge. -/
theorem mean_wedge [Fintype Site] (p : Partition Site Block) (q : State Site) (b : Block)
    (j : Fin 3) :
    p.mean (fun i => wedge (q.chi i) (q.psi i) j) b =
      wedge ((p.fields q).chi b) ((p.fields q).psi b) j +
      p.mean (fun i => wedge (q.chi i - (p.fields q).chi b)
        (q.psi i - (p.fields q).psi b) j) b := by
  have hm (a c : Fin 3) := mean_product p (fun i => q.chi i a) (fun i => q.psi i c) b
  fin_cases j
  · simp only [wedge, Partition.fields, mean_sub, Pi.sub_apply, Fin.zero_eta, Fin.isValue]
    rw [hm 0 1, hm 1 0]
    ring
  · simp only [wedge, Partition.fields, mean_sub, Pi.sub_apply, Fin.mk_one, Fin.isValue]
    rw [hm 0 2, hm 2 0]
    ring
  · simp only [wedge, Partition.fields, mean_sub, Pi.sub_apply, Fin.reduceFinMk, Fin.isValue]
    rw [hm 1 2, hm 2 1]
    ring

/-- Exported C19Core declaration: onsiteGradient. -/
def onsiteGradient (q : State Site) (i : Site) : SiteVector :=
  let a := density (q.chi i)
  let d := density (q.psi i)
  (c3ScaleReal (a + d) (q.psi i),
    c3ScaleReal (d + 3 * (a - 19 ^ 2) ^ 5 / 19 ^ 8) (q.chi i))

/-- Exported C19Core declaration: areaGradient. -/
def areaGradient (q : State Site) (e : Bond Site) (i : Site) : SiteVector :=
  let w := -bondAreaDifference q e
  (c3ScaleReal (e.weight / (19 : ℝ) ^ 2) (wedgeAdjoint (q.chi i) w),
    c3ScaleReal (e.weight / (19 : ℝ) ^ 2) (-wedgeAdjoint (q.psi i) w))

/-- Exported C19Core declaration: springGradient. -/
def springGradient (q : State Site) (e : Bond Site) : SiteVector :=
  (0, c3ScaleReal e.weight (-chiBondDifference q e))

/-- Positive work coefficient. The target has the opposite sign in the first variation. -/
def endpointGradient (q : State Site) (e : Bond Site) (i : Site) : SiteVector :=
  areaGradient q e i + springGradient q e

/-- Exported C19Core declaration: onsite_work. -/
theorem onsite_work (q d : State Site) (i : Site) :
    pair (onsiteGradient q i) (atSite d i) =
      substrateSitePotentialFirstVariation 19 q d i := by
  simp [onsiteGradient, pair, atSite, substrateSitePotentialFirstVariation,
    substrateRadialWellFirstVariation, realPair_scale_left]
  ring

/-- Exported C19Core declaration: bond_work. -/
theorem bond_work (q d : State Site) (e : Bond Site) :
    pair (endpointGradient q e e.source) (atSite d e.source) -
      pair (endpointGradient q e e.target) (atSite d e.target) =
        exteriorAreaBondFirstVariation 19 q d e + substrateChiSpringBondFirstVariation q d e := by
  have area (i : Site) : pair (areaGradient q e i) (atSite d i) =
      (e.weight / (19 : ℝ)^2) * c3RealPair (-bondAreaDifference q e)
        (wedgeFirstVariation q d i) := by
    simp [pair, areaGradient, atSite, realPair_scale_left,
      realPair_wedgeAdjoint, realPair_neg_wedgeAdjoint, wedgeFirstVariation,
      c3Add_eq_add, realPair_add_right]
    ring
  change (pairing (atSite d e.source)) (endpointGradient q e e.source) -
    (pairing (atSite d e.target)) (endpointGradient q e e.target) = _
  simp only [endpointGradient, map_add]
  change pair (areaGradient q e e.source) (atSite d e.source) +
      pair (springGradient q e) (atSite d e.source) -
    (pair (areaGradient q e e.target) (atSite d e.target) +
      pair (springGradient q e) (atSite d e.target)) = _
  simp only [area]
  simp [pair, springGradient, atSite, realPair_scale_left, exteriorAreaBondFirstVariation,
    substrateChiSpringBondFirstVariation, bondAreaFirstVariation, chiBondFirstVariation,
    difference_eq_sub, realPair_sub_right, realPair_neg_left]
  ring

variable [Fintype Site] [Fintype Edge]

/-- Exported C19Core declaration: siteGradient. -/
def siteGradient (q : State Site) (bond : Edge → Bond Site) (i : Site) : SiteVector := by
  classical
  exact onsiteGradient q i + ∑ e, (
    (if (bond e).source = i then endpointGradient q (bond e) i else 0) -
    (if (bond e).target = i then endpointGradient q (bond e) i else 0))

open Classical in
omit [Fintype Site] in
/-- Exported C19Core declaration: site_gradient_work. -/
theorem site_gradient_work (q d : State Site) (bond : Edge → Bond Site) (i : Site) :
    pair (siteGradient q bond i) (atSite d i) =
      substrateSitePotentialFirstVariation 19 q d i +
      ∑ e, ((if (bond e).source = i then
        pair (endpointGradient q (bond e) i) (atSite d i) else 0) -
      (if (bond e).target = i then
        pair (endpointGradient q (bond e) i) (atSite d i) else 0)) := by
  classical
  change (pairing (atSite d i)) (siteGradient q bond i) = _
  rw [siteGradient, map_add, map_sum]
  congr 1
  · exact onsite_work q d i
  · apply Finset.sum_congr rfl
    intro e _
    rw [map_sub]
    split_ifs <;> simp [pairing]

/-- Exported C19Core declaration: gradient_work. -/
theorem gradient_work (q d : State Site) (bond : Edge → Bond Site) :
    (∑ i, pair (siteGradient q bond i) (atSite d i)) =
      substratePotentialFirstVariation 19 q d bond := by
  classical
  simp_rw [site_gradient_work]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp [Finset.sum_sub_distrib, bond_work, substratePotentialFirstVariation,
    Finset.sum_add_distrib, add_assoc]

/-- Exported C19Core declaration: sum_pair_probe. -/
private theorem sum_pair_probe (x : Site → C3) (i : Site) (j : Fin 3) (r : ℂ) :
    (∑ k, c3RealPair (x k) (LeanGauge.probe i j r k)) = (x i j * star r).re := by
  classical
  have term (a : Site) (b : Fin 3) :
      (x a b * star (LeanGauge.probe i j r a b)).re =
        (if a = i then if b = j then (x a b * star r).re else 0 else 0) := by
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [LeanGauge.probe, ha, hb]
  simp only [c3RealPair, term]
  simp [Finset.sum_ite_eq']

/-- Exported C19Core declaration: acceleration_eq_neg_gradient. -/
theorem acceleration_eq_neg_gradient (q : State Site) (bond : Edge → Bond Site) (i : Site) :
    atSite (LeanGauge.acceleration q bond) i = -siteGradient q bond i := by
  classical
  apply Prod.ext <;> funext j <;> apply Complex.ext <;>
    simp [atSite, LeanGauge.acceleration, LeanGauge.force, ← gradient_work,
      pair, sum_pair_probe, Complex.mul_re]

/-- Exported C19Core declaration: cutGradient. -/
def cutGradient (q : State Site) (e : Bond Site) (region : Finset Site) : SiteVector := by
  classical
  exact if e.source ∈ region then
    if e.target ∈ region then areaGradient q e e.source - areaGradient q e e.target
    else endpointGradient q e e.source
  else if e.target ∈ region then -endpointGradient q e e.target else 0

open Classical in
omit [Fintype Site] in
/-- Exported C19Core declaration: cutGradient_eq. -/
theorem cutGradient_eq (q : State Site) (e : Bond Site) (region : Finset Site) :
    cutGradient q e region =
      (if e.source ∈ region then endpointGradient q e e.source else 0) -
      (if e.target ∈ region then endpointGradient q e e.target else 0) := by
  classical
  unfold cutGradient
  split_ifs <;> simp [endpointGradient, add_sub_add_right_eq_sub]

/-- Exported C19Core declaration: regionGradient. -/
def regionGradient (q : State Site) (bond : Edge → Bond Site)
    (region : Finset Site) : SiteVector :=
  (∑ i ∈ region, onsiteGradient q i) + ∑ e, cutGradient q (bond e) region

omit [Fintype Site] in
/-- Exported C19Core declaration: regionGradient_eq. -/
theorem regionGradient_eq (q : State Site) (bond : Edge → Bond Site)
    (region : Finset Site) :
    regionGradient q bond region = ∑ i ∈ region, siteGradient q bond i := by
  classical
  unfold regionGradient
  simp_rw [siteGradient]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp [cutGradient_eq, Finset.sum_sub_distrib]

/-- GOV-01 and GOV-02 aggregated without a closure approximation. -/
def blockAcceleration (p : Partition Site Block) (q : State Site)
    (bond : Edge → Bond Site) : State Block :=
  ⟨fun b j => -(regionGradient q bond (p.sites b)).1 j / (p.volume b : ℂ),
   fun b j => -(regionGradient q bond (p.sites b)).2 j / (p.volume b : ℂ)⟩

/-- Exported C19Core declaration: blockAcceleration_eq. -/
theorem blockAcceleration_eq (p : Partition Site Block) (q : State Site)
    (bond : Edge → Bond Site) :
    blockAcceleration p q bond = p.fields (LeanGauge.acceleration q bond) := by
  have hp (i : Site) (j : Fin 3) : (LeanGauge.acceleration q bond).psi i j =
      -(siteGradient q bond i).1 j := congrArg (fun v => v.1 j)
        (acceleration_eq_neg_gradient q bond i)
  have hc (i : Site) (j : Fin 3) : (LeanGauge.acceleration q bond).chi i j =
      -(siteGradient q bond i).2 j := congrArg (fun v => v.2 j)
        (acceleration_eq_neg_gradient q bond i)
  apply state_ext <;> funext b j <;>
    simp [blockAcceleration, Partition.fields, Partition.mean, regionGradient_eq,
      hp, hc, Finset.sum_neg_distrib, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]

/-- Exported C19Core declaration: block_advance. -/
theorem block_advance (h : ℝ) (p : Partition Site Block) (bond : Edge → Bond Site)
    (old now : State Site) :
    (p.fields (LeanGauge.advance h bond old now)).psi =
      fun b j => 2 * (p.fields now).psi b j - (p.fields old).psi b j +
        (h : ℂ)^2 * (blockAcceleration p now bond).psi b j := by
  funext b j
  rw [blockAcceleration_eq]
  simp [Partition.fields, Partition.mean, LeanGauge.advance, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Exported C19Core declaration: block_advance_chi. -/
theorem block_advance_chi (h : ℝ) (p : Partition Site Block) (bond : Edge → Bond Site)
    (old now : State Site) :
    (p.fields (LeanGauge.advance h bond old now)).chi =
      fun b j => 2 * (p.fields now).chi b j - (p.fields old).chi b j +
        (h : ℂ)^2 * (blockAcceleration p now bond).chi b j := by
  funext b j
  rw [blockAcceleration_eq]
  simp [Partition.fields, Partition.mean, LeanGauge.advance, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end
end C19Core.CoarseGraining
