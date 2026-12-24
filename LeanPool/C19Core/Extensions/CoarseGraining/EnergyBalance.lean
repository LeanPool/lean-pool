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

public import LeanPool.C19Core.Extensions.CoarseGraining.Governing

/-! LeanPool C19Core coarse-graining module. -/

@[expose] public section

namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site Edge : Type} [Fintype Site] [Fintype Edge]

/-- Exported C19Core declaration: indicator. -/
def indicator (r : Finset Site) (i : Site) : ℝ := by
  classical
  exact if i ∈ r then 1 else 0

/-- Exported C19Core declaration: bondShare. -/
def bondShare (r : Finset Site) (e : Bond Site) : ℝ :=
  (indicator r e.source + indicator r e.target) / 2

/-- Exported C19Core declaration: regionPotential. -/
def regionPotential (r : Finset Site) (q : State Site) (bond : Edge → Bond Site) : ℝ :=
  (∑ i ∈ r, substrateSitePotential 19 q i) + ∑ e, bondShare r (bond e) *
    (exteriorAreaBond 19 q (bond e) + substrateChiSpringBond q (bond e))

/-- Exported C19Core declaration: regionVariation. -/
def regionVariation (r : Finset Site) (q v : State Site) (bond : Edge → Bond Site) : ℝ :=
  (∑ i ∈ r, substrateSitePotentialFirstVariation 19 q v i) + ∑ e, bondShare r (bond e) *
    (exteriorAreaBondFirstVariation 19 q v (bond e) +
      substrateChiSpringBondFirstVariation q v (bond e))

/-- Exported C19Core declaration: regionWork. -/
def regionWork (r : Finset Site) (q v : State Site) (bond : Edge → Bond Site) : ℝ :=
  ∑ i ∈ r, pair (siteGradient q bond i) (atSite v i)

/-- Positive sign means power leaving the region. The sum uses both directed copies. -/
def outwardPower (r : Finset Site) (q v : State Site) (bond : Edge → Bond Site) : ℝ :=
  ∑ e, let b := bond e
    (indicator r b.source - indicator r b.target) / 2 *
      (pair (endpointGradient q b b.source) (atSite v b.source) +
        pair (endpointGradient q b b.target) (atSite v b.target))

omit [Fintype Site] in
/-- Exported C19Core declaration: region_work_eq_variation_add_power. -/
theorem region_work_eq_variation_add_power
    (r : Finset Site) (q v : State Site) (bond : Edge → Bond Site) :
    regionWork r q v bond = regionVariation r q v bond + outwardPower r q v bond := by
  classical
  unfold regionWork regionVariation outwardPower
  simp_rw [site_gradient_work]
  rw [Finset.sum_add_distrib, Finset.sum_comm, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib, ← bond_work, bondShare]
  simp only [Finset.sum_ite_eq, indicator]
  split_ifs <;> ring

/-- Exported C19Core declaration: outwardPower_univ. -/
theorem outwardPower_univ (q v : State Site) (bond : Edge → Bond Site) :
    outwardPower Finset.univ q v bond = 0 := by
  simp [outwardPower, indicator]

/-- Exported C19Core declaration: outwardPower_compl. -/
theorem outwardPower_compl [DecidableEq Site]
    (r : Finset Site) (q v : State Site) (bond : Edge → Bond Site) :
    outwardPower (Finset.univ \ r) q v bond = -outwardPower r q v bond := by
  classical
  unfold outwardPower
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  dsimp [indicator]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  split_ifs <;> ring

omit [Fintype Site] in
/-- Exported C19Core declaration: outwardPower_disjoint_union. -/
theorem outwardPower_disjoint_union [DecidableEq Site] (r s : Finset Site) (hrs : Disjoint r s)
    (q v : State Site) (bond : Edge → Bond Site) :
    outwardPower (r ∪ s) q v bond = outwardPower r q v bond + outwardPower s q v bond := by
  classical
  have hi (i : Site) : indicator (r ∪ s) i = indicator r i + indicator s i := by
    simp only [indicator, Finset.mem_union]
    by_cases hr : i ∈ r
    · have hn : i ∉ s := fun hs => Finset.disjoint_left.mp hrs hr hs
      simp [hr, hn]
    · simp [hr]
  unfold outwardPower
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [hi]
  ring

/-- Exported C19Core declaration: interfacePower. -/
def interfacePower (r s : Finset Site) (q v : State Site) (bond : Edge → Bond Site) : ℝ :=
  ∑ e, let b := bond e
    (indicator r b.source * indicator s b.target -
      indicator s b.source * indicator r b.target) / 2 *
      (pair (endpointGradient q b b.source) (atSite v b.source) +
        pair (endpointGradient q b b.target) (atSite v b.target))

omit [Fintype Site] in
/-- Exported C19Core declaration: interfacePower_swap. -/
theorem interfacePower_swap (r s : Finset Site) (q v : State Site) (bond : Edge → Bond Site) :
    interfacePower r s q v bond = -interfacePower s r q v bond := by
  unfold interfacePower
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  ring

/-- Exported C19Core declaration: sum_interfacePower. -/
theorem sum_interfacePower {Block : Type} [Fintype Block] (p : Partition Site Block)
    (b : Block) (q v : State Site) (bond : Edge → Bond Site) :
    (∑ c, interfacePower (p.sites b) (p.sites c) q v bond) =
      outwardPower (p.sites b) q v bond := by
  classical
  have hi (i : Site) : (∑ c, indicator (p.sites c) i) = 1 := by
    simp [indicator]
  unfold interfacePower outwardPower
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hi, hi]
  ring

/-- Exported C19Core declaration: regionPotential_univ. -/
theorem regionPotential_univ (q : State Site) (bond : Edge → Bond Site) :
    regionPotential Finset.univ q bond = substratePotential 19 q bond := by
  simp [regionPotential, bondShare, indicator, substratePotential,
    Finset.sum_add_distrib, add_assoc]

omit [Fintype Site] in
/-- Exported C19Core declaration: region_potential_hasDerivAt. -/
theorem region_potential_hasDerivAt
    (r : Finset Site) (q v : State Site) (bond : Edge → Bond Site) :
    HasDerivAt (fun t : ℝ => regionPotential r (stateLine q v t) bond)
      (regionVariation r q v bond) 0 := by
  unfold regionPotential regionVariation
  apply HasDerivAt.fun_add
  · exact HasDerivAt.fun_sum (fun i _ => substrate_site_potential_hasDerivAt 19 q v i)
  · apply HasDerivAt.fun_sum
    intro e _
    exact ((exterior_area_bond_hasDerivAt 19 q v (bond e)).add
      (substrate_chi_spring_bond_hasDerivAt q v (bond e))).const_mul _

/-- Exported C19Core declaration: siteKinetic. -/
def siteKinetic (v : SiteVector) : ℝ := (density v.1 + density v.2) / 2

/-- Exported C19Core declaration: regionKinetic. -/
def regionKinetic (r : Finset Site) (v : State Site) : ℝ :=
  ∑ i ∈ r, siteKinetic (atSite v i)

/-- Exported C19Core declaration: regionEnergy. -/
def regionEnergy (r : Finset Site) (q v : State Site) (bond : Edge → Bond Site) : ℝ :=
  regionKinetic r v + regionPotential r q bond

/-- Exported C19Core declaration: regionEnergy_univ. -/
theorem regionEnergy_univ (q v : State Site) (bond : Edge → Bond Site) :
    regionEnergy Finset.univ q v bond =
      substrateHamiltonian 19 1 q ⟨v.psi, v.chi⟩ bond := by
  rw [regionEnergy, regionPotential_univ]
  simp [substrateHamiltonian, kinetic, regionKinetic, siteKinetic, atSite,
    add_div, Finset.sum_div, Finset.sum_add_distrib]

omit [Fintype Site] in
/-- Exported C19Core declaration: region_kinetic_hasDerivAt. -/
theorem region_kinetic_hasDerivAt (r : Finset Site) (v a : State Site) :
    HasDerivAt (fun t : ℝ => regionKinetic r (stateLine v a t))
      (∑ i ∈ r, pair (atSite v i) (atSite a i)) 0 := by
  unfold regionKinetic
  apply HasDerivAt.fun_sum
  intro i _
  have one (x y : C3) : HasDerivAt (fun t : ℝ => density (c3Line x y t))
      (2 * c3RealPair x y) 0 := by
    convert density_quadratic_line_hasDerivAt x y c3Zero using 1
    funext t
    congr 1
    funext j
    simp [c3Line, c3QuadraticLine, c3Zero, c3Add, c3ScaleReal]
  convert ((one (v.psi i) (a.psi i)).add (one (v.chi i) (a.chi i))).div_const 2 using 1
  · rfl
  · simp [atSite, pair]
    ring

/-- Exported C19Core declaration: pair_comm. -/
theorem pair_comm (x y : SiteVector) : pair x y = pair y x := by
  simp [pair, c3RealPair, Complex.mul_re, mul_comm]

/-- Exported C19Core declaration: pair_neg_left. -/
theorem pair_neg_left (x y : SiteVector) : pair (-x) y = -pair x y := by
  change (pairing y) (-x) = -(pairing y) x
  exact map_neg _ _

/-- The local continuity identity in the direction of the full continuous-time generator. -/
theorem region_energy_hasDerivAt (r : Finset Site) (q v : State Site)
    (bond : Edge → Bond Site) :
    HasDerivAt (fun t : ℝ => regionEnergy r (stateLine q v t)
      (stateLine v (LeanGauge.acceleration q bond) t) bond) (-outwardPower r q v bond) 0 := by
  have hk := region_kinetic_hasDerivAt r v (LeanGauge.acceleration q bond)
  have hp := region_potential_hasDerivAt r q v bond
  unfold regionEnergy
  convert hk.fun_add hp using 1
  rw [show (∑ i ∈ r, pair (atSite v i) (atSite (LeanGauge.acceleration q bond) i)) =
      -regionWork r q v bond by
    unfold regionWork
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pair_comm, acceleration_eq_neg_gradient, pair_neg_left]]
  rw [region_work_eq_variation_add_power]
  ring

/-- Exported C19Core declaration: stepVelocity. -/
def stepVelocity (h : ℝ) (old now : State Site) : State Site :=
  ⟨fun i j => (now.psi i j - old.psi i j) / (h : ℂ),
   fun i j => (now.chi i j - old.chi i j) / (h : ℂ)⟩

/-- Exported C19Core declaration: centeredVelocity. -/
def centeredVelocity (h : ℝ) (old now next : State Site) : State Site :=
  ⟨fun i j => ((stepVelocity h old now).psi i j + (stepVelocity h now next).psi i j) / 2,
   fun i j => ((stepVelocity h old now).chi i j + (stepVelocity h now next).chi i j) / 2⟩

/-- Exported C19Core declaration: scalePair. -/
def scalePair (h : ℝ) (x : SiteVector) : SiteVector :=
  (c3ScaleReal h x.1, c3ScaleReal h x.2)

/-- Exported C19Core declaration: pair_scale_left. -/
theorem pair_scale_left (h : ℝ) (x y : SiteVector) :
    pair (scalePair h x) y = h * pair x y := by
  simp [scalePair, pair, realPair_scale_left, mul_add]

/-- Exported C19Core declaration: step_velocity_difference. -/
theorem step_velocity_difference (h : ℝ) (hh : h ≠ 0) (old now : State Site)
    (bond : Edge → Bond Site) (i : Site) :
    atSite (stepVelocity h now (LeanGauge.advance h bond old now)) i -
        atSite (stepVelocity h old now) i =
      scalePair h (atSite (LeanGauge.acceleration now bond) i) := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  apply Prod.ext <;> funext j <;>
    simp [atSite, stepVelocity, LeanGauge.advance, scalePair, c3ScaleReal] <;>
    field_simp <;> ring

omit [Fintype Site] in
/-- Exported C19Core declaration: site_kinetic_increment. -/
theorem site_kinetic_increment (h : ℝ) (old now next : State Site) (i : Site) :
    siteKinetic (atSite (stepVelocity h now next) i) -
        siteKinetic (atSite (stepVelocity h old now) i) =
      pair (atSite (stepVelocity h now next) i - atSite (stepVelocity h old now) i)
        (atSite (centeredVelocity h old now next) i) := by
  generalize h1 : stepVelocity h old now = incoming
  generalize h2 : stepVelocity h now next = outgoing
  simp [centeredVelocity, h1, h2, siteKinetic, atSite, pair, c3RealPair, density,
    Fin.sum_univ_three, Complex.normSq, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

/-- Exported C19Core declaration: centeredWorkDefect. -/
def centeredWorkDefect (r : Finset Site) (h : ℝ) (old now next : State Site)
    (bond : Edge → Bond Site) : ℝ :=
  regionPotential r next bond - regionPotential r now bond -
    h * regionVariation r now (centeredVelocity h old now next) bond

/-- Exported C19Core declaration: region_centered_energy_balance. -/
theorem region_centered_energy_balance (r : Finset Site) (h : ℝ) (hh : h ≠ 0)
    (old now : State Site) (bond : Edge → Bond Site) :
    let next := LeanGauge.advance h bond old now
    regionEnergy r next (stepVelocity h now next) bond -
      regionEnergy r now (stepVelocity h old now) bond =
        -h * outwardPower r now (centeredVelocity h old now next) bond +
          centeredWorkDefect r h old now next bond := by
  dsimp only
  have hk : regionKinetic r (stepVelocity h now (LeanGauge.advance h bond old now)) -
      regionKinetic r (stepVelocity h old now) =
    -h * regionWork r now (centeredVelocity h old now (LeanGauge.advance h bond old now)) bond := by
    unfold regionKinetic regionWork
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [site_kinetic_increment, step_velocity_difference h hh, pair_scale_left,
      acceleration_eq_neg_gradient, pair_neg_left]
    ring
  rw [region_work_eq_variation_add_power] at hk
  unfold regionEnergy centeredWorkDefect
  linarith

end
end C19Core.CoarseGraining
