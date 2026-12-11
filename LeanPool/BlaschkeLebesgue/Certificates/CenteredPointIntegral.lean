/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.CenteredRetention
public import LeanPool.BlaschkeLebesgue.CompletionCellQuadrature

/-!
# Sound quadrature on cells retained by centered activation checks

The midpoint and checked first derivatives certify the sign of the actual
activation functions throughout a cell. The existing second-derivative
quadrature estimate then supplies its nonnegative lower contribution.
-/

@[expose] public section

open Set MeasureTheory

namespace BlaschkeLebesgue.Certificates.CenteredProjective

open FixedPoint ProjectiveExpressions

/-- A retained square accepts the usual midpoint lower integral with its space-derivative error. -/
theorem retained_quadrature_lower {p : ℕ} {par : Params Interval} {U V Um Vm half : Interval}
    {js jt : Values Jet} {mid : Values Interval} {a b ms mt h : ℝ}
    (hjs : valuesJet p (par.map (Jet.const p)) (Jet.var p U) (Jet.const p V) = some js)
    (hjt : valuesJet p (par.map (Jet.const p)) (Jet.const p U) (Jet.var p V) = some jt)
    (hmid : valuesInterval p par Um Vm = some mid) (hret : CenteredProjective.retained p half mid
      js jt = true)
    (hp : par.Rel (fun I z ↦ I.Contains p z) (realParams a b))
    (hU : ∀ s ∈ Icc (ms - h) (ms + h), U.Contains p s)
    (hV : ∀ t ∈ Icc (mt - h) (mt + h), V.Contains p t)
    (hUm : Um.Contains p ms) (hVm : Vm.Contains p mt) (hhalf : half.Contains p h)
    (ha : 0 ≤ a) (hchi : |Completion.obliquity a b| < 1) (hh : 0 ≤ h)
    (hcell : Icc (ms - h) (ms + h) ×ˢ Icc (mt - h) (mt + h) ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    4 * h * h * max (Completion.unitSquareSmoothDensity a b ms mt -
      value p js.V.dd.absMax * h ^ 2 / 6 - value p jt.V.dd.absMax * h ^ 2 / 6) 0 ≤
      ∫ s in (ms - h)..(ms + h), ∫ t in (mt - h)..(mt + h),
        Completion.unitSquareDensity a b s t := by
  have hmt : mt ∈ Icc (mt - h) (mt + h) := ⟨by linarith, by linarith⟩
  have hpos := retained_sound hjs hjt hmid hret hp hU hV hUm hVm hhalf hh
  have hG := fun s hs t ht ↦ (hpos s hs t ht).1
  have hD := fun s hs t ht ↦ (hpos s hs t ht).2
  have hds (s : ℝ) (hs : s ∈ Icc (ms - h) (ms + h)) :=
    spatialJetS_derivatives hjs hp (hU s hs) (hV mt hmt)
  have hdt (s : ℝ) (hs : s ∈ Icc (ms - h) (ms + h)) (t : ℝ) (ht : t ∈ Icc (mt - h) (mt + h)) :=
    spatialJetT_derivatives hjt hp (hU s hs) (hV t ht)
  exact Completion.unitSquare_cell_quadrature_lower
      (Hx := fun q ↦ (spatialJetS a b q.1 q.2).V.d) (Hxx := fun q ↦ (spatialJetS a b q.1 q.2).V.dd)
      (Hy := fun q ↦ (spatialJetT a b q.1 q.2).V.d) (Hyy := fun q ↦ (spatialJetT a b q.1 q.2).V.dd)
      (Ms := value p js.V.dd.absMax) (Mt := value p jt.V.dd.absMax)
      ha hchi hh hh hcell hG hD
      (fun s hs ↦ (hds s hs).1) (fun s hs ↦ (hds s hs).2.1)
      (fun s hs t ht ↦ (hdt s hs t ht).1) (fun s hs t ht ↦ (hdt s hs t ht).2.1)
      (fun s hs ↦ (abs_le.mp (Interval.abs_le_absMax (hds s hs).2.2.2)).1)
      (fun s hs t ht ↦ (abs_le.mp (Interval.abs_le_absMax (hdt s hs t ht).2.2.2)).1)

end BlaschkeLebesgue.Certificates.CenteredProjective
