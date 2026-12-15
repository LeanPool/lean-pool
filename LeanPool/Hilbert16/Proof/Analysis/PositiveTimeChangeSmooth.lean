/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.PositiveTimeChangeOrbit
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import LeanPool.Hilbert16.Proof.Analysis.SmoothIntegralCurveExtension

/-!
# Local smooth extensions of parameter-dependent clocks

Source: `Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 236–249, and the
finite-time smooth dependence used in §2.4, lines 265–274.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- The actual restricted clocks admit jointly smooth extensions at finite times.
Source: G06A_PositiveTimeChange proof steps 6–7, expanding §2.3, lines 236–249.

Proof: Fix a parameter and finite time. On each required finite reference segment
containing zero, augment the divided field by the scalar equation A'=1/h(q,z),
with initial data (eta(q,0),0). The positive factor is smooth and nowhere zero
on the open domain. The reference augmented path (eta,theta) is continuous,
solves the augmented ODE in the interval interior, and has compact graph there.
Apply smoothODEDependence, composing its initial-data variables with the supplied
smooth initial point. Its uniqueness clause identifies the solution with eta and
the actual integral clock throughout the restricted interval. It extends a short
distance past both finite endpoints. For J=Iic 0 use the interval from the
negative reference time to zero; for J=Ici 0 use the interval from zero to the
positive time. For the full line use the interval joining zero to the time.
The singleton interval at zero is allowed by smoothODEDependence.

For inverse smoothness carry out this construction around the old time psi(q,t).
The extended clock has strictly positive time derivative. Apply the smooth
implicit function theorem to theta(q,s)-t with unknown s. Its base identity,
root equation and local uniqueness identify the smooth root with psi on W×J.
At a half-line endpoint, shrink until the extended clock is strictly increasing
on both sides of zero; since it fixes zero, its inverse preserves signs and lies
in J for the relevant inputs. The restricted inverse identities then identify
the root. Compose the local orbit extension with this smooth inverse to extend
eta(q,psi(q,t)). Independently extend the forward clock at old time t and
intersect the resulting finitely many open neighborhoods with W×univ. This
gives one O and the three claimed extensions. No assertion concerns the original
totalizations on the wrong half-line or a uniform infinite-time neighborhood. -/
theorem positiveTimeChangeSmooth
    {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Set Q) (U C : Set E) (J : Set ℝ)
    (hW : IsOpen W) (hU : IsOpen U) (_hC : IsCompact C) (hCU : C ⊆ U)
    (hJ : J = univ ∨ J = Ici 0 ∨ J = Iic 0)
    (V : Q → E → E) (h : Q → E → ℝ)
    (hV : ContDiffOn ℝ ∞ (fun qz : Q × E ↦ V qz.1 qz.2) (W ×ˢ U))
    (hh : ContDiffOn ℝ ∞ (fun qz : Q × E ↦ h qz.1 qz.2) (W ×ˢ U))
    (hpos : ∀ q ∈ W, ∀ z ∈ U, 0 < h q z)
    (m M : ℝ) (_hm : 0 < m)
    (_hbounds : ∀ q ∈ W, ∀ z ∈ C, m ≤ h q z ∧ h q z ≤ M)
    (eta : Q → ℝ → E)
    (heta : ∀ q ∈ W, IsIntegralCurveOn (eta q) (fun _ ↦ V q) J)
    (hetaC : ∀ q ∈ W, MapsTo (eta q) J C)
    (heta0 : ContDiffOn ℝ ∞ (fun q ↦ eta q 0) W)
    (psi : Q → ℝ → ℝ)
    (hclock : ∀ q ∈ W, PositiveOrbitClock C J (V q) (h q) m M (eta q) (psi q)) :
    ∀ q ∈ W, ∀ t ∈ J,
      ∃ (O : Set (Q × ℝ)) (f g : Q × ℝ → ℝ) (y : Q × ℝ → E),
        IsOpen O ∧ (q, t) ∈ O ∧ O ⊆ W ×ˢ univ ∧
        ContDiffOn ℝ ∞ f O ∧ ContDiffOn ℝ ∞ g O ∧ ContDiffOn ℝ ∞ y O ∧
        EqOn f (fun qt ↦ ∫ u in (0 : ℝ)..qt.2, (h qt.1 (eta qt.1 u))⁻¹)
          (O ∩ (W ×ˢ J)) ∧
        EqOn g (fun qt ↦ psi qt.1 qt.2) (O ∩ (W ×ˢ J)) ∧
        EqOn y (fun qt ↦ eta qt.1 (psi qt.1 qt.2)) (O ∩ (W ×ˢ J)) := by
  -- Evolve both clocks as state variables. This is the differential form of the
  -- forward-clock integral and the inverse-clock identities already in hclock.
  let S := (E × ℝ) × (E × ℝ)
  let U' : Set S := (U ×ˢ univ) ×ˢ (U ×ˢ univ)
  let X : Q → S → S := fun q z ↦
    ((V q z.1.1, (h q z.1.1)⁻¹), (h q z.2.1 • V q z.2.1, h q z.2.1))
  let x : Q → ℝ → S := fun q t ↦
    ((eta q t, ∫ u in (0 : ℝ)..t, (h q (eta q u))⁻¹),
      (eta q (psi q t), psi q t))
  have hU' : IsOpen U' := (hU.prod isOpen_univ).prod (hU.prod isOpen_univ)
  have hv₁ : ContDiffOn ℝ ∞ (fun z : Q × S ↦ V z.1 z.2.1.1) (W ×ˢ U') :=
    hV.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst.fst)
      (fun _ hz ↦ ⟨hz.1, hz.2.1.1⟩)
  have hv₂ : ContDiffOn ℝ ∞ (fun z : Q × S ↦ V z.1 z.2.2.1) (W ×ˢ U') :=
    hV.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd.fst)
      (fun _ hz ↦ ⟨hz.1, hz.2.2.1⟩)
  have hh₁ : ContDiffOn ℝ ∞ (fun z : Q × S ↦ h z.1 z.2.1.1) (W ×ˢ U') :=
    hh.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst.fst)
      (fun _ hz ↦ ⟨hz.1, hz.2.1.1⟩)
  have hh₂ : ContDiffOn ℝ ∞ (fun z : Q × S ↦ h z.1 z.2.2.1) (W ×ˢ U') :=
    hh.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd.fst)
      (fun _ hz ↦ ⟨hz.1, hz.2.2.1⟩)
  have hX : ContDiffOn ℝ ∞ (fun z : Q × S ↦ X z.1 z.2) (W ×ˢ U') :=
    (hv₁.prodMk (hh₁.inv (fun z hz ↦ (hpos z.1 hz.1 z.2.1.1 hz.2.1.1).ne'))).prodMk
      ((hh₂.smul hv₂).prodMk hh₂)
  have hx : ∀ q ∈ W, IsIntegralCurveOn (x q) (fun _ ↦ X q) J := by
    intro q hq t ht
    exact ((heta q hq t ht).prodMk ((hclock q hq).primitive_deriv t ht)).prodMk
      (((hclock q hq).orbit t ht).prodMk
        ((hclock q hq).inverse_deriv t ht).hasDerivWithinAt)
  have hxU : ∀ q ∈ W, MapsTo (x q) J U' := by
    intro q hq t ht
    exact ⟨⟨hCU (hetaC q hq ht), mem_univ _⟩,
      ⟨hCU ((hclock q hq).maps ht), mem_univ _⟩⟩
  have hx0 : ContDiffOn ℝ ∞ (fun q ↦ x q 0) W := by
    apply ((heta0.prodMk (contDiffOn_const (c := (0 : ℝ)))).prodMk
      (heta0.prodMk (contDiffOn_const (c := (0 : ℝ))))).congr
    intro q hq
    simp only [x, (hclock q hq).inverse_zero, intervalIntegral.integral_same]
  have hord : OrdConnected J := by
    rcases hJ with rfl | rfl | rfl <;> infer_instance
  have hzero : (0 : ℝ) ∈ J := by rcases hJ with rfl | rfl | rfl <;> simp
  intro q hq t ht
  obtain ⟨O, Y, hO, hqt, hOW, hY, hYX⟩ :=
    smoothIntegralCurveExtension W U' J hW hU' hord hzero X hX x hx hxU hx0 q hq t ht
  refine ⟨O, (fun z ↦ (Y z).1.2), (fun z ↦ (Y z).2.2),
    (fun z ↦ (Y z).2.1), hO, hqt, hOW, hY.fst.snd, hY.snd.snd, hY.snd.fst,
    ?_, ?_, ?_⟩
  · intro z hz
    exact congrArg (fun v : S ↦ v.1.2) (hYX hz)
  · intro z hz
    exact congrArg (fun v : S ↦ v.2.2) (hYX hz)
  · intro z hz
    exact congrArg (fun v : S ↦ v.2.1) (hYX hz)

end Hilbert16
