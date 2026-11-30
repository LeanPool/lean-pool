/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.NominalDomainInvarianceOn

/-! # Transporting the source interior through a nominal regular tube
Source: manuscript §2.4, lines 269–280.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily Hilbert16Target

/-- The time-zero section point of an interior nominal tube point is interior.
Source: §2.4, lines 269–280. Connect its inverse time to zero along the tube slice.
The whole closed segment lies in the source rectangle. Its time slices solve the
nominal ODE. Two-sided cofactor sign preservation transfers the three negative
factor values to time zero, regardless of the sign of the initial tube time.
DAG: G11_NominalTubeDomain. -/
theorem nominalTubeDomain {s : ℕ} {d : Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (k : Edge s)
    (tube : OpenPartialHomeomorph (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : ℝ) (hl : lo < 0) (hh : 0 < hi)
    (hsource : tube.source = D.parameters ×ˢ (Ioo lo hi ×ˢ Ioo (-width) width))
    (hback : ∀ z ∈ tube.target, (tube.symm z).1 = z.1)
    (hslice : ∀ r ∈ Ioo (-width) width,
      (tube (0, (0, r))).2 = (D.localData k).crossSection.parametrization r)
    (hode : ∀ p ∈ D.parameters, ∀ t ∈ Ioo lo hi, ∀ r ∈ Ioo (-width) width,
      HasDerivAt (fun a ↦ (tube (p, (a, r))).2)
        (parameterField d T p (tube (p, (t, r))).2) t)
    {z : Plane} (hz : ((0 : Parameters s), z) ∈ tube.target)
    (hdom : (finTwoArrowEquiv ℝ) z ∈ ChebyshevData.domain s) :
    (finTwoArrowEquiv ℝ) ((D.localData k).crossSection.parametrization
      (tube.symm (0, z)).2.2) ∈ ChebyshevData.domain s := by
  let w := tube.symm ((0 : Parameters s), z)
  have hw : w ∈ D.parameters ×ˢ (Ioo lo hi ×ˢ Ioo (-width) width) := by
    rw [← hsource]
    exact tube.map_target hz
  have hp : w.1 = 0 := hback _ hz
  let path : ℝ → Plane := fun a ↦ (tube (0, (a, w.2.2))).2
  let I := Icc (min 0 w.2.1) (max 0 w.2.1)
  have htime : I ⊆ Ioo lo hi := by
    intro a ha
    exact ⟨(lt_min hl hw.2.1.1).trans_le ha.1,
      ha.2.trans_lt (max_lt hh hw.2.1.2)⟩
  have hpath : IsIntegralCurveOn path (fun _ ↦ parameterField d T 0) I := by
    intro a ha
    exact (hode 0 (hp ▸ hw.1) a (htime ha) w.2.2 hw.2.2).hasDerivWithinAt
  have hstart : path w.2.1 = z := by
    have heq : ((0 : Parameters s), (w.2.1, w.2.2)) = w := by
      rw [← hp]
    change (tube (0, (w.2.1, w.2.2))).2 = z
    rw [heq]
    exact congrArg Prod.snd (tube.right_inv hz)
  have hfinish := nominalDomainInvarianceOn d T hpath
    (show w.2.1 ∈ I from ⟨min_le_right _ _, le_max_right _ _⟩)
    (by simpa only [hstart] using hdom) 0 ⟨min_le_left _ _, le_max_left _ _⟩
  change (finTwoArrowEquiv ℝ) (path 0) ∈ _ at hfinish
  simpa only [path, hslice w.2.2 hw.2.2] using hfinish

end Hilbert16.HostCyclicPassage
