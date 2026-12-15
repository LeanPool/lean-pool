/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileT5PhysicalRNSeat
public import LeanPool.C173.C173NativeProfileFixedBoxLimitJoin
public import LeanPool.C173.C173NativeProfileRootContact

/-! # Literal Hellinger objective on the complete original physical box -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
namespace C173.Call47

open Pathwise RootDensity Hierarchy
open Call45 (stiffnessShiftSize)

/-- Exact physical Hellinger infimum on the full fixed alternative box,
after dividing by g⁸. This identifies the actual observed target laws
through their native unrestricted RN roots and never limits the
infimum to a recoverable graded family. -/
theorem nativeProfile_fixed_box_original_hellinger {ι Ω X : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure M]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (S : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (s : Set NativeGraphParams) (hU : ∀ θ ∈ s, 0 ≤ θ.2.2)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) < α / 4)
    (target : ∀ θ : s, GibbsQuarticPath M (harmonicGraphMatrix G θ.val.1 θ.val.2.1)
      (fun _ ↦ θ.val.2.2) 0 T) :
    let K := harmonicGraphMatrix G α κ
    let μ := P.map (S.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let Mₛ (θ : s) := (M.map ((target θ).stateSegment H)).map obs
    ∀ (R : ℝ → Measure C(Horizon H, ℝ))
      (fR : ℝ → Lp ℝ 2 ν) (fS : NativeGraphParams → Lp ℝ 2 ν),
      (∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, (R g).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((fR g y)^2))
        ∧ ∀ᵐ y ∂ν, 0 ≤ fR g y) →
      (∀ θ ∈ s, fS θ =ᵐ[ν] nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K T [] θ) →
      ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0,
        sInf (Set.range fun θ : s ↦ hierarchySquaredHellinger ν (R g) (Mₛ θ)/g^8) =
          nativeProfileFixedBoxCost (s := s) fR fS g := by
  let K := harmonicGraphMatrix G α κ
  let μ := P.map (S.stateSegment H)
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let W (θ : s) := (M.map ((target θ).stateSegment H)).map obs
  dsimp only
  intro R fR fS hR hS
  have hFixed (θ : s) : (W θ).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((fS θ.val y)^2))
      ∧ ∀ᵐ y ∂ν, 0 ≤ fS θ.val y :=
    nativeProfile_original_RN_seat G hα hκ hT hH S θ.val (hU θ.val θ.property)
      (hNear θ.val θ.property) (target θ) (fS θ.val) (hS θ.val θ.property)
  filter_upwards [hR] with g hg
  change sInf (Set.range fun θ : s ↦ hierarchySquaredHellinger ν (R g) (W θ)/g^8) =
    nativeProfileFixedBoxCost (s := s) fR fS g
  unfold nativeProfileFixedBoxCost
  apply congrArg sInf
  congr 1
  funext θ
  exact congrArg (fun x : ℝ ↦ x/g^8)
    (native_hellinger_eq_norm_sq_of_root ν (R g) (W θ) (fR g) (fS θ.val)
      hg.1 (hFixed θ).1 hg.2 (hFixed θ).2)

end C173.Call47
