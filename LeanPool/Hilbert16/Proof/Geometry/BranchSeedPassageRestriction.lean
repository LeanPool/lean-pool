/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassage
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixRestriction

/-! Restrict separate saddle tails and passages to common parameter and section patches.
Source: §2.3 lines 232–250; PROOF_ROUTE Section 2 items 3–4.
DAG node: G11D_BranchSeedPassageRestriction. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
variable {U W : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)}
variable {S R : SignedSection}

/-- Shortening a section with the same parametrization shrinks its actual image.
Source: the local section convention of §2.3. -/
theorem SignedSection.image_subset_of_radius_le (h : R.radius ≤ S.radius)
    (hp : R.parametrization = S.parametrization) : R.image ⊆ S.image := by
  rintro z ⟨s, hs, rfl⟩
  exact ⟨s, Ioo_subset_Ioo (neg_le_neg h) h hs, congrFun hp s |>.symm⟩

/-- Retain all route choices on a smaller parameter set and smaller section image.
Source: common-neighborhood choices in §2.3. -/
def BranchRoute.restrictSection (B : BranchRoute U V Ω S) (hWU : W ⊆ U)
    (hRS : R.image ⊆ S.image) : BranchRoute W V Ω R :=
  { B.restrict hWU with
    ball_avoids_section := fun q hq ↦ (B.ball_avoids_section q (hWU hq)).mono_right hRS }

/-- A separate-piece witness survives restriction if its endpoint stays in the new
section interval. All trajectories and flight times are retained.
Source: §2.3 lines 232–250. Proof: every ODE and confinement field is unchanged;
section avoidance follows from image inclusion and the endpoint equation from equality
of parametrizations. No trajectory is extended or chosen afresh. -/
def BranchSeedPassage.restrictSection (B : BranchRoute U V Ω S) (hWU : W ⊆ U)
    (hRS : R.image ⊆ S.image) (hp : R.parametrization = S.parametrization)
    {q : Q} {s ε : ℝ} (P : BranchSeedPassage B q s ε)
    (hs : s ∈ Ioo (-R.radius) R.radius) :
    BranchSeedPassage (B.restrictSection hWU hRS) q s ε where
  coordinate_mem := hs
  time := P.time
  time_mem := P.time_mem
  tail := P.tail
  passage := P.passage
  tail_ode := P.tail_ode
  passage_ode := P.passage_ode
  join := P.join
  hit := P.hit.trans (congrFun hp s).symm
  tail_limit := P.tail_limit
  tail_ray := P.tail_ray
  tail_ball := P.tail_ball
  passage_corridor := P.passage_corridor
  passage_avoids := fun t ht hh ↦ P.passage_avoids t ht (hRS hh)

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
/-- A continuous physical endpoint initially at the section center has coordinate in
any prescribed positive interval for all sufficiently small parameters.
Source: shrinking the section patch in §2.3 lines 239–250. Proof: the center belongs
to the open coordinate domain, where the coordinate is continuous; compose with the
endpoint and use the left inverse at zero. -/
theorem SignedSection.eventually_coordinate_mem (S : SignedSection) (u : Q → Plane)
    (hu : ContinuousAt u 0) (hu0 : u 0 = S.parametrization 0) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ q in 𝓝 (0 : Q), S.coordinate (u q) ∈ Ioo (-r) r := by
  have hz : (0 : ℝ) ∈ Ioo (-S.radius) S.radius :=
    ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  have hc : ContinuousAt S.coordinate (u 0) := by
    rw [hu0]
    exact S.coordinate_smooth.continuousOn.continuousAt
      (S.coordinateDomain_open.mem_nhds (S.image_in_domain 0 hz))
  apply (hc.comp hu).eventually
  simp only [Function.comp_apply, hu0, S.left_inverse 0 hz]
  exact isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hr, hr⟩

end Hilbert16.SeparatrixGap
