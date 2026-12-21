/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.NearIdentity
public import LeanPool.EastinKnill.Topology

-- Modified by Lean Pool contributors for this port.

/-!
# Finitely many logical transversal gates, up to phase

The logical transversal gates form a compact group `G` (`EastinKnill.Topology`), and those that
act on the code as a scalar form a subgroup `N`. By `exists_transversal_mul_eq_smul`, `N`
contains a neighbourhood of the identity, so `N` is open in `G`, and an open subgroup of a compact
group has finite index. Coset representatives of `N` in `G` give the finite set of logical gates,
up to phase.

Eastin and Knill reach the same point through Lie theory (a closed subgroup of a Lie group is a
Lie group, with finitely many components when compact); the argument here needs only the
logarithm of a unitary near the identity.
-/

@[expose] public section

open Matrix NormedSpace Unitary selfAdjoint Filter Topology
open scoped Matrix.Norms.L2Operator Real

namespace EastinKnill

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

lemma argSelfAdjoint_one {A : Type*} [CStarAlgebra A] :
    argSelfAdjoint (1 : unitary A) = 0 := by
  simpa using argSelfAdjoint_expUnitary (A := A) (x := 0) (by simpa using Real.pi_pos)

lemma isOpen_phaseGroup {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ} (hP : IsCodeProjector P)
    (hdet : DetectsSingleSiteErrors P) :
    IsOpen (phaseGroup hP : Set (logicalGroup hP.isSelfAdjoint)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hcont : ∀ i, Continuous fun g : logicalGroup hP.isSelfAdjoint => ((g : Gates X) i) :=
    fun i => (continuous_apply i).comp continuous_subtypeVal
  -- the arguments of the single-site factors tend to `0` at the identity
  have harg : Tendsto
      (fun g : logicalGroup hP.isSelfAdjoint => ∑ i, ‖argSelfAdjoint ((g : Gates X) i)‖)
      (𝓝 1) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : ι, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun i _ => ?_
    have hat : ContinuousAt (argSelfAdjoint : unitary (Matrix (X i) (X i) ℂ) → _) 1 :=
      continuousOn_argSelfAdjoint.continuousAt (Metric.ball_mem_nhds _ two_pos)
    have := (hat.tendsto.comp ((hcont i).tendsto 1)).norm
    simpa [argSelfAdjoint_one] using this
  have hsub : ∀ i, Tendsto (fun g : logicalGroup hP.isSelfAdjoint =>
      ‖(((g : Gates X) i : Matrix (X i) (X i) ℂ) - 1)‖) (𝓝 1) (𝓝 0) := by
    intro i
    have hc : Continuous fun g : logicalGroup hP.isSelfAdjoint =>
        ‖(((g : Gates X) i : Matrix (X i) (X i) ℂ) - 1)‖ :=
      ((continuous_subtypeVal.comp (hcont i)).sub
        (continuous_const (y := (1 : Matrix (X i) (X i) ℂ)))).norm
    simpa using hc.tendsto 1
  have hev : ∀ᶠ g : logicalGroup hP.isSelfAdjoint in 𝓝 1,
      (∀ i, ‖(((g : Gates X) i : Matrix (X i) (X i) ℂ) - 1)‖ < 2) ∧
        ∑ i, ‖argSelfAdjoint ((g : Gates X) i)‖ < π :=
    (eventually_all.mpr fun i => (hsub i).eventually (gt_mem_nhds two_pos)).and
      (harg.eventually (gt_mem_nhds Real.pi_pos))
  refine Filter.mem_of_superset hev fun g ⟨h2, hsum⟩ => ?_
  exact exists_transversal_mul_eq_smul hP hdet g.property h2 hsum

/-- **Finitely many logical transversal gates, up to phase.** For a code that detects every
error on a single site, there is a finite set `S` of logical transversal gates such that every
logical transversal gate acts on the code as some gate of `S`, times a scalar. -/
theorem finitely_many_logical_gates (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ)
    (hP : IsCodeProjector P) (hdet : DetectsSingleSiteErrors P) :
    ∃ S : Set ((i : ι) → Matrix.unitaryGroup (X i) ℂ), S.Finite ∧ (∀ g ∈ S, IsLogical P g) ∧
      ∀ g, IsLogical P g → ∃ g' ∈ S, ∃ z : ℂ, transversal g * P = z • (transversal g' * P) := by
  have : Finite (logicalGroup hP.isSelfAdjoint ⧸ phaseGroup hP) :=
    Subgroup.quotient_finite_of_isOpen _ (isOpen_phaseGroup hP hdet)
  let representatives (q : logicalGroup hP.isSelfAdjoint ⧸ phaseGroup hP) : Gates X := q.out.val
  refine ⟨Set.range representatives, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.property
  · intro g hg
    set q : logicalGroup hP.isSelfAdjoint ⧸ phaseGroup hP :=
      QuotientGroup.mk (⟨g, hg⟩ : logicalGroup hP.isSelfAdjoint)
    obtain ⟨z, hz⟩ : q.out⁻¹ * ⟨g, hg⟩ ∈ phaseGroup hP :=
      QuotientGroup.eq.mp (by rw [QuotientGroup.out_eq'])
    refine ⟨_, ⟨q, rfl⟩, z, ?_⟩
    have hsplit : g = (q.out : Gates X) *
        ((q.out⁻¹ * ⟨g, hg⟩ : logicalGroup hP.isSelfAdjoint) : Gates X) := by
      simp
    rw [hsplit, transversal_mul, mul_assoc, hz, mul_smul_comm]

end EastinKnill
