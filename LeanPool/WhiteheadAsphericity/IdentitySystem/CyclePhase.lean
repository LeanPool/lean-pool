/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.CycleWord
public import LeanPool.WhiteheadAsphericity.IdentitySystem.FacePhase
public import LeanPool.WhiteheadAsphericity.IdentitySystem.BoundaryCount
public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.MixingOperators

/-!
# Phase of the weighted face permutation

The scalar hypotheses in the boundary argument come from the regular
representation. The coordinates of a face start at the same dart as its
word. In the operator product the last inverse label acts on the left.
-/

@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open Filter OAI OAI.KervaireSpectral OAI.KervaireMatrix OAI.KervaireRegular
open OAI.KervaireCycle OAI.KervaireBoundary
open scoped Topology

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- Spectral phase of a group element after scalar rotation by the given turn. -/
def turnPhase (t : ℝ) (g : G) : ℝ :=
  groupPhase (scalarRotation t) (scalarRotation_unitary _) g

theorem turnPhase_zero (g : G) : turnPhase 0 g = groupPhase 1 (one_mem _) g := by
  have h (z : ℂ) (he : z = 1) (hz : z ∈ unitary ℂ) :
      groupPhase z hz g = groupPhase 1 (one_mem _) g := by
    subst z
    rfl
  exact h _ scalarRotation_zero (scalarRotation_unitary _)

theorem turnPhase_limit (g : G) :
    Tendsto (fun t => turnPhase t g) (𝓝[≥] 0) (𝓝 (turnPhase 0 g)) := by
  rw [turnPhase_zero]
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro x hx
  obtain ⟨hl, hm⟩ := tendsto_nhdsWithin_iff.mp hx
  have hx' : Tendsto (fun n => max (x n) 0) atTop (𝓝 (0 : ℝ)) := by
    simpa using hl.max (tendsto_const_nhds (x := (0 : ℝ)))
  refine (tendsto_groupPhase_rotation g hx' (fun n => le_max_right _ _)).congr' ?_
  filter_upwards [hm] with n hn
  exact congrArg (fun t => turnPhase t g) (max_eq_left hn)

theorem turnPhase_nonneg (g : G) : 0 ≤ turnPhase 0 g := by
  rw [turnPhase_zero]
  let _ := isStarNormal_of_mem_unitary
    (Unitary.smul_mem ⟨(1 : ℂ), one_mem _⟩ (leftOperator_unitary g))
  unfold groupPhase
  exact vectorPhase_nonneg _ _

theorem turnPhase_faithful (g : G) : turnPhase 0 g = 0 → g = 1 := by
  rw [turnPhase_zero]
  exact (groupPhase_eq_zero_iff g).mp

theorem turnPhase_one (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    turnPhase (-ε) (1 : G) = 1 - ε :=
  groupPhase_rotation_one hε hε'

variable (C : ClosedDiagram rows D V) [Fintype D]

theorem faceEquiv_rotate (z : C.Faces) (i : Fin (C.facePred z + 1)) :
    C.ribbon.face (C.faceEquiv ⟨z, i⟩) =
      C.faceEquiv ⟨z, finRotate (C.facePred z + 1) i⟩ := by
  simpa only [finRotate_apply] using C.faceEquiv_step z i

omit [Fintype D] in
theorem orbitWeight_walk (n : ℕ) (d : D) :
    orbitWeight C.ribbon.face (fun e => (C.ribbon.coeff (C.ribbon.θ e))⁻¹) n d =
      (C.ribbon.walk d n)⁻¹ := by
  induction n with
  | zero => simp [Ribbon.walk]
  | succ n ih => rw [orbitWeight_succ, ih, C.ribbon.walk_inv_succ]

theorem orbitWeight_faceWord (z : C.Faces) :
    orbitWeight (finRotate (C.facePred z + 1))
      (fun i => (C.ribbon.coeff (C.ribbon.θ (C.faceEquiv ⟨z, i⟩)))⁻¹)
      (C.facePred z + 1) 0 = C.faceWord z := by
  have h := orbitWeight_embedding C.ribbon.face (finRotate (C.facePred z + 1))
    (fun i => C.faceEquiv ⟨z, i⟩) (C.faceEquiv_rotate z)
    (fun d => (C.ribbon.coeff (C.ribbon.θ d))⁻¹) (C.facePred z + 1) 0
  refine h.symm.trans ?_
  rw [C.faceEquiv_zero, C.facePred_succ, C.orbitWeight_walk]
  rfl

/-- The trace of the phase of a shift with one inverse label per dart. -/
def cyclePhase (γ : D → ℝ) : ℝ :=
  let _ := isStarNormal_of_mem_unitary (weightedShift_unitary C.ribbon.face
    (fun d => scalarRotation (γ d)) (fun d => (C.ribbon.coeff (C.ribbon.θ d))⁻¹)
    (fun _ => scalarRotation_unitary _))
  KervaireMatrix.phase (weightedShift C.ribbon.face
    (fun d => scalarRotation (γ d)) (fun d => (C.ribbon.coeff (C.ribbon.θ d))⁻¹))

open scoped Classical in
theorem cyclePhase_eq (γ : D → ℝ) (η : C.Faces → ℝ)
    (hη : ∀ z, (∑ d, if C.faceOf d = z then γ d else 0) = η z) :
    C.cyclePhase γ = ((Fintype.card D : ℝ) - Fintype.card C.Faces) / 2 +
      ∑ z, turnPhase (η z) (C.faceWord z) := by
  have h := phase_boundary_cycles C.facePred C.faceEquiv C.ribbon.face
    C.faceEquiv_rotate γ (fun d => (C.ribbon.coeff (C.ribbon.θ d))⁻¹) η (by
      intro z
      rw [← hη z]
      apply Finset.sum_congr rfl
      intro d _
      by_cases he : C.faceOf d = z <;> simp [C.faceEquiv_symm_fst, he])
  refine h.trans (congrArg (fun t => ((Fintype.card D : ℝ) - Fintype.card C.Faces) / 2 + t) ?_)
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (turnPhase (η z)) (C.orbitWeight_faceWord z)

/-- The only remaining input is the upper bound for the product of the
two unitary factors, for arbitrary opposite rotations of the bands. -/
theorem trivialAt_of_cyclePhase_bound [Fintype V]
    (hc : C.ribbon.Connected) (hp : C.ribbon.Planar)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
    (p : D) (ht : ∀ d, ¬ orbit C.ribbon.face p d → C.ribbon.TrivialAt d)
    (hu : ∀ γ : D → ℝ, (∀ d, γ (C.ribbon.θ d) = -γ d) →
      ∃ f : ℕ, 2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) ≤ f ∧
        C.cyclePhase γ ≤ (Fintype.card D : ℝ) / 4 + ((Fintype.card D : ℝ) - f) / 2) :
    C.ribbon.TrivialAt p := by
  classical
  let : Nonempty D := ⟨p⟩
  apply (C.faceWord_eq_one_iff p).mp
  refine C.trivial_of_phase_bound (C.faceOf p) C.faceWord ?_ turnPhase
    turnPhase_limit turnPhase_nonneg turnPhase_faithful turnPhase_one ?_
  · intro z hz
    apply (C.faceWord_eq_one_iff_out z).mpr
    apply ht
    intro he
    have h : C.faceOf p = C.faceOf z.out := Quotient.sound he
    exact hz (h.trans z.out_eq).symm
  · intro ε _ _
    obtain ⟨γ, hγ, hη⟩ := C.exists_boundaryFlow hc (C.faceOf p) ε
    obtain ⟨f, hf, hphase⟩ := hu γ hγ
    rw [C.cyclePhase_eq γ _ hη] at hphase
    have hcount := C.boundary_count hc hp hw hf
    rw [Nat.card_eq_fintype_card (α := C.Faces)] at hcount
    exact phase_sum_le hcount hphase

end IdentitySystem.Diagrams.ClosedDiagram
