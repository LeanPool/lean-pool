/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Linear.ProjectedBasisSpan

/-! # A lattice basis with controlled product of norms -/

@[expose] public section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open scoped BigOperators Matrix
open Erdos3.BohrLattice.BoxCertificate Set Module Submodule

/-- A shortest lattice vector can serve as the first basis vector without
changing the integral span or the covolume. -/
private theorem basis_starting_with_shortest {n : ℕ}
    (b : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ)) {v : Fin (n + 1) → ℝ}
    (hvL : v ∈ span ℤ (Set.range b)) (hv0 : v ≠ 0)
    (hvmin : ∀ x ∈ span ℤ (Set.range b), x ≠ 0 → ‖v‖ ≤ ‖x‖) :
    ∃ b' : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ),
      b' 0 = v ∧ span ℤ (Set.range b') = span ℤ (Set.range b) ∧
      |((Matrix.of b')ᵀ).det| = |(Matrix.of b).det| := by
  classical
  let L := span ℤ (Set.range b)
  let vL : L := ⟨v, hvL⟩
  have hvL0 : vL ≠ 0 := by
    intro h
    apply hv0
    exact congrArg Subtype.val h
  have hμpos : ∀ x : L, x ≠ 0 → 0 < ‖(x : Fin (n + 1) → ℝ)‖ := by
    intro x hx
    exact norm_pos_iff.mpr (by
      intro h
      apply hx
      exact Subtype.ext h)
  have hμhom : ∀ (c : ℤ), 0 < c → ∀ x : L,
      ‖((c • x : L) : Fin (n + 1) → ℝ)‖ =
        (c : ℝ) * ‖(x : Fin (n + 1) → ℝ)‖ := by
    intro c hc x
    have hcast : (((c • x : L) : Fin (n + 1) → ℝ)) =
        (c : ℝ) • (x : Fin (n + 1) → ℝ) := by
      ext i
      simp
    rw [hcast]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos]
    exact_mod_cast hc
  have hμmin : ∀ x : L, x ≠ 0 →
      ‖(vL : Fin (n + 1) → ℝ)‖ ≤ ‖(x : Fin (n + 1) → ℝ)‖ := by
    intro x hx
    exact hvmin x x.property (by
      intro h
      apply hx
      exact Subtype.ext h)
  obtain ⟨-, Bz, hBz0⟩ :=
    Erdos3.BohrLattice.PrimitiveExtension.shortest_zspan_vector_primitive_and_extends
      (Nat.succ_pos n) b vL hvL0
      (fun x : L ↦ ‖(x : Fin (n + 1) → ℝ)‖) hμpos hμhom hμmin
  let b' : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) :=
    Bz.ofZLatticeBasis ℝ L
  have hb'0 : b' 0 = v := by
    rw [show b' 0 = ((Bz 0 : L) : Fin (n + 1) → ℝ) by
      exact Basis.ofZLatticeBasis_apply ℝ L Bz 0]
    exact congrArg Subtype.val (by simpa using hBz0)
  have hb'span : span ℤ (Set.range b') = L := by
    exact Bz.ofZLatticeBasis_span ℝ L
  refine ⟨b', hb'0, hb'span, ?_⟩
  have hchange := abs_det_zspan_basis_eq b Bz
  have hmat : Matrix.of (((↑) : L → (Fin (n + 1) → ℝ)) ∘ Bz) =
      Matrix.of b' := by
    ext i j
    simp [b', Matrix.of_apply]
  rw [hmat] at hchange
  rw [Matrix.det_transpose]
  exact hchange

/-- The points in the product bound may be chosen to span the original lattice.
The induction uses projection along a shortest vector and rounded lifts of the
projected basis. -/
theorem exists_integral_spanning_product_certificate :
    ∀ {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ)),
      ∃ C : SuccessiveProductCertificate
        (span ℤ (Set.range b)).toAddSubgroup (fun _ ↦ 1)
        (minkowskiSecondConstant n * |(Matrix.of b).det|),
      span ℤ (Set.range C.point) = span ℤ (Set.range b) := by
  intro n
  induction n with
  | zero =>
      intro b
      refine ⟨{
        scale := fun i ↦ Fin.elim0 i
        point := fun i ↦ Fin.elim0 i
        scale_nonneg := fun i ↦ Fin.elim0 i
        point_mem := fun i ↦ Fin.elim0 i
        independent := linearIndependent_empty_type
        mem_scaledBox := fun i ↦ Fin.elim0 i
        product_le := ?_ }, ?_⟩
      · simp [minkowskiSecondConstant]
      · simp
  | succ n ih =>
      intro b
      classical
      let L : Submodule ℤ (Fin (n + 1) → ℝ) := span ℤ (Set.range b)
      obtain ⟨v, hvL, hv0, hvmin⟩ := exists_shortest_nonzero_of_basis b
      obtain ⟨b', hb'0, hb'span, hMabs⟩ := basis_starting_with_shortest b hvL hv0 hvmin
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (Matrix.of b')ᵀ
      have hMdet : M.det ≠ 0 := by
        have hbdet : (Pi.basisFun ℝ (Fin (n + 1))).det b' ≠ 0 :=
          (AlternatingMap.map_basis_ne_zero_iff b'
            (Pi.basisFun ℝ (Fin (n + 1))).det).mpr
              (Pi.basisFun ℝ (Fin (n + 1))).det_ne_zero
        rw [Pi.basisFun_det_apply] at hbdet
        simpa only [M, Matrix.det_transpose] using hbdet
      obtain ⟨h, hh⟩ := exists_abs_apply_eq_norm v
      have hvh : v h ≠ 0 := by
        intro hz
        have : ‖v‖ = 0 := by simpa [hz] using hh.symm
        exact hv0 (norm_eq_zero.mp this)
      have hMh0 : M h 0 ≠ 0 := by
        change b' 0 h ≠ 0
        rwa [hb'0]
      let Q : Matrix (Fin n) (Fin n) ℝ := projectedTail h M
      let qB : Basis (Fin n) ℝ (Fin n → ℝ) := projectedTailBasis h M hMdet hMh0
      obtain ⟨cq, hcqspan⟩ := ih qB
      have hQpoint : ∀ j, ∃ z : Fin n → ℤ,
          Matrix.mulVec Q (intCastVec z) = cq.point j := by
        intro j
        have hm := cq.point_mem j
        change cq.point j ∈ span ℤ (Set.range qB) at hm
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        obtain ⟨z, hz⟩ := hm
        refine ⟨z, ?_⟩
        rw [← hz]
        ext i
        simp [Q, qB, Matrix.mulVec, dotProduct, intCastVec, mul_comm]
      choose z hz using hQpoint
      let lift := fun j ↦ roundedTailLift h M (z j)
      let scale : Fin (n + 1) → ℝ := Fin.cons ‖v‖ (fun j ↦ 2 * cq.scale j)
      let point : Fin (n + 1) → Fin (n + 1) → ℝ := Fin.cons v lift
      have hcol (j : Fin (n + 1)) : (fun i ↦ M i j) ∈ L := by
        change b' j ∈ span ℤ (Set.range b)
        rw [← hb'span]
        exact subset_span (Set.mem_range_self j)
      have hliftL (j : Fin n) : lift j ∈ L :=
        roundedTailLift_mem_of_columns_mem h L M hcol (z j)
      have hcol0 : (fun i ↦ M i 0) = v := hb'0
      have hproj_lift (j : Fin n) : deleteProjection h v (lift j) = cq.point j := by
        rw [← hcol0]
        exact (deleteProjection_roundedTailLift h M hMh0 (z j)).trans (hz j)
      have hqnorm : ∀ j, ‖cq.point j‖ ≤ cq.scale j := by
        intro j
        apply (mem_realBox_const_iff_norm_le (cq.scale_nonneg j) _).mp
        rw [← realBox_smul_one_eq_const]
        exact cq.mem_scaledBox j
      have hliftnorm (j : Fin n) : ‖lift j‖ ≤ 2 * cq.scale j := by
        have hne : lift j ≠ 0 := by
          intro he
          apply cq.independent.ne_zero j
          rw [← hproj_lift j, he]
          ext i
          simp [deleteProjection]
        have hp : |M h 0| = ‖(fun i ↦ M i 0)‖ := by
          rw [hcol0, congrFun hcol0 h, hh]
        have hmin : ‖(fun i ↦ M i 0)‖ ≤ ‖lift j‖ := by
          rw [hcol0]
          exact hvmin (lift j) (hliftL j) hne
        have hu := roundedTailLift_norm_le_two h M (z j) hp hMh0 hmin
        change ‖lift j‖ ≤ 2 * ‖Q.mulVec (intCastVec (z j))‖ at hu
        rw [hz j] at hu
        exact hu.trans (mul_le_mul_of_nonneg_left (hqnorm j) (by norm_num))
      have hind : LinearIndependent ℝ point := by
        have hi := roundedTailLift_linearIndependent h M hMh0 z (by
          change LinearIndependent ℝ (fun j ↦ Q.mulVec (intCastVec (z j)))
          simp_rw [hz]
          exact cq.independent)
        rw [hcol0] at hi
        exact hi
      have hqdet : |(Matrix.of qB).det| = |Q.det| := by
        have hmat : Matrix.of qB = Qᵀ := by
          ext i j
          simp [qB, Q, Matrix.of_apply, Matrix.col]
        rw [hmat, Matrix.det_transpose]
      have hfactor : |(Matrix.of b).det| = ‖v‖ * |Q.det| := by
        rw [← hMabs]
        have hd := abs_det_eq_abs_pivot_mul_abs_det_projectedTail h M hMh0
        have hentry : M h 0 = v h := congrFun hcol0 h
        rw [hentry, hh] at hd
        exact hd
      have hspan : span ℤ (Set.range point) = L := by
        have hz : deleteProjectionLinear h v (b' 0) = 0 := by
          rw [hb'0, deleteProjectionLinear_apply, deleteProjection_self h v hvh]
        have ht : ∀ j, deleteProjectionLinear h v (b' j.succ) = qB j := by
          intro j
          ext i
          simp [qB, projectedTail, M, Function.swap, deleteProjection, hb'0]
        have hw : ∀ j, lift j ∈ span ℤ (Set.range b') := by
          intro j
          rw [hb'span]
          exact hliftL j
        have hs : span ℤ (Set.range (fun j => deleteProjectionLinear h v (lift j))) =
            span ℤ (Set.range qB) := by
          simpa only [deleteProjectionLinear_apply, hproj_lift] using hcqspan
        have hhspan := span_fin_cons_of_projected_span b' qB
          (deleteProjectionLinear h v) hz ht lift hw hs
        simpa only [hb'0, hb'span] using hhspan
      refine ⟨{
        scale := scale
        point := point
        scale_nonneg := ?_
        point_mem := ?_
        independent := hind
        mem_scaledBox := ?_
        product_le := ?_ }, hspan⟩
      · intro i
        refine Fin.cases (norm_nonneg v) (fun j ↦ ?_) i
        exact mul_nonneg (by norm_num) (cq.scale_nonneg j)
      · intro i
        refine Fin.cases hvL (fun j ↦ hliftL j) i
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [realBox_smul_one_eq_const]
          apply (mem_realBox_const_iff_norm_le (norm_nonneg v) v).mpr
          simp
        · have hm := (mem_realBox_const_iff_norm_le
              (mul_nonneg (by norm_num) (cq.scale_nonneg j)) (lift j)).mpr
              (hliftnorm j)
          rw [realBox_smul_one_eq_const]
          simpa [scale, point] using hm
      · have hcq : ∏ j, cq.scale j ≤ minkowskiSecondConstant n * |Q.det| := by
          simpa [hqdet] using cq.product_le
        calc
          ∏ i, scale i = ‖v‖ * ((2 : ℝ) ^ n * ∏ j, cq.scale j) := by
            simp [scale, Fin.prod_univ_succ, Finset.prod_mul_distrib,
              Finset.prod_const]
          _ ≤ ‖v‖ * ((2 : ℝ) ^ n *
              (minkowskiSecondConstant n * |Q.det|)) := by
            gcongr
          _ = minkowskiSecondConstant (n + 1) * |(Matrix.of b).det| := by
            rw [minkowskiSecondConstant_succ, hfactor]
            ring

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
