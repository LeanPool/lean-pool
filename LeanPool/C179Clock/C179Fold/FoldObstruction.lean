/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.PortBoundary
public import LeanPool.C179Clock.C179Fold.HyperbolicChain
public import LeanPool.C179Clock.C179Fold.SplitMatrixJoin

/-! A joined seven/five-point obstruction. Normalized countable host family,
unit-circle spectral separation, arbitrary adaptive assignment/trace; actual
metric on H². This is not the forward Ax clock reduction or cover theorem. -/

@[expose] public section

namespace A62U5.Verify
open scoped UpperHalfPlane MatrixGroups
open MeasureTheory
noncomputable section

theorem det_complexify (G : Mat2 ℝ) : (complexify G).det = (G.det : ℂ) := by
  simp [Matrix.det_fin_two]

theorem norm_det_complexify {G : Mat2 ℝ} (h : |G.det| = 1) : ‖(complexify G).det‖ = 1 := by
  rwa [det_complexify,Complex.norm_real,Real.norm_eq_abs]

/-- Unit-circle exclusion plus |det|=1 already forbids complex scalar
proportionality. No independent choice of a representative scale is allowed. -/
theorem not_complex_scalar {G H : Mat2 ℝ} (hg : |G.det| = 1) (hh : |H.det| = 1)
    (hu : ∀ z : ℂ, Complex.normSq z=1 → (complexify H-z • complexify G).det ≠ 0) :
    ∀ z : ℂ, complexify H ≠ z • complexify G := by
  intro z e
  have he := congrArg (fun m : Mat2 ℂ => ‖m.det‖) e
  simp only [Matrix.det_smul,Fintype.card_fin,norm_mul,norm_pow,norm_det_complexify
    hg,norm_det_complexify hh,mul_one] at he
  have hnorm : Complex.normSq z=1 := by rw [Complex.normSq_eq_norm_sq,←he]
  apply hu z hnorm
  rw [e,sub_self,Matrix.det_zero]

theorem not_real_scalar {G H : Mat2 ℝ} (hn : ∀ z : ℂ, complexify H ≠ z • complexify G) :
    ∀ a : ℝ, H ≠ a • G := by
  intro a e; apply hn a; rw [e]
  ext i j; simp

/-- For either four overlapping quartets (all determinant signs), or two
overlaps (one determinant sign), cross-products of the rank-one boundary
powers cannot hold on all spinors. -/
theorem boundary_obstruction (G : ℕ → Mat2 ℝ) {L K : ℕ} (hK : 3 ≤ K)
    (mode : L = 4 ∨ (L = 2 ∧ ∀ i, i < L + 3 → (G i).det = (G 1).det))
    (normed : ∀ i, i < L + 3 → |(G i).det| = 1)
    (unitSep : ∀ i k, i < L + 3 → k < L + 3 → i ≠ k → ∀ z : ℂ, Complex.normSq z=1 →
       (complexify (G k)-z • complexify (G i)).det ≠ 0)
    (cross : ∀ k : Fin L, let B := fun i => bilinear (complexify (G i))^K
       (B 3-B 0)*(B (k.val+2)-B (k.val+1))=(B (k.val+3)-B k.val)*(B 2-B 1)) : False := by
  have hL : 2≤L := by rcases mode with he|⟨he,_⟩ <;> omega
  have hpos : 0<L := by omega
  have np i k (hi : i<L+3) (hk : k<L+3) (hne : i≠k) :=
    not_complex_scalar (normed i hi) (normed k hk) (unitSep i k hi hk hne)
  have du i (hi : i<L+3) : (G i).det ≠ 0 := by
    intro h; simpa [h] using normed i hi
  have hd (i : Fin 4) : (complexify (G i.val)).det ≠ 0 := by
    rw [det_complexify]; exact_mod_cast du i.val (by omega)
  have phase (k : Fin L) (z : ℂ) (hz : z^K=1) :
        (complexify (G (k.val+2))-z • complexify (G (k.val+1))).det ≠ 0 := by
    apply unitSep _ _ (by omega) (by omega) (by omega)
    rw [Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one hz (by omega)]; norm_num
  obtain ⟨M,_,hm⟩ := overlaps_common_line (fun i => complexify (G i)) L hpos K hK _
    (Complex.isPrimitiveRoot_exp K (by omega)) hd
    (fun i k hik => np _ _ (by omega) (by omega) (fun h => hik (Fin.ext h))) phase cross
  have h10 : G 1 ≠ 0 := by intro he; apply du 1 (by omega); rw [he, Matrix.det_zero]
  obtain ⟨F,T,hT,hl⟩ := phase_chain_level (fun k => G (k+1)) hpos (by omega : 0<K) h10
    (not_real_scalar (np 1 2 (by omega) (by omega) (by decide))) (fun k hk => hm ⟨k,hk⟩)
  have forb {i k : ℕ} (hi : i<L+3) (hk : k<L+3) (hne : i≠k) :
      ¬(G i=G k ∨ G i= -G k) := by
    have hn := not_real_scalar (np k i hk hi (Ne.symm hne))
    rintro (h|h)
    · exact hn 1 (by simpa using h)
    · exact hn (-1) (by simpa using h)
  rcases mode with rfl|⟨rfl,hor⟩
  · obtain ⟨i,k,hik,hc⟩ := A62U5.MatrixJoin.five_matrix_collision
      (G 1) (G 2) (fun i => G (i.val+1)) F T hT (normed _ (by decide)) (normed _ (by decide))
      (unitSep 1 2 (by decide) (by decide) (by decide))
      (fun i => normed _ (by omega)) (fun i => (hl i (by omega)).1) (fun i => (hl i (by omega)).2)
    exact forb (by omega) (by omega) (fun h => hik (Fin.ext (by omega))) hc
  · obtain ⟨i,k,hik,hc⟩ := A62U5.MatrixJoin.three_matrix_collision
      (G 1) (G 2) (fun i => G (i.val+1)) F T hT (normed _ (by decide)) (normed _ (by decide))
      (unitSep 1 2 (by decide) (by decide) (by decide))
      (fun i => normed _ (by omega)) (fun i => (hl i (by omega)).1) (fun i => (hl i (by omega)).2)
      (fun i => hor _ (by omega))
    exact forb (by omega) (by omega) (fun h => hik (Fin.ext (by omega))) hc

end


end A62U5.Verify
