/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.ProjectiveSlice
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Joined normalized matrix argument through (2) of DRE8 §4. Neither a
common pole nor a good testing spinor nor nonconstancy is assumed here. -/

@[expose] public section


namespace A62U5.Verify
open MvPolynomial
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [Infinite F]

/-- The paired projective slice with coordinates `(x, 1)` and `(1, y)`. -/
def slicePort (x y : F) : (Fin 2 ⊕ Fin 2) → F :=
  Sum.elim ![x,1] ![1,y]

omit [CharZero F] [Infinite F] in
theorem eval_slice (G : Mat2 F) (x y : F) :
    eval (slicePort x y) (bilinear G) =
      (firstP G).eval y*x + (secondP G).eval y := by
  simp [slicePort,bilinear_explicit,firstP,secondP]; ring

/-- The base quartet is projective, not a tuple of slopes pre-chosen to be good. -/
theorem quartet_no_constant (G : Fin 4 → Mat2 F) (K : ℕ) (hK : 3 ≤ K)
    (hg : ∀ i, (G i).det ≠ 0)
    (hnp : ∀ i k, i ≠ k → ∀ t : F, G k ≠ t • G i) :
    (bilinear (G 2))^K - (bilinear (G 1))^K ≠ 0 ∧
    ∀ c : F, (bilinear (G 3))^K - (bilinear (G 0))^K ≠
       ((bilinear (G 2))^K - (bilinear (G 1))^K)*C c := by
  obtain ⟨y,hu,hinj⟩ := common_affine_slice G hg hnp
  let u (i : Fin 4) := (firstP (G i)).eval y
  let s (i : Fin 4) := (secondP (G i)).eval y/u i
  have ht (i : Fin 4) (x : F) : eval (slicePort x y) (bilinear (G i)) = u i*(x+s i) := by
    rw [eval_slice]; dsimp [u,s]; field_simp [hu i]
  constructor
  · intro he
    have he' := congrArg (eval (slicePort (-(s 1)) y)) he
    simp only [map_sub,map_pow,map_zero,ht,neg_add_cancel,mul_zero,zero_pow (by omega : K≠0),
        sub_zero,mul_pow] at he'
    have hne : -s 1 + s 2 ≠ 0 := by
      intro hz; apply (by decide : (1:Fin 4) ≠ 2); apply hinj
      change s 1 = s 2; grind only
    exact (mul_ne_zero (pow_ne_zero _ (hu 2)) (pow_ne_zero _ hne)) he'
  · intro c he
    apply four_no_constant hK s u hinj hu c
    intro x
    have he' := congrArg (eval (slicePort x y)) he
    simpa [ht,mul_comm c] using he'

omit [CharZero F] [Infinite F] in
theorem bilinear_homogeneous (G : Mat2 F) : (bilinear G).IsHomogeneous 2 := by
  rw [bilinear_explicit]
  apply IsHomogeneous.add <;> apply (isHomogeneous_X F _).mul (n := 1)
  all_goals exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

omit [CharZero F] [Infinite F] in
theorem diff_homogeneous (G H : Mat2 F) (K : ℕ) :
    ((bilinear G)^K - (bilinear H)^K).IsHomogeneous (2*K) := by
  exact (homogeneousSubmodule _ F (2*K)).sub_mem ((bilinear_homogeneous G).pow K)
    ((bilinear_homogeneous H).pow K)

/- Arbitrarily many overlaps, including two for the orientable-host variant. -/
theorem overlaps_common_line (G : ℕ → Mat2 F) (L : ℕ) (hL : 0 < L) (K : ℕ) (hK : 3 ≤ K)
    (root : F) (hroot : IsPrimitiveRoot root K)
    (hg : ∀ i : Fin 4, (G i.val).det ≠ 0)
    (hnp : ∀ i k : Fin 4, i ≠ k → ∀ t : F, G k.val ≠ t • G i.val)
    (hphase : ∀ i : Fin L, ∀ z : F, z^K=1 → (G (i.val+2)-z • G (i.val+1)).det ≠ 0)
    (cross : ∀ i : Fin L,
      ((bilinear (G 3))^K-(bilinear (G 0))^K)*
         ((bilinear (G (i.val+2)))^K-(bilinear (G (i.val+1)))^K) =
      ((bilinear (G (i.val+3)))^K-(bilinear (G i.val))^K)*
         ((bilinear (G 2))^K-(bilinear (G 1))^K)) :
    ∃ M : Mat2 F, M.det ≠ 0 ∧ ∀ i : Fin L, ∃ ζ t : F, ζ^K=1 ∧ t ≠ 0 ∧
         G (i.val+2)-ζ • G (i.val+1) = t • M := by
  let n (i : Fin L) := (bilinear (G (i.val+3)))^K - (bilinear (G i.val))^K
  let d (i : Fin L) := (bilinear (G (i.val+2)))^K - (bilinear (G (i.val+1)))^K
  obtain ⟨hd,hc⟩ := quartet_no_constant (fun i : Fin 4 => G i.val) K hK hg hnp
  let i₀ : Fin L := ⟨0,hL⟩
  have hn : n i₀ ≠ 0 := by simpa [n,i₀] using (hc 0)
  have hdeg : (n i₀).totalDegree = (d i₀).totalDegree :=
    ((diff_homogeneous _ _ _).totalDegree hn).trans ((diff_homogeneous _ _ _).totalDegree hd).symm
  obtain ⟨p,hp,hpd⟩ := common_pole_of_equal_degree n d i₀ hn hd hdeg hc cross
  exact common_phase_matrix_line i₀ K (by omega) root hroot _ _ hphase hp hpd
end


end A62U5.Verify
