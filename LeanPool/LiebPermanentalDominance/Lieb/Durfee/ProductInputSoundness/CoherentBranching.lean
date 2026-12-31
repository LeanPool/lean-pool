/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.TensorContractions

/-! # Coherent branching and the marked pullback -/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7

namespace Lieb.Durfee

section CoherentBranchingAndMarkedPullback

open scoped ComplexOrder

/-- Splitting a sum over `Fin (a + b) → Fin D` via `Fin.addCases`. -/
private theorem sum_fin_addCases {a b D : ℕ} (F : (Fin (a + b) → Fin D) → ℂ) :
    ∑ x : Fin (a + b) → Fin D, F x =
      ∑ f : Fin a → Fin D, ∑ g : Fin b → Fin D, F (Fin.addCases f g) := by
  rw [← Fintype.sum_prod_type']
  let e : ((Fin a → Fin D) × (Fin b → Fin D)) ≃ (Fin (a + b) → Fin D) :=
    { toFun := fun p => Fin.addCases p.1 p.2
      invFun := fun x => (x ∘ Fin.castAdd b, x ∘ Fin.natAdd a)
      left_inv := fun ⟨f, g⟩ => by
        ext i <;> simp [Function.comp_apply]
      right_inv := fun x => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp }
  exact (Fintype.sum_equiv e (fun p => F (Fin.addCases p.1 p.2)) F fun _ => rfl).symm

/-- Polarization identity for matrices over `ℂ`: equal quadratic forms imply equal matrices. -/
private theorem matrix_eq_of_quad_eq {I : Type*} [Fintype I]
    (M₁ M₂ : Matrix I I ℂ)
    (h : ∀ v : I → ℂ, star v ⬝ᵥ (M₁ *ᵥ v) = star v ⬝ᵥ (M₂ *ᵥ v)) : M₁ = M₂ := by
  classical
  set D : Matrix I I ℂ := M₁ - M₂
  have h0 : ∀ v : I → ℂ, star v ⬝ᵥ (D *ᵥ v) = 0 := fun v => by
    simp only [D, Matrix.sub_mulVec, dotProduct_sub, h v, sub_self]
  have hbil : ∀ u v : I → ℂ, star u ⬝ᵥ (D *ᵥ v) = 0 := by
    intro u v
    have h1 := h0 (u + v)
    have h2 := h0 (u + Complex.I • v)
    have hlin : ∀ (a b : I → ℂ),
        star (a + b) ⬝ᵥ (D *ᵥ (a + b)) =
          star a ⬝ᵥ (D *ᵥ a) + star a ⬝ᵥ (D *ᵥ b) + star b ⬝ᵥ (D *ᵥ a) + star b ⬝ᵥ (D *ᵥ b) :=
            fun a b => by
      rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
    rw [hlin, h0 u, h0 v, zero_add, add_zero] at h1
    rw [hlin, h0 u, h0 (Complex.I • v), zero_add, add_zero, Matrix.mulVec_smul, dotProduct_smul,
      star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_I] at h2
    have h3 : (2 : ℂ) * Complex.I * (star u ⬝ᵥ (D *ᵥ v)) = 0 := by
      linear_combination Complex.I * h1 + h2
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  ext i j
  have hij := hbil (Pi.single i 1) (Pi.single j 1)
  have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (D *ᵥ Pi.single j 1) = D i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hval] at hij
  exact sub_eq_zero.1 hij

/-- Matrix entries of `centralProj p` are real (`star (centralProj p f g) = centralProj p f g`). -/
private theorem star_centralProj_apply {N D : ℕ} (p : Nat.Partition N)
    (f g : Fin N → Fin D) :
    star (centralProj (d := D) p f g) = centralProj (d := D) p f g := by
  have h := congrFun (star_centralProj_mulVec (D := D) p (Pi.single g 1)) f
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- `PsiMᴴ * PsiM = ((n + 1)!^s) • 1`. -/
private theorem PsiM_conjTranspose_mul_PsiM_eq {s n : ℕ} :
    (PsiM (s := s) (n := n))ᴴ * PsiM (s := s) (n := n) =
      (((n + 1).factorial : ℂ) ^ s) • (1 : Matrix (Fin s → Fin (n + 2)) (Fin s → Fin (n +
        2)) ℂ) := by
  have h := PsiM_conjTranspose_mul_diag_mul (s := s) (n := n) (fun _ => (1 : ℂ))
  have hx1 : xcomp (fun _ : Fin (n + 2) => (1 : ℂ)) = fun _ => (1 : ℂ) := by
    funext i; simp [xcomp]
  rw [tensorMat_diagonal_one, Matrix.mul_one, hx1, tensorMat_diagonal_one] at h
  exact h

/-- Partial-transpose quadratic form of an ordinary operator `P` on `(ℂ^D)^{⊗ (a + b)}` evaluated on
a bipartite tensor `X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ`. -/
@[expose] noncomputable def ptQuad {a b D : ℕ}
    (P : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ)
    (X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ) : ℂ :=
  ∑ f1 : Fin a → Fin D, ∑ f2 : Fin a → Fin D,
    ∑ g1 : Fin b → Fin D, ∑ g2 : Fin b → Fin D,
      star (X f1 g2) * X f2 g1 * P (Fin.addCases f1 g1) (Fin.addCases f2 g2)

theorem ptQuad_one {a b D : ℕ} (X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ) :
    ptQuad (1 : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ) X =
      ∑ f : Fin a → Fin D, ∑ g : Fin b → Fin D, star (X f g) * X f g := by
  unfold ptQuad
  refine Finset.sum_congr rfl fun f1 _ => ?_
  have hinj : ∀ (f2 : Fin a → Fin D) (g1 g2 : Fin b → Fin D),
      (Fin.addCases f1 g1 : Fin (a + b) → Fin D) = (Fin.addCases f2 g2 : Fin (a + b) → Fin D) ↔
        f1 = f2 ∧ g1 = g2 := by
    intro f2 g1 g2
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun j => ?_⟩
      · have := congrFun h (Fin.castAdd b i); simpa using this
      · have := congrFun h (Fin.natAdd a j); simpa using this
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [Matrix.one_apply, hinj]
  rw [Finset.sum_eq_single f1]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun g1 _ => ?_
    rw [Finset.sum_eq_single g1]
    · simp
    · intro g2 _ hne; simp [Ne.symm hne]
    · simp
  · intro f2 _ hne
    refine Finset.sum_eq_zero fun g1 _ => Finset.sum_eq_zero fun g2 _ => ?_
    simp [Ne.symm hne]
  · simp

private theorem ptQuad_add {a b D : ℕ}
    (P₁ P₂ : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ)
    (X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ) :
    ptQuad (P₁ + P₂) X = ptQuad P₁ X + ptQuad P₂ X := by
  simp only [ptQuad, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem ptQuad_sum {ι : Type*} {a b D : ℕ} (s : Finset ι)
    (P : ι → Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ)
    (X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ) :
    ptQuad (∑ i ∈ s, P i) X = ∑ i ∈ s, ptQuad (P i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ptQuad]
  | insert i s hi ih => rw [Finset.sum_insert hi, ptQuad_add, ih, Finset.sum_insert hi]

private theorem ptQuad_pure {a b D : ℕ}
    (P : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ)
    (u : (Fin a → Fin D) → ℂ) (v : (Fin b → Fin D) → ℂ) :
    ptQuad P (fun f g => u f * v g) =
      star (prodT u (star v)) ⬝ᵥ (P *ᵥ prodT u (star v)) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_addCases]
  simp_rw [sum_fin_addCases]
  unfold ptQuad
  simp only [Finset.mul_sum, Pi.star_apply, prodT]
  have hcomp : ∀ (f : Fin a → Fin D) (g : Fin b → Fin D),
      (Fin.addCases f g ∘ Fin.castAdd b = f) ∧ (Fin.addCases f g ∘ Fin.natAdd a = g) := fun f g =>
    ⟨funext fun i => by simp, funext fun j => by simp⟩
  have hswap : ∀ f1 : Fin a → Fin D,
      ∑ f2 : Fin a → Fin D, ∑ g1 : Fin b → Fin D, ∑ g2 : Fin b → Fin D,
          star (u f1 * v g2) * (u f2 * v g1) * P (Fin.addCases f1 g1) (Fin.addCases f2 g2) =
      ∑ g1 : Fin b → Fin D, ∑ f2 : Fin a → Fin D, ∑ g2 : Fin b → Fin D,
          star (u f1 * star (v g1)) * (P (Fin.addCases f1 g1) (Fin.addCases f2 g2) * (u f2 *
            star (v g2))) := by
    intro f1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun f2 _ => Finset.sum_congr rfl
      fun g2 _ => ?_
    simp only [star_mul', star_star]; ring
  refine Finset.sum_congr rfl fun f1 _ => ?_
  rw [hswap f1]
  refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun f2 _ => Finset.sum_congr rfl
    fun g2 _ => ?_
  rw [(hcomp f1 g1).1, (hcomp f1 g1).2, (hcomp f2 g2).1, (hcomp f2 g2).2]

private theorem ptQuad_star_of_real_herm {a b D : ℕ}
    (P : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ)
    (hreal : ∀ F G, star (P F G) = P F G) (hherm : Pᴴ = P)
    (X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ) :
    ptQuad P (fun f g => star (X f g)) = ptQuad P X := by
  unfold ptQuad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => ?_
  have hsym : P (Fin.addCases f2 g2) (Fin.addCases f1 g1) =
    P (Fin.addCases f1 g1) (Fin.addCases f2 g2) := by
    have h1 := congrFun (congrFun hherm (Fin.addCases f1 g1)) (Fin.addCases f2 g2)
    rw [Matrix.conjTranspose_apply, hreal] at h1
    exact h1
  rw [star_star, hsym]; ring

private theorem ptQuad_unitary {a b D : ℕ}
    (P : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin D) ℂ)
    (hPU : tensorMat (fun _ : Fin (a + b) => (U : Matrix (Fin D) (Fin D) ℂ).map
      (starRingEnd ℂ)) * P =
      P * tensorMat (fun _ : Fin (a + b) => (U : Matrix (Fin D) (Fin D) ℂ).map (starRingEnd ℂ)))
    (X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ) :
    let Um : Matrix (Fin D) (Fin D) ℂ := U
    let XU : (Fin a → Fin D) → (Fin b → Fin D) → ℂ := fun f g =>
      ∑ f' : Fin a → Fin D, ∑ g' : Fin b → Fin D,
        tensorMat (fun _ : Fin a => Um.map (starRingEnd ℂ)) f f' *
          tensorMat (fun _ : Fin b => Um) g g' * X f' g'
    ptQuad P XU = ptQuad P X := by
  intro Um XU
  set Uc : Matrix (Fin D) (Fin D) ℂ := Um.map (starRingEnd ℂ)
  have hUc_unit : Ucᴴ * Uc = 1 := by
    have hUU : Umᴴ * Um = 1 := by
      have := U.property.1; rwa [Matrix.star_eq_conjTranspose] at this
    ext i j
    have h1 := congrArg (starRingEnd ℂ) (congrFun (congrFun hUU i) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, map_sum, map_mul,
      Complex.star_def, starRingEnd_self_apply] at h1 ⊢
    simp only [Uc, Matrix.map_apply, starRingEnd_self_apply]
    rw [h1]
    split_ifs <;> simp
  have hU_mul : (tensorMat (fun _ : Fin (a + b) => Uc))ᴴ * P *
      tensorMat (fun _ : Fin (a + b) => Uc) = P := by
    rw [Matrix.mul_assoc, ← hPU, ← Matrix.mul_assoc, ← tensorMat_conjTranspose, tensorMat_mul]
    have : (fun _ : Fin (a + b) => Ucᴴ * Uc) = fun _ => (1 : Matrix (Fin D) (Fin D) ℂ) := by
      funext _; exact hUc_unit
    rw [this, tensorMat_one, Matrix.one_mul]
  have htm_split : ∀ (f f' : Fin a → Fin D) (g g' : Fin b → Fin D),
      tensorMat (fun _ : Fin (a + b) => Um) (Fin.addCases f g) (Fin.addCases f' g') =
        tensorMat (fun _ : Fin a => Um) f f' * tensorMat (fun _ : Fin b => Um) g g' := by
    intro f f' g g'
    simp only [tensorMat, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]
  have htm_conj : ∀ {m : ℕ} (f f' : Fin m → Fin D),
      star (tensorMat (fun _ : Fin m => Um.map (starRingEnd ℂ)) f f') =
        tensorMat (fun _ : Fin m => Um) f f' := by
    intro m f f'
    simp only [tensorMat, star_prod, Matrix.map_apply, Complex.star_def, starRingEnd_self_apply]
  have htm_conj' : ∀ {m : ℕ} (f f' : Fin m → Fin D),
      tensorMat (fun _ : Fin m => Um.map (starRingEnd ℂ)) f f' =
        star (tensorMat (fun _ : Fin m => Um) f f') := by
    intro m f f'
    simp only [tensorMat, star_prod, Matrix.map_apply, Complex.star_def]
  unfold ptQuad
  simp only [XU, star_sum, star_mul', htm_conj]
  have hlin : ∑ f1 : Fin a → Fin D, ∑ f2 : Fin a → Fin D,
        ∑ g1 : Fin b → Fin D, ∑ g2 : Fin b → Fin D,
          (∑ f1' : Fin a → Fin D, ∑ g2' : Fin b → Fin D,
            tensorMat (fun _ : Fin a => Um) f1 f1' * star (tensorMat (fun _ : Fin b => Um) g2 g2') *
              star (X f1' g2')) *
          (∑ f2' : Fin a → Fin D, ∑ g1' : Fin b → Fin D,
            star (tensorMat (fun _ : Fin a => Um) f2 f2') * tensorMat (fun _ : Fin b => Um) g1 g1' *
              X f2' g1') * P (Fin.addCases f1 g1) (Fin.addCases f2 g2) =
      ∑ f1' : Fin a → Fin D, ∑ f2' : Fin a → Fin D,
        ∑ g1' : Fin b → Fin D, ∑ g2' : Fin b → Fin D,
          star (X f1' g2') * X f2' g1' *
            (∑ f1 : Fin a → Fin D, ∑ g1 : Fin b → Fin D,
              ∑ f2 : Fin a → Fin D, ∑ g2 : Fin b → Fin D,
                tensorMat (fun _ : Fin (a + b) => Um) (Fin.addCases f1 g1) (Fin.addCases f1' g1') *
                P (Fin.addCases f1 g1) (Fin.addCases f2 g2) *
                star (tensorMat (fun _ : Fin (a + b) => Um) (Fin.addCases f2 g2)
                  (Fin.addCases f2' g2'))) := by
    have hreord : ∀ (T : (Fin a → Fin D) → (Fin a → Fin D) → (Fin b → Fin D) → (Fin b → Fin D) →
        (Fin a → Fin D) → (Fin a → Fin D) → (Fin b → Fin D) → (Fin b → Fin D) → ℂ),
        ∑ f1, ∑ f2, ∑ g1, ∑ g2, ∑ f1', ∑ g2', ∑ f2', ∑ g1', T f1 f2 g1 g2 f1' f2' g1' g2' =
        ∑ f1', ∑ f2', ∑ g1', ∑ g2', ∑ f1, ∑ g1, ∑ f2, ∑ g2, T f1 f2 g1 g2 f1' f2' g1' g2' := by
      intro T
      let L := ((Fin a → Fin D) × (Fin a → Fin D)) × ((Fin b → Fin D) × (Fin b → Fin D))
      let R := ((Fin a → Fin D) × (Fin b → Fin D)) × ((Fin a → Fin D) × (Fin b → Fin D))
      calc ∑ f1, ∑ f2, ∑ g1, ∑ g2, ∑ f1', ∑ g2', ∑ f2', ∑ g1', T f1 f2 g1 g2 f1' f2' g1' g2'
          = ∑ p : L, ∑ q : R, T p.1.1 p.1.2 p.2.1 p.2.2 q.1.1 q.2.1 q.2.2 q.1.2 := by
            simp only [L, R, Fintype.sum_prod_type]
        _ = ∑ q : R, ∑ p : L, T p.1.1 p.1.2 p.2.1 p.2.2 q.1.1 q.2.1 q.2.2 q.1.2 := Finset.sum_comm
        _ = ∑ f1', ∑ f2', ∑ g1', ∑ g2', ∑ f1, ∑ g1, ∑ f2, ∑ g2, T f1 f2 g1 g2 f1' f2' g1' g2' := by
            simp only [L, R, Fintype.sum_prod_type]
            conv_lhs => enter [2, f1']; rw [Finset.sum_comm]
            conv_lhs => enter [2, f1', 2, f2']; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f1' _ => Finset.sum_congr rfl fun f2' _ =>
              Finset.sum_congr rfl fun g1' _ => Finset.sum_congr rfl fun g2' _ => ?_
            conv_lhs => enter [2, f1]; rw [Finset.sum_comm]
    have hL0 : ∀ f1 f2 g1 g2,
          (∑ f1' : Fin a → Fin D, ∑ g2' : Fin b → Fin D,
            tensorMat (fun _ : Fin a => Um) f1 f1' * star (tensorMat (fun _ : Fin b => Um) g2 g2') *
              star (X f1' g2')) *
          (∑ f2' : Fin a → Fin D, ∑ g1' : Fin b → Fin D,
            star (tensorMat (fun _ : Fin a => Um) f2 f2') * tensorMat (fun _ : Fin b => Um) g1 g1' *
              X f2' g1') * P (Fin.addCases f1 g1) (Fin.addCases f2 g2) =
        ∑ f1' : Fin a → Fin D, ∑ g2' : Fin b → Fin D, ∑ f2' : Fin a → Fin D, ∑ g1' : Fin b → Fin D,
          star (X f1' g2') * X f2' g1' *
          (tensorMat (fun _ : Fin (a + b) => Um) (Fin.addCases f1 g1) (Fin.addCases f1' g1') *
           P (Fin.addCases f1 g1) (Fin.addCases f2 g2) *
           star (tensorMat (fun _ : Fin (a + b) => Um) (Fin.addCases f2 g2)
             (Fin.addCases f2' g2'))) := by
      intro f1 f2 g1 g2
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f1' _ => Finset.sum_congr rfl fun g2' _ =>
        Finset.sum_congr rfl fun f2' _ => Finset.sum_congr rfl fun g1' _ => ?_
      rw [htm_split f1 f1' g1 g1', htm_split f2 f2' g2 g2', star_mul']; ring
    simp_rw [hL0]
    rw [hreord]
    refine Finset.sum_congr rfl fun f1' _ => Finset.sum_congr rfl fun f2' _ =>
      Finset.sum_congr rfl fun g1' _ => Finset.sum_congr rfl fun g2' _ => ?_
    simp_rw [Finset.mul_sum]
  have hLHS_clean : ∑ f1 : Fin a → Fin D, ∑ f2 : Fin a → Fin D,
        ∑ g1 : Fin b → Fin D, ∑ g2 : Fin b → Fin D,
          (∑ f1' : Fin a → Fin D, ∑ g2' : Fin b → Fin D,
            tensorMat (fun _ : Fin a => Um) f1 f1' * star (tensorMat (fun _ : Fin b => Um) g2 g2') *
              star (X f1' g2')) *
          (∑ f2' : Fin a → Fin D, ∑ g1' : Fin b → Fin D,
            tensorMat (fun _ : Fin a => Um.map (starRingEnd ℂ)) f2 f2' *
              tensorMat (fun _ : Fin b => Um) g1 g1' * X f2' g1') *
            P (Fin.addCases f1 g1) (Fin.addCases f2 g2) =
      ∑ f1' : Fin a → Fin D, ∑ f2' : Fin a → Fin D,
        ∑ g1' : Fin b → Fin D, ∑ g2' : Fin b → Fin D,
          star (X f1' g2') * X f2' g1' *
            (∑ f1 : Fin a → Fin D, ∑ g1 : Fin b → Fin D,
              ∑ f2 : Fin a → Fin D, ∑ g2 : Fin b → Fin D,
                tensorMat (fun _ : Fin (a + b) => Um) (Fin.addCases f1 g1) (Fin.addCases f1' g1') *
                P (Fin.addCases f1 g1) (Fin.addCases f2 g2) *
                star (tensorMat (fun _ : Fin (a + b) => Um) (Fin.addCases f2 g2)
                  (Fin.addCases f2' g2'))) := by
    simp_rw [htm_conj']
    exact hlin
  rw [hLHS_clean]
  refine Finset.sum_congr rfl fun f1' _ => Finset.sum_congr rfl fun f2' _ =>
    Finset.sum_congr rfl fun g1' _ => Finset.sum_congr rfl fun g2' _ => ?_
  congr 1
  have hent := congrFun (congrFun hU_mul (Fin.addCases f1' g1')) (Fin.addCases f2' g2')
  rw [Matrix.mul_apply] at hent
  simp_rw [Matrix.mul_apply, Finset.sum_mul] at hent
  rw [Finset.sum_comm, sum_fin_addCases] at hent
  simp_rw [sum_fin_addCases] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun g1 _ =>
    Finset.sum_congr rfl fun f2 _ => Finset.sum_congr rfl fun g2 _ => ?_
  simp only [Matrix.conjTranspose_apply, Uc, htm_conj, ← htm_conj']

/-- Local Gram–Schmidt helper (identical to `HD7.exists_orthogonal_span`). -/
private theorem exists_orth_span {I : Type*} [Fintype I] :
    ∀ (m : ℕ) (v : Fin m → I → ℂ),
      ∃ (e : Fin m → I → ℂ) (c : Fin m → Fin m → ℂ),
        (∀ j k, j ≠ k → ∑ d : I, star (e j d) * e k d = 0) ∧
        (∀ l d, v l d = ∑ k : Fin m, c l k * e k d)
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun l => l.elim0⟩
  | m + 1, v => by
    classical
    obtain ⟨e0, c0, horth0, hspan0⟩ := exists_orth_span m (fun j => v j.castSucc)
    let normSq : Fin m → ℂ := fun k => ∑ d : I, star (e0 k d) * e0 k d
    let coeff : Fin m → ℂ := fun k =>
      if normSq k = 0 then 0 else (∑ d : I, star (e0 k d) * v (Fin.last m) d) / normSq k
    let w : I → ℂ := fun d => v (Fin.last m) d - ∑ k : Fin m, coeff k * e0 k d
    have hnormSq_zero : ∀ k, normSq k = 0 → ∀ d, e0 k d = 0 := by
      intro k hk d
      have hre := congrArg Complex.re hk
      rw [Complex.zero_re, Complex.re_sum] at hre
      have hterm : ∀ x : I, (star (e0 k x) * e0 k x).re = ‖e0 k x‖ ^ 2 := fun x => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      simp_rw [hterm] at hre
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖e0 k x‖)).1 hre d
        (Finset.mem_univ d)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)
    have hw_orth : ∀ j : Fin m, ∑ d : I, star (e0 j d) * w d = 0 := by
      intro j
      simp only [w, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∑ k : Fin m, ∑ d : I, star (e0 j d) * (coeff k * e0 k d) =
          coeff j * normSq j := by
        rw [Finset.sum_eq_single j]
        · simp only [normSq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        · intro k _ hkj
          have : ∑ d : I, star (e0 j d) * (coeff k * e0 k d) =
              coeff k * ∑ d : I, star (e0 j d) * e0 k d := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
          rw [this, horth0 j k (Ne.symm hkj), mul_zero]
        · simp
      rw [hinner]
      by_cases hj : normSq j = 0
      · have h0 : ∀ d, e0 j d = 0 := hnormSq_zero j hj
        simp [h0, hj]
      · simp only [coeff, hj, ↓reduceIte, div_mul_cancel₀ _ hj, sub_self]
    refine ⟨Fin.snoc e0 w,
      Fin.snoc (fun l => Fin.snoc (c0 l) 0) (Fin.snoc coeff 1), ?_, ?_⟩
    · intro j k hjk
      revert hjk
      refine Fin.lastCases ?_ (fun j' => ?_) j <;> refine Fin.lastCases ?_ (fun k' => ?_) k
      · intro hjk; exact absurd rfl hjk
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have h := congrArg star (hw_orth k')
        simp only [star_sum, star_mul', star_star, star_zero] at h
        rw [← h]
        exact Finset.sum_congr rfl fun d _ => mul_comm _ _
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact hw_orth j'
      · intro hjk
        simp only [Fin.snoc_castSucc]
        exact horth0 j' k' fun h => hjk (congrArg Fin.castSucc h)
    · intro l d
      rw [Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, one_mul, w]; ring
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
        exact hspan0 l' d

/-- Orthonormal decomposition of a bipartite tensor of Schmidt rank `≤ m`. -/
private theorem exists_orthonormal_decomp {a b D m : ℕ}
    (u : Fin m → (Fin a → Fin D) → ℂ) (v : Fin m → (Fin b → Fin D) → ℂ)
    (X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ)
    (hX : ∀ f g, X f g = ∑ t : Fin m, u t f * v t g) :
    ∃ (a' : Fin m → (Fin a → Fin D) → ℂ) (e' : Fin m → (Fin b → Fin D) → ℂ),
      (∀ f g, X f g = ∑ j : Fin m, a' j f * e' j g) ∧
      (∑ f : Fin a → Fin D, ∑ g : Fin b → Fin D, star (X f g) * X f g =
        ∑ j : Fin m, ∑ f : Fin a → Fin D, star (a' j f) * a' j f) ∧
      (∀ j l : Fin m,
        star (prodT (a' j) (star (e' l))) ⬝ᵥ prodT (a' j) (star (e' l)) ≤
          ∑ f : Fin a → Fin D, star (a' j f) * a' j f) := by
  classical
  obtain ⟨e, c, horth, hspan⟩ := exists_orth_span m v
  let A : Fin m → (Fin a → Fin D) → ℂ := fun j f => ∑ t : Fin m, u t f * c t j
  have hXA : ∀ f g, X f g = ∑ j : Fin m, A j f * e j g := by
    intro f g; rw [hX f g]
    simp_rw [hspan _ g, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  let nR : Fin m → ℝ := fun j => ∑ g : Fin b → Fin D, ‖e j g‖ ^ 2
  have hnR_eq : ∀ j : Fin m, (∑ g : Fin b → Fin D, star (e j g) * e j g) = (nR j : ℂ) := fun j => by
    simp only [nR, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnR_nonneg : ∀ j : Fin m, 0 ≤ nR j := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let e' : Fin m → (Fin b → Fin D) → ℂ := fun j g =>
    if nR j = 0 then 0 else ((Real.sqrt (nR j) : ℝ) : ℂ)⁻¹ * e j g
  let a' : Fin m → (Fin a → Fin D) → ℂ := fun j f =>
    if nR j = 0 then 0 else ((Real.sqrt (nR j) : ℝ) : ℂ) * A j f
  have hAe : ∀ j f g, a' j f * e' j g = A j f * e j g := by
    intro j f g
    simp only [a', e']
    split_ifs with h0
    · have he0 : e j g = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0 g (Finset.mem_univ g)
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 this)
      simp [he0]
    · have hsq_ne : ((Real.sqrt (nR j) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne (hnR_nonneg j) (Ne.symm h0))).ne'
      calc (((Real.sqrt (nR j) : ℝ) : ℂ) * A j f) * ((((Real.sqrt (nR j) : ℝ) : ℂ)⁻¹) * e j g)
          = ((((Real.sqrt (nR j) : ℝ) : ℂ) * (((Real.sqrt (nR j) : ℝ) : ℂ)⁻¹)) * (A j f *
            e j g)) := by ring
        _ = A j f * e j g := by rw [mul_inv_cancel₀ hsq_ne, one_mul]
  have he'_orth : ∀ j l, j ≠ l → ∑ g : Fin b → Fin D, star (e' j g) * e' l g = 0 := by
    intro j l hjl
    by_cases hj : nR j = 0
    · simp [e', hj]
    · by_cases hl : nR l = 0
      · simp [e', hl]
      · simp only [e', hj, hl, ↓reduceIte]
        have : ∑ g : Fin b → Fin D,
              star ((((Real.sqrt (nR j) : ℝ) : ℂ)⁻¹) * e j g) *
                ((((Real.sqrt (nR l) : ℝ) : ℂ)⁻¹) * e l g) =
            star (((Real.sqrt (nR j) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (nR l) : ℝ) : ℂ)⁻¹) *
              ∑ g : Fin b → Fin D, star (e j g) * e l g := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by rw [star_mul']; ring
        rw [this, horth j l hjl, mul_zero]
  have he'_norm : ∀ j : Fin m, ∑ g : Fin b → Fin D, star (e' j g) * e' j g =
      if nR j = 0 then 0 else 1 := by
    intro j
    simp only [e']
    split_ifs with h0
    · simp
    · have hpos : 0 < nR j := lt_of_le_of_ne (hnR_nonneg j) (Ne.symm h0)
      have hsqC : ((Real.sqrt (nR j) : ℝ) : ℂ) * ((Real.sqrt (nR j) : ℝ) : ℂ) = (nR j : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hpos.le
      have hpull : ∑ g : Fin b → Fin D,
            star ((((Real.sqrt (nR j) : ℝ) : ℂ)⁻¹) * e j g) * ((((Real.sqrt (nR j) : ℝ) : ℂ)⁻¹) *
              e j g) =
          ((((Real.sqrt (nR j) : ℝ) : ℂ) * ((Real.sqrt (nR j) : ℝ) : ℂ))⁻¹) *
            ∑ g : Fin b → Fin D, star (e j g) * e j g := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by
          rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_inv]; ring
      rw [hpull, hnR_eq j, hsqC, inv_mul_cancel₀ (by exact_mod_cast hpos.ne')]
  have hX' : ∀ f g, X f g = ∑ j : Fin m, a' j f * e' j g := fun f g => by
    rw [hXA f g]; exact Finset.sum_congr rfl fun j _ => (hAe j f g).symm
  refine ⟨a', e', hX', ?_, ?_⟩
  · simp_rw [hX', star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext f; rw [Finset.sum_comm]
      arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_eq_single j]
    · have hpull : ∑ g : Fin b → Fin D, star (a' j f) * star (e' j g) * (a' j f * e' j g) =
          (star (a' j f) * a' j f) * ∑ g : Fin b → Fin D, star (e' j g) * e' j g := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
      rw [hpull, he'_norm j]
      by_cases h0 : nR j = 0 <;> simp [a', h0]
    · intro l _ hlj
      have hpull : ∑ g : Fin b → Fin D, star (a' j f) * star (e' j g) * (a' l f * e' l g) =
          (star (a' j f) * a' l f) * ∑ g : Fin b → Fin D, star (e' j g) * e' l g := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
      rw [hpull, he'_orth j l (Ne.symm hlj), mul_zero]
    · simp
  · intro j l
    have heq : star (prodT (a' j) (star (e' l))) ⬝ᵥ prodT (a' j) (star (e' l)) =
        (∑ f : Fin a → Fin D, star (a' j f) * a' j f) *
          (∑ g : Fin b → Fin D, star (e' l g) * e' l g) := by
      simp only [dotProduct, Pi.star_apply]
      rw [sum_fin_addCases, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have h1 : (Fin.addCases f g ∘ Fin.castAdd b) = f := funext fun i => by simp
      have h2 : (Fin.addCases f g ∘ Fin.natAdd a) = g := funext fun k => by simp
      simp only [prodT, h1, h2, Pi.star_apply, star_mul', star_star]; ring
    rw [heq, he'_norm l]
    split_ifs
    · rw [mul_zero]
      exact Finset.sum_nonneg fun f _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
        exact Complex.zero_le_real.2 (Complex.normSq_nonneg _)
    · rw [mul_one]

/-- **Schmidt-rank unitary PT bound**:
for any bipartite tensor `X` of Schmidt rank `≤ m` and any Hermitian projection `P` (`Pᴴ = P`,
`P * P = P`), `0 ≤ (m - 1) ‖X‖² + 2 ptQuad P X`. -/
theorem ptQuad_rank_unitary_bound {a b D m : ℕ}
    (P : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ)
    (hPherm : Pᴴ = P) (hPidem : P * P = P)
    (u : Fin m → (Fin a → Fin D) → ℂ) (v : Fin m → (Fin b → Fin D) → ℂ)
    (X : (Fin a → Fin D) → (Fin b → Fin D) → ℂ)
    (hX : ∀ f g, X f g = ∑ t : Fin m, u t f * v t g) :
    0 ≤ ((m : ℂ) - 1) * (∑ f : Fin a → Fin D, ∑ g : Fin b → Fin D, star (X f g) * X f g) +
      2 * ptQuad P X := by
  classical
  obtain ⟨a', e', hX', hnormX, hnorm_z⟩ := exists_orthonormal_decomp u v X hX
  set W : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ := (2 : ℂ) • P - 1
  have hWherm : Wᴴ = W := by
    simp only [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hPherm]; simp
  have hWsq : W * W = 1 := by
    simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hPidem]
    ext F G; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let z : Fin m → Fin m → (Fin (a + b) → Fin D) → ℂ := fun j l => prodT (a' j) (star (e' l))
  have hpos_sum : (0 : ℂ) ≤ ∑ j : Fin m, ∑ l : Fin m,
      star (z j l + W *ᵥ z l j) ⬝ᵥ (z j l + W *ᵥ z l j) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun F _ => by
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
        exact Complex.zero_le_real.2 (Complex.normSq_nonneg _)
  have hexpand : ∀ j l : Fin m,
      star (z j l + W *ᵥ z l j) ⬝ᵥ (z j l + W *ᵥ z l j) =
        star (z j l) ⬝ᵥ z j l + star (z l j) ⬝ᵥ z l j +
        star (z j l) ⬝ᵥ (W *ᵥ z l j) + star (z l j) ⬝ᵥ (W *ᵥ z j l) := by
    intro j l
    have hWW : star (W *ᵥ z l j) ⬝ᵥ (W *ᵥ z l j) = star (z l j) ⬝ᵥ z l j := by
      rw [Matrix.star_mulVec, hWherm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hWsq,
        Matrix.vecMul_one]
    have hcross : star (W *ᵥ z l j) ⬝ᵥ z j l = star (z l j) ⬝ᵥ (W *ᵥ z j l) := by
      rw [Matrix.star_mulVec, hWherm, Matrix.dotProduct_mulVec]
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hWW, hcross]; ring
  have hptW : ptQuad W X = ∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ (W *ᵥ z l j) := by
    have hRHS : ∀ j l : Fin m, star (z j l) ⬝ᵥ (W *ᵥ z l j) =
        ∑ f1 : Fin a → Fin D, ∑ f2 : Fin a → Fin D,
          ∑ g1 : Fin b → Fin D, ∑ g2 : Fin b → Fin D,
            star (a' j f1) * star (e' j g2) * (a' l f2 * e' l g1) *
              W (Fin.addCases f1 g1) (Fin.addCases f2 g2) := by
      intro j l
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_addCases]
      simp_rw [sum_fin_addCases, Finset.mul_sum]
      conv_rhs =>
        arg 2; ext f1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun g1 _ =>
        Finset.sum_congr rfl fun f2 _ => Finset.sum_congr rfl fun g2 _ => ?_
      have h1 : (Fin.addCases f1 g1 ∘ Fin.castAdd b) = f1 := funext fun i => by simp
      have h2 : (Fin.addCases f1 g1 ∘ Fin.natAdd a) = g1 := funext fun k => by simp
      have h3 : (Fin.addCases f2 g2 ∘ Fin.castAdd b) = f2 := funext fun i => by simp
      have h4 : (Fin.addCases f2 g2 ∘ Fin.natAdd a) = g2 := funext fun k => by simp
      simp only [z, prodT, h1, h2, h3, h4, Pi.star_apply, star_mul', star_star]; ring
    simp_rw [hRHS]
    unfold ptQuad
    have hL0 : ∀ (f1 f2 : Fin a → Fin D) (g1 g2 : Fin b → Fin D),
          star (X f1 g2) * X f2 g1 * W (Fin.addCases f1 g1) (Fin.addCases f2 g2) =
        ∑ j : Fin m, ∑ l : Fin m,
          star (a' j f1) * star (e' j g2) * (a' l f2 * e' l g1) *
            W (Fin.addCases f1 g1) (Fin.addCases f2 g2) := fun f1 f2 g1 g2 => by
      rw [hX' f1 g2, hX' f2 g1, star_sum]
      simp_rw [star_mul', Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hL0]
    let I4 := ((Fin a → Fin D) × (Fin a → Fin D)) × ((Fin b → Fin D) × (Fin b → Fin D))
    calc ∑ f1, ∑ f2, ∑ g1, ∑ g2, ∑ j, ∑ l,
            star (a' j f1) * star (e' j g2) * (a' l f2 * e' l g1) *
              W (Fin.addCases f1 g1) (Fin.addCases f2 g2)
        = ∑ p : I4, ∑ q : Fin m × Fin m,
            star (a' q.1 p.1.1) * star (e' q.1 p.2.2) * (a' q.2 p.1.2 * e' q.2 p.2.1) *
              W (Fin.addCases p.1.1 p.2.1) (Fin.addCases p.1.2 p.2.2) := by
          simp only [I4, Fintype.sum_prod_type]
      _ = ∑ q : Fin m × Fin m, ∑ p : I4,
            star (a' q.1 p.1.1) * star (e' q.1 p.2.2) * (a' q.2 p.1.2 * e' q.2 p.2.1) *
              W (Fin.addCases p.1.1 p.2.1) (Fin.addCases p.1.2 p.2.2) := Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ f1, ∑ f2, ∑ g1, ∑ g2,
            star (a' j f1) * star (e' j g2) * (a' l f2 * e' l g1) *
              W (Fin.addCases f1 g1) (Fin.addCases f2 g2) := by
          simp only [I4, Fintype.sum_prod_type]
  have hptW_val : ptQuad W X = 2 * ptQuad P X -
      ∑ f : Fin a → Fin D, ∑ g : Fin b → Fin D, star (X f g) * X f g := by
    have hWsub : ∀ F G, W F G = 2 * P F G - (1 : Matrix (Fin (a + b) → Fin D) (Fin (a + b) →
      Fin D) ℂ) F G :=
      fun F G => by simp [W]
    calc ptQuad W X
        = ∑ f1 : Fin a → Fin D, ∑ f2 : Fin a → Fin D, ∑ g1 : Fin b → Fin D, ∑ g2 : Fin b → Fin D,
            (2 * (star (X f1 g2) * X f2 g1 * P (Fin.addCases f1 g1) (Fin.addCases f2 g2)) -
              star (X f1 g2) * X f2 g1 *
                (1 : Matrix (Fin (a + b) → Fin D) (Fin (a + b) → Fin D) ℂ)
                  (Fin.addCases f1 g1) (Fin.addCases f2 g2)) := by
          unfold ptQuad
          refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
            Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => by rw [hWsub]; ring
      _ = 2 * ptQuad P X - ptQuad 1 X := by
          simp only [ptQuad, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * ptQuad P X - ∑ f, ∑ g, star (X f g) * X f g := by rw [ptQuad_one]
  have hsum_le : ∑ j : Fin m, ∑ l : Fin m,
      star (z j l + W *ᵥ z l j) ⬝ᵥ (z j l + W *ᵥ z l j) ≤
      2 * ((m : ℂ) * (∑ f : Fin a → Fin D, ∑ g : Fin b → Fin D, star (X f g) * X f g) +
        ptQuad W X) := by
    simp_rw [hexpand, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l ≤
        (m : ℂ) * ∑ j : Fin m, ∑ f : Fin a → Fin D, star (a' j f) * a' j f := by
      calc ∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l
          ≤ ∑ j : Fin m, ∑ _l : Fin m, ∑ f : Fin a → Fin D, star (a' j f) * a' j f :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hnorm_z j l
        _ = (m : ℂ) * ∑ j : Fin m, ∑ f : Fin a → Fin D, star (a' j f) * a' j f := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ j : Fin m, ∑ l : Fin m, star (z l j) ⬝ᵥ z l j =
        ∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l := Finset.sum_comm
    have h3 : ∑ j : Fin m, ∑ l : Fin m, star (z l j) ⬝ᵥ (W *ᵥ z j l) = ptQuad W X := by
      rw [Finset.sum_comm, ← hptW]
    rw [h2, ← hptW, h3, hnormX]
    have hsum2 : (∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l) +
        (∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l) ≤
        2 * ((m : ℂ) * ∑ j : Fin m, ∑ f : Fin a → Fin D, star (a' j f) * a' j f) := by
      have := add_le_add h1 h1
      rwa [two_mul]
    have hadd := add_le_add_right hsum2 (ptQuad W X + ptQuad W X)
    have hre1 : (ptQuad W X + ptQuad W X) + ((∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l) +
        (∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l)) =
        (∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l) +
        (∑ j : Fin m, ∑ l : Fin m, star (z j l) ⬝ᵥ z j l) + ptQuad W X + ptQuad W X := by ring
    have hre2 : (ptQuad W X + ptQuad W X) +
        2 * ((m : ℂ) * ∑ j : Fin m, ∑ f : Fin a → Fin D, star (a' j f) * a' j f) =
        2 * ((m : ℂ) * ∑ j : Fin m, ∑ f : Fin a → Fin D, star (a' j f) * a' j f + ptQuad W X) :=
          by ring
    rwa [hre1, hre2] at hadd
  have h2le := hpos_sum.trans hsum_le
  rw [hptW_val] at h2le
  have hgoal : (2 : ℂ) * (((m : ℂ) - 1) * (∑ f, ∑ g, star (X f g) * X f g) + 2 * ptQuad P X) =
      2 * ((m : ℂ) * (∑ f, ∑ g, star (X f g) * X f g) +
        (2 * ptQuad P X - ∑ f, ∑ g, star (X f g) * X f g)) := by ring
  rw [← hgoal] at h2le
  have hre := (Complex.nonneg_iff.1 h2le)
  rw [Complex.nonneg_iff]
  constructor
  · have := hre.1; simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at this
    linarith
  · have := hre.2; simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero] at this
    linarith

/-- Marked partial-transpose quadratic form averaged over `σ ∈ S_s`:
at `P = 1` this is `markedNormSq`, and at `P = centralProj ν₀` this is `markedTransposedProj`. -/
@[expose] noncomputable def markedPtQuad {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (μ : Nat.Partition (s - k))
    (P : Matrix (Fin (s - k + (q - k)) → Fin D) (Fin (s - k + (q - k)) → Fin D) ℂ)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) : ℂ :=
  (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
    ptQuad P (fun fL gR => (centralProj (d := D) μ *ᵥ
      (fun fL' => contractK k hks hkq (permTensorMat (d := D) σ *ᵥ a) w fL' gR)) fL)

private theorem contractK_tensorAction_blockLeftAlg_eq {s q D : ℕ} (k : ℕ) (hks : k ≤
    s) (hkq : k ≤ q)
    (z : MonoidAlgebra ℂ (Perm (Fin (s - k)))) (v : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (fL : Fin (s - k) → Fin D) (gR : Fin (q - k) → Fin D) :
    contractK k hks hkq (tensorAction (d := D) (blockLeftAlg (Nat.sub_le s k) z) *ᵥ v) w fL gR =
      (tensorAction (d := D) z *ᵥ (fun fL' => contractK k hks hkq v w fL' gR)) fL := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [contractK]
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add, map_add, Matrix.add_mulVec, map_add, Matrix.add_mulVec, Pi.add_apply, ← h₁, ← h₂]
    simp only [contractK, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  | single τ r =>
    rw [blockLeftAlg_single, tensorAction_single, tensorAction_single, Matrix.smul_mulVec,
      Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, permTensorMat_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [contractK, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      permTensorMat_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc]; congr 1; congr 1
    have hcomp : joinTail hks fL c ∘ ⇑(blockPerm (Nat.sub_le s k) τ 1) =
      joinTail hks (fL ∘ ⇑τ) c := by
      funext i
      by_cases hi : i.val < s - k
      · have hi1 : i = blockEquiv (Nat.sub_le s k) (Sum.inl ⟨i.val, hi⟩) := by
            ext; simp [blockEquiv]
        simp only [Function.comp_apply]
        conv_lhs => rw [hi1, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        have hi2 : blockEquiv (Nat.sub_le s k) (Sum.inl (τ ⟨i.val, hi⟩)) = ⟨(τ ⟨i.val, hi⟩).val,
          by omega⟩ := by
          ext; simp [blockEquiv]
        rw [Perm.sumCongr_apply, Sum.map_inl, hi2, joinTail_apply_lt hks fL c _ (τ ⟨i.val,
            hi⟩).isLt,
          joinTail_apply_lt hks (fL ∘ ⇑τ) c i hi]; rfl
      · have hi1 : i = blockEquiv (Nat.sub_le s k) (Sum.inr ⟨i.val - (s - k), by omega⟩) := by
          ext; simp [blockEquiv]; omega
        simp only [Function.comp_apply]
        conv_lhs => rw [hi1, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rw [Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply, ← hi1,
          joinTail_apply_ge hks fL c i (by omega), joinTail_apply_ge hks (fL ∘ ⇑τ) c i (by omega)]
    rw [hcomp]

theorem markedNormSq_eq_markedPtQuad_one {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (μ : Nat.Partition (s - k)) (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) :
    markedNormSq k hks hkq μ a w = markedPtQuad k hks hkq μ 1 a w := by
  unfold markedNormSq markedPtQuad
  congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 := (ptQuad_one (fun fL gR => (centralProj (d := D) μ *ᵥ
    (fun fL' => contractK k hks hkq (permTensorMat (d := D) σ *ᵥ a) w fL' gR)) fL)).symm
  rw [← h1]
  refine Finset.sum_congr rfl fun fL _ => Finset.sum_congr rfl fun gR _ => ?_
  rw [contractK_tensorAction_blockLeftAlg_eq k hks hkq (centralIdempotent μ) (permTensorMat (d :=
    D) σ *ᵥ a) w fL gR]
  rfl

/-- Linear pullback map `L_k` from `(ℂ^{n+2})^{⊗ (s(n+1) + (n+2))}` to bipartite tensors on
`(Fin (s - k) → Fin (n + 2)) × (Fin (n + 2 - k) → Fin (n + 2))` satisfying
`pullbackL (prodT (dualTN a) w) = star (contractK k a w)`. -/
private noncomputable def pullbackL {s n : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ n + 2)
    (X : (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2)) → ℂ)
    (fL : Fin (s - k) → Fin (n + 2)) (gR : Fin (n + 2 - k) → Fin (n + 2)) : ℂ :=
  (((n + 1).factorial : ℂ) ^ s)⁻¹ *
    ∑ d : Fin k → Fin (n + 2), ∑ F : Fin (s * (n + 1)) → Fin (n + 2),
      star (PsiM (s := s) (n := n) F (joinTail hks fL d)) * X (Fin.addCases F (joinHead hkq d gR))

private theorem pullbackL_prodT_dualTN {s n : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (fL : Fin (s - k) → Fin (n + 2)) (gR : Fin (n + 2 - k) → Fin (n + 2)) :
    pullbackL k hks hkq (prodT (dualTN a) w) fL gR = star (contractK k hks hkq a w fL gR) := by
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hdual : dualTN a = PsiM (s := s) (n := n) *ᵥ star a := by
    funext F; simp only [dualTN, dualT, PsiM, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hinv : ∀ b : Fin s → Fin (n + 2),
      c⁻¹ * ∑ F : Fin (s * (n + 1)) → Fin (n + 2), star (PsiM (s := s) (n := n) F b) * dualTN a F =
        star (a b) := by
    intro b
    have h1 : (PsiM (s := s) (n := n))ᴴ *ᵥ dualTN a = c • star a := by
      rw [hdual, Matrix.mulVec_mulVec, PsiM_conjTranspose_mul_PsiM_eq, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have h2 := congrFun h1 b
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply] at h2
    rw [h2, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  unfold pullbackL contractK
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hprod : ∀ F : Fin (s * (n + 1)) → Fin (n + 2),
      prodT (dualTN a) w (Fin.addCases F (joinHead hkq d gR)) = dualTN a F *
        w (joinHead hkq d gR) := by
    intro F
    have h1 : Fin.addCases F (joinHead hkq d gR) ∘ Fin.castAdd (n + 2) = F :=
      funext fun i => by simp
    have h2 : Fin.addCases F (joinHead hkq d gR) ∘ Fin.natAdd (s * (n + 1)) = joinHead hkq d gR :=
      funext fun j => by simp
    simp only [prodT, h1, h2]
  simp_rw [hprod]
  rw [show c⁻¹ * ∑ F, star (PsiM F (joinTail hks fL d)) * (dualTN a F * w (joinHead hkq d gR)) =
      (c⁻¹ * ∑ F, star (PsiM F (joinTail hks fL d)) * dualTN a F) * w (joinHead hkq d gR) by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun F _ => by ring,
    hinv, star_mul', star_star]

private theorem permTensorMat_blockPerm_blkPerm_prodT {s n : ℕ} (σ : Perm (Fin s))
    (a : (Fin s → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) :
    permTensorMat (d := n + 2) (blockPerm (Nat.le_add_right (s * (n + 1)) (n + 2)) (blkPerm (n :=
      n) σ) 1) *ᵥ
        prodT (dualTN a) w =
      prodT (dualTN (permTensorMat (d := n + 2) σ *ᵥ a)) w := by
  have hdual_perm : permTensorMat (d := n + 2) (blkPerm (n := n) σ) *ᵥ dualTN a =
      dualTN (permTensorMat (d := n + 2) σ *ᵥ a) := by
    have h1 : dualTN a = PsiM (s := s) (n := n) *ᵥ star a := by
      funext F; simp only [dualTN, dualT, PsiM, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h2 : dualTN (permTensorMat (d := n + 2) σ *ᵥ a) =
        PsiM (s := s) (n := n) *ᵥ star (permTensorMat (d := n + 2) σ *ᵥ a) := by
      funext F; simp only [dualTN, dualT, PsiM, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hPsi := tensorAction_blkAlg_mul_PsiM (s := s) (n := n) (MonoidAlgebra.single σ (1 : ℂ))
    have hblk : blkAlg (n := n) (MonoidAlgebra.single σ (1 : ℂ)) =
        MonoidAlgebra.single (blkPerm (n := n) σ) (1 : ℂ) := by simp [blkAlg, blkHom]
    rw [hblk, tensorAction_single, tensorAction_single, one_smul, one_smul] at hPsi
    have hstar : star (permTensorMat (d := n + 2) σ *ᵥ a) =
        permTensorMat (d := n + 2) σ *ᵥ star a := by
      funext b; simp [Matrix.mulVec, dotProduct, permTensorMat_apply]
    rw [h1, h2, hstar, Matrix.mulVec_mulVec, hPsi, ← Matrix.mulVec_mulVec]
  funext f
  simp only [Matrix.mulVec, dotProduct, permTensorMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, prodT]
  have hL : (f ∘ ⇑(blockPerm (Nat.le_add_right (s * (n + 1)) (n + 2)) (blkPerm (n := n) σ) 1)) ∘
      Fin.castAdd (n + 2) = (f ∘ Fin.castAdd (n + 2)) ∘ ⇑(blkPerm (n := n) σ) := by
    funext i
    have hi : Fin.castAdd (n + 2) i = blockEquiv (Nat.le_add_right (s * (n + 1)) (n +
      2)) (Sum.inl i) := by
      ext; simp [blockEquiv]
    simp only [Function.comp_apply]
    conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp [blockEquiv]
  have hR : (f ∘ ⇑(blockPerm (Nat.le_add_right (s * (n + 1)) (n + 2)) (blkPerm (n := n) σ) 1)) ∘
      Fin.natAdd (s * (n + 1)) = f ∘ Fin.natAdd (s * (n + 1)) := by
    funext j
    have hj : Fin.natAdd (s * (n + 1)) j =
        blockEquiv (Nat.le_add_right (s * (n + 1)) (n + 2))
          (Sum.inr ((finCongr (Nat.add_sub_cancel_left _ _)).symm j)) := by
      ext; simp [blockEquiv]
    simp only [Function.comp_apply]
    conv_lhs => rw [hj, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg f (Fin.ext (by simp [blockEquiv]))
  rw [hL, hR]
  have hval := congrFun hdual_perm (f ∘ Fin.castAdd (n + 2))
  simp only [Matrix.mulVec, dotProduct, permTensorMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
  rw [hval]

open scoped Classical in
private theorem pullback_unitary_sum :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (k : ℕ),
    ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ n + 2),
    ∀ (U : ↥(unitaryGroup (Fin (n + 2)) ℂ)),
    ∀ (X : (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2)) → ℂ),
    ∀ (fL : Fin (s - k) → Fin (n + 2)),
    ∀ (gR : Fin (n + 2 - k) → Fin (n + 2)),
    let Um : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := U
    ∀ (_hU_orth : ∀ d' d'' : Fin k → Fin (n + 2),
          ∑ d : Fin k → Fin (n + 2),
            tensorMat (fun _ : Fin k => Um.map (starRingEnd ℂ)) d d' *
              tensorMat (fun _ : Fin k => Um) d d'' =
            if d' = d'' then 1 else 0),
    ∀ (_hF_step : ∀ (d : Fin k → Fin (n + 2)) (F' : Fin (s * (n + 1)) → Fin (n + 2)),
          ∑ F : Fin (s * (n + 1)) → Fin (n + 2),
            star (PsiM (s := s) (n := n) F (joinTail hks fL d)) *
              tensorMat (fun _ : Fin (s * (n + 1)) => Um) F F' =
          (Um.det ^ s) * ∑ fL' : Fin (s - k) → Fin (n + 2), ∑ d' : Fin k → Fin (n + 2),
            tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) fL fL' *
              tensorMat (fun _ : Fin k => Um.map (starRingEnd ℂ)) d d' *
              star (PsiM (s := s) (n := n) F' (joinTail hks fL' d'))),
    ∑ d : Fin k → Fin (n + 2), ∑ F : Fin (s * (n + 1)) → Fin (n + 2),
      star (PsiM (s := s) (n := n) F (joinTail hks fL d)) *
        (∑ F' : Fin (s * (n + 1)) → Fin (n + 2), ∑ d'' : Fin k → Fin (n + 2),
          ∑ gR' : Fin (n + 2 - k) → Fin (n + 2),
            tensorMat (fun _ : Fin (s * (n + 1)) => Um) F F' *
              tensorMat (fun _ : Fin k => Um) d d'' *
              tensorMat (fun _ : Fin (n + 2 - k) => Um) gR gR' *
              X (Fin.addCases F' (joinHead hkq d'' gR'))) =
    (Um.det ^ s) * ∑ fL' : Fin (s - k) → Fin (n + 2), ∑ gR' : Fin (n + 2 - k) → Fin (n + 2),
      tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) fL fL' *
        tensorMat (fun _ : Fin (n + 2 - k) => Um) gR gR' *
        (∑ d' : Fin k → Fin (n + 2), ∑ F' : Fin (s * (n + 1)) → Fin (n + 2),
          star (PsiM (s := s) (n := n) F' (joinTail hks fL' d')) *
            X (Fin.addCases F' (joinHead hkq d' gR'))) := by
  classical
  intro s n k hks hkq U X fL gR Um hU_orth hF_step
  calc ∑ d, ∑ F, star (PsiM F (joinTail hks fL d)) *
          (∑ F', ∑ d'', ∑ gR',
            tensorMat (fun _ => Um) F F' * tensorMat (fun _ => Um) d d'' *
              tensorMat (fun _ => Um) gR gR' * X (Fin.addCases F' (joinHead hkq d'' gR')))
      = ∑ d, ∑ F', ∑ d'', ∑ gR',
          (∑ F, star (PsiM F (joinTail hks fL d)) * tensorMat (fun _ => Um) F F') *
            (tensorMat (fun _ => Um) d d'' * tensorMat (fun _ => Um) gR gR' *
              X (Fin.addCases F' (joinHead hkq d'' gR'))) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun F' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun gR' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun F _ => by ring
    _ = ∑ d, ∑ F', ∑ d'', ∑ gR',
          ((Um.det ^ s) * ∑ fL', ∑ d',
            tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
              tensorMat (fun _ => Um.map (starRingEnd ℂ)) d d' *
              star (PsiM F' (joinTail hks fL' d'))) *
            (tensorMat (fun _ => Um) d d'' * tensorMat (fun _ => Um) gR gR' *
              X (Fin.addCases F' (joinHead hkq d'' gR'))) := by
        simp_rw [hF_step]
    _ = (Um.det ^ s) * ∑ fL', ∑ gR', ∑ d', ∑ d'', ∑ F',
          (∑ d, tensorMat (fun _ => Um.map (starRingEnd ℂ)) d d' *
            tensorMat (fun _ => Um) d d'') *
            (tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
              tensorMat (fun _ => Um) gR gR' *
              (star (PsiM F' (joinTail hks fL' d')) * X (Fin.addCases F'
                (joinHead hkq d'' gR')))) := by
        -- Reindex via product types
        let T := fun d F' d'' gR' fL' d' =>
          tensorMat (fun _ : Fin k => Um.map (starRingEnd ℂ)) d d' *
            tensorMat (fun _ : Fin k => Um) d d'' *
            (tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) fL fL' *
              tensorMat (fun _ : Fin (n + 2 - k) => Um) gR gR' *
              (star (PsiM F' (joinTail hks fL' d')) * X (Fin.addCases F' (joinHead hkq d'' gR'))))
        have hL : ∀ d F' d'' gR',
            ((Um.det ^ s) * ∑ fL', ∑ d',
              tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
                tensorMat (fun _ => Um.map (starRingEnd ℂ)) d d' *
                star (PsiM F' (joinTail hks fL' d'))) *
              (tensorMat (fun _ => Um) d d'' * tensorMat (fun _ => Um) gR gR' *
                X (Fin.addCases F' (joinHead hkq d'' gR'))) =
            (Um.det ^ s) * ∑ fL', ∑ d', T d F' d'' gR' fL' d' := fun d F' d'' gR' => by
          rw [mul_assoc]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun fL' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d' _ => by simp only [T]; ring
        simp_rw [hL]
        conv_lhs => simp only [← Finset.mul_sum]
        congr 1
        have hR : ∀ fL' gR' d' d'' F',
            (∑ d, tensorMat (fun _ => Um.map (starRingEnd ℂ)) d d' *
              tensorMat (fun _ => Um) d d'') *
              (tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
                tensorMat (fun _ => Um) gR gR' *
                (star (PsiM F' (joinTail hks fL' d')) *
                  X (Fin.addCases F' (joinHead hkq d'' gR')))) =
            ∑ d, T d F' d'' gR' fL' d' := fun fL' gR' d' d'' F' => by
          rw [Finset.sum_mul]
        have hR_all :
            ∑ fL', ∑ gR', ∑ d', ∑ d'', ∑ F',
              (∑ d, tensorMat (fun _ => Um.map (starRingEnd ℂ)) d d' *
                tensorMat (fun _ => Um) d d'') *
                (tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
                  tensorMat (fun _ => Um) gR gR' *
                  (star (PsiM F' (joinTail hks fL' d')) *
                    X (Fin.addCases F' (joinHead hkq d'' gR')))) =
            ∑ fL', ∑ gR', ∑ d', ∑ d'', ∑ F', ∑ d, T d F' d'' gR' fL' d' :=
          Finset.sum_congr rfl fun fL' _ => Finset.sum_congr rfl fun gR' _ =>
            Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun d'' _ =>
              Finset.sum_congr rfl fun F' _ => hR fL' gR' d' d'' F'
        rw [hR_all]
        let A := ((Fin k → Fin (n + 2)) × (Fin (s * (n + 1)) → Fin (n + 2))) ×
                 ((Fin k → Fin (n + 2)) × (Fin (n + 2 - k) → Fin (n + 2)))
        let B := (Fin (s - k) → Fin (n + 2)) × (Fin k → Fin (n + 2))
        calc ∑ d, ∑ F', ∑ d'', ∑ gR', ∑ fL', ∑ d', T d F' d'' gR' fL' d'
            = ∑ p : A, ∑ q : B, T p.1.1 p.1.2 p.2.1 p.2.2 q.1 q.2 := by
              simp only [A, B, Fintype.sum_prod_type]
          _ = ∑ q : B, ∑ p : A, T p.1.1 p.1.2 p.2.1 p.2.2 q.1 q.2 := Finset.sum_comm
          _ = ∑ fL', ∑ d', ∑ d, ∑ F', ∑ d'', ∑ gR', T d F' d'' gR' fL' d' := by
              simp only [A, B, Fintype.sum_prod_type]
          _ = ∑ fL', ∑ gR', ∑ d', ∑ d'', ∑ F', ∑ d, T d F' d'' gR' fL' d' := by
              refine Finset.sum_congr rfl fun fL' _ => ?_
              let C1 := (Fin k → Fin (n + 2)) × (Fin (s * (n + 1)) → Fin (n + 2))
              let C2 := (Fin k → Fin (n + 2)) × (Fin (n + 2 - k) → Fin (n + 2))
              calc ∑ d', ∑ d, ∑ F', ∑ d'', ∑ gR', T d F' d'' gR' fL' d'
                  = ∑ d', ∑ p : C1, ∑ q : C2, T p.1 p.2 q.1 q.2 fL' d' := by
                    simp only [C1, C2, Fintype.sum_prod_type]
                _ = ∑ d', ∑ q : C2, ∑ p : C1, T p.1 p.2 q.1 q.2 fL' d' := by
                    refine Finset.sum_congr rfl fun d' _ => Finset.sum_comm
                _ = ∑ d', ∑ d'', ∑ gR', ∑ d, ∑ F', T d F' d'' gR' fL' d' := by
                    simp only [C1, C2, Fintype.sum_prod_type]
                _ = ∑ gR', ∑ d', ∑ d'', ∑ F', ∑ d, T d F' d'' gR' fL' d' := by
                    conv_lhs =>
                      arg 2; ext d'; arg 2; ext d''; arg 2; ext gR'
                      rw [Finset.sum_comm]
                    conv_lhs => arg 2; ext d'; rw [Finset.sum_comm]
                    rw [Finset.sum_comm]
    _ = (Um.det ^ s) * ∑ fL', ∑ gR',
          tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
            tensorMat (fun _ => Um) gR gR' *
            (∑ d', ∑ F', star (PsiM F' (joinTail hks fL' d')) *
              X (Fin.addCases F' (joinHead hkq d' gR'))) := by
        congr 1
        refine Finset.sum_congr rfl fun fL' _ => Finset.sum_congr rfl fun gR' _ => ?_
        simp_rw [hU_orth]
        have hcollapse : ∀ d',
            ∑ d'', ∑ F', (if d' = d'' then (1 : ℂ) else 0) *
              (tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
                tensorMat (fun _ => Um) gR gR' *
                (star (PsiM F' (joinTail hks fL' d')) *
                  X (Fin.addCases F' (joinHead hkq d'' gR')))) =
            tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
              tensorMat (fun _ => Um) gR gR' *
              ∑ F', star (PsiM F' (joinTail hks fL' d')) *
                X (Fin.addCases F' (joinHead hkq d' gR')) := by
          intro d'
          rw [Finset.sum_eq_single d']
          · simp only [↓reduceIte, one_mul, Finset.mul_sum]
          · intro d'' _ hne; simp [Ne.symm hne]
          · simp
        simp_rw [hcollapse, ← Finset.mul_sum]

private theorem pullbackL_tensorMat_unitary {s n : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ n + 2)
    (U : Matrix.unitaryGroup (Fin (n + 2)) ℂ)
    (X : (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2)) → ℂ)
    (fL : Fin (s - k) → Fin (n + 2)) (gR : Fin (n + 2 - k) → Fin (n + 2)) :
    let Um : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := U
    pullbackL k hks hkq (tensorMat (fun _ : Fin (s * (n + 1) + (n + 2)) => Um) *ᵥ X) fL gR =
      (Um.det ^ s) * ∑ fL' : Fin (s - k) → Fin (n + 2), ∑ gR' : Fin (n + 2 - k) → Fin (n + 2),
        tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) fL fL' *
          tensorMat (fun _ : Fin (n + 2 - k) => Um) gR gR' *
          pullbackL k hks hkq X fL' gR' := by
  intro Um
  -- Apply `tensorMat_mul_PsiM_of_unitary` to the inverse and take adjoints.
  have hPsi_adj : (PsiM (s := s) (n := n))ᴴ * tensorMat (fun _ : Fin (s * (n + 1)) => Um) =
      (Um.det ^ s) • (tensorMat (fun _ : Fin s => Um.map (starRingEnd ℂ)) * (PsiM (s := s) (n :=
        n))ᴴ) := by
    have hinv := congrArg Matrix.conjTranspose (tensorMat_mul_PsiM_of_unitary (s := s) (n := n) U⁻¹)
    have hUm_inv : ((U⁻¹ : Matrix.unitaryGroup (Fin (n + 2)) ℂ) : Matrix (Fin (n + 2)) (Fin (n +
      2)) ℂ) = Umᴴ := by
      change star Um = Umᴴ; exact Matrix.star_eq_conjTranspose Um
    have hdet_inv : star (Umᴴ.det ^ s) = Um.det ^ s := by
      rw [star_pow, Matrix.det_conjTranspose, Complex.star_def, starRingEnd_self_apply]
    have hmap_h : (Umᴴ.map (starRingEnd ℂ))ᴴ = Um.map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    simp only [hUm_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      ← tensorMat_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hdet_inv, hmap_h] at hinv
    exact hinv
  have hU_orth : ∀ d' d'' : Fin k → Fin (n + 2),
      ∑ d : Fin k → Fin (n + 2),
        tensorMat (fun _ : Fin k => Um.map (starRingEnd ℂ)) d d' *
          tensorMat (fun _ : Fin k => Um) d d'' =
        if d' = d'' then 1 else 0 := by
    intro d' d''
    have hUU : Umᴴ * Um = 1 := by
      have := U.property.1; rwa [Matrix.star_eq_conjTranspose] at this
    have h1 : (tensorMat (fun _ : Fin k => Um))ᴴ * tensorMat (fun _ : Fin k => Um) = 1 := by
      rw [← tensorMat_conjTranspose, tensorMat_mul]
      have : (fun _ : Fin k => Umᴴ * Um) = fun _ => (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) := by
        funext _; exact hUU
      rw [this, tensorMat_one]
    have h2 := congrFun (congrFun h1 d') d''
    rw [Matrix.mul_apply, Matrix.one_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Matrix.conjTranspose_apply, tensorMat, star_prod, Matrix.map_apply, Complex.star_def]
  have htm_joinTail : ∀ (a1 a2 : Fin (s - k) → Fin (n + 2)) (d1 d2 : Fin k → Fin (n + 2)),
      tensorMat (fun _ : Fin s => Um.map (starRingEnd ℂ)) (joinTail hks a1 d1)
        (joinTail hks a2 d2) =
        tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) a1 a2 *
          tensorMat (fun _ : Fin k => Um.map (starRingEnd ℂ)) d1 d2 := by
    intro a1 a2 d1 d2
    unfold tensorMat
    let e : Fin (s - k) ⊕ Fin k ≃ Fin s :=
      (Equiv.sumCongr (Equiv.refl _) (finCongr (Nat.sub_sub_self hks)).symm).trans
        (blockEquiv (Nat.sub_le s k))
    rw [← Fintype.prod_equiv e (fun x => (Um.map (starRingEnd ℂ)) (joinTail hks a1 d1 (e x))
        (joinTail hks a2 d2 (e x))) _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [e, joinTail, joinFin]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [e, joinTail, joinFin]
  have htm_joinHead : ∀ (d1 d2 : Fin k → Fin (n + 2)) (b1 b2 : Fin (n + 2 - k) → Fin (n + 2)),
      tensorMat (fun _ : Fin (n + 2) => Um) (joinHead hkq d1 b1) (joinHead hkq d2 b2) =
        tensorMat (fun _ : Fin k => Um) d1 d2 * tensorMat (fun _ : Fin (n +
          2 - k) => Um) b1 b2 := by
    intro d1 d2 b1 b2
    unfold tensorMat
    rw [← Fintype.prod_equiv (blockEquiv hkq) (fun x => Um (joinHead hkq d1 b1 (blockEquiv hkq x))
        (joinHead hkq d2 b2 (blockEquiv hkq x))) _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_; simp [joinHead, joinFin]
    · refine Finset.prod_congr rfl fun j _ => ?_; simp [joinHead, joinFin]
  unfold pullbackL
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  -- Expand `(tensorMat U *ᵥ X) (Fin.addCases F (joinHead d gR))`
  have hUX : ∀ (F : Fin (s * (n + 1)) → Fin (n + 2)) (d : Fin k → Fin (n + 2)),
      (tensorMat (fun _ : Fin (s * (n + 1) + (n + 2)) => Um) *ᵥ X) (Fin.addCases F
        (joinHead hkq d gR)) =
        ∑ F' : Fin (s * (n + 1)) → Fin (n + 2), ∑ d'' : Fin k → Fin (n + 2), ∑ gR' : Fin (n +
          2 - k) → Fin (n + 2),
          tensorMat (fun _ : Fin (s * (n + 1)) => Um) F F' *
            tensorMat (fun _ : Fin k => Um) d d'' *
            tensorMat (fun _ : Fin (n + 2 - k) => Um) gR gR' *
            X (Fin.addCases F' (joinHead hkq d'' gR')) := by
    intro F d
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_addCases]
    refine Finset.sum_congr rfl fun F' _ => ?_
    rw [sum_fin_eq_sum_joinHead hkq]
    refine Finset.sum_congr rfl fun d'' _ => Finset.sum_congr rfl fun gR' _ => ?_
    have hsplit : tensorMat (fun _ : Fin (s * (n + 1) + (n + 2)) => Um)
          (Fin.addCases F (joinHead hkq d gR)) (Fin.addCases F' (joinHead hkq d'' gR')) =
        tensorMat (fun _ : Fin (s * (n + 1)) => Um) F F' *
          tensorMat (fun _ : Fin (n + 2) => Um) (joinHead hkq d gR) (joinHead hkq d'' gR') := by
      simp only [tensorMat, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]
    rw [hsplit, htm_joinHead]; ring
  simp_rw [hUX]
  -- Contract `F` using `hPsi_adj`
  have hF_step : ∀ (d : Fin k → Fin (n + 2)) (F' : Fin (s * (n + 1)) → Fin (n + 2)),
      ∑ F : Fin (s * (n + 1)) → Fin (n + 2),
        star (PsiM (s := s) (n := n) F (joinTail hks fL d)) *
          tensorMat (fun _ : Fin (s * (n + 1)) => Um) F F' =
      (Um.det ^ s) * ∑ fL' : Fin (s - k) → Fin (n + 2), ∑ d' : Fin k → Fin (n + 2),
        tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) fL fL' *
          tensorMat (fun _ : Fin k => Um.map (starRingEnd ℂ)) d d' *
          star (PsiM (s := s) (n := n) F' (joinTail hks fL' d')) := by
    intro d F'
    have hent := congrFun (congrFun hPsi_adj (joinTail hks fL d)) F'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] at hent
    rw [hent, sum_fin_eq_sum_joinTail hks]
    congr 1
    refine Finset.sum_congr rfl fun fL' _ => Finset.sum_congr rfl fun d' _ => ?_
    rw [htm_joinTail]
  have hL1 : ∑ d : Fin k → Fin (n + 2), ∑ F : Fin (s * (n + 1)) → Fin (n + 2),
        star (PsiM (s := s) (n := n) F (joinTail hks fL d)) *
          (∑ F' : Fin (s * (n + 1)) → Fin (n + 2), ∑ d'' : Fin k → Fin (n + 2),
            ∑ gR' : Fin (n + 2 - k) → Fin (n + 2),
              tensorMat (fun _ : Fin (s * (n + 1)) => Um) F F' *
                tensorMat (fun _ : Fin k => Um) d d'' *
                tensorMat (fun _ : Fin (n + 2 - k) => Um) gR gR' *
                X (Fin.addCases F' (joinHead hkq d'' gR'))) =
      (Um.det ^ s) * ∑ fL' : Fin (s - k) → Fin (n + 2), ∑ gR' : Fin (n + 2 - k) → Fin (n + 2),
        tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) fL fL' *
          tensorMat (fun _ : Fin (n + 2 - k) => Um) gR gR' *
          (∑ d' : Fin k → Fin (n + 2), ∑ F' : Fin (s * (n + 1)) → Fin (n + 2),
            star (PsiM (s := s) (n := n) F' (joinTail hks fL' d')) *
              X (Fin.addCases F' (joinHead hkq d' gR'))) :=
    @pullback_unitary_sum s n k hks hkq U X fL gR hU_orth hF_step
  rw [hL1, ← mul_assoc, mul_comm c⁻¹, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun fL' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun gR' _ => by ring

open scoped Classical in
private theorem marked_pullback_phi_eq :
    ∀ {n : ℕ},
    ∀ {s : ℕ},
    ∀ (k : ℕ),
    ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ n + 2),
    ∀ (μ : (s - k).Partition),
    let N := s * (n + 1) + (n + 2)
    let K : (Fin (s - k) → Fin (n + 2)) → (Fin (n + 2 - k) → Fin (n + 2)) → (Fin N → Fin (n +
      2)) → ℂ :=
        fun fL gR z =>
          (((n + 1).factorial : ℂ) ^ s)⁻¹ *
            ∑ fL' : Fin (s - k) → Fin (n + 2), centralProj (d := n + 2) μ fL fL' *
              ∑ d : Fin k → Fin (n + 2),
                if z ∘ Fin.natAdd (s * (n + 1)) = joinHead hkq d gR then
                  star (PsiM (s := s) (n := n) (z ∘ Fin.castAdd (n + 2)) (joinTail hks fL' d))
                else 0
    ∀ (X : (Fin N → Fin (n + 2)) → ℂ) fL gR,
    (centralProj (d := n + 2) μ *ᵥ (fun fL' => pullbackL k hks hkq X fL' gR)) fL =
      ∑ z : Fin N → Fin (n + 2), K fL gR z * X z := by
  classical
  intro n s k hks hkq μ N K X fL gR
  simp only [Matrix.mulVec, dotProduct, pullbackL, K]
  rw [sum_fin_addCases]
  have hR : ∑ F : Fin (s * (n + 1)) → Fin (n + 2), ∑ g : Fin (n + 2) → Fin (n + 2),
        ((((n + 1).factorial : ℂ) ^ s)⁻¹ *
          ∑ fL' : Fin (s - k) → Fin (n + 2), centralProj (d := n + 2) μ fL fL' *
            ∑ d : Fin k → Fin (n + 2),
              if (Fin.addCases F g ∘ Fin.natAdd (s * (n + 1))) = joinHead hkq d gR then
                star (PsiM (Fin.addCases F g ∘ Fin.castAdd (n + 2)) (joinTail hks fL' d))
              else 0) * X (Fin.addCases F g) =
      ∑ fL' : Fin (s - k) → Fin (n + 2), centralProj (d := n + 2) μ fL fL' *
        ((((n + 1).factorial : ℂ) ^ s)⁻¹ *
          ∑ d : Fin k → Fin (n + 2), ∑ F : Fin (s * (n + 1)) → Fin (n + 2),
            star (PsiM F (joinTail hks fL' d)) * X (Fin.addCases F (joinHead hkq d gR))) := by
    have hcomp : ∀ (F : Fin (s * (n + 1)) → Fin (n + 2)) (g : Fin (n + 2) → Fin (n + 2)),
        Fin.addCases F g ∘ Fin.castAdd (n + 2) = F ∧
        Fin.addCases F g ∘ Fin.natAdd (s * (n + 1)) = g := fun F g =>
      ⟨funext fun i => by simp, funext fun j => by simp⟩
    have h1 : ∀ F : Fin (s * (n + 1)) → Fin (n + 2),
        ∑ g : Fin (n + 2) → Fin (n + 2),
          ((((n + 1).factorial : ℂ) ^ s)⁻¹ *
            ∑ fL', centralProj (d := n + 2) μ fL fL' *
              ∑ d, if g = joinHead hkq d gR then star (PsiM F (joinTail hks fL' d)) else 0) *
            X (Fin.addCases F g) =
        ∑ fL', ∑ d, centralProj (d := n + 2) μ fL fL' * ((((n + 1).factorial : ℂ) ^ s)⁻¹ *
          (star (PsiM F (joinTail hks fL' d)) * X (Fin.addCases F (joinHead hkq d gR)))) := by
      intro F
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun fL' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single (joinHead hkq d gR)]
      · simp only [↓reduceIte]; ring
      · intro g _ hne; simp [hne]
      · simp
    have h2 : ∀ F g,
        ((((n + 1).factorial : ℂ) ^ s)⁻¹ *
          ∑ fL', centralProj (d := n + 2) μ fL fL' *
            ∑ d, if (Fin.addCases F g ∘ Fin.natAdd (s * (n + 1))) = joinHead hkq d gR then
              star (PsiM (Fin.addCases F g ∘ Fin.castAdd (n + 2)) (joinTail hks fL' d)) else 0) *
          X (Fin.addCases F g) =
        ((((n + 1).factorial : ℂ) ^ s)⁻¹ *
          ∑ fL', centralProj (d := n + 2) μ fL fL' *
            ∑ d, if g = joinHead hkq d gR then star (PsiM F (joinTail hks fL' d)) else 0) *
          X (Fin.addCases F g) := fun F g => by rw [(hcomp F g).1, (hcomp F g).2]
    simp_rw [h2, h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun fL' _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  exact hR.symm

open scoped Classical in
private theorem marked_operator_commutes_with_unitary :
    ∀ {n : ℕ},
    ∀ {s : ℕ},
    ∀ (k : ℕ),
    ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ n + 2),
    ∀ (μ : (s - k).Partition),
    ∀ (P : Matrix (Fin (s - k + (n + 2 - k)) → Fin (n + 2)) (Fin (s - k + (n + 2 - k)) → Fin (n +
      2)) ℂ),
    ∀ (_hPcomm : ∀ (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ), (tensorMat fun _x ↦ M) * P = P *
      tensorMat fun _x ↦ M),
    let N := s * (n + 1) + (n + 2)
    let K : (Fin (s - k) → Fin (n + 2)) → (Fin (n + 2 - k) → Fin (n + 2)) → (Fin N → Fin (n +
      2)) → ℂ :=
        fun fL gR z =>
          (((n + 1).factorial : ℂ) ^ s)⁻¹ *
            ∑ fL' : Fin (s - k) → Fin (n + 2), centralProj (d := n + 2) μ fL fL' *
              ∑ d : Fin k → Fin (n + 2),
                if z ∘ Fin.natAdd (s * (n + 1)) = joinHead hkq d gR then
                  star (PsiM (s := s) (n := n) (z ∘ Fin.castAdd (n + 2)) (joinTail hks fL' d))
                else 0
    let Q0 : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := Matrix.of fun z1 z2 =>
        ∑ f1 : Fin (s - k) → Fin (n + 2), ∑ f2 : Fin (s - k) → Fin (n + 2),
          ∑ g1 : Fin (n + 2 - k) → Fin (n + 2), ∑ g2 : Fin (n + 2 - k) → Fin (n + 2),
            star (K f1 g2 z1) * K f2 g1 z2 * P (Fin.addCases f1 g1) (Fin.addCases f2 g2)
    ∀ (_hQ0_quad : ∀ X : (Fin N → Fin (n + 2)) → ℂ,
          star X ⬝ᵥ (Q0 *ᵥ X) =
            ptQuad P (fun fL gR => (centralProj (d := n +
              2) μ *ᵥ (fun fL' => pullbackL k hks hkq X fL' gR)) fL)),
    ∀ U : Matrix.unitaryGroup (Fin (n + 2)) ℂ,
    tensorMat (fun _ : Fin N => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) * Q0 =
      Q0 * tensorMat (fun _ : Fin N => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) := by
  classical
  intro n s k hks hkq μ P hPcomm N K Q0 hQ0_quad U
  set Um : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
  set TU := tensorMat (fun _ : Fin N => Um)
  have hTU_unit : TUᴴ * TU = 1 := by
    rw [← tensorMat_conjTranspose, tensorMat_mul]
    have hUU : Umᴴ * Um = 1 := by have := U.property.1; rwa [Matrix.star_eq_conjTranspose] at this
    have : (fun _ : Fin N => Umᴴ * Um) = fun _ => (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) := by
      funext _; exact hUU
    rw [this, tensorMat_one]
  have hTU_quad : ∀ X : (Fin N → Fin (n + 2)) → ℂ,
      star X ⬝ᵥ ((TUᴴ * Q0 * TU) *ᵥ X) = star X ⬝ᵥ (Q0 *ᵥ X) := by
    intro X
    have hL : star X ⬝ᵥ ((TUᴴ * Q0 * TU) *ᵥ X) = star (TU *ᵥ X) ⬝ᵥ (Q0 *ᵥ (TU *ᵥ X)) := by
      symm
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [hL, hQ0_quad (TU *ᵥ X), hQ0_quad X]
    -- The central projector commutes with the tensor power of the conjugate unitary.
    have hPhiU : ∀ fL gR,
        (centralProj (d := n + 2) μ *ᵥ (fun fL' => pullbackL k hks hkq (TU *ᵥ X) fL' gR)) fL =
        (Um.det ^ s) * ∑ fL' : Fin (s - k) → Fin (n + 2), ∑ gR' : Fin (n + 2 - k) → Fin (n + 2),
          tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) fL fL' *
            tensorMat (fun _ : Fin (n + 2 - k) => Um) gR gR' *
            (centralProj (d := n + 2) μ *ᵥ (fun fL'' => pullbackL k hks hkq X fL'' gR')) fL' := by
      intro fL gR
      have hcomm_μ : centralProj (d := n + 2) μ *
            tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) =
          tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ)) *
            centralProj (d := n + 2) μ :=
        tensorAction_mul_tensorMat _ _
      calc (centralProj (d := n + 2) μ *ᵥ (fun fL' => pullbackL k hks hkq (TU *ᵥ X) fL' gR)) fL
          = ∑ fL1, centralProj (d := n + 2) μ fL fL1 *
              ((Um.det ^ s) * ∑ fL2, ∑ gR',
                tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL1 fL2 *
                  tensorMat (fun _ => Um) gR gR' * pullbackL k hks hkq X fL2 gR') := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun fL1 _ => ?_
            rw [pullbackL_tensorMat_unitary k hks hkq U X fL1 gR]
        _ = (Um.det ^ s) * ∑ fL2, ∑ gR',
              (((centralProj (d := n + 2) μ *
                tensorMat (fun _ : Fin (s - k) => Um.map (starRingEnd ℂ))) :
                  Matrix (Fin (s - k) → Fin (n + 2)) (Fin (s - k) → Fin (n + 2)) ℂ) fL fL2) *
                tensorMat (fun _ => Um) gR gR' *
                pullbackL k hks hkq X fL2 gR' := by
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun fL2 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun gR' _ => ?_
            refine Finset.sum_congr rfl fun fL1 _ => by ring
        _ = (Um.det ^ s) * ∑ fL', ∑ gR',
              tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' *
                tensorMat (fun _ => Um) gR gR' *
                (centralProj (d := n + 2) μ *ᵥ (fun fL'' => pullbackL k hks hkq X fL'' gR'))
                  fL' := by
            rw [hcomm_μ]
            congr 1
            simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext gR'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun fL' _ => Finset.sum_congr rfl fun gR' _ =>
              Finset.sum_congr rfl fun fL2 _ => by ring
    have hdet_norm : star (Um.det ^ s) * (Um.det ^ s) = 1 := by
      rw [star_pow, ← mul_pow]
      have h1 : star Um.det * Um.det = 1 := by
        rw [← Matrix.det_conjTranspose, ← Matrix.det_mul]
        have hUU : Umᴴ * Um = 1 := by
          have := U.property.1; rwa [Matrix.star_eq_conjTranspose] at this
        rw [hUU, Matrix.det_one]
      rw [h1, one_pow]
    have hpt_sc : ∀ (c0 : ℂ) (Y : (Fin (s - k) → Fin (n + 2)) → (Fin (n + 2 - k) → Fin (n +
      2)) → ℂ),
        ptQuad P (fun fL gR => c0 * Y fL gR) = (star c0 * c0) * ptQuad P Y := fun c0 Y => by
      unfold ptQuad; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
        Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => by rw [star_mul']; ring
    have hfn : (fun fL gR => (centralProj (d := n + 2) μ *ᵥ (fun fL' => pullbackL k hks hkq
      (TU *ᵥ X) fL' gR)) fL) =
        fun fL gR => (Um.det ^ s) * ∑ fL', ∑ gR',
          tensorMat (fun _ => Um.map (starRingEnd ℂ)) fL fL' * tensorMat (fun _ => Um) gR gR' *
            (centralProj (d := n + 2) μ *ᵥ (fun fL'' => pullbackL k hks hkq X fL'' gR')) fL' :=
      funext fun fL => funext fun gR => hPhiU fL gR
    rw [hfn, hpt_sc, hdet_norm, one_mul, ptQuad_unitary P U (hPcomm _)]
  have hconj : TUᴴ * Q0 * TU = Q0 := matrix_eq_of_quad_eq _ _ hTU_quad
  calc TU * Q0 = TU * (TUᴴ * Q0 * TU) := by rw [hconj]
    _ = (TU * TUᴴ) * Q0 * TU := by simp only [Matrix.mul_assoc]
    _ = Q0 * TU := by
        have hUU : Um * Umᴴ = 1 := by
          have := U.property.2; rwa [Matrix.star_eq_conjTranspose] at this
        have h1 : TU * TUᴴ = 1 := by
          rw [← tensorMat_conjTranspose, tensorMat_mul]
          have : (fun _ : Fin N => Um * Umᴴ) = fun _ => (1 : Matrix (Fin (n + 2)) (Fin (n +
            2)) ℂ) := by
            funext _; exact hUU
          rw [this, tensorMat_one]
        rw [h1, Matrix.one_mul]

/-- **Multiplicity-one expansion for `markedPtQuad`**: for any real Hermitian `P` commuting with
`tensorMat M` for all `M`, `markedPtQuad k μ P a w` expands as a fixed linear combination of
`eigenW (dualTN a) w μ' ν` depending only on `(γ, k, μ, P, ν)`. -/
private theorem markedPtQuad_exists_coeff {n s : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ n + 2)
    (γ : Nat.Partition s) (hγcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ n + 2)
    (μ : Nat.Partition (s - k))
    (P : Matrix (Fin (s - k + (n + 2 - k)) → Fin (n + 2))
                (Fin (s - k + (n + 2 - k)) → Fin (n + 2)) ℂ)
    (hPreal : ∀ F G, star (P F G) = P F G) (hPherm : Pᴴ = P)
    (hPcomm : ∀ M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ,
      tensorMat (fun _ : Fin (s - k + (n + 2 - k)) => M) * P =
        P * tensorMat (fun _ : Fin (s - k + (n + 2 - k)) => M)) :
    ∃ cQ : Nat.Partition (s * (n + 1) + (n + 2)) → ℂ,
      ∀ (a : (Fin s → Fin (n + 2)) → ℂ), centralProj (d := n + 2) γ *ᵥ a = a →
      ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ), IsSymT w →
        markedPtQuad k hks hkq μ P a w =
          ∑ μ' : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
            cQ ν * eigenW (dualTN a) w μ' ν := by
  let N := s * (n + 1) + (n + 2)
  let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
  -- Linear map `Phi : (Fin N → Fin (n + 2)) → (Fin (s - k) → Fin (n + 2)) → (Fin (n + 2 - k)
  -- → Fin (n + 2)) → ℂ`
  -- `Phi X fL gR = (centralProj μ *ᵥ (fun fL' => pullbackL k hks hkq X fL' gR)) fL`
  let K : (Fin (s - k) → Fin (n + 2)) → (Fin (n + 2 - k) → Fin (n + 2)) → (Fin N → Fin (n + 2)) →
    ℂ :=
    fun fL gR z =>
      (((n + 1).factorial : ℂ) ^ s)⁻¹ *
        ∑ fL' : Fin (s - k) → Fin (n + 2), centralProj (d := n + 2) μ fL fL' *
          ∑ d : Fin k → Fin (n + 2),
            if z ∘ Fin.natAdd (s * (n + 1)) = joinHead hkq d gR then
              star (PsiM (s := s) (n := n) (z ∘ Fin.castAdd (n + 2)) (joinTail hks fL' d))
            else 0
  have hPhi_eq : ∀ (X : (Fin N → Fin (n + 2)) → ℂ) fL gR,
      (centralProj (d := n + 2) μ *ᵥ (fun fL' => pullbackL k hks hkq X fL' gR)) fL =
        ∑ z : Fin N → Fin (n + 2), K fL gR z * X z :=
    @marked_pullback_phi_eq n s k hks hkq μ
  -- Base matrix `Q0` whose quadratic form is `ptQuad P (Phi X)`
  let Q0 : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := Matrix.of fun z1 z2 =>
    ∑ f1 : Fin (s - k) → Fin (n + 2), ∑ f2 : Fin (s - k) → Fin (n + 2),
      ∑ g1 : Fin (n + 2 - k) → Fin (n + 2), ∑ g2 : Fin (n + 2 - k) → Fin (n + 2),
        star (K f1 g2 z1) * K f2 g1 z2 * P (Fin.addCases f1 g1) (Fin.addCases f2 g2)
  have hQ0_quad : ∀ X : (Fin N → Fin (n + 2)) → ℂ,
      star X ⬝ᵥ (Q0 *ᵥ X) =
        ptQuad P (fun fL gR => (centralProj (d := n + 2) μ *ᵥ
          (fun fL' => pullbackL k hks hkq X fL' gR)) fL) := by
    intro X
    unfold ptQuad
    simp_rw [hPhi_eq]
    simp only [star_sum, star_mul', Matrix.mulVec, dotProduct, Q0, Matrix.of_apply, Pi.star_apply]
    let I4 := ((Fin (s - k) → Fin (n + 2)) × (Fin (s - k) → Fin (n + 2))) ×
              ((Fin (n + 2 - k) → Fin (n + 2)) × (Fin (n + 2 - k) → Fin (n + 2)))
    let I2 := (Fin N → Fin (n + 2)) × (Fin N → Fin (n + 2))
    have hL : ∑ z1, star (X z1) * ∑ z2,
          (∑ f1, ∑ f2, ∑ g1, ∑ g2,
            star (K f1 g2 z1) * K f2 g1 z2 * P (Fin.addCases f1 g1) (Fin.addCases f2 g2)) * X z2 =
        ∑ q : I2, ∑ p : I4,
          star (X q.1) * star (K p.1.1 p.2.2 q.1) * (K p.1.2 p.2.1 q.2 * X q.2) *
            P (Fin.addCases p.1.1 p.2.1) (Fin.addCases p.1.2 p.2.2) := by
      simp only [I2, I4, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z2 _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
        Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => by ring
    have hR : ∑ f1, ∑ f2, ∑ g1, ∑ g2,
          (∑ z1, star (K f1 g2 z1) * star (X z1)) * (∑ z2, K f2 g1 z2 * X z2) *
            P (Fin.addCases f1 g1) (Fin.addCases f2 g2) =
        ∑ p : I4, ∑ q : I2,
          star (X q.1) * star (K p.1.1 p.2.2 q.1) * (K p.1.2 p.2.1 q.2 * X q.2) *
            P (Fin.addCases p.1.1 p.2.1) (Fin.addCases p.1.2 p.2.2) := by
      simp only [I2, I4, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
        Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun z2 _ => by ring
    rw [hL, hR, Finset.sum_comm]
  -- `Q0` commutes with `tensorMat U` for all unitary `U ∈ U(n + 2)`
  have hQ0U : ∀ U : Matrix.unitaryGroup (Fin (n + 2)) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) * Q0 =
        Q0 * tensorMat (fun _ : Fin N => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) :=
    @marked_operator_commutes_with_unitary n s k hks hkq μ P hPcomm hQ0_quad
  -- Average `Q0` over `σ ∈ S_s` via `blockPerm ha (blkPerm σ) 1`
  let Q : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ :=
    (s.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin s),
      permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) * Q0 *
        permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ) 1)
  have hQU : ∀ U : Matrix.unitaryGroup (Fin (n + 2)) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) * Q =
        Q * tensorMat (fun _ : Fin N => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) := by
    intro U
    simp only [Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have hP : ∀ π : Perm (Fin N),
        tensorMat (fun _ : Fin N => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) *
          permTensorMat (d := n + 2) π =
          permTensorMat (d := n + 2) π * tensorMat (fun _ : Fin N => (U : Matrix (Fin (n +
            2)) (Fin (n + 2)) ℂ)) :=
      fun π => by
        have := (tensorAction_mul_tensorMat (MonoidAlgebra.single π (1 : ℂ)) (U : Matrix (Fin
          (n + 2)) (Fin (n + 2)) ℂ)).symm
        simpa [tensorAction_single] using this
    calc tensorMat (fun _ => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) *
            (permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) * Q0 *
              permTensorMat (blockPerm ha (blkPerm σ) 1))
        = (tensorMat (fun _ => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) *
            permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1)) * Q0 *
              permTensorMat (blockPerm ha (blkPerm σ) 1) := by
          simp only [Matrix.mul_assoc]
      _ = permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) *
            (tensorMat (fun _ => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) * Q0) *
            permTensorMat (blockPerm ha (blkPerm σ) 1) := by rw [hP]; simp only [Matrix.mul_assoc]
      _ = permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) * Q0 *
            (tensorMat (fun _ => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) *
              permTensorMat (blockPerm ha (blkPerm σ) 1)) :=
                by rw [hQ0U U]; simp only [Matrix.mul_assoc]; rfl
      _ = permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) * Q0 *
        permTensorMat (blockPerm ha (blkPerm σ) 1) *
            tensorMat (fun _ => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) := by
          rw [hP]; simp only [Matrix.mul_assoc]; rfl
  have hQblk : ∀ ρ : Perm (Fin s),
      permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) ρ) 1) * Q =
        Q * permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) ρ) 1) := by
    intro ρ
    simp only [Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight ρ⁻¹) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight]
    have h1 : blkPerm (n := n) ρ * blkPerm (n := n) σ⁻¹ = blkPerm (n := n) (σ * ρ⁻¹)⁻¹ := by
      change blkHom ρ * blkHom σ⁻¹ = blkHom (σ * ρ⁻¹)⁻¹
      rw [← map_mul, _root_.mul_inv_rev, inv_inv]
    have h2 : blkPerm (n := n) (σ * ρ⁻¹) * blkPerm (n := n) ρ = blkPerm (n := n) σ := by
      change blkHom (σ * ρ⁻¹) * blkHom ρ = blkHom σ
      rw [← map_mul, inv_mul_cancel_right]
    calc permTensorMat (blockPerm ha (blkPerm ρ) 1) *
            (permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) * Q0 *
              permTensorMat (blockPerm ha (blkPerm σ) 1))
        = (permTensorMat (blockPerm ha (blkPerm ρ) 1) * permTensorMat (blockPerm ha
          (blkPerm σ⁻¹) 1)) * Q0 *
            permTensorMat (blockPerm ha (blkPerm σ) 1) := by simp only [Matrix.mul_assoc]
      _ = permTensorMat (blockPerm ha (blkPerm (σ * ρ⁻¹)⁻¹) 1) * Q0 *
            (permTensorMat (blockPerm ha (blkPerm (σ * ρ⁻¹)) 1) *
              permTensorMat (blockPerm ha (blkPerm ρ) 1)) := by
          rw [← permTensorMat_mul, blockPerm_mul, mul_one, h1, ← permTensorMat_mul,
            blockPerm_mul, mul_one, h2]
      _ = permTensorMat (blockPerm ha (blkPerm (σ * ρ⁻¹)⁻¹) 1) * Q0 *
            permTensorMat (blockPerm ha (blkPerm (σ * ρ⁻¹)) 1) *
              permTensorMat (blockPerm ha (blkPerm ρ) 1) := by
          simp only [Matrix.mul_assoc]
  obtain ⟨cQ, hcQ⟩ := dual_multiplicity_one_diag γ hγcol Q hQU hQblk
  refine ⟨cQ, fun a ha' w hw => ?_⟩
  rw [← hcQ a ha' w hw]
  set X := prodT (dualTN a) w
  have hQ_eval : star X ⬝ᵥ (Q *ᵥ X) = markedPtQuad k hks hkq μ P a w := by
    simp only [Q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
      dotProduct_sum,
      markedPtQuad]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have hperm_h : (permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ) 1))ᴴ =
        permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) := by
      rw [permTensorMat_conjTranspose]; congr 1
    have h1 : star X ⬝ᵥ ((permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) * Q0 *
          permTensorMat (blockPerm ha (blkPerm σ) 1)) *ᵥ X) =
        star (permTensorMat (blockPerm ha (blkPerm σ) 1) *ᵥ X) ⬝ᵥ
          (Q0 *ᵥ (permTensorMat (blockPerm ha (blkPerm σ) 1) *ᵥ X)) := by
      symm
      rw [Matrix.star_mulVec, hperm_h, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hQ0_quad, permTensorMat_blockPerm_blkPerm_prodT σ a w]
    have hstar_eq : (fun fL gR => (centralProj (d := n + 2) μ *ᵥ
        (fun fL' => pullbackL k hks hkq (prodT (dualTN (permTensorMat σ *ᵥ a)) w) fL' gR)) fL) =
        fun fL gR => star ((centralProj (d := n + 2) μ *ᵥ
          (fun fL' => contractK k hks hkq (permTensorMat σ *ᵥ a) w fL' gR)) fL) := by
      funext fL gR
      simp_rw [pullbackL_prodT_dualTN]
      have h := congrFun (star_centralProj_mulVec (D := n + 2) μ
        (fun fL' => contractK k hks hkq (permTensorMat σ *ᵥ a) w fL' gR)) fL
      exact h.symm
    rw [hstar_eq, ptQuad_star_of_real_herm P hPreal hPherm]
  exact hQ_eval.symm

end CoherentBranchingAndMarkedPullback

/-! ### Section 3C Part 2.2: `liftCoh`, Master Trace Formula, `branchLift`, and Pointwise
Formula (1) -/

section CoherentBranchingPart2

open scoped ComplexOrder

private theorem blockPerm_pair_injective {t N : ℕ} (ht : t ≤ N) :
    Function.Injective (fun p : Perm (Fin t) × Perm (Fin (N - t)) => blockPerm ht p.1 p.2) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  ext i
  · have hi := congrArg (fun π : Perm (Fin N) => π (blockEquiv ht (Sum.inl i))) h
    simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
      Sum.map_inl] at hi
    exact congrArg Fin.val (Sum.inl.inj ((blockEquiv ht).injective hi))
  · have hj := congrArg (fun π : Perm (Fin N) => π (blockEquiv ht (Sum.inr i))) h
    simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
      Sum.map_inr] at hj
    exact congrArg Fin.val (Sum.inr.inj ((blockEquiv ht).injective hj))

theorem centralProj_conjTranspose {t d : ℕ} (η : Nat.Partition t) :
    (centralProj (d := d) η)ᴴ = centralProj (d := d) η := by
  rw [centralProj, tensorAction_starAlg, starAlg_centralIdempotent]

/-- If `A` commutes with `permTensorMat σ` (`σ ∈ S_t`) and `centralProj η * A = A`, then
`Tr(permTensorMat σ * A) = (χ^η(σ) / f^η) * Tr(A)`. -/
private theorem trace_permTensorMat_mul_of_central {t d : ℕ} (η : Nat.Partition t)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (hAcomm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A = A * permTensorMat (d := d) σ)
    (hAη : centralProj (d := d) η * A = A) (σ : Perm (Fin t)) :
    Matrix.trace (permTensorMat (d := d) σ * A) =
      (spechtChar η σ / spechtChar η 1) * Matrix.trace A := by
  let zavg : MonoidAlgebra ℂ (Perm (Fin t)) :=
    (t.factorial : ℂ)⁻¹ • ∑ τ : Perm (Fin t),
      MonoidAlgebra.single τ (1 : ℂ) * (centralIdempotent η * MonoidAlgebra.single σ 1) *
        MonoidAlgebra.single τ⁻¹ 1
  have hzavg : zavg = (spechtChar η σ / spechtChar η 1) • centralIdempotent η := by
    have hhor' : IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition η) :=
      ⟨le_rfl, fun _ hx => by simp at hx⟩
    have hsym1 : symIdemTail (le_rfl : t ≤ t) = 1 := by
      unfold symIdemTail
      have huniv : (Finset.univ : Finset (Perm (Fin (t - t)))) = {1} := by
        ext τ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i; exact absurd i.isLt (by omega)
      have hf0 : ((t - t).factorial : ℂ) = 1 := by rw [Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one]
      rw [huniv, Finset.sum_singleton, hf0, inv_one, one_smul, blockPerm_one]; rfl
    have hbp_id : ∀ τ : Perm (Fin t), blockPerm (le_rfl : t ≤ t) τ 1 = τ := fun τ => by
      ext i
      have hi : i = blockEquiv (le_rfl : t ≤ t) (Sum.inl i) := by ext; simp [blockEquiv]
      conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      simp [blockEquiv]
    have hblk_id : ∀ x : MonoidAlgebra ℂ (Perm (Fin t)), blockLeftAlg (le_rfl : t ≤ t) x = x := by
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂]
      | single ρ r => rw [blockLeftAlg_single, hbp_id]
    have hF_eq : blockLeftAlg (le_rfl : t ≤ t) (centralIdempotent η) * centralIdempotent η *
        symIdemTail (le_rfl : t ≤ t) = centralIdempotent η := by
      rw [hblk_id, hsym1, mul_one, centralIdempotent_mul_self]
    have hcomm : ∀ ρ : Perm (Fin t),
        MonoidAlgebra.single (blockPerm (le_rfl : t ≤ t) ρ 1) (1 : ℂ) * zavg =
          zavg * MonoidAlgebra.single (blockPerm (le_rfl : t ≤ t) ρ 1) (1 : ℂ) := by
      intro ρ; rw [hbp_id ρ]
      simp only [zavg, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun τ => ?_
      simp only [Equiv.coe_mulLeft, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
      rw [mul_assoc _ _ (MonoidAlgebra.single ρ 1), MonoidAlgebra.single_mul_single, mul_one,
        _root_.mul_inv_rev, mul_assoc τ⁻¹ ρ⁻¹ ρ, inv_mul_cancel, mul_one]
    have hFz : centralIdempotent η * zavg = zavg := by
      simp only [zavg, mul_smul_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← centralIdempotent_mul_comm η,
        mul_assoc (MonoidAlgebra.single τ 1), ← mul_assoc (centralIdempotent η),
        centralIdempotent_mul_self]
    have hmul1 := multiplicity_one_avgBlockLeft (le_rfl : t ≤ t) η η hhor' zavg
      (by rwa [hF_eq]) (by rwa [hF_eq, centralIdempotent_mul_comm]) hcomm
    rw [hF_eq] at hmul1
    have htrz : LinearMap.trace ℂ (spechtSpace η) (spechtAct η zavg) = spechtChar η σ := by
      simp only [zavg, spechtAct_smul, spechtAct_sum, map_smul, map_sum]
      have ht : ∀ τ : Perm (Fin t),
          LinearMap.trace ℂ (spechtSpace η) (spechtAct η
            (MonoidAlgebra.single τ 1 * (centralIdempotent η * MonoidAlgebra.single σ 1) *
              MonoidAlgebra.single τ⁻¹ 1)) = spechtChar η σ := fun τ => by
        rw [spechtAct_mul, spechtAct_mul, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
          ← spechtAct_mul, MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel,
          show MonoidAlgebra.single (1 : Perm (Fin t)) (1 : ℂ) = 1 from rfl, spechtAct_one,
          LinearMap.id_comp, spechtAct_mul, spechtAct_centralIdempotent, ite_eq_left rfl,
          one_smul, LinearMap.id_comp, trace_spechtAct]
        rw [Finset.sum_eq_single σ]
        · simp [MonoidAlgebra.coeff_single]
        · intro ρ _ hne; simp [MonoidAlgebra.coeff_single, Ne.symm hne]
        · simp
      simp_rw [ht]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero t)), one_mul]
    rw [htrz] at hmul1
    exact hmul1
  have htr_zavg : Matrix.trace (tensorAction (d := d) zavg * A) =
      Matrix.trace (permTensorMat (d := d) σ * A) := by
    simp only [zavg, map_smul, map_sum, map_mul, tensorAction_single, one_smul, Matrix.smul_mul,
      Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
    have ht : ∀ τ : Perm (Fin t),
        Matrix.trace (permTensorMat (d := d) τ * (tensorAction (d := d) (centralIdempotent η) *
          permTensorMat (d := d) σ) *
          permTensorMat (d := d) τ⁻¹ * A) = Matrix.trace (permTensorMat (d := d) σ * A) := by
      intro τ
      change Matrix.trace (permTensorMat (d := d) τ * (centralProj (d := d) η *
        permTensorMat (d := d) σ) *
          permTensorMat (d := d) τ⁻¹ * A) = Matrix.trace (permTensorMat (d := d) σ * A)
      have hCσ : centralProj (d := d) η * permTensorMat (d := d) σ =
          permTensorMat (d := d) σ * centralProj (d := d) η := by
        have := congrArg (tensorAction (d := d)) (centralIdempotent_mul_comm η
          (MonoidAlgebra.single σ (1 : ℂ)))
        simpa [centralProj, map_mul, tensorAction_single] using this.symm
      rw [Matrix.mul_assoc (permTensorMat (d := d) τ * _), hAcomm τ⁻¹, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permTensorMat_mul,
        inv_mul_cancel, permTensorMat_one, Matrix.one_mul, hCσ, Matrix.mul_assoc, hAη]
    simp_rw [ht]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero t)),
        one_mul]
  rw [← htr_zavg, hzavg, map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← centralProj, hAη]

/-- Embed a `t`-tuple in `Fin d` into an `N`-tuple in `Fin (d + 1)` by placing `f` on the first `t`
slots (via `blockEquiv ht`) and `Fin.last d` on the last `N - t` slots. -/
private def embedLast {t N d : ℕ} (ht : t ≤ N) (f : Fin t → Fin d) : Fin N → Fin (d + 1) :=
  fun x => match (blockEquiv ht).symm x with
    | Sum.inl i => (f i).castSucc
    | Sum.inr _ => Fin.last d

private theorem embedLast_injective {t N d : ℕ} (ht : t ≤ N) :
    Function.Injective (embedLast (d := d) ht) := by
  intro f g h
  funext i
  have hi := congrFun h (blockEquiv ht (Sum.inl i))
  simp only [embedLast, Equiv.symm_apply_apply] at hi
  exact Fin.castSucc_injective d hi

/-- Coherent lift of a matrix `A` on `(ℂ^d)^{⊗ t}` to `(ℂ^{d+1})^{⊗ N}` by tensoring with
`|e_d⟩⟨e_d|^{⊗ (N - t)}` on the last `N - t` coordinates. -/
private noncomputable def liftCoh {t N d : ℕ} (ht : t ≤ N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    Matrix (Fin N → Fin (d + 1)) (Fin N → Fin (d + 1)) ℂ :=
  Matrix.of fun F G =>
    if hF : (∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
            (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d) then
      if hG : (∀ i : Fin t, (G (blockEquiv ht (Sum.inl i))).val < d) ∧
              (∀ j : Fin (N - t), G (blockEquiv ht (Sum.inr j)) = Fin.last d) then
        A (fun i => ⟨(F (blockEquiv ht (Sum.inl i))).val, hF.1 i⟩)
          (fun i => ⟨(G (blockEquiv ht (Sum.inl i))).val, hG.1 i⟩)
      else 0
    else 0

private theorem liftCoh_embedLast {t N d : ℕ} (ht : t ≤ N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (f g : Fin t → Fin d) :
    liftCoh ht A (embedLast ht f) (embedLast ht g) = A f g := by
  have hF : (∀ i : Fin t, (embedLast ht f (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), embedLast ht f (blockEquiv ht (Sum.inr j)) = Fin.last d) :=
    ⟨fun i => by simp [embedLast, (f i).isLt], fun j => by simp [embedLast]⟩
  have hG : (∀ i : Fin t, (embedLast ht g (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), embedLast ht g (blockEquiv ht (Sum.inr j)) = Fin.last d) :=
    ⟨fun i => by simp [embedLast, (g i).isLt], fun j => by simp [embedLast]⟩
  simp only [liftCoh, Matrix.of_apply]
  rw [dite_eq_left hF, dite_eq_left hG]
  congr 1 <;> funext i <;> simp [embedLast]

private theorem liftCoh_eq_zero_of_not_embed {t N d : ℕ} (ht : t ≤ N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (F G : Fin N → Fin (d + 1))
    (hnot : ¬ ((∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d))) :
    liftCoh ht A F G = 0 := by
  simp [liftCoh, hnot]

private theorem sum_embedLast_of_support {t N d : ℕ} (ht : t ≤ N)
    (φ : (Fin N → Fin (d + 1)) → ℂ)
    (hsupp : ∀ H, ¬ ((∀ i : Fin t, (H (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), H (blockEquiv ht (Sum.inr j)) = Fin.last d)) → φ H = 0) :
    ∑ H : Fin N → Fin (d + 1), φ H = ∑ h : Fin t → Fin d, φ (embedLast ht h) := by
  rw [← Finset.sum_image (g := embedLast (d := d) ht) (fun _ _ _ _ h => embedLast_injective ht h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun H _ hH => ?_
  apply hsupp H
  intro hcond
  apply hH
  refine Finset.mem_image.2 ⟨fun i => ⟨(H (blockEquiv ht (Sum.inl i))).val, hcond.1 i⟩,
    Finset.mem_univ _, ?_⟩
  funext x
  obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
  cases u with
  | inl i => simp [embedLast]
  | inr j => simp [embedLast, hcond.2 j]

private theorem liftCoh_mul {t N d : ℕ} (ht : t ≤ N)
    (A B : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    liftCoh ht A * liftCoh ht B = liftCoh ht (A * B) := by
  ext F G
  rw [Matrix.mul_apply]
  by_cases hF : (∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d)
  · by_cases hG : (∀ i : Fin t, (G (blockEquiv ht (Sum.inl i))).val < d) ∧
        (∀ j : Fin (N - t), G (blockEquiv ht (Sum.inr j)) = Fin.last d)
    · rw [sum_embedLast_of_support ht _ (fun H hnot => by simp [liftCoh, hnot])]
      simp only [liftCoh, Matrix.of_apply]
      rw [dite_eq_left hF, dite_eq_left hG, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hH : (∀ i : Fin t, (embedLast ht h (blockEquiv ht (Sum.inl i))).val < d) ∧
          (∀ j : Fin (N - t), embedLast ht h (blockEquiv ht (Sum.inr j)) = Fin.last d) :=
        ⟨fun i => by simp [embedLast, (h i).isLt], fun j => by simp [embedLast]⟩
      rw [dite_eq_left hF, dite_eq_left hH, dite_eq_left hH, dite_eq_left hG]
      have hh : (fun i : Fin t => (⟨(embedLast ht h (blockEquiv ht (Sum.inl i))).val,
        hH.1 i⟩ : Fin d)) = h :=
        funext fun i => by simp [embedLast]
      rw [hh]
    · simp [liftCoh, hG]
  · simp [liftCoh, hF]

private theorem liftCoh_add {t N d : ℕ} (ht : t ≤ N)
    (A B : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    liftCoh ht (A + B) = liftCoh ht A + liftCoh ht B := by
  ext F G; simp only [liftCoh, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private theorem liftCoh_smul {t N d : ℕ} (ht : t ≤ N) (c : ℂ)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    liftCoh ht (c • A) = c • liftCoh ht A := by
  ext F G; simp only [liftCoh, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private theorem liftCoh_zero {t N d : ℕ} (ht : t ≤ N) :
    liftCoh ht (0 : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) = 0 := by
  ext F G; simp [liftCoh]

private theorem liftCoh_sum {ι : Type*} {t N d : ℕ} (ht : t ≤ N) (s : Finset ι)
    (A : ι → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    liftCoh ht (∑ i ∈ s, A i) = ∑ i ∈ s, liftCoh ht (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftCoh_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, liftCoh_add, ih, Finset.sum_insert hi]

private theorem trace_liftCoh {t N d : ℕ} (ht : t ≤ N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    Matrix.trace (liftCoh ht A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_embedLast_of_support ht _ (fun H hnot => liftCoh_eq_zero_of_not_embed ht A H H hnot)]
  exact Finset.sum_congr rfl fun f _ => liftCoh_embedLast ht A f f

private theorem exists_blockPerm_of_maps_inl {t N : ℕ} (ht : t ≤ N) (π : Perm (Fin N))
    (hmaps : ∀ i : Fin t, ∃ i' : Fin t, π (blockEquiv ht (Sum.inl i)) =
      blockEquiv ht (Sum.inl i')) :
    ∃ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))), π = blockPerm ht σ τ := by
  classical
  let fL : Fin t → Fin t := fun i => (hmaps i).choose
  have hfL_spec : ∀ i, π (blockEquiv ht (Sum.inl i)) = blockEquiv ht (Sum.inl (fL i)) :=
    fun i => (hmaps i).choose_spec
  have hfL_inj : Function.Injective fL := fun i₁ i₂ h => by
    have h1 : π (blockEquiv ht (Sum.inl i₁)) = π (blockEquiv ht (Sum.inl i₂)) := by
      rw [hfL_spec, hfL_spec, h]
    exact Sum.inl.inj ((blockEquiv ht).injective (π.injective h1))
  let σ : Perm (Fin t) := Equiv.ofBijective fL ((Finite.injective_iff_bijective).1 hfL_inj)
  have hmapsR : ∀ j : Fin (N - t), ∃ j' : Fin (N - t),
      π (blockEquiv ht (Sum.inr j)) = blockEquiv ht (Sum.inr j') := by
    intro j
    cases h : (blockEquiv ht).symm (π (blockEquiv ht (Sum.inr j))) with
    | inl i' =>
      have hi : π (blockEquiv ht (Sum.inr j)) = π (blockEquiv ht (Sum.inl (σ.symm i'))) := by
        rw [hfL_spec]
        have h1 : fL (σ.symm i') = i' := by
          change σ (σ.symm i') = i'; simp
        rw [h1, ← h, Equiv.apply_symm_apply]
      exact absurd ((blockEquiv ht).injective (π.injective hi)) (by simp)
    | inr j' =>
      exact ⟨j', by rw [← h, Equiv.apply_symm_apply]⟩
  let fR : Fin (N - t) → Fin (N - t) := fun j => (hmapsR j).choose
  have hfR_spec : ∀ j, π (blockEquiv ht (Sum.inr j)) = blockEquiv ht (Sum.inr (fR j)) :=
    fun j => (hmapsR j).choose_spec
  have hfR_inj : Function.Injective fR := fun j₁ j₂ h => by
    have h1 : π (blockEquiv ht (Sum.inr j₁)) = π (blockEquiv ht (Sum.inr j₂)) := by
      rw [hfR_spec, hfR_spec, h]
    exact Sum.inr.inj ((blockEquiv ht).injective (π.injective h1))
  let τ : Perm (Fin (N - t)) := Equiv.ofBijective fR ((Finite.injective_iff_bijective).1 hfR_inj)
  refine ⟨σ, τ, ?_⟩
  ext x
  obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
  cases u with
  | inl i =>
    simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
      Sum.map_inl, σ, Equiv.ofBijective_apply]
    exact congrArg Fin.val (hfL_spec i)
  | inr j =>
    simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
      Sum.map_inr, τ, Equiv.ofBijective_apply]
    exact congrArg Fin.val (hfR_spec j)

private theorem liftCoh_one_mul_permTensorMat_mul_liftCoh_one {t N d : ℕ} (ht : t ≤ N)
    (π : Perm (Fin N)) :
    (∀ σ τ, π ≠ blockPerm ht σ τ) →
      liftCoh (d := d) ht 1 * permTensorMat (d := d + 1) π * liftCoh (d := d) ht 1 = 0 := by
  intro hnot
  ext F G
  rw [Matrix.zero_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun H _ => ?_
  by_cases hG : (∀ i : Fin t, (G (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), G (blockEquiv ht (Sum.inr j)) = Fin.last d)
  · by_cases hF : (∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
        (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d)
    · by_cases hH : (∀ i : Fin t, (H (blockEquiv ht (Sum.inl i))).val < d) ∧
          (∀ j : Fin (N - t), H (blockEquiv ht (Sum.inr j)) = Fin.last d)
      · rw [Matrix.mul_apply, sum_embedLast_of_support ht _ (fun K hK => by simp [liftCoh, hK])]
        have h1 : ∀ k : Fin t → Fin d,
            liftCoh ht (1 : Matrix _ _ ℂ) F (embedLast ht k) * permTensorMat (d := d +
              1) π (embedLast ht k) H = 0 := by
          intro k
          by_cases hH' : H = embedLast ht k ∘ ⇑π
          · exfalso
            have hmaps : ∀ i : Fin t, ∃ i' : Fin t,
                π (blockEquiv ht (Sum.inl i)) = blockEquiv ht (Sum.inl i') := by
              intro i
              have hi := hH.1 i
              rw [hH', Function.comp_apply] at hi
              cases hu : (blockEquiv ht).symm (π (blockEquiv ht (Sum.inl i))) with
              | inl i' => exact ⟨i', by rw [← hu, Equiv.apply_symm_apply]⟩
              | inr j' =>
                simp only [embedLast, hu, Fin.val_last, lt_self_iff_false] at hi
            obtain ⟨σ, τ, hπ⟩ := exists_blockPerm_of_maps_inl ht π hmaps
            exact hnot σ τ hπ
          · simp [permTensorMat_apply, hH']
        simp [h1]
      · simp [liftCoh, hH]
    · simp [Matrix.mul_apply, liftCoh, hF]
  · simp [liftCoh, hG]

private theorem liftCoh_one_mul_blockPerm_mul_liftCoh_one {t N d : ℕ} (ht : t ≤ N)
    (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))) :
    liftCoh (d := d) ht 1 * permTensorMat (d := d + 1) (blockPerm ht σ τ) * liftCoh (d := d) ht 1 =
      liftCoh ht (permTensorMat (d := d) σ) := by
  ext F G
  by_cases hF : (∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d)
  · by_cases hG : (∀ i : Fin t, (G (blockEquiv ht (Sum.inl i))).val < d) ∧
        (∀ j : Fin (N - t), G (blockEquiv ht (Sum.inr j)) = Fin.last d)
    · set f : Fin t → Fin d := fun i => ⟨(F (blockEquiv ht (Sum.inl i))).val, hF.1 i⟩
      set g : Fin t → Fin d := fun i => ⟨(G (blockEquiv ht (Sum.inl i))).val, hG.1 i⟩
      have hFe : F = embedLast ht f := by
        funext x; obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
        cases u with
        | inl i => ext; simp [embedLast, f]
        | inr j => simp [embedLast, hF.2 j]
      have hGe : G = embedLast ht g := by
        funext x; obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
        cases u with
        | inl i => ext; simp [embedLast, g]
        | inr j => simp [embedLast, hG.2 j]
      rw [hFe, hGe, liftCoh_embedLast]
      rw [Matrix.mul_apply, sum_embedLast_of_support ht _ (fun H hH => by simp [liftCoh, hH])]
      simp_rw [liftCoh_embedLast, Matrix.one_apply]
      rw [Finset.sum_eq_single g]
      · simp only [↓reduceIte, mul_one]
        rw [Matrix.mul_apply, sum_embedLast_of_support ht _ (fun K hK => by simp [liftCoh, hK])]
        simp_rw [liftCoh_embedLast, Matrix.one_apply]
        rw [Finset.sum_eq_single f]
        · simp only [↓reduceIte, one_mul, permTensorMat_apply]
          have hcomp : embedLast ht f ∘ ⇑(blockPerm ht σ τ) = embedLast ht (f ∘ ⇑σ) := by
            funext x; obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
            cases u with
            | inl i => simp [embedLast, blockPerm]
            | inr j => simp [embedLast, blockPerm]
          simp only [hcomp, (embedLast_injective ht).eq_iff]
        · intro k _ hne; simp [Ne.symm hne]
        · simp
      · intro h _ hne; simp [hne]
      · simp
    · simp [Matrix.mul_apply, liftCoh, hG]
  · simp [Matrix.mul_apply, liftCoh, hF]

/-- **Master Trace Formula**: for `A` on `(ℂ^d)^{⊗ t}` commuting with `S_t` and supported on
`centralProj η`, and any `z ∈ ℂ[S_N]`,
`Tr(tensorAction z * liftCoh ht A)` evaluates via Wedderburn on `blockLeftAlg ht e_η *
symIdemTail ht * z`. -/
private theorem trace_tensorAction_mul_liftCoh {t N d : ℕ} (ht : t ≤ N) (η : Nat.Partition t)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (hAcomm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A = A * permTensorMat (d := d) σ)
    (hAη : centralProj (d := d) η * A = A)
    (z : MonoidAlgebra ℂ (Perm (Fin N))) :
    Matrix.trace (tensorAction (d := d + 1) z * liftCoh ht A) =
      (((t.factorial * (N - t).factorial : ℕ) : ℂ) * Matrix.trace A /
        ((N.factorial : ℂ) * spechtChar η 1 ^ 2)) *
      ∑ ν : Nat.Partition N, spechtChar ν 1 *
        LinearMap.trace ℂ (spechtSpace ν)
          (spechtAct ν (blockLeftAlg ht (centralIdempotent η) * symIdemTail ht * z)) := by
  have hwrap : ∀ π : Perm (Fin N),
      Matrix.trace (permTensorMat (d := d + 1) π * liftCoh ht A) =
        Matrix.trace ((liftCoh (d := d) ht 1 * permTensorMat (d := d + 1) π * liftCoh (d :=
          d) ht 1) *
          liftCoh ht A) := fun π => by
    have hA1 : liftCoh ht A = liftCoh (d := d) ht 1 * liftCoh ht A * liftCoh (d := d) ht 1 := by
      rw [liftCoh_mul, liftCoh_mul, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [hA1]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (liftCoh (d := d) ht 1)]
    simp only [Matrix.mul_assoc]
  have hbp : ∀ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))),
      Matrix.trace (permTensorMat (d := d + 1) (blockPerm ht σ τ) * liftCoh ht A) =
        (spechtChar η σ / spechtChar η 1) * Matrix.trace A := fun σ τ => by
    rw [hwrap, liftCoh_one_mul_blockPerm_mul_liftCoh_one, liftCoh_mul, trace_liftCoh,
      trace_permTensorMat_mul_of_central η A hAcomm hAη]
  have hzero : ∀ π : Perm (Fin N),
      (∀ σ τ, π ≠ blockPerm ht σ τ) →
      Matrix.trace (permTensorMat (d := d + 1) π * liftCoh ht A) = 0 := fun π h => by
    rw [hwrap, liftCoh_one_mul_permTensorMat_mul_liftCoh_one ht π h, Matrix.zero_mul,
      Matrix.trace_zero]
  have hLHS : Matrix.trace (tensorAction (d := d + 1) z * liftCoh ht A) =
      (Matrix.trace A / spechtChar η 1) *
        ∑ σ : Perm (Fin t), ∑ τ : Perm (Fin (N - t)),
          z.coeff (blockPerm ht σ τ) * spechtChar η σ := by
    have hlin : Matrix.trace (tensorAction (d := d + 1) z * liftCoh ht A) =
        ∑ π : Perm (Fin N), z.coeff π * Matrix.trace (permTensorMat (d := d + 1) π *
          liftCoh ht A) := by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, Matrix.add_mul, Matrix.trace_add, hx, hy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [MonoidAlgebra.coeff_add, _root_.add_apply, add_mul]
      | single π r =>
        rw [tensorAction_single, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [Finset.sum_eq_single π]
        · simp [MonoidAlgebra.coeff_single]
        · intro ρ _ hne; simp [MonoidAlgebra.coeff_single, hne]
        · simp
    rw [hlin]
    have hbij : ∑ π : Perm (Fin N), z.coeff π * Matrix.trace (permTensorMat (d := d + 1) π *
      liftCoh ht A) =
        ∑ σ : Perm (Fin t), ∑ τ : Perm (Fin (N - t)),
          z.coeff (blockPerm ht σ τ) * ((spechtChar η σ / spechtChar η 1) * Matrix.trace A) := by
      have hinj := blockPerm_pair_injective ht
      have hsub : ∑ π : Perm (Fin N), z.coeff π * Matrix.trace (permTensorMat (d := d + 1) π *
        liftCoh ht A) =
          ∑ π ∈ (Finset.univ : Finset (Perm (Fin t) × Perm (Fin (N - t)))).image
              (fun p => blockPerm ht p.1 p.2),
            z.coeff π * Matrix.trace (permTensorMat (d := d + 1) π * liftCoh ht A) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun π _ hnot => ?_
        have hne : ∀ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))), π ≠ blockPerm ht σ τ := by
          intro σ τ heq
          exact hnot (Finset.mem_image.2 ⟨(σ, τ), Finset.mem_univ _, heq.symm⟩)
        rw [hzero π hne, mul_zero]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by rw [hbp]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by ring
  -- Now relate `∑ σ, ∑ τ, z.coeff (blockPerm ht σ τ) * χ^η(σ)` to `(blockLeftAlg ht e_η *
  -- symIdemTail ht * z).coeff 1`
  have hRHS_coeff : (blockLeftAlg ht (centralIdempotent η) * symIdemTail ht * z).coeff 1 =
      (spechtChar η 1 / ((t.factorial * (N - t).factorial : ℕ) : ℂ)) *
        ∑ σ : Perm (Fin t), ∑ τ : Perm (Fin (N - t)),
          z.coeff (blockPerm ht σ τ) * spechtChar η σ := by
    have hprod : blockLeftAlg ht (centralIdempotent η) * symIdemTail ht =
        (spechtChar η 1 / ((t.factorial * (N - t).factorial : ℕ) : ℂ)) •
          ∑ σ : Perm (Fin t), ∑ τ : Perm (Fin (N - t)),
            spechtChar η σ • MonoidAlgebra.single (blockPerm ht σ τ) (1 : ℂ) := by
      have he : centralIdempotent η =
          (spechtChar η 1 / (t.factorial : ℂ)) •
            ∑ σ : Perm (Fin t), spechtChar η σ • MonoidAlgebra.single σ (1 : ℂ) := by
        ext σ
        rw [coeff_centralIdempotent, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum,
          _root_.smul_apply, _root_.sum_apply]
        rw [Finset.sum_eq_single σ]
        · simp [smul_eq_mul, MonoidAlgebra.coeff_single]
        · intro ρ _ hne; simp [MonoidAlgebra.coeff_single, hne]
        · simp
      rw [he, map_smul, map_sum]
      simp_rw [map_smul, blockLeftAlg_single]
      unfold symIdemTail
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul]
      have hsc : spechtChar η 1 / (t.factorial : ℂ) * ((N - t).factorial : ℂ)⁻¹ =
          spechtChar η 1 / ((t.factorial * (N - t).factorial : ℕ) : ℂ) := by
        rw [Nat.cast_mul]; ring
      rw [hsc]; congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_one, blockPerm_mul, mul_one, one_mul]
    rw [hprod, smul_mul_assoc, MonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, _root_.sum_apply]
    have hinv_sum : ∑ σ : Perm (Fin t),
          ((∑ τ : Perm (Fin (N - t)), spechtChar η σ • MonoidAlgebra.single (blockPerm ht σ τ)
            (1 : ℂ)) * z).coeff 1 =
        ∑ σ : Perm (Fin t), ∑ τ : Perm (Fin (N - t)),
          spechtChar η σ * z.coeff (blockPerm ht σ⁻¹ τ⁻¹) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [smul_mul_assoc, MonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul]
      congr 1
      have hsingle_mul : (MonoidAlgebra.single (blockPerm ht σ τ) (1 : ℂ) * z).coeff 1 =
          z.coeff (blockPerm ht σ τ)⁻¹ := by
        rw [coeff_mul_one, Finset.sum_eq_single (blockPerm ht σ τ)]
        · simp [MonoidAlgebra.coeff_single]
        · intro ρ _ hne; simp [MonoidAlgebra.coeff_single, Ne.symm hne]
        · simp
      rw [hsingle_mul]
      congr 1
    rw [hinv_sum]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun τ => ?_
    simp [spechtChar_inv, mul_comm]
  rw [hLHS]
  have hwedd := coeff_one_eq_sum_trace_spechtAct (blockLeftAlg ht (centralIdempotent η) *
    symIdemTail ht * z)
  rw [hRHS_coeff] at hwedd
  have hfac_ne : ((t.factorial * (N - t).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  have hfη_ne : spechtChar η 1 ≠ 0 := spechtChar_one_ne_zero' η
  have hNf_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have hsum_eq : ∑ σ : Perm (Fin t), ∑ τ : Perm (Fin (N - t)),
        z.coeff (blockPerm ht σ τ) * spechtChar η σ =
      (((t.factorial * (N - t).factorial : ℕ) : ℂ) / ((N.factorial : ℂ) * spechtChar η 1)) *
        ∑ ν : Nat.Partition N, spechtChar ν 1 *
          LinearMap.trace ℂ (spechtSpace ν)
            (spechtAct ν (blockLeftAlg ht (centralIdempotent η) * symIdemTail ht * z)) := by
    have hmul := congrArg (((t.factorial * (N - t).factorial : ℕ) : ℂ) / spechtChar η 1 * ·) hwedd
    calc ∑ σ, ∑ τ, z.coeff (blockPerm ht σ τ) * spechtChar η σ
        = (((t.factorial * (N - t).factorial : ℕ) : ℂ) / spechtChar η 1) *
            ((spechtChar η 1 / ((t.factorial * (N - t).factorial : ℕ) : ℂ)) *
              ∑ σ, ∑ τ, z.coeff (blockPerm ht σ τ) * spechtChar η σ) := by field_simp [hfac_ne,
                hfη_ne]
      _ = (((t.factorial * (N - t).factorial : ℕ) : ℂ) / spechtChar η 1) *
            ((N.factorial : ℂ)⁻¹ * ∑ ν, spechtChar ν 1 *
              LinearMap.trace ℂ (spechtSpace ν)
                (spechtAct ν (blockLeftAlg ht (centralIdempotent η) * symIdemTail ht * z))) := hmul
      _ = _ := by field_simp [hNf_ne, hfη_ne]
  rw [hsum_eq]
  field_simp [hfη_ne, hNf_ne]

/-- `S_N`-averaged coherent lift (`branchLift ht A`), projecting onto tensors with `N - t` copies of
`Fin.last d` and `A` acting on the remaining `t` slots in `ℂ^d`. -/
private noncomputable def branchLift {t N d : ℕ} (ht : t ≤ N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    Matrix (Fin N → Fin (d + 1)) (Fin N → Fin (d + 1)) ℂ :=
  (((t.factorial * (N - t).factorial : ℕ) : ℂ)⁻¹) •
    ∑ π : Perm (Fin N),
      permTensorMat (d := d + 1) π * liftCoh ht A * permTensorMat (d := d + 1) π⁻¹

private theorem branchLift_sum {ι : Type*} {t N d : ℕ} (ht : t ≤ N) (s : Finset ι)
    (A : ι → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    branchLift ht (∑ i ∈ s, A i) = ∑ i ∈ s, branchLift ht (A i) := by
  unfold branchLift
  simp_rw [liftCoh_sum, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm, Finset.smul_sum]

private theorem branchLift_comm_permTensorMat {t N d : ℕ} (ht : t ≤ N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (ρ : Perm (Fin N)) :
    permTensorMat (d := d + 1) ρ * branchLift ht A =
      branchLift ht A * permTensorMat (d := d + 1) ρ := by
  unfold branchLift
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => ?_
  simp only [Equiv.coe_mulLeft]
  calc permTensorMat (d := d + 1) ρ * (permTensorMat π * liftCoh ht A * permTensorMat π⁻¹)
      = permTensorMat (ρ * π) * liftCoh ht A * permTensorMat π⁻¹ := by
        simp only [← Matrix.mul_assoc, ← permTensorMat_mul]
    _ = permTensorMat (ρ * π) * liftCoh ht A * (permTensorMat (ρ * π)⁻¹ * permTensorMat ρ) := by
        congr 1
        rw [← permTensorMat_mul, _root_.mul_inv_rev, mul_assoc π⁻¹ ρ⁻¹ ρ, inv_mul_cancel, mul_one]
    _ = permTensorMat (ρ * π) * liftCoh ht A * permTensorMat (ρ * π)⁻¹ * permTensorMat ρ := by
        simp only [Matrix.mul_assoc]

private theorem branchLift_comm_tensorAction {t N d : ℕ} (ht : t ≤ N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (z : MonoidAlgebra ℂ (Perm (Fin N))) :
    tensorAction (d := d + 1) z * branchLift ht A =
      branchLift ht A * tensorAction (d := d + 1) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Matrix.add_mul, Matrix.mul_add, hx, hy]
  | single ρ r =>
    rw [tensorAction_single, Matrix.smul_mul, Matrix.mul_smul, branchLift_comm_permTensorMat]

private theorem permTensorMat_blockPerm_mul_liftCoh {t N d : ℕ} (ht : t ≤ N)
    (σ : Perm (Fin t)) (τ : Perm (Fin (N - t)))
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    permTensorMat (d := d + 1) (blockPerm ht σ τ) * liftCoh ht A =
      liftCoh ht (permTensorMat (d := d) σ * A) := by
  ext F G
  simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hiff : ((∀ i : Fin t, ((F ∘ ⇑(blockPerm ht σ τ)) (blockEquiv ht (Sum.inl i))).val < d) ∧
        (∀ j : Fin (N - t), (F ∘ ⇑(blockPerm ht σ τ)) (blockEquiv ht (Sum.inr j)) = Fin.last d)) ↔
      ((∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
        (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d)) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simpa [blockPerm] using h1 (σ⁻¹ i)
      · simpa [blockPerm] using h2 (τ⁻¹ j)
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simpa [blockPerm] using h1 (σ i)
      · simpa [blockPerm] using h2 (τ j)
  by_cases hF : (∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d)
  · have hF' := hiff.2 hF
    by_cases hG : (∀ i : Fin t, (G (blockEquiv ht (Sum.inl i))).val < d) ∧
        (∀ j : Fin (N - t), G (blockEquiv ht (Sum.inr j)) = Fin.last d)
    · simp only [liftCoh, Matrix.of_apply]
      rw [dite_eq_left hF', dite_eq_left hG, dite_eq_left hF, dite_eq_left hG]
      rw [Matrix.mul_apply]
      simp only [permTensorMat_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      congr 1; funext i; ext; simp [blockPerm]
    · simp [liftCoh, hG]
  · have hF' : ¬ ((∀ i : Fin t, ((F ∘ ⇑(blockPerm ht σ τ)) (blockEquiv ht (Sum.inl i))).val < d) ∧
        (∀ j : Fin (N - t), (F ∘ ⇑(blockPerm ht σ τ)) (blockEquiv ht (Sum.inr j)) = Fin.last d)) :=
      fun h => hF (hiff.1 h)
    simp only [liftCoh, Matrix.of_apply]
    rw [dite_eq_right hF', dite_eq_right hF]

private theorem liftCoh_mul_permTensorMat_blockPerm {t N d : ℕ} (ht : t ≤ N)
    (σ : Perm (Fin t)) (τ : Perm (Fin (N - t)))
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    liftCoh ht A * permTensorMat (d := d + 1) (blockPerm ht σ τ) =
      liftCoh ht (A * permTensorMat (d := d) σ) := by
  have h1 : permTensorMat (d := d + 1) (blockPerm ht σ τ) * liftCoh ht (permTensorMat (d :=
    d) σ⁻¹ * A) =
      liftCoh ht A := by
    rw [permTensorMat_blockPerm_mul_liftCoh, ← Matrix.mul_assoc, ← permTensorMat_mul,
      mul_inv_cancel,
      permTensorMat_one, Matrix.one_mul]
  have hinv : (blockPerm ht σ⁻¹ τ⁻¹)⁻¹ = blockPerm ht σ τ := by
    rw [← blockHom_apply ht (σ⁻¹, τ⁻¹), ← blockHom_apply ht (σ, τ), ← map_inv]; simp
  have h2 := congrArg Matrix.conjTranspose
    (permTensorMat_blockPerm_mul_liftCoh (d := d) ht σ⁻¹ τ⁻¹ Aᴴ)
  have hconj : ∀ X : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ, (liftCoh ht X)ᴴ = liftCoh ht Xᴴ := by
    intro X; ext F G; simp only [Matrix.conjTranspose_apply, liftCoh, Matrix.of_apply]
    split_ifs <;> simp
  rw [Matrix.conjTranspose_mul, permTensorMat_conjTranspose, hconj, hconj,
    Matrix.conjTranspose_mul, permTensorMat_conjTranspose, Matrix.conjTranspose_conjTranspose,
    hinv, inv_inv] at h2
  exact h2

private theorem branchLift_mul_liftCoh {t N d : ℕ} (ht : t ≤ N)
    (A B : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (hAcomm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A = A * permTensorMat (d := d) σ) :
    branchLift ht A * liftCoh ht B = liftCoh ht (A * B) := by
  unfold branchLift
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have hterm : ∀ π : Perm (Fin N),
      (permTensorMat (d := d + 1) π * liftCoh ht A * permTensorMat (d := d + 1) π⁻¹) *
        liftCoh ht B =
        if ∃ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))), π = blockPerm ht σ τ then
          liftCoh ht (A * B)
        else 0 := by
    intro π
    split_ifs with h
    · obtain ⟨σ, τ, rfl⟩ := h
      have hinv : (blockPerm ht σ τ)⁻¹ = blockPerm ht σ⁻¹ τ⁻¹ := by
        rw [← blockHom_apply ht (σ, τ), ← blockHom_apply ht (σ⁻¹, τ⁻¹), ← map_inv]; rfl
      rw [hinv, permTensorMat_blockPerm_mul_liftCoh, liftCoh_mul_permTensorMat_blockPerm,
        liftCoh_mul,
        hAcomm σ, Matrix.mul_assoc A, ← permTensorMat_mul, mul_inv_cancel, permTensorMat_one,
          Matrix.mul_one]
    · push Not at h
      have hnot_inv : ∀ σ τ, π⁻¹ ≠ blockPerm ht σ τ := by
        intro σ τ heq
        apply h σ⁻¹ τ⁻¹
        have h1 := congrArg Inv.inv heq
        rw [inv_inv, ← blockHom_apply ht (σ, τ), ← map_inv] at h1
        exact h1
      have hA1 : liftCoh ht A = liftCoh ht A * liftCoh (d := d) ht 1 := by rw [liftCoh_mul,
        Matrix.mul_one]
      have hB1 : liftCoh ht B = liftCoh (d := d) ht 1 * liftCoh ht B := by rw [liftCoh_mul,
        Matrix.one_mul]
      calc (permTensorMat (d := d + 1) π * liftCoh ht A * permTensorMat (d := d + 1) π⁻¹) *
        liftCoh ht B
          = permTensorMat π * liftCoh ht A *
              (liftCoh (d := d) ht 1 * permTensorMat π⁻¹ * liftCoh (d := d) ht 1) *
                liftCoh ht B := by
            conv_lhs => rw [hA1, hB1]
            simp only [Matrix.mul_assoc]
        _ = 0 := by
            rw [liftCoh_one_mul_permTensorMat_mul_liftCoh_one ht π⁻¹ hnot_inv]
            simp
  simp_rw [hterm]
  have hcard : #(Finset.univ.filter fun π : Perm (Fin N) =>
      ∃ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))), π = blockPerm ht σ τ) =
      t.factorial * (N - t).factorial := by
    have hinj := blockPerm_pair_injective ht
    have hset : (Finset.univ.filter fun π : Perm (Fin N) =>
        ∃ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))), π = blockPerm ht σ τ) =
        (Finset.univ : Finset (Perm (Fin t) × Perm (Fin (N - t)))).image
          (fun p => blockPerm ht p.1 p.2) := by
      ext π; simp [eq_comm]
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.factorial_pos _)).ne'),
    one_smul]

private theorem branchLift_mul {t N d : ℕ} (ht : t ≤ N)
    (A B : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (hAcomm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A = A * permTensorMat (d := d) σ) :
    branchLift ht A * branchLift ht B = branchLift ht (A * B) := by
  conv_lhs => rhs; unfold branchLift
  rw [Matrix.mul_smul, Matrix.mul_sum]
  unfold branchLift
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  calc branchLift ht A * (permTensorMat (d := d + 1) π * liftCoh ht B * permTensorMat (d := d +
    1) π⁻¹)
      = (branchLift ht A * permTensorMat (d := d + 1) π) * liftCoh ht B * permTensorMat (d := d +
        1) π⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = permTensorMat (d := d + 1) π * (branchLift ht A * liftCoh ht B) * permTensorMat (d := d +
      1) π⁻¹ := by
        rw [← branchLift_comm_permTensorMat]; simp only [Matrix.mul_assoc]
    _ = permTensorMat (d := d + 1) π * liftCoh ht (A * B) * permTensorMat (d := d + 1) π⁻¹ := by
        rw [branchLift_mul_liftCoh ht A B hAcomm]

/-- `branchLift ht (weightProj m)` equals `weightProj (Fin.snoc m (N - t))`. -/
private theorem branchLift_weightProj {t N d : ℕ} (ht : t ≤ N) (m : Fin d → ℕ) :
    branchLift ht (weightProj (d := d) m) = weightProj (d := d + 1) (Fin.snoc m (N - t)) := by
  ext F G
  simp only [branchLift, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hmul : ∀ π : Perm (Fin N), (permTensorMat (d := d + 1) π * liftCoh ht (weightProj (d := d)
      m) * permTensorMat (d := d + 1) π⁻¹) F G = liftCoh ht (weightProj (d := d) m) (F ∘ ⇑π) (G ∘
      ⇑π) := fun π => by
    simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single (G ∘ ⇑π)]
    · have hinv : (G ∘ ⇑π) ∘ ⇑π⁻¹ = G := by funext x; simp
      rw [hinv, ite_eq_left rfl]
    · intro H _ hne
      have hne' : G ≠ H ∘ ⇑π⁻¹ := fun h => hne (by rw [h]; funext x; simp)
      rw [ite_eq_right hne']
    · simp
  simp_rw [hmul]
  conv_rhs => simp only [weightProj, Matrix.diagonal_apply]
  by_cases hFG : F = G
  · subst hFG
    rw [ite_eq_left rfl]
    have hterm : ∀ π : Perm (Fin N), liftCoh ht (weightProj (d := d) m) (F ∘ ⇑π) (F ∘ ⇑π) =
          if (∀ i : Fin t, (F (π (blockEquiv ht (Sum.inl i)))).val < d) ∧
             (∀ j : Fin (N - t), F (π (blockEquiv ht (Sum.inr j))) = Fin.last d) ∧
             fillContent F = Fin.snoc m (N - t) then 1 else 0 := by
      intro π
      simp only [liftCoh, Matrix.of_apply, weightProj, Matrix.diagonal_apply,
        Function.comp_apply, ↓reduceIte]
      by_cases hcond : (∀ i : Fin t, (F (π (blockEquiv ht (Sum.inl i)))).val < d) ∧
          (∀ j : Fin (N - t), F (π (blockEquiv ht (Sum.inr j))) = Fin.last d)
      · rw [dite_eq_left hcond, dite_eq_left hcond]
        have hfc : fillContent (fun i : Fin t => (⟨(F (π (blockEquiv ht (Sum.inl i)))).val,
          hcond.1 i⟩ : Fin d)) = m ↔ fillContent F = Fin.snoc m (N - t) := by
          have hval : ∀ v : Fin (d + 1), fillContent F v = Fin.snoc (α := fun _ => ℕ)
                (fillContent (fun i : Fin t => (⟨(F (π (blockEquiv ht (Sum.inl i)))).val,
                  hcond.1 i⟩ : Fin d)))
                (N - t) v := by
            intro v
            refine Fin.lastCases ?_ (fun a => ?_) v
            · simp only [Fin.snoc_last, fillContent]
              rw [← Fintype.card_fin (N - t)]
              symm
              refine Finset.card_bij (fun (j : Fin (N - t)) _ => π (blockEquiv ht (Sum.inr j)))
                (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hcond.2 j⟩)
                (fun j₁ _ j₂ _ h => Sum.inr.inj ((blockEquiv ht).injective (π.injective h)))
                (fun x hx => ?_)
              cases hu : (blockEquiv ht).symm (π⁻¹ x) with
              | inl i =>
                have h1 := hcond.1 i
                have h2 : π (blockEquiv ht (Sum.inl i)) = x := by
                  rw [← hu, Equiv.apply_symm_apply]
                  simp
                rw [h2, (Finset.mem_filter.1 hx).2] at h1
                simp at h1
              | inr j =>
                exact ⟨j, Finset.mem_univ _, by rw [← hu, Equiv.apply_symm_apply]; simp⟩
            · simp only [Fin.snoc_castSucc, fillContent]
              symm
              refine Finset.card_bij (fun (i : Fin t) _ => π (blockEquiv ht (Sum.inl i)))
                (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext (by
                  have := congrArg Fin.val (Finset.mem_filter.1 hi).2; simpa using this)⟩)
                (fun i₁ _ i₂ _ h => Sum.inl.inj ((blockEquiv ht).injective (π.injective h)))
                (fun x hx => ?_)
              cases hu : (blockEquiv ht).symm (π⁻¹ x) with
              | inl i =>
                have h2 : π (blockEquiv ht (Sum.inl i)) = x := by
                  rw [← hu, Equiv.apply_symm_apply]
                  simp
                exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext (by
                  simp only [h2, (Finset.mem_filter.1 hx).2, Fin.val_castSucc])⟩, h2⟩
              | inr j =>
                have h2 : π (blockEquiv ht (Sum.inr j)) = x := by
                  rw [← hu, Equiv.apply_symm_apply]
                  simp
                have hlast := hcond.2 j
                rw [h2, (Finset.mem_filter.1 hx).2] at hlast
                exact absurd (congrArg Fin.val hlast) (by simp; omega)
          constructor
          · intro hm; funext v; rw [hval v, hm]
          · intro hF; funext a
            have ha := congrFun hF a.castSucc
            rw [hval a.castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc] at ha
            exact ha
        by_cases h1 : fillContent F = Fin.snoc m (N - t)
        · rw [ite_eq_left (hfc.2 h1), ite_eq_left ⟨hcond.1, hcond.2, h1⟩]
        · rw [ite_eq_right (fun h => h1 (hfc.1 h)), ite_eq_right (fun h => h1 h.2.2)]
      · have hnot : ¬ ((∀ i : Fin t, (F (π (blockEquiv ht (Sum.inl i)))).val < d) ∧
            (∀ j : Fin (N - t), F (π (blockEquiv ht (Sum.inr j))) = Fin.last d) ∧
            fillContent F = Fin.snoc m (N - t)) := fun h => hcond ⟨h.1, h.2.1⟩
        rw [dite_eq_right hcond, ite_eq_right hnot]
    simp_rw [hterm]
    by_cases hF : fillContent F = Fin.snoc m (N - t)
    · rw [ite_eq_left hF]
      -- Count permutations mapping `inl` to `{x | (F x).1 < d}` and `inr` to `{x | F x =
      -- Fin.last d}`
      set R : Finset (Fin N) := Finset.univ.filter fun x : Fin N => F x = Fin.last d
      set L : Finset (Fin N) := Finset.univ.filter fun x : Fin N => (F x).val < d
      have hRcard : R.card = N - t := by
        have := congrFun hF (Fin.last d); simp only [fillContent, Fin.snoc_last] at this; exact this
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]; intro x hxL hxR
        have h1 := (Finset.mem_filter.1 hxL).2
        rw [(Finset.mem_filter.1 hxR).2] at h1; simp at h1
      have hunion : L ∪ R = Finset.univ := by
        ext x; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        by_cases h : (F x).val < d
        · exact Or.inl h
        · exact Or.inr (Fin.ext (by have := (F x).isLt; simp; omega))
      have hLcard : L.card = t := by
        have h1 := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, hRcard] at h1; omega
      let eL : Fin t ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hLcard])).symm
      let eR : Fin (N - t) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
      let eLR : Fin t ⊕ Fin (N - t) ≃ Fin N :=
        Equiv.ofBijective (Sum.elim (fun i => (eL i).val) (fun j => (eR j).val)) <|
          (Fintype.bijective_iff_injective_and_card _).2 ⟨by
            rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
            · exact congrArg Sum.inl (eL.injective (Subtype.ext h))
            · exact absurd (Finset.disjoint_left.1 hdisj (eL i₁).property (h ▸ (eR j₂).property)) id
            · exact absurd (Finset.disjoint_left.1 hdisj (h ▸ (eL i₂).property) (eR j₁).property) id
            · exact congrArg Sum.inr (eR.injective (Subtype.ext h)), by
            simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
      let π0 : Perm (Fin N) := (blockEquiv ht).symm.trans eLR
      have hcond_iff : ∀ π : Perm (Fin N),
          ((∀ i : Fin t, (F (π (blockEquiv ht (Sum.inl i)))).val < d) ∧
           (∀ j : Fin (N - t), F (π (blockEquiv ht (Sum.inr j))) = Fin.last d)) ↔
          ∃ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))), π = π0 * blockPerm ht σ τ := by
        intro π
        constructor
        · rintro ⟨h1, h2⟩
          have hmaps : ∀ i : Fin t, ∃ i' : Fin t,
              (π0⁻¹ * π) (blockEquiv ht (Sum.inl i)) = blockEquiv ht (Sum.inl i') := by
            intro i
            have hm : π (blockEquiv ht (Sum.inl i)) ∈ L :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 i⟩
            refine ⟨eL.symm ⟨π (blockEquiv ht (Sum.inl i)), hm⟩, ?_⟩
            apply π0.injective
            simp [π0, eLR]
          obtain ⟨σ, τ, hστ⟩ := exists_blockPerm_of_maps_inl ht (π0⁻¹ * π) hmaps
          exact ⟨σ, τ, by rw [← hστ, ← mul_assoc, mul_inv_cancel, one_mul]⟩
        · rintro ⟨σ, τ, rfl⟩
          refine ⟨fun i => ?_, fun j => ?_⟩
          · have : (π0 * blockPerm ht σ τ) (blockEquiv ht (Sum.inl i)) = (eL (σ i)).val := by
              simp [π0, blockPerm, eLR]
            rw [this]; exact (Finset.mem_filter.1 (eL (σ i)).property).2
          · have : (π0 * blockPerm ht σ τ) (blockEquiv ht (Sum.inr j)) = (eR (τ j)).val := by
              simp [π0, blockPerm, eLR]
            rw [this]; exact (Finset.mem_filter.1 (eR (τ j)).property).2
      have hcard : #(Finset.univ.filter fun π : Perm (Fin N) =>
          (∀ i : Fin t, (F (π (blockEquiv ht (Sum.inl i)))).val < d) ∧
          (∀ j : Fin (N - t), F (π (blockEquiv ht (Sum.inr j))) = Fin.last d) ∧
          fillContent F = Fin.snoc m (N - t)) = t.factorial * (N - t).factorial := by
        have hset : (Finset.univ.filter fun π : Perm (Fin N) =>
            (∀ i : Fin t, (F (π (blockEquiv ht (Sum.inl i)))).val < d) ∧
            (∀ j : Fin (N - t), F (π (blockEquiv ht (Sum.inr j))) = Fin.last d) ∧
            fillContent F = Fin.snoc m (N - t)) =
            (Finset.univ : Finset (Perm (Fin t) × Perm (Fin (N - t)))).image
              (fun p => π0 * blockPerm ht p.1 p.2) := by
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF, and_true, Finset.mem_image]
          rw [hcond_iff π]
          constructor
          · rintro ⟨σ, τ, rfl⟩; exact ⟨(σ, τ), rfl⟩
          · rintro ⟨⟨σ, τ⟩, rfl⟩; exact ⟨σ, τ, rfl⟩
        rw [hset, Finset.card_image_of_injective _ (fun p₁ p₂ h =>
            blockPerm_pair_injective ht (mul_left_cancel h)),
          Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
          Fintype.card_fin, Fintype.card_fin]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul,
        mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.factorial_pos _)
          (Nat.factorial_pos _)).ne')]
    · rw [ite_eq_right hF]
      have h0 : ∑ π : Perm (Fin N), (if (∀ i : Fin t, (F (π (blockEquiv ht (Sum.inl i)))).val < d) ∧
              (∀ j : Fin (N - t), F (π (blockEquiv ht (Sum.inr j))) = Fin.last d) ∧
              fillContent F = Fin.snoc m (N - t) then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun π _ => by simp [hF]
      rw [h0, mul_zero]
  · rw [ite_eq_right hFG]
    have h0 : ∑ π : Perm (Fin N), liftCoh ht (weightProj (d := d) m) (F ∘ ⇑π) (G ∘ ⇑π) = 0 := by
      refine Finset.sum_eq_zero fun π _ => ?_
      simp only [liftCoh, Matrix.of_apply, weightProj, Matrix.diagonal_apply]
      split_ifs with h1 h2 h3
      · exfalso; apply hFG
        funext x
        obtain ⟨u, hu⟩ := (blockEquiv ht).surjective (π⁻¹ x)
        have hx' : x = π (blockEquiv ht u) := by rw [hu]; simp
        rw [hx']
        cases u with
        | inl i =>
          have hi := congrArg Fin.val (congrFun h3 i)
          exact Fin.ext hi
        | inr j =>
          have hF' := h1.2 j; have hG' := h2.2 j
          simp only [Function.comp_apply] at hF' hG'
          rw [hF', hG']
      all_goals rfl
    rw [h0, mul_zero]

open Classical in
/-- Trace of `tensorAction (youngIdempotent α) * branchLift ht A` when `A` commutes with `S_t`
and `centralProj η * A = A`. -/
private theorem trace_youngIdempotent_mul_branchLift {t N d : ℕ} (ht : t ≤ N)
    (η : Nat.Partition t) (α : Nat.Partition N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (hAcomm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A = A * permTensorMat (d := d) σ)
    (hAη : centralProj (d := d) η * A = A) :
    Matrix.trace (tensorAction (d := d + 1) (youngIdempotent α) * branchLift ht A) =
      if IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition α) then
        Matrix.trace A / spechtChar η 1
      else 0 := by
  unfold branchLift
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ π : Perm (Fin N),
      Matrix.trace (tensorAction (d := d + 1) (youngIdempotent α) *
        (permTensorMat (d := d + 1) π * liftCoh ht A * permTensorMat (d := d + 1) π⁻¹)) =
      Matrix.trace (tensorAction (d := d + 1)
        (MonoidAlgebra.single π⁻¹ (1 : ℂ) * youngIdempotent α * MonoidAlgebra.single π (1 : ℂ)) *
        liftCoh ht A) := fun π => by
    have hre : tensorAction (d := d + 1) (youngIdempotent α) *
          (permTensorMat (d := d + 1) π * liftCoh ht A * permTensorMat (d := d + 1) π⁻¹) =
        (tensorAction (d := d + 1) (youngIdempotent α) * permTensorMat (d := d + 1) π *
          liftCoh ht A) *
          permTensorMat (d := d + 1) π⁻¹ := by simp only [Matrix.mul_assoc]
    rw [hre, Matrix.trace_mul_comm]
    simp only [map_mul, tensorAction_single, one_smul, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← map_sum]
  have havg : ∑ π : Perm (Fin N),
        MonoidAlgebra.single π⁻¹ (1 : ℂ) * youngIdempotent α * MonoidAlgebra.single π (1 : ℂ) =
      ((N.factorial : ℂ) / spechtChar α 1) • centralIdempotent α := by
    have h1 := Fintype.sum_equiv (Equiv.inv (Perm (Fin N)))
      (fun π => MonoidAlgebra.single π⁻¹ (1 : ℂ) * youngIdempotent α *
        MonoidAlgebra.single π (1 : ℂ))
      (fun π => MonoidAlgebra.single π (1 : ℂ) * youngIdempotent α *
        MonoidAlgebra.single π⁻¹ (1 : ℂ))
      (fun π => by simp)
    rw [h1]
    have h2 := congrArg ((N.factorial : ℂ) • ·) (avg_conj_youngIdempotent α)
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)), one_smul,
      smul_smul] at h2
    rw [h2]; rfl
  rw [havg, map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    trace_tensorAction_mul_liftCoh ht η A hAcomm hAη (centralIdempotent α)]
  rw [Finset.sum_eq_single α]
  · rw [spechtAct_mul, spechtAct_centralIdempotent, ite_eq_left rfl, one_smul, LinearMap.comp_id,
      trace_blockLeftAlg_centralIdempotent_mul_symIdemTail ht η α]
    have hfac_ne : ((t.factorial * (N - t).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    have hNf_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
    have hfα_ne : spechtChar α 1 ≠ 0 := spechtChar_one_ne_zero' α
    have hfη_ne : spechtChar η 1 ≠ 0 := spechtChar_one_ne_zero' η
    split_ifs
    · field_simp [hfac_ne, hNf_ne, hfα_ne, hfη_ne]
    · simp
  · intro ν _ hne
    rw [spechtAct_mul, spechtAct_centralIdempotent, ite_eq_right (Ne.symm hne), zero_smul,
      LinearMap.comp_zero, map_zero, mul_zero]
  · simp

open Classical in
/-- Trace of `centralProj α * branchLift ht A` when `A` commutes with `S_t` and `centralProj η
* A = A`. -/
private theorem trace_centralProj_mul_branchLift {t N d : ℕ} (ht : t ≤ N)
    (η : Nat.Partition t) (α : Nat.Partition N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (hAcomm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A = A * permTensorMat (d := d) σ)
    (hAη : centralProj (d := d) η * A = A) :
    Matrix.trace (centralProj (d := d + 1) α * branchLift ht A) =
      if IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition α) then
        (spechtChar α 1 / spechtChar η 1) * Matrix.trace A
      else 0 := by
  have havg := congrArg (spechtChar α 1 • ·) (avg_conj_youngIdempotent α)
  conv_rhs at havg => rw [smul_smul, mul_inv_cancel₀ (spechtChar_one_ne_zero' α), one_smul]
  rw [centralProj, ← havg, map_smul, map_smul, map_sum, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ σ : Perm (Fin N),
      Matrix.trace (tensorAction (d := d + 1)
        (MonoidAlgebra.single σ 1 * youngIdempotent α * MonoidAlgebra.single σ⁻¹ 1) *
          branchLift ht A) =
      Matrix.trace (tensorAction (d := d + 1) (youngIdempotent α) * branchLift ht A) := fun σ => by
    simp only [map_mul, tensorAction_single, one_smul]
    rw [Matrix.mul_assoc (permTensorMat σ * _), branchLift_comm_permTensorMat,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (permTensorMat σ⁻¹),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
      permTensorMat_one, Matrix.one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc _ (N.factorial : ℂ),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)), one_mul,
    trace_youngIdempotent_mul_branchLift ht η α A hAcomm hAη]
  split_ifs <;> ring

/-- The highest-weight vector `hwVec η d hcol` is nonzero at `hwFill η d hcol`. -/
private theorem hwVec_hwFill_ne_zero {t d : ℕ} (η : Nat.Partition t)
    (hcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d) :
    hwVec η d hcol (hwFill η d hcol) ≠ 0 := by
  set f0 := hwFill η d hcol
  have h1 : hwVec η d hcol f0 = tensorAction (d := d) (youngIdempotent η) f0 f0 := rfl
  rw [h1, youngIdempotent, map_smul, Matrix.smul_apply, smul_eq_mul, youngSymmetrizer_eq_ysym,
    tensorAction_ysym_apply]
  refine mul_ne_zero (div_ne_zero (spechtChar_one_ne_zero' η)
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero t))) ?_
  have hrow : ∀ r ∈ YoungTab.rowStab (tabCell η), f0 ∘ ⇑r = f0 := fun r hr => by
    funext i; apply Fin.ext
    simp only [Function.comp_apply, f0, hwFill_val]
    exact (YoungTab.mem_rowStab (tabCell η)).1 hr i
  have hsum : ∑ q ∈ YoungTab.colStab (tabCell η), ∑ r ∈ YoungTab.rowStab (tabCell η),
        (if f0 = f0 ∘ ⇑(q * r) then ((Perm.sign q : ℤ) : ℂ) else 0) =
      (#(YoungTab.rowStab (tabCell η)) : ℂ) := by
    rw [Finset.sum_eq_single (1 : Perm (Fin t))]
    · simp only [one_mul, Perm.sign_one, Units.val_one, Int.cast_one]
      have hterm : ∀ r ∈ YoungTab.rowStab (tabCell η), (if f0 = f0 ∘ ⇑r then (1 : ℂ) else 0) = 1 :=
        fun r hr => by rw [hrow r hr, ite_eq_left rfl]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro q hq hne
      refine Finset.sum_eq_zero fun r hr => ?_
      -- Handle `f0 = f0 ∘ (q * r)` directly:
      rw [ite_eq_right]
      intro heq
      apply hne; ext i
      have hri : f0 (q i) = f0 i := by
        have h1 := congrFun heq (r⁻¹ i)
        have hrr : r (r⁻¹ i) = i := by change (r * r⁻¹) i = i; simp
        simp only [Function.comp_apply, Perm.mul_apply, hrr] at h1
        have h2 := congrFun (hrow r⁻¹ (YoungTab.inv_mem_rowStab _ hr)) i
        simp only [Function.comp_apply] at h2
        rw [← h1, h2]
      have hrow_eq : YoungTab.rowOf (tabCell η) (q i) = YoungTab.rowOf (tabCell η) i := by
        have := congrArg Fin.val hri; simpa [f0, hwFill_val] using this
      have hcol_eq : YoungTab.colOf (tabCell η) (q i) = YoungTab.colOf (tabCell η) i :=
        (YoungTab.mem_colStab (tabCell η)).1 hq i
      have hcell : tabCell η (q i) = tabCell η i :=
        Subtype.ext (Prod.ext hrow_eq hcol_eq)
      exact congrArg Fin.val ((tabCell η).injective hcell)
    · intro hnot; exact absurd (YoungTab.one_mem_colStab _) hnot
  rw [hsum]
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (YoungTab.one_mem_rowStab _))

/-- Trace of the rank-1 highest-weight idempotent `youngWeightMat η (fillContent (hwFill η))`
is `1`. -/
private theorem trace_youngWeightMat_hwFill {t d : ℕ} (η : Nat.Partition t)
    (hcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d) :
    Matrix.trace (youngWeightMat (d := d) η (fillContent (hwFill η d hcol))) = 1 := by
  set M := youngWeightMat (d := d) η (fillContent (hwFill η d hcol))
  set v0 := hwVec η d hcol
  have hM_idem : M * M = M := by
    calc M * M = tensorAction (youngIdempotent η) *
          (weightProj (d := d) (fillContent (hwFill η d hcol)) * tensorAction (youngIdempotent η)) *
          weightProj (d := d) (fillContent (hwFill η d hcol)) := by simp only [M, youngWeightMat,
            Matrix.mul_assoc]
      _ = (tensorAction (youngIdempotent η) * tensorAction (youngIdempotent η)) *
          (weightProj (d := d) (fillContent (hwFill η d hcol)) *
            weightProj (d := d) (fillContent (hwFill η d hcol))) := by
            rw [← tensorAction_mul_weightProj_comm]; simp only [Matrix.mul_assoc]
      _ = M := by rw [← map_mul, youngIdempotent_mul_self, weightProj_mul_self]; rfl
  have hMv0 : M *ᵥ v0 = v0 := by
    rw [show v0 = M *ᵥ Pi.single (hwFill η d hcol) 1 from
      (youngWeightMat_mulVec_single_hwFill η d hcol).symm,
      Matrix.mulVec_mulVec, hM_idem]
  have hc : ∀ f : Fin t → Fin d, ∃ c : ℂ, M *ᵥ Pi.single f 1 = c • v0 :=
    fun f => exists_youngWeightMat_mulVec_eq_smul_hwVec η d hcol (Pi.single f 1)
  choose c hc_spec using hc
  have hM_ent : ∀ g f : Fin t → Fin d, M g f = c f * v0 g := fun g f => by
    have h1 := congrFun (hc_spec f) g
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  have hsum : (∑ f : Fin t → Fin d, c f * v0 f) * v0 (hwFill η d hcol) = v0 (hwFill η d hcol) := by
    have h1 := congrFun hMv0 (hwFill η d hcol)
    simp only [Matrix.mulVec, dotProduct] at h1
    conv_rhs => rw [← h1]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => by rw [hM_ent]; ring
  have htr : Matrix.trace M = ∑ f : Fin t → Fin d, c f * v0 f := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun f _ => hM_ent f f
  rw [htr]
  exact mul_right_cancel₀ (hwVec_hwFill_ne_zero η hcol) (by rw [one_mul]; exact hsum)

private theorem trace_weightProj_mul_centralProj_hwFill {t d : ℕ} (η : Nat.Partition t)
    (hcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d) :
    Matrix.trace (weightProj (d := d) (fillContent (hwFill η d hcol)) * centralProj (d := d) η) =
      spechtChar η 1 := by
  set P := weightProj (d := d) (fillContent (hwFill η d hcol))
  have havg := congrArg (spechtChar η 1 • ·) (avg_conj_youngIdempotent η)
  conv_rhs at havg => rw [smul_smul, mul_inv_cancel₀ (spechtChar_one_ne_zero' η), one_smul]
  rw [centralProj, ← havg, map_smul, map_smul, map_sum, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ σ : Perm (Fin t),
      Matrix.trace (P * tensorAction (d := d)
        (MonoidAlgebra.single σ 1 * youngIdempotent η * MonoidAlgebra.single σ⁻¹ 1)) = 1 :=
          fun σ => by
    simp only [map_mul, tensorAction_single, one_smul]
    have hPcomm : P * permTensorMat (d := d) σ = permTensorMat (d := d) σ * P := by
      have h1 := tensorAction_mul_weightProj_comm (d := d) (MonoidAlgebra.single σ (1 : ℂ))
        (fillContent (hwFill η d hcol))
      simpa [P, tensorAction_single] using h1.symm
    calc Matrix.trace (P * (permTensorMat σ * tensorAction (youngIdempotent η) * permTensorMat σ⁻¹))
        = Matrix.trace ((P * permTensorMat σ * tensorAction (youngIdempotent η)) *
          permTensorMat σ⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (permTensorMat σ⁻¹ * (permTensorMat σ * P *
        tensorAction (youngIdempotent η))) := by
          rw [Matrix.trace_mul_comm, hPcomm]
      _ = Matrix.trace (P * tensorAction (youngIdempotent η)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
            permTensorMat_one, Matrix.one_mul]
      _ = Matrix.trace (tensorAction (youngIdempotent η) * P) := Matrix.trace_mul_comm _ _
      _ = 1 := trace_youngWeightMat_hwFill η hcol
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2
      (Nat.factorial_ne_zero t)),
    mul_one]

private theorem trace_centralProj_ne_zero {t d : ℕ} (η : Nat.Partition t)
    (hcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d) :
    Matrix.trace (centralProj (d := d) η) ≠ 0 := by
  set E := centralProj (d := d) η
  have hdiag_nn : ∀ f : Fin t → Fin d, 0 ≤ (E f f).re := fun f => by
    have h1 : E = Eᴴ * E := by rw [centralProj_conjTranspose, centralProj_mul_self]
    conv_rhs => rw [h1]
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun g _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  set m := fillContent (hwFill η d hcol)
  have hsub : (Matrix.trace (weightProj (d := d) m * E)).re ≤ (Matrix.trace E).re := by
    simp only [Matrix.trace, Matrix.diag, weightProj, Matrix.diagonal_mul, Complex.re_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    split_ifs
    · simp
    · simp [hdiag_nn f]
  rw [trace_weightProj_mul_centralProj_hwFill η hcol] at hsub
  have hpos : 0 < (Matrix.trace E).re := lt_of_lt_of_le (spechtChar_one_re_pos η) hsub
  intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Any idempotent matrix `H` (`H * H = H`) with `Matrix.trace H = 1` has rank 1, so any matrix `T`
commuting with `H` acts as a scalar on `H`: `∃ c : ℂ, T * H = c • H`. -/
private theorem rankOne_idem_comm_eq_smul {I : Type*} [Fintype I]
    (H T : Matrix I I ℂ) (hH : H * H = H) (htr : Matrix.trace H = 1) (hcomm : T * H = H * T) :
    ∃ c : ℂ, T * H = c • H := by
  classical
  let fH : (I → ℂ) →ₗ[ℂ] (I → ℂ) := Matrix.toLin' H
  let R := LinearMap.range fH
  let K := LinearMap.ker fH
  have hcoprod_inj : Function.Injective (R.subtype.coprod K.subtype) := by
    intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ heq
    simp only [LinearMap.coprod_apply, Submodule.coe_subtype] at heq
    have hdiff : (x - x') + (y - y') = 0 := by
      have : x + y - (x' + y') = 0 := sub_eq_zero.2 heq
      linear_combination this
    obtain ⟨u, hu⟩ := hx; obtain ⟨u', hu'⟩ := hx'
    have hHx : H *ᵥ (x - x') = x - x' := by
      change fH (x - x') = x - x'
      rw [← hu, ← hu', ← map_sub]
      change H *ᵥ (H *ᵥ (u - u')) = H *ᵥ (u - u')
      rw [Matrix.mulVec_mulVec, hH]
    have hHy : H *ᵥ (y - y') = 0 := by
      change fH (y - y') = 0
      rw [map_sub, LinearMap.mem_ker.1 hy, LinearMap.mem_ker.1 hy', sub_self]
    have hx0 : x - x' = 0 := by
      have := congrArg (H *ᵥ ·) hdiff
      rw [Matrix.mulVec_add, hHx, hHy, add_zero, Matrix.mulVec_zero] at this
      exact this
    have hy0 : y - y' = 0 := by linear_combination hdiff - hx0
    exact Prod.ext (Subtype.ext (sub_eq_zero.1 hx0)) (Subtype.ext (sub_eq_zero.1 hy0))
  have hcoprod_surj : Function.Surjective (R.subtype.coprod K.subtype) := by
    intro v
    have hRv : fH v ∈ R := ⟨v, rfl⟩
    have hKv : v - fH v ∈ K := by
      rw [LinearMap.mem_ker, map_sub]
      change H *ᵥ v - H *ᵥ (H *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, hH, sub_self]
    refine ⟨(⟨fH v, hRv⟩, ⟨v - fH v, hKv⟩), ?_⟩
    simp only [LinearMap.coprod_apply, Submodule.coe_subtype, add_sub_cancel]
  let eRK : (↥R × ↥K) ≃ₗ[ℂ] (I → ℂ) := LinearEquiv.ofBijective (R.subtype.coprod K.subtype)
    ⟨hcoprod_inj, hcoprod_surj⟩
  let bR := Module.finBasis ℂ ↥R
  let bK := Module.finBasis ℂ ↥K
  let b := (bR.prod bK).map eRK
  have htr_eq : Matrix.trace H = (Module.finrank ℂ ↥R : ℂ) := by
    have h1 : Matrix.trace H = LinearMap.trace ℂ (I → ℂ) fH := by
      rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I) fH]
      congr 1; ext i j
      simp [fH, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, LinearMap.trace_eq_matrix_trace ℂ b fH]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, LinearMap.toMatrix_apply]
    have hL : ∀ i : Fin (Module.finrank ℂ ↥R), b.repr (fH (b (Sum.inl i))) (Sum.inl i) = 1 :=
      fun i => by
      have hfix : fH (b (Sum.inl i)) = b (Sum.inl i) := by
        obtain ⟨u, hu⟩ := (bR i).property
        have hb : b (Sum.inl i) = (bR i).val := by
          simp only [b, eRK, Module.Basis.map_apply, Module.Basis.prod_apply]
          change (R.subtype.coprod K.subtype) (bR i, 0) = (bR i).val; simp
        rw [hb, ← hu]; change H *ᵥ (H *ᵥ u) = H *ᵥ u; rw [Matrix.mulVec_mulVec, hH]
      rw [hfix, b.repr_self, Finsupp.single_eq_same]
    have hR : ∀ j : Fin (Module.finrank ℂ ↥K), b.repr (fH (b (Sum.inr j))) (Sum.inr j) = 0 :=
      fun j => by
      have hzero : fH (b (Sum.inr j)) = 0 := by
        have hb : b (Sum.inr j) = (bK j).val := by
          simp only [b, eRK, Module.Basis.map_apply, Module.Basis.prod_apply]
          change (R.subtype.coprod K.subtype) (0, bK j) = (bK j).val; simp
        rw [hb]; exact LinearMap.mem_ker.1 (bK j).property
      rw [hzero, map_zero, _root_.zero_apply]
    simp_rw [hL, hR]
    simp
  have hfr : Module.finrank ℂ ↥R = 1 := by
    rw [htr] at htr_eq; exact_mod_cast htr_eq.symm
  let i0 : Fin (Module.finrank ℂ ↥R) := ⟨0, by omega⟩
  set v0 : I → ℂ := (bR i0).val
  have hspan : ∀ w : ↥R, w = bR.repr w i0 • bR i0 := fun w => by
    conv_lhs => rw [← bR.sum_repr w]
    rw [Finset.sum_eq_single i0]
    · intro i _ hne; exfalso; apply hne; exact Fin.ext (by omega)
    · simp
  have hTv0_mem : T *ᵥ v0 ∈ R := by
    obtain ⟨u, hu⟩ := (bR i0).property
    refine ⟨T *ᵥ u, ?_⟩
    change H *ᵥ (T *ᵥ u) = T *ᵥ v0
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, show H *ᵥ u = v0 from hu]
  set c : ℂ := bR.repr ⟨T *ᵥ v0, hTv0_mem⟩ i0
  have hTv0 : T *ᵥ v0 = c • v0 := congrArg Subtype.val (hspan ⟨T *ᵥ v0, hTv0_mem⟩)
  refine ⟨c, ?_⟩
  ext i j
  have hcol : (T * H) *ᵥ Pi.single j 1 = (c • H) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    have hHj_mem : H *ᵥ Pi.single j 1 ∈ R := ⟨Pi.single j 1, rfl⟩
    have hHj : H *ᵥ Pi.single j 1 = bR.repr ⟨H *ᵥ Pi.single j 1, hHj_mem⟩ i0 • v0 :=
      congrArg Subtype.val (hspan ⟨H *ᵥ Pi.single j 1, hHj_mem⟩)
    rw [hHj, Matrix.mulVec_smul, hTv0, smul_comm]
  have hij := congrFun hcol i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

/-- Block-diagonal extension `diag(M, 1)` of a `d × d` matrix `M` to `(d + 1) × (d + 1)`. -/
private def blockDiagLast {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j = Fin.last d then 1 else 0

private theorem blockDiagLast_conjTranspose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (blockDiagLast M)ᴴ = blockDiagLast Mᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, blockDiagLast, Matrix.of_apply]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp [hi, hj]
  · have hj' : j = Fin.last d := Fin.ext (by have := j.isLt; simp; omega)
    have hine : i ≠ Fin.last d := fun h => by rw [h] at hi; simp at hi
    simp [hi, hj', hine]
  · have hi' : i = Fin.last d := Fin.ext (by have := i.isLt; simp; omega)
    have hjne : j ≠ Fin.last d := fun h => by rw [h] at hj; simp at hj
    simp [hj, hi', hjne]
  · have hi' : i = Fin.last d := Fin.ext (by have := i.isLt; simp; omega)
    have hj' : j = Fin.last d := Fin.ext (by have := j.isLt; simp; omega)
    simp [hi', hj']

private theorem liftCoh_conjTranspose {t N d : ℕ} (ht : t ≤ N)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    (liftCoh ht A)ᴴ = liftCoh ht Aᴴ := by
  ext F G; simp only [Matrix.conjTranspose_apply, liftCoh, Matrix.of_apply]
  split_ifs <;> simp

private theorem tensorMat_blockDiagLast_mul_liftCoh {t N d : ℕ} (ht : t ≤ N)
    (M : Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    tensorMat (fun _ : Fin N => blockDiagLast M) * liftCoh ht A =
      liftCoh ht (tensorMat (fun _ : Fin t => M) * A) := by
  ext F G
  rw [Matrix.mul_apply, sum_embedLast_of_support ht _ (fun H hH => by
    rw [liftCoh_eq_zero_of_not_embed ht A H G hH, mul_zero])]
  by_cases hG : (∀ i : Fin t, (G (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), G (blockEquiv ht (Sum.inr j)) = Fin.last d)
  · by_cases hF : (∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
        (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d)
    · simp only [liftCoh, Matrix.of_apply]
      rw [dite_eq_left hF, dite_eq_left hG, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hH : (∀ i : Fin t, (embedLast ht h (blockEquiv ht (Sum.inl i))).val < d) ∧
          (∀ j : Fin (N - t), embedLast ht h (blockEquiv ht (Sum.inr j)) = Fin.last d) :=
        ⟨fun i => by simp [embedLast, (h i).isLt], fun j => by simp [embedLast]⟩
      rw [dite_eq_left hH, dite_eq_left hG]
      have hh : (fun i : Fin t => (⟨(embedLast ht h (blockEquiv ht (Sum.inl i))).val,
        hH.1 i⟩ : Fin d)) = h :=
        funext fun i => by simp [embedLast]
      rw [hh]; congr 1
      unfold tensorMat
      rw [← Fintype.prod_equiv (blockEquiv ht) (fun x => blockDiagLast M (F (blockEquiv ht x))
          (embedLast ht h (blockEquiv ht x))) _ (fun _ => rfl), Fintype.prod_sum_type]
      have hR : ∏ j : Fin (N - t), blockDiagLast M (F (blockEquiv ht (Sum.inr j)))
            (embedLast ht h (blockEquiv ht (Sum.inr j))) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [blockDiagLast, hF.2 j, embedLast]
      rw [hR, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [blockDiagLast, hF.1 i, embedLast, (h i).isLt]
    · rw [liftCoh_eq_zero_of_not_embed ht _ F G hF]
      refine Finset.sum_eq_zero fun h _ => ?_
      suffices h0 : tensorMat (fun _ : Fin N => blockDiagLast M) F (embedLast ht h) = 0 by
        rw [h0, zero_mul]
      unfold tensorMat
      by_cases h1 : ∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d
      · have h2 : ∃ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) ≠ Fin.last d := by
          by_contra hc; push Not at hc; exact hF ⟨h1, hc⟩
        obtain ⟨j, hj⟩ := h2
        refine Finset.prod_eq_zero (Finset.mem_univ (blockEquiv ht (Sum.inr j))) ?_
        have hlt : (F (blockEquiv ht (Sum.inr j))).val < d := by
          have := (F (blockEquiv ht (Sum.inr j))).isLt
          by_contra hc; apply hj; exact Fin.ext (by simp; omega)
        simp [blockDiagLast, hlt, embedLast]
      · push Not at h1; obtain ⟨i, hi⟩ := h1
        refine Finset.prod_eq_zero (Finset.mem_univ (blockEquiv ht (Sum.inl i))) ?_
        have hne : embedLast ht h (blockEquiv ht (Sum.inl i)) ≠ Fin.last d := fun heq => by
          have := congrArg Fin.val heq; simp [embedLast] at this; have := (h i).isLt; omega
        simp [blockDiagLast, hi, hne]
  · simp [liftCoh, hG]

private theorem liftCoh_mul_tensorMat_blockDiagLast {t N d : ℕ} (ht : t ≤ N)
    (M : Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    liftCoh ht A * tensorMat (fun _ : Fin N => blockDiagLast M) =
      liftCoh ht (A * tensorMat (fun _ : Fin t => M)) := by
  have h1 := congrArg Matrix.conjTranspose (tensorMat_blockDiagLast_mul_liftCoh ht Mᴴ Aᴴ)
  rw [Matrix.conjTranspose_mul, liftCoh_conjTranspose, liftCoh_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← tensorMat_conjTranspose,
    ← tensorMat_conjTranspose] at h1
  simp only [blockDiagLast_conjTranspose, Matrix.conjTranspose_conjTranspose] at h1
  exact h1

/-- The `Fin.last d`-insertion operator on `(ℂ^{d+1})^{⊗ N}` associated to `ν ⊢ N + p`:
`insLastMat ν F G = centralProj ν (addCases F (const (Fin.last d))) (addCases G (const
(Fin.last d)))`. -/
private noncomputable def insLastMat {N p d : ℕ} (ν : Nat.Partition (N + p)) :
    Matrix (Fin N → Fin (d + 1)) (Fin N → Fin (d + 1)) ℂ :=
  Matrix.of fun F G =>
    centralProj (d := d + 1) ν
      (Fin.addCases F (fun _ : Fin p => Fin.last d))
      (Fin.addCases G (fun _ : Fin p => Fin.last d))

private theorem insLastMat_comm_permTensorMat {N p d : ℕ} (ν : Nat.Partition (N + p))
    (π : Perm (Fin N)) :
    permTensorMat (d := d + 1) π * insLastMat (N := N) (p := p) (d := d) ν =
      insLastMat (N := N) (p := p) (d := d) ν * permTensorMat (d := d + 1) π := by
  set ha := Nat.le_add_right N p
  have hcomm : permTensorMat (d := d + 1) (blockPerm ha π 1) * centralProj (d := d + 1) ν =
      centralProj (d := d + 1) ν * permTensorMat (d := d + 1) (blockPerm ha π 1) := by
    have h1 := centralIdempotent_mul_comm ν (MonoidAlgebra.single (blockPerm ha π 1) (1 : ℂ))
    have h2 := congrArg (tensorAction (d := d + 1)) h1
    simpa [centralProj, map_mul, tensorAction_single] using h2
  have hcomp : ∀ (ρ : Perm (Fin N)) (F : Fin N → Fin (d + 1)),
      (Fin.addCases F (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d +
        1)) ∘ ⇑(blockPerm ha ρ 1) =
        Fin.addCases (F ∘ ⇑ρ) (fun _ : Fin p => Fin.last d) := fun ρ F => by
    funext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · have hi : Fin.castAdd p i = blockEquiv ha (Sum.inl i) := by ext; simp [blockEquiv]
      simp only [Function.comp_apply]
      conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      have hi2 : blockEquiv ha (Sum.inl (ρ i)) = Fin.castAdd p (ρ i) := by ext; simp [blockEquiv]
      rw [Perm.sumCongr_apply, Sum.map_inl, hi2, Fin.addCases_left, Fin.addCases_left]; rfl
    · have hj : Fin.natAdd N j = blockEquiv ha (Sum.inr ((finCongr
        (Nat.add_sub_cancel_left N p)).symm j)) := by
        ext; simp [blockEquiv]
      simp only [Function.comp_apply]
      conv_lhs => rw [hj, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rw [Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply, ← hj, Fin.addCases_right,
        Fin.addCases_right]
  ext F G
  simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, insLastMat, Matrix.of_apply]
  have hent := congrFun (congrFun hcomm (Fin.addCases F (fun _ : Fin p => Fin.last d)))
    (Fin.addCases G (fun _ : Fin p => Fin.last d))
  simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hent
  have hR_sum : ∑ H : Fin N → Fin (d + 1),
      (if G = H ∘ ⇑π then centralProj (d := d + 1) ν (Fin.addCases F (fun _ => Fin.last d))
        (Fin.addCases H (fun _ => Fin.last d)) else 0) =
      centralProj (d := d + 1) ν (Fin.addCases F (fun _ => Fin.last d))
        (Fin.addCases (G ∘ ⇑π⁻¹) (fun _ => Fin.last d)) := by
    rw [Finset.sum_eq_single (G ∘ ⇑π⁻¹)]
    · have hinv : (G ∘ ⇑π⁻¹) ∘ ⇑π = G := by funext i; simp
      rw [hinv, ite_eq_left rfl]
    · intro H _ hne
      have hne' : G ≠ H ∘ ⇑π := fun h => hne (by rw [h]; funext i; simp)
      rw [ite_eq_right hne']
    · simp
  rw [hR_sum, ← hcomp π F, hent]
  have hcomp_inv : (Fin.addCases G (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d + 1)) ∘
      ⇑(blockPerm ha π 1)⁻¹ = Fin.addCases (G ∘ ⇑π⁻¹) (fun _ : Fin p => Fin.last d) := by
    have hbp_inv : (blockPerm ha π 1)⁻¹ = blockPerm ha π⁻¹ 1 := by
      rw [← blockHom_apply ha (π, 1), ← blockHom_apply ha (π⁻¹, 1), ← map_inv]; rfl
    rw [hbp_inv]; exact hcomp π⁻¹ G
  rw [Finset.sum_eq_single (Fin.addCases (G ∘ ⇑π⁻¹) (fun _ => Fin.last d))]
  · rw [← hcomp_inv]
    have hback : ((Fin.addCases G (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d + 1)) ∘
        ⇑(blockPerm ha π 1)⁻¹) ∘ ⇑(blockPerm ha π 1) = Fin.addCases G (fun _ => Fin.last d) := by
      funext x; simp
    rw [hback, ite_eq_left rfl, mul_one]
  · intro H _ hne
    have hne' : (Fin.addCases G (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d + 1)) ≠
        H ∘ ⇑(blockPerm ha π 1) := fun h => hne (by rw [← hcomp_inv, h]; funext x; simp)
    rw [ite_eq_right hne', mul_zero]
  · simp

private theorem insLastMat_comm_tensorAction {N p d : ℕ} (ν : Nat.Partition (N + p))
    (z : MonoidAlgebra ℂ (Perm (Fin N))) :
    tensorAction (d := d + 1) z * insLastMat (N := N) (p := p) (d := d) ν =
      insLastMat (N := N) (p := p) (d := d) ν * tensorAction (d := d + 1) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Matrix.add_mul, Matrix.mul_add, hx, hy]
  | single π r => rw [tensorAction_single, Matrix.smul_mul, Matrix.mul_smul,
      insLastMat_comm_permTensorMat]

private theorem insLastMat_comm_blockDiagLast {N p d : ℕ} (ν : Nat.Partition (N + p))
    (M : Matrix (Fin d) (Fin d) ℂ) :
    tensorMat (fun _ : Fin N => blockDiagLast M) * insLastMat (N := N) (p := p) (d := d) ν =
      insLastMat (N := N) (p := p) (d := d) ν * tensorMat (fun _ : Fin N => blockDiagLast M) := by
  have hcomm := (tensorAction_mul_tensorMat (centralIdempotent ν) (blockDiagLast M)).symm
  ext F G
  have hent := congrFun (congrFun hcomm (Fin.addCases F (fun _ : Fin p => Fin.last d)))
    (Fin.addCases G (fun _ : Fin p => Fin.last d))
  simp only [Matrix.mul_apply, insLastMat, Matrix.of_apply, centralProj] at hent ⊢
  have hL : ∑ H : Fin (N + p) → Fin (d + 1),
      tensorMat (fun _ : Fin (N + p) => blockDiagLast M) (Fin.addCases F (fun _ => Fin.last d)) H *
        tensorAction (centralIdempotent ν) H (Fin.addCases G (fun _ => Fin.last d)) =
      ∑ H1 : Fin N → Fin (d + 1),
        tensorMat (fun _ : Fin N => blockDiagLast M) F H1 *
          tensorAction (centralIdempotent ν) (Fin.addCases H1 (fun _ => Fin.last d))
            (Fin.addCases G (fun _ => Fin.last d)) := by
    rw [sum_fin_addCases]
    refine Finset.sum_congr rfl fun H1 _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin p => Fin.last d)]
    · have htm : tensorMat (fun _ : Fin (N + p) => blockDiagLast M)
          (Fin.addCases F (fun _ => Fin.last d)) (Fin.addCases H1 (fun _ => Fin.last d)) =
          tensorMat (fun _ : Fin N => blockDiagLast M) F H1 := by
        simp only [tensorMat, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]
        have h1 : ∏ _j : Fin p, blockDiagLast M (Fin.last d) (Fin.last d) = 1 :=
          Finset.prod_eq_one fun _ _ => by simp [blockDiagLast]
        rw [h1, mul_one]
      rw [htm]
    · intro H2 _ hne
      have hex : ∃ j : Fin p, H2 j ≠ Fin.last d := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      obtain ⟨j, hj⟩ := hex
      have h0 : tensorMat (fun _ : Fin (N + p) => blockDiagLast M)
          (Fin.addCases F (fun _ => Fin.last d)) (Fin.addCases H1 H2) = 0 := by
        unfold tensorMat
        refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd N j)) ?_
        simp [blockDiagLast, hj]
      rw [h0, zero_mul]
    · simp
  have hR : ∑ H : Fin (N + p) → Fin (d + 1),
      tensorAction (centralIdempotent ν) (Fin.addCases F (fun _ => Fin.last d)) H *
        tensorMat (fun _ : Fin (N + p) => blockDiagLast M) H (Fin.addCases G
          (fun _ => Fin.last d)) =
      ∑ H1 : Fin N → Fin (d + 1),
        tensorAction (centralIdempotent ν) (Fin.addCases F (fun _ => Fin.last d))
            (Fin.addCases H1 (fun _ => Fin.last d)) *
          tensorMat (fun _ : Fin N => blockDiagLast M) H1 G := by
    rw [sum_fin_addCases]
    refine Finset.sum_congr rfl fun H1 _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin p => Fin.last d)]
    · have htm : tensorMat (fun _ : Fin (N + p) => blockDiagLast M)
          (Fin.addCases H1 (fun _ => Fin.last d)) (Fin.addCases G (fun _ => Fin.last d)) =
          tensorMat (fun _ : Fin N => blockDiagLast M) H1 G := by
        simp only [tensorMat, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]
        have h1 : ∏ _j : Fin p, blockDiagLast M (Fin.last d) (Fin.last d) = 1 :=
          Finset.prod_eq_one fun _ _ => by simp [blockDiagLast]
        rw [h1, mul_one]
      rw [htm]
    · intro H2 _ hne
      have hex : ∃ j : Fin p, H2 j ≠ Fin.last d := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      obtain ⟨j, hj⟩ := hex
      have h0 : tensorMat (fun _ : Fin (N + p) => blockDiagLast M)
          (Fin.addCases H1 H2) (Fin.addCases G (fun _ => Fin.last d)) = 0 := by
        unfold tensorMat
        refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd N j)) ?_
        have hlt : (H2 j).val < d := by
          have := (H2 j).isLt; by_contra hc; apply hj; exact Fin.ext (by simp; omega)
        simp [blockDiagLast, hlt]
      rw [h0, mul_zero]
    · simp
  rw [← hL, ← hR]; exact hent

private theorem insLastMat_eq_zero_of_fillContent_ne {N p d : ℕ} (ν : Nat.Partition (N + p))
    (F G : Fin N → Fin (d + 1)) (hne : fillContent F ≠ fillContent G) :
    insLastMat (N := N) (p := p) (d := d) ν F G = 0 := by
  have hfc_add : ∀ H : Fin N → Fin (d + 1), ∀ v : Fin (d + 1),
      fillContent (Fin.addCases H (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d + 1)) v =
        fillContent H v + if v = Fin.last d then p else 0 := fun H v => by
    unfold fillContent
    have hcard : #(Finset.univ.filter fun x : Fin (N + p) =>
        (Fin.addCases H (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d + 1)) x = v) =
        #(Finset.univ.filter fun i : Fin N => H i = v) +
        #(Finset.univ.filter fun _j : Fin p => Fin.last d = v) := by
      have h1 : #(Finset.univ.filter fun x : Fin (N + p) =>
          (Fin.addCases H (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d + 1)) x = v) =
          #(Finset.univ.filter fun u : Fin N ⊕ Fin p =>
            (Fin.addCases H (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d +
              1)) (finSumFinEquiv u) = v) := by
        refine Finset.card_bij (fun x _ => finSumFinEquiv.symm x) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.1 hx).2⟩
        · intro x₁ _ x₂ _ h; exact finSumFinEquiv.symm.injective h
        · intro u hu; exact ⟨finSumFinEquiv u, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (Finset.mem_filter.1 hu).2⟩, by simp⟩
      rw [h1]
      have hsplit : (Finset.univ.filter fun u : Fin N ⊕ Fin p =>
          (Fin.addCases H (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d +
            1)) (finSumFinEquiv u) = v) =
          (Finset.univ.filter fun i : Fin N => H i = v).image Sum.inl ∪
          (Finset.univ.filter fun _j : Fin p => Fin.last d = v).image Sum.inr := by
        ext u; cases u with
        | inl i => simp [finSumFinEquiv_apply_left]
        | inr j => by_cases hv : Fin.last d = v <;> simp [hv]
      rw [hsplit, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hu1
          obtain ⟨_, _, h⟩ := Finset.mem_image.1 hu2; simp at h),
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    rw [hcard]; congr 1
    by_cases hv : v = Fin.last d
    · subst hv; simp
    · have : Fin.last d ≠ v := Ne.symm hv
      simp [hv, this]
  have hne' : fillContent (Fin.addCases F (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d +
    1)) ≠
      fillContent (Fin.addCases G (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d + 1)) := by
    intro heq; apply hne; funext v
    have hv := congrFun heq v
    rw [hfc_add F v, hfc_add G v] at hv; omega
  have hcomm := tensorAction_mul_weightProj_comm (d := d + 1) (centralIdempotent ν)
    (fillContent (Fin.addCases F (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d + 1)))
  have hent := congrFun (congrFun hcomm (Fin.addCases F (fun _ : Fin p => Fin.last d)))
    (Fin.addCases G (fun _ : Fin p => Fin.last d))
  simp only [weightProj, Matrix.mul_diagonal, Matrix.diagonal_mul, ↓reduceIte, one_mul,
    ite_eq_right hne'.symm, mul_zero] at hent
  exact hent.symm

private theorem insLastMat_comm_weightProj {N p d : ℕ} (ν : Nat.Partition (N + p))
    (m : Fin (d + 1) → ℕ) :
    insLastMat (N := N) (p := p) (d := d) ν * weightProj (d := d + 1) m =
      weightProj (d := d + 1) m * insLastMat (N := N) (p := p) (d := d) ν := by
  ext F G
  simp only [weightProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hFG : fillContent F = fillContent G
  · rw [hFG]; split_ifs <;> simp
  · rw [insLastMat_eq_zero_of_fillContent_ne ν F G hFG]; split_ifs <;> simp

private theorem insLastMat_comm_branchLift_centralProj {t N p d : ℕ} (ht : t ≤ N)
    (η : Nat.Partition t) (ν : Nat.Partition (N + p)) :
    insLastMat (N := N) (p := p) (d := d) ν * branchLift ht (centralProj (d := d) η) =
      branchLift ht (centralProj (d := d) η) * insLastMat (N := N) (p := p) (d := d) ν := by
  set T := insLastMat (N := N) (p := p) (d := d) ν
  have hPt_comm : T * branchLift (d := d) ht 1 = branchLift (d := d) ht 1 * T := by
    have h1 : (1 : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) =
        ∑ m ∈ (Finset.univ : Finset (Fin t → Fin d)).image fillContent, weightProj (d := d) m := by
      ext f g
      simp only [Matrix.one_apply, Matrix.sum_apply, weightProj, Matrix.diagonal_apply]
      by_cases hfg : f = g
      · subst hfg
        rw [ite_eq_left rfl, Finset.sum_eq_single (fillContent f)]
        · simp
        · intro m _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ f)) hnot
      · rw [ite_eq_right hfg]; symm; exact Finset.sum_eq_zero fun m _ => by simp [hfg]
    rw [h1, branchLift_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [branchLift_weightProj, insLastMat_comm_weightProj]
  have hsum_all : ∑ η' : Nat.Partition t, branchLift ht (centralProj (d := d) η') =
      branchLift (d := d) ht 1 := by
    rw [← branchLift_sum, sum_centralProj_eq_one]
  have hoff : ∀ η₁ η₂ : Nat.Partition t, η₁ ≠ η₂ →
      branchLift ht (centralProj (d := d) η₁) * T * branchLift ht (centralProj (d := d) η₂) =
        0 := by
    intro η₁ η₂ hne
    by_cases hcol₁ : (YoungDiagram.ofPartition η₁).colLen 0 ≤ d
    · by_cases hcol₂ : (YoungDiagram.ofPartition η₂).colLen 0 ≤ d
      · unfold branchLift
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_eq_zero]; right
        rw [smul_eq_zero]; right
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_eq_zero fun π₁ _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun π₂ _ => ?_
        let Q : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ := Matrix.of fun f g =>
          (permTensorMat (d := d + 1) π₁⁻¹ * T * permTensorMat (d := d + 1) π₂)
            (embedLast ht f) (embedLast ht g)
        have hQ_eq : liftCoh ht Q = liftCoh (d := d) ht 1 *
            (permTensorMat (d := d + 1) π₁⁻¹ * T * permTensorMat (d := d + 1) π₂) *
            liftCoh (d := d) ht 1 := by
          ext F G
          by_cases hF : (∀ i : Fin t, (F (blockEquiv ht (Sum.inl i))).val < d) ∧
              (∀ j : Fin (N - t), F (blockEquiv ht (Sum.inr j)) = Fin.last d)
          · by_cases hG : (∀ i : Fin t, (G (blockEquiv ht (Sum.inl i))).val < d) ∧
                (∀ j : Fin (N - t), G (blockEquiv ht (Sum.inr j)) = Fin.last d)
            · set f : Fin t → Fin d := fun i => ⟨(F (blockEquiv ht (Sum.inl i))).val, hF.1 i⟩
              set g : Fin t → Fin d := fun i => ⟨(G (blockEquiv ht (Sum.inl i))).val, hG.1 i⟩
              have hFe : F = embedLast ht f := by
                funext x; obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
                cases u with | inl i => ext; simp [embedLast, f] | inr j => simp [embedLast, hF.2 j]
              have hGe : G = embedLast ht g := by
                funext x; obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
                cases u with | inl i => ext; simp [embedLast, g] | inr j => simp [embedLast, hG.2 j]
              rw [hFe, hGe, liftCoh_embedLast, Matrix.mul_apply,
                sum_embedLast_of_support ht _ (fun H hH => by simp [liftCoh, hH])]
              simp_rw [liftCoh_embedLast, Matrix.one_apply]
              rw [Finset.sum_eq_single g]
              · simp only [↓reduceIte, mul_one]
                rw [Matrix.mul_apply, sum_embedLast_of_support ht _ (fun K hK => by simp
                  [liftCoh, hK])]
                simp_rw [liftCoh_embedLast, Matrix.one_apply]
                rw [Finset.sum_eq_single f]
                · simp [Q]
                · intro k _ hne; simp [Ne.symm hne]
                · simp
              · intro h _ hne; simp [hne]
              · simp
            · simp [Matrix.mul_apply, liftCoh, hG]
          · simp [Matrix.mul_apply, liftCoh, hF]
        have hQU : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
            tensorMat (fun _ : Fin t => (U : Matrix (Fin d) (Fin d) ℂ)) * Q =
              Q * tensorMat (fun _ : Fin t => (U : Matrix (Fin d) (Fin d) ℂ)) := by
          intro U
          set Um : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
          have hT'comm : tensorMat (fun _ : Fin N => blockDiagLast Um) *
                (permTensorMat (d := d + 1) π₁⁻¹ * T * permTensorMat (d := d + 1) π₂) =
              (permTensorMat (d := d + 1) π₁⁻¹ * T * permTensorMat (d := d + 1) π₂) *
                tensorMat (fun _ : Fin N => blockDiagLast Um) := by
            have hP : ∀ ρ : Perm (Fin N),
                tensorMat (fun _ : Fin N => blockDiagLast Um) * permTensorMat (d := d + 1) ρ =
                  permTensorMat (d := d + 1) ρ * tensorMat (fun _ : Fin N => blockDiagLast Um) :=
                    fun ρ => by
              have := (tensorAction_mul_tensorMat (MonoidAlgebra.single ρ (1 : ℂ))
                (blockDiagLast Um)).symm
              simpa [tensorAction_single] using this
            calc tensorMat (fun _ => blockDiagLast Um) * (permTensorMat π₁⁻¹ * T * permTensorMat π₂)
                = (tensorMat (fun _ => blockDiagLast Um) * permTensorMat π₁⁻¹) * T *
                  permTensorMat π₂ := by
                  simp only [Matrix.mul_assoc]
              _ = permTensorMat π₁⁻¹ * (tensorMat (fun _ => blockDiagLast Um) * T) *
                permTensorMat π₂ := by
                  rw [hP]; simp only [Matrix.mul_assoc]
              _ = permTensorMat π₁⁻¹ * T * (tensorMat (fun _ => blockDiagLast Um) *
                permTensorMat π₂) := by
                  rw [insLastMat_comm_blockDiagLast]; simp only [Matrix.mul_assoc]; rfl
              _ = permTensorMat π₁⁻¹ * T * permTensorMat π₂ *
                tensorMat (fun _ => blockDiagLast Um) := by
                  rw [hP]; simp only [Matrix.mul_assoc]
          have hcomm1 : tensorMat (fun _ : Fin N => blockDiagLast Um) * liftCoh (d := d) ht 1 =
              liftCoh (d := d) ht 1 * tensorMat (fun _ : Fin N => blockDiagLast Um) := by
            rw [tensorMat_blockDiagLast_mul_liftCoh, liftCoh_mul_tensorMat_blockDiagLast,
              Matrix.mul_one, Matrix.one_mul]
          have hlift : liftCoh ht (tensorMat (fun _ : Fin t => Um) * Q) =
              liftCoh ht (Q * tensorMat (fun _ : Fin t => Um)) := by
            rw [← tensorMat_blockDiagLast_mul_liftCoh, ← liftCoh_mul_tensorMat_blockDiagLast, hQ_eq]
            calc tensorMat (fun _ => blockDiagLast Um) *
                    (liftCoh ht 1 * (permTensorMat π₁⁻¹ * T * permTensorMat π₂) * liftCoh ht 1)
                = (tensorMat (fun _ => blockDiagLast Um) * liftCoh ht 1) *
                    (permTensorMat π₁⁻¹ * T * permTensorMat π₂) * liftCoh ht 1 :=
                      by simp only [Matrix.mul_assoc]
              _ = liftCoh ht 1 * (tensorMat (fun _ => blockDiagLast Um) *
                    (permTensorMat π₁⁻¹ * T * permTensorMat π₂)) * liftCoh ht 1 := by
                    rw [hcomm1]; simp only [Matrix.mul_assoc]
              _ = liftCoh ht 1 * (permTensorMat π₁⁻¹ * T * permTensorMat π₂) *
                    (tensorMat (fun _ => blockDiagLast Um) * liftCoh ht 1) := by
                    rw [hT'comm]; simp only [Matrix.mul_assoc]
              _ = liftCoh ht 1 * (permTensorMat π₁⁻¹ * T * permTensorMat π₂) * liftCoh ht 1 *
                    tensorMat (fun _ => blockDiagLast Um) :=
                      by rw [hcomm1]; simp only [Matrix.mul_assoc]
          ext f g
          have h1 := congrFun (congrFun hlift (embedLast ht f)) (embedLast ht g)
          rwa [liftCoh_embedLast, liftCoh_embedLast] at h1
        have hzeroQ := centralProj_mul_commU_mul_centralProj_eq_zero η₁ η₂ hne hcol₁ hcol₂ Q hQU
        have h1 : liftCoh ht (centralProj (d := d) η₁) = liftCoh ht (centralProj (d := d) η₁) *
          liftCoh ht 1 := by
          rw [liftCoh_mul, Matrix.mul_one]
        have h2 : liftCoh ht (centralProj (d := d) η₂) = liftCoh ht 1 *
          liftCoh ht (centralProj (d := d) η₂) := by
          rw [liftCoh_mul, Matrix.one_mul]
        calc permTensorMat π₁ * liftCoh ht (centralProj η₁) * permTensorMat π₁⁻¹ * T *
                (permTensorMat π₂ * liftCoh ht (centralProj η₂) * permTensorMat π₂⁻¹)
            = permTensorMat π₁ * (liftCoh ht (centralProj η₁) * liftCoh ht Q *
                liftCoh ht (centralProj η₂)) * permTensorMat π₂⁻¹ := by
              rw [hQ_eq]
              conv_lhs => rw [h1, h2]
              simp only [Matrix.mul_assoc]
          _ = permTensorMat π₁ * liftCoh ht (centralProj η₁ * Q * centralProj η₂) *
            permTensorMat π₂⁻¹ := by
              rw [liftCoh_mul, liftCoh_mul]
          _ = 0 := by rw [hzeroQ, liftCoh_zero, Matrix.mul_zero, Matrix.zero_mul]
      · rw [centralProj_eq_zero_of_lt_colLen η₂ (not_le.1 hcol₂)]
        simp [branchLift, liftCoh_zero]
    · rw [centralProj_eq_zero_of_lt_colLen η₁ (not_le.1 hcol₁)]
      simp [branchLift, liftCoh_zero]
  have h1 : branchLift ht (centralProj (d := d) η) * T =
      branchLift ht (centralProj (d := d) η) * T * branchLift ht (centralProj (d := d) η) := by
    calc branchLift ht (centralProj (d := d) η) * T
        = (branchLift ht (centralProj (d := d) η) * branchLift (d := d) ht 1) * T := by
          rw [branchLift_mul ht _ _ (fun σ => by
            have := centralIdempotent_mul_comm η (MonoidAlgebra.single σ (1 : ℂ))
            simpa [centralProj, map_mul, tensorAction_single] using congrArg (tensorAction (d :=
              d)) this),
            Matrix.mul_one]
      _ = branchLift ht (centralProj (d := d) η) * T * branchLift (d := d) ht 1 := by
          rw [Matrix.mul_assoc, ← hPt_comm, ← Matrix.mul_assoc]
      _ = ∑ η' : Nat.Partition t, branchLift ht (centralProj (d := d) η) * T *
            branchLift ht (centralProj (d := d) η') := by
          rw [← hsum_all, Matrix.mul_sum]
      _ = branchLift ht (centralProj (d := d) η) * T * branchLift ht (centralProj (d := d) η) := by
          rw [Finset.sum_eq_single η]
          · intro η' _ hne; exact hoff η η' (Ne.symm hne)
          · simp
  have h2 : T * branchLift ht (centralProj (d := d) η) =
      branchLift ht (centralProj (d := d) η) * T * branchLift ht (centralProj (d := d) η) := by
    calc T * branchLift ht (centralProj (d := d) η)
        = T * (branchLift (d := d) ht 1 * branchLift ht (centralProj (d := d) η)) := by
          rw [branchLift_mul ht _ _ (fun _ => by rw [Matrix.mul_one, Matrix.one_mul]),
            Matrix.one_mul]
      _ = branchLift (d := d) ht 1 * T * branchLift ht (centralProj (d := d) η) := by
          rw [← Matrix.mul_assoc, hPt_comm]
      _ = ∑ η' : Nat.Partition t, branchLift ht (centralProj (d := d) η') * T *
            branchLift ht (centralProj (d := d) η) := by
          rw [← hsum_all, Matrix.sum_mul, Matrix.sum_mul]
      _ = branchLift ht (centralProj (d := d) η) * T * branchLift ht (centralProj (d := d) η) := by
          rw [Finset.sum_eq_single η]
          · intro η' _ hne; exact hoff η' η hne
          · simp
  rw [h2, ← h1]

/-- Key trace identity relating `Tr(centralProj α * insLastMat ν * liftCoh ht A)` at level `N`
to `Tr(centralProj ν * blockLeftAlg (N ≤ N + p) (centralIdempotent α) * liftCoh (t ≤ N + p)
A)` at level `N + p`. -/
private theorem trace_centralProj_mul_insLastMat_mul_liftCoh {t N p d : ℕ} (ht : t ≤ N)
    (α : Nat.Partition N) (ν : Nat.Partition (N + p))
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    Matrix.trace (centralProj (d := d + 1) α * insLastMat (N := N) (p := p) (d := d) ν *
      liftCoh ht A) =
      Matrix.trace (tensorAction (d := d + 1)
        (centralIdempotent ν * blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α)) *
        liftCoh (ht.trans (Nat.le_add_right N p)) A) := by
  have hblk : ∀ (F G : Fin N → Fin (d + 1)) (g1 g2 : Fin p → Fin (d + 1)),
      tensorAction (d := d + 1) (blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α))
        (Fin.addCases F g1) (Fin.addCases G g2) =
      if g1 = g2 then centralProj (d := d + 1) α F G else 0 := by
    intro F G g1 g2
    have hlin : ∀ z : MonoidAlgebra ℂ (Perm (Fin N)),
        tensorAction (d := d + 1) (blockLeftAlg (Nat.le_add_right N p) z)
          (Fin.addCases F g1) (Fin.addCases G g2) =
        if g1 = g2 then tensorAction (d := d + 1) z F G else 0 := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]; split_ifs <;> simp
      | single σ r =>
        rw [blockLeftAlg_single, tensorAction_single, tensorAction_single, Matrix.smul_apply,
          Matrix.smul_apply, smul_eq_mul, smul_eq_mul, permTensorMat_apply, permTensorMat_apply]
        have hcomp : (Fin.addCases F g1 : Fin (N + p) → Fin (d +
          1)) ∘ ⇑(blockPerm (Nat.le_add_right N p) σ 1) =
            Fin.addCases (F ∘ ⇑σ) g1 := by
          funext x; refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · have hi : Fin.castAdd p i = blockEquiv (Nat.le_add_right N p) (Sum.inl i) :=
              by ext; simp [blockEquiv]
            simp only [Function.comp_apply]
            conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
            have hi2 : blockEquiv (Nat.le_add_right N p) (Sum.inl (σ i)) = Fin.castAdd p (σ i) :=
              by ext; simp [blockEquiv]
            rw [Perm.sumCongr_apply, Sum.map_inl, hi2, Fin.addCases_left, Fin.addCases_left]; rfl
          · have hj : Fin.natAdd N j = blockEquiv (Nat.le_add_right N p)
                (Sum.inr ((finCongr (Nat.add_sub_cancel_left N p)).symm j)) :=
                  by ext; simp [blockEquiv]
            simp only [Function.comp_apply]
            conv_lhs => rw [hj, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
            rw [Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply, ← hj, Fin.addCases_right,
              Fin.addCases_right]
        rw [hcomp]
        have hiff : (Fin.addCases G g2 : Fin (N + p) → Fin (d + 1)) = Fin.addCases (F ∘ ⇑σ) g1 ↔
            G = F ∘ ⇑σ ∧ g1 = g2 := by
          constructor
          · intro h
            refine ⟨funext fun i => ?_, funext fun j => ?_⟩
            · have := congrFun h (Fin.castAdd p i); simpa using this
            · have := congrFun h (Fin.natAdd N j); simpa using this.symm
          · rintro ⟨rfl, rfl⟩; rfl
        simp only [hiff]; split_ifs <;> simp_all
    exact hlin (centralIdempotent α)
  have hemb_add : ∀ f : Fin t → Fin d,
      embedLast (ht.trans (Nat.le_add_right N p)) f =
        Fin.addCases (embedLast ht f) (fun _ : Fin p => Fin.last d) := fun f => by
    funext x; refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · rw [Fin.addCases_left]
      by_cases hi : i.val < t
      · have h1 : Fin.castAdd p i = blockEquiv (ht.trans (Nat.le_add_right N p)) (Sum.inl ⟨i.val,
          hi⟩) := by
          ext; simp [blockEquiv]
        have h2 : i = blockEquiv ht (Sum.inl ⟨i.val, hi⟩) := by ext; simp [blockEquiv]
        conv_lhs => rw [h1]; simp only [embedLast, Equiv.symm_apply_apply]
        conv_rhs => rw [h2]; simp only [embedLast, Equiv.symm_apply_apply]
      · have h1 : Fin.castAdd p i = blockEquiv (ht.trans (Nat.le_add_right N p))
            (Sum.inr ⟨i.val - t, by omega⟩) := by ext; simp [blockEquiv]; omega
        have h2 : i = blockEquiv ht (Sum.inr ⟨i.val - t, by omega⟩) :=
          by ext; simp [blockEquiv]; omega
        conv_lhs => rw [h1]; simp only [embedLast, Equiv.symm_apply_apply]
        conv_rhs => rw [h2]; simp only [embedLast, Equiv.symm_apply_apply]
    · rw [Fin.addCases_right]
      have h1 : Fin.natAdd N j = blockEquiv (ht.trans (Nat.le_add_right N p))
          (Sum.inr ⟨N + j.val - t, by omega⟩) := by ext; simp [blockEquiv]; omega
      conv_lhs => rw [h1]; simp only [embedLast, Equiv.symm_apply_apply]
  rw [← centralIdempotent_mul_comm ν, map_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_embedLast_of_support ht _ (fun F hF => Finset.sum_eq_zero fun G _ => by
    have : liftCoh ht A G F = 0 := by simp [liftCoh, hF]
    rw [this, mul_zero])]
  rw [sum_embedLast_of_support (ht.trans (Nat.le_add_right N p)) _
    (fun F hF => Finset.sum_eq_zero fun G _ => by
    have : liftCoh (ht.trans (Nat.le_add_right N p)) A G F = 0 := by simp [liftCoh, hF]
    rw [this, mul_zero])]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_embedLast_of_support ht _ (fun G hG => by rw [liftCoh_eq_zero_of_not_embed ht A G _ hG,
    mul_zero])]
  rw [sum_embedLast_of_support (ht.trans (Nat.le_add_right N p)) _ (fun G hG => by
    rw [liftCoh_eq_zero_of_not_embed (ht.trans (Nat.le_add_right N p)) A G _ hG, mul_zero])]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [liftCoh_embedLast, liftCoh_embedLast]
  congr 1
  rw [sum_fin_addCases, hemb_add f, hemb_add g]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin p => Fin.last d)]
  · rw [hblk (embedLast ht f) H (fun _ => Fin.last d) (fun _ => Fin.last d), ite_eq_left rfl]
    rfl
  · intro g2 _ hne
    rw [hblk (embedLast ht f) H (fun _ => Fin.last d) g2, ite_eq_right (Ne.symm hne), zero_mul]
  · simp

open scoped Classical in
private theorem residual_mul_highest_weight_proj :
    ∀ {t : ℕ},
    ∀ {N : ℕ},
    ∀ {p : ℕ},
    ∀ {d : ℕ},
    ∀ (ht : t ≤ N),
    ∀ (η : t.Partition),
    ∀ (hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d),
    ∀ (α : N.Partition),
    ∀ (ν : (N + p).Partition),
    let T := insLastMat (N := N) (p := p) (d := d) ν
    let Eα := tensorAction (d := d + 1) (youngIdempotent α)
    let Cα := centralProj (d := d + 1) α
    let Cη := centralProj (d := d) η
    let f0 := hwFill η d hηcol
    let m0 := fillContent f0
    let A_hw : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ := weightProj (d := d) m0 * Cη
    let Phw := branchLift ht A_hw
    ∀ (cν : ℂ),
    let R := Cα * (T - cν • (1 : Matrix (Fin N → Fin (d + 1)) (Fin N → Fin (d + 1)) ℂ)) * Cα
    ∀ (_hRcommS : ∀ π : Perm (Fin N), permTensorMat (d := d + 1) π * R = R * permTensorMat (d :=
      d + 1) π),
    ∀ (_hR_Eα_Phw : R * Eα * Phw = 0),
    R * Phw = 0 := by
  classical
  intro t N p d ht η hηcol α ν T Eα Cα Cη f0 m0 A_hw Phw cν R hRcommS hR_Eα_Phw
  have havg := congrArg (tensorAction (d := d + 1)) (avg_conj_youngIdempotent α)
  simp only [map_smul, map_sum, map_mul, tensorAction_single, one_smul] at havg
  have hsum0 : R * ((N.factorial : ℂ)⁻¹ • ∑ π : Perm (Fin N),
        permTensorMat (d := d + 1) π * Eα * permTensorMat (d := d + 1) π⁻¹) * Phw = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    rw [smul_eq_zero]; right
    refine Finset.sum_eq_zero fun π _ => ?_
    calc R * (permTensorMat π * Eα * permTensorMat π⁻¹) * Phw
        = (R * permTensorMat π) * Eα * (permTensorMat π⁻¹ * Phw) :=
          by simp only [Matrix.mul_assoc]
      _ = permTensorMat π * ((R * Eα * Phw) * permTensorMat π⁻¹) := by
          rw [← hRcommS π, branchLift_comm_permTensorMat]
          simp only [Matrix.mul_assoc]; rfl
      _ = 0 := by rw [hR_Eα_Phw, Matrix.zero_mul, Matrix.mul_zero]
  rw [havg, Matrix.mul_smul, Matrix.smul_mul, smul_eq_zero] at hsum0
  have hRCα : R * Cα = R := by
    simp only [R, Matrix.mul_assoc]; rw [show Cα * Cα = Cα from centralProj_mul_self α]
  rw [← centralProj, hRCα] at hsum0
  exact hsum0.resolve_left (inv_ne_zero (spechtChar_one_ne_zero' α))

open scoped Classical in
private theorem residual_mul_lift_eq_zero :
    ∀ {t : ℕ},
    ∀ {N : ℕ},
    ∀ {p : ℕ},
    ∀ {d : ℕ},
    ∀ (ht : t ≤ N),
    ∀ (η : t.Partition),
    ∀ (hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d),
    ∀ (α : N.Partition),
    ∀ (ν : (N + p).Partition),
    let T := insLastMat (N := N) (p := p) (d := d) ν
    let Cα := centralProj (d := d + 1) α
    let f0 := hwFill η d hηcol
    let m0 := fillContent f0
    ∀ (cν : ℂ),
    let R := Cα * (T - cν • (1 : Matrix (Fin N → Fin (d + 1)) (Fin N → Fin (d + 1)) ℂ)) * Cα
    let Eη := tensorAction (d := d) (youngIdempotent η)
    ∀ (_hR_hw_lift : R * liftCoh ht (youngWeightMat (d := d) η m0) = 0),
    ∀ (_hR_comm_diag : ∀ M : Matrix (Fin d) (Fin d) ℂ,
          tensorMat (fun _ : Fin N => blockDiagLast M) * R = R *
            tensorMat (fun _ : Fin N => blockDiagLast M)),
    R * liftCoh ht Eη = 0 := by
  classical
  intro t N p d ht η hηcol α ν T Cα f0 m0 cν R Eη hR_hw_lift hR_comm_diag
  have hrow0 : ∀ F : Fin N → Fin (d + 1), ∀ g : Fin t → Fin d,
      (R * liftCoh ht Eη) F (embedLast ht g) = 0 := by
    intro F
    let B : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
      Matrix.of fun _ h => (R * liftCoh ht Eη) F (embedLast ht h)
    have hBN : ∀ (r : Fin t → Fin d) (M : Matrix (Fin d) (Fin d) ℂ),
        ∑ h : Fin t → Fin d, B r h * tensorMat (fun _ : Fin t => M) h f0 = 0 := by
      intro r M
      have hC : ∀ M' : Matrix (Fin d) (Fin d) ℂ,
          ∑ a, ∑ b, Matrix.of (fun a b => if b = f0 then B r a else 0) a b *
            tensorMat (fun _ : Fin t => M') a b =
          ∑ h, B r h * tensorMat (fun _ : Fin t => M') h f0 := fun M' => by
        simp only [Matrix.of_apply, ite_mul, zero_mul]
        exact sum_sum_ite_eq_right (fun a b => B r a * tensorMat (fun _ : Fin t => M') a b) f0
      rw [← hC]
      refine tensorPoly_eq_zero_of_unitary _ (fun U _ => ?_) M
      rw [hC]
      have h1 : ∑ h : Fin t → Fin d, B r h * tensorMat (fun _ : Fin t => U) h f0 =
          (R * liftCoh ht (Eη * tensorMat (fun _ : Fin t => U))) F (embedLast ht f0) := by
        rw [← liftCoh_mul_tensorMat_blockDiagLast, ← Matrix.mul_assoc, Matrix.mul_apply,
          sum_embedLast_of_support ht _ (fun H hH => by
            have h0 : (R * liftCoh ht Eη) F H = 0 := by
              rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun K _ => by simp [liftCoh, hH]
            rw [h0, zero_mul])]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [B, Matrix.of_apply]
        congr 1
        have htm := congrFun (congrFun (tensorMat_blockDiagLast_mul_liftCoh ht U
          (1 : Matrix _ _ ℂ))
          (embedLast ht h)) (embedLast ht f0)
        rw [Matrix.mul_one, liftCoh_embedLast, Matrix.mul_apply,
          sum_embedLast_of_support ht _ (fun K hK => by simp [liftCoh, hK])] at htm
        rw [Finset.sum_eq_single f0] at htm
        · rw [liftCoh_embedLast, Matrix.one_apply_eq, mul_one] at htm; exact htm.symm
        · intro k _ hne; rw [liftCoh_embedLast, Matrix.one_apply_ne hne, mul_zero]
        · simp
      rw [h1]
      have hEηU : Eη * tensorMat (fun _ : Fin t => U) = tensorMat (fun _ : Fin t => U) * Eη :=
        tensorAction_mul_tensorMat (youngIdempotent η) U
      have hcol0 : (R * liftCoh ht (tensorMat (fun _ : Fin t => U) * Eη)) F (embedLast ht f0) =
        0 := by
        rw [← tensorMat_blockDiagLast_mul_liftCoh, ← Matrix.mul_assoc, ← hR_comm_diag U,
          Matrix.mul_assoc]
        have hvec : (R * liftCoh ht Eη) *ᵥ Pi.single (embedLast ht f0) 1 = 0 := by
          have hW1 : liftCoh ht Eη *ᵥ Pi.single (embedLast ht f0) 1 =
              liftCoh ht (youngWeightMat (d := d) η m0) *ᵥ Pi.single (embedLast ht f0) 1 := by
            funext H
            simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            by_cases hH : (∀ i : Fin t, (H (blockEquiv ht (Sum.inl i))).val < d) ∧
                (∀ j : Fin (N - t), H (blockEquiv ht (Sum.inr j)) = Fin.last d)
            · set h : Fin t → Fin d := fun i => ⟨(H (blockEquiv ht (Sum.inl i))).val, hH.1 i⟩
              have hHe : H = embedLast ht h := by
                funext x; obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
                cases u with | inl i => ext; simp [embedLast, h] | inr j => simp [embedLast,
                  hH.2 j]
              rw [hHe, liftCoh_embedLast, liftCoh_embedLast, youngWeightMat, weightProj,
                Matrix.mul_diagonal, ite_eq_left rfl, mul_one]
            · rw [liftCoh_eq_zero_of_not_embed ht _ H _ hH,
                liftCoh_eq_zero_of_not_embed ht _ H _ hH]
          rw [← Matrix.mulVec_mulVec, hW1, Matrix.mulVec_mulVec, hR_hw_lift, Matrix.zero_mulVec]
        have h2 : ((tensorMat (fun _ : Fin N => blockDiagLast U) * (R * liftCoh ht Eη)) *ᵥ
            Pi.single (embedLast ht f0) 1) F = 0 := by
          rw [← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_zero, Pi.zero_apply]
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
      rw [hEηU, hcol0]
    have hBA := mul_tensorAction_rowSym_eq_zero η hηcol B hBN
    have hBEη : B * Eη = B := by
      ext r g
      rw [Matrix.mul_apply]
      have h1m : R * liftCoh ht Eη = (R * liftCoh ht Eη) * liftCoh ht Eη := by
        rw [Matrix.mul_assoc R, liftCoh_mul, ← map_mul, youngIdempotent_mul_self]
      have h1 : (R * liftCoh ht Eη) F (embedLast ht g) =
          ((R * liftCoh ht Eη) * liftCoh ht Eη) F (embedLast ht g) := congrFun (congrFun h1m F) _
      conv_rhs => simp only [B, Matrix.of_apply]; rw [h1]
      rw [Matrix.mul_apply, sum_embedLast_of_support ht _ (fun H hH => by
        rw [liftCoh_eq_zero_of_not_embed ht Eη H _ hH, mul_zero])]
      refine Finset.sum_congr rfl fun h _ => by rw [liftCoh_embedLast]; rfl
    rw [← hBEη, Matrix.mul_assoc, tensorAction_youngIdempotent_mul_rowSym, Matrix.mul_smul] at hBA
    have hcard : (#(YoungTab.rowStab (tabCell η)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (YoungTab.one_mem_rowStab _))
    have hB0 : B = 0 := (smul_eq_zero.1 (by rwa [hBEη] at hBA)).resolve_left hcard
    intro g
    have := congrFun (congrFun hB0 f0) g
    simpa [B] using this
  ext F G
  rw [Matrix.zero_apply]
  by_cases hG : (∀ i : Fin t, (G (blockEquiv ht (Sum.inl i))).val < d) ∧
      (∀ j : Fin (N - t), G (blockEquiv ht (Sum.inr j)) = Fin.last d)
  · set g : Fin t → Fin d := fun i => ⟨(G (blockEquiv ht (Sum.inl i))).val, hG.1 i⟩
    have hGe : G = embedLast ht g := by
      funext x; obtain ⟨u, rfl⟩ := (blockEquiv ht).surjective x
      cases u with | inl i => ext; simp [embedLast, g] | inr j => simp [embedLast, hG.2 j]
    rw [hGe]; exact hrow0 F g
  · rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun H _ => by simp [liftCoh, hG]

/-- Existence of the scalar eigenvalue of `insLastMat ν` on `centralProj α * branchLift ht
(centralProj η)`. -/
private theorem centralProj_mul_insLastMat_mul_branchLift_exists {t N p d : ℕ} (ht : t ≤ N)
    (η : Nat.Partition t) (hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d)
    (α : Nat.Partition N)
    (hhor_ηα : IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition α))
    (ν : Nat.Partition (N + p)) :
    ∃ cν : ℂ,
      centralProj (d := d + 1) α * insLastMat (N := N) (p := p) (d := d) ν *
          branchLift ht (centralProj (d := d) η) =
        cν • (centralProj (d := d + 1) α * branchLift ht (centralProj (d := d) η)) := by
  set T := insLastMat (N := N) (p := p) (d := d) ν
  set Eα := tensorAction (d := d + 1) (youngIdempotent α)
  set Cα := centralProj (d := d + 1) α
  set Cη := centralProj (d := d) η
  set Pη := branchLift ht Cη
  set f0 := hwFill η d hηcol
  set m0 := fillContent f0
  set A_hw : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ := weightProj (d := d) m0 * Cη
  have hCη_comm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * Cη = Cη * permTensorMat (d :=
    d) σ := fun σ => by
    have := centralIdempotent_mul_comm η (MonoidAlgebra.single σ (1 : ℂ))
    simpa [Cη, centralProj, map_mul, tensorAction_single] using congrArg (tensorAction (d :=
      d)) this
  have hW_comm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * weightProj (d := d) m0 =
      weightProj (d := d) m0 * permTensorMat (d := d) σ := fun σ => by
    have := tensorAction_mul_weightProj_comm (d := d) (MonoidAlgebra.single σ (1 : ℂ)) m0
    simpa [tensorAction_single] using this
  have hAhw_comm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A_hw = A_hw *
    permTensorMat (d := d) σ := fun σ => by
    calc permTensorMat (d := d) σ * A_hw
        = (permTensorMat (d := d) σ * weightProj (d := d) m0) * Cη := (Matrix.mul_assoc _ _ _).symm
      _ = weightProj (d := d) m0 * (permTensorMat (d := d) σ * Cη) := by rw [hW_comm σ,
        Matrix.mul_assoc]
      _ = A_hw * permTensorMat (d := d) σ := by rw [hCη_comm σ, ← Matrix.mul_assoc]
  have hAhw_idem : A_hw * A_hw = A_hw := by
    have hWC : Cη * weightProj (d := d) m0 = weightProj (d := d) m0 * Cη :=
      tensorAction_mul_weightProj_comm (centralIdempotent η) m0
    calc A_hw * A_hw = weightProj (d := d) m0 * (Cη * weightProj (d := d) m0) * Cη := by
          simp only [A_hw, Matrix.mul_assoc]
      _ = (weightProj (d := d) m0 * weightProj (d := d) m0) * (Cη * Cη) := by
          rw [hWC]; simp only [Matrix.mul_assoc]
      _ = A_hw := by rw [weightProj_mul_self, centralProj_mul_self η]
  have hAhw_Cη : Cη * A_hw = A_hw := by
    calc Cη * A_hw = (Cη * weightProj (d := d) m0) * Cη := (Matrix.mul_assoc _ _ _).symm
      _ = weightProj (d := d) m0 * (Cη * Cη) := by
          rw [show Cη * weightProj (d := d) m0 = weightProj (d := d) m0 * Cη from
            tensorAction_mul_weightProj_comm (centralIdempotent η) m0, Matrix.mul_assoc]
      _ = A_hw := by rw [centralProj_mul_self η]
  set Phw := branchLift ht A_hw
  have hPhw_idem : Phw * Phw = Phw := by rw [branchLift_mul ht _ _ hAhw_comm, hAhw_idem]
  have hPhw_eq : Phw = weightProj (d := d + 1) (Fin.snoc m0 (N - t)) * Pη := by
    rw [← branchLift_weightProj ht m0, branchLift_mul ht _ _ hW_comm]
  set H := Eα * Phw
  have hH_idem : H * H = H := by
    calc H * H = Eα * (Phw * Eα) * Phw := by simp only [H, Matrix.mul_assoc]
      _ = (Eα * Eα) * (Phw * Phw) := by
          rw [← branchLift_comm_tensorAction ht A_hw (youngIdempotent α)]
          simp only [Matrix.mul_assoc]; rfl
      _ = H := by rw [← map_mul, youngIdempotent_mul_self, hPhw_idem]
  have hH_tr : Matrix.trace H = 1 := by
    rw [trace_youngIdempotent_mul_branchLift ht η α A_hw hAhw_comm hAhw_Cη, ite_eq_left hhor_ηα,
      trace_weightProj_mul_centralProj_hwFill η hηcol, div_self (spechtChar_one_ne_zero' η)]
  have hTH_comm : T * H = H * T := by
    have hTPhw : T * Phw = Phw * T := by
      rw [hPhw_eq, ← Matrix.mul_assoc, insLastMat_comm_weightProj, Matrix.mul_assoc,
        insLastMat_comm_branchLift_centralProj, ← Matrix.mul_assoc]
    calc T * H = (T * Eα) * Phw := (Matrix.mul_assoc _ _ _).symm
      _ = Eα * (T * Phw) := by rw [← insLastMat_comm_tensorAction, Matrix.mul_assoc]
      _ = H * T := by rw [hTPhw, ← Matrix.mul_assoc]
  obtain ⟨cν, hcν⟩ := rankOne_idem_comm_eq_smul H T hH_idem hH_tr hTH_comm
  refine ⟨cν, ?_⟩
  set R := Cα * (T - cν • (1 : Matrix (Fin N → Fin (d + 1)) (Fin N → Fin (d + 1)) ℂ)) * Cα
  have hRcommS : ∀ π : Perm (Fin N), permTensorMat (d := d + 1) π * R = R * permTensorMat (d :=
    d + 1) π := by
    intro π
    have hCcomm : permTensorMat (d := d + 1) π * Cα = Cα * permTensorMat (d := d + 1) π := by
      have := centralIdempotent_mul_comm α (MonoidAlgebra.single π (1 : ℂ))
      simpa [Cα, centralProj, map_mul, tensorAction_single] using congrArg (tensorAction (d :=
        d + 1)) this
    have hsub : permTensorMat (d := d + 1) π * (T - cν • 1) = (T - cν • 1) * permTensorMat (d :=
      d + 1) π := by
      rw [Matrix.mul_sub, Matrix.sub_mul, insLastMat_comm_permTensorMat, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    calc permTensorMat π * (Cα * (T - cν • 1) * Cα)
        = (permTensorMat π * Cα) * (T - cν • 1) * Cα := by simp only [Matrix.mul_assoc]
      _ = Cα * (permTensorMat π * (T - cν • 1)) * Cα := by rw [hCcomm]; simp only [Matrix.mul_assoc]
      _ = Cα * (T - cν • 1) * (permTensorMat π * Cα) := by rw [hsub]; simp only [Matrix.mul_assoc]
      _ = Cα * (T - cν • 1) * Cα * permTensorMat π := by rw [hCcomm]; simp only [Matrix.mul_assoc]
  have hR_Eα_Phw : R * Eα * Phw = 0 := by
    have hCE : Cα * Eα = Eα := by
      have h1 : centralIdempotent α * youngIdempotent α = youngIdempotent α := by
        have hsy := centralIdempotent_mul_apply α α ⟨youngSymmetrizer α, ⟨1, by simp⟩⟩
        simp only [↓reduceIte, one_smul] at hsy
        unfold youngIdempotent; rw [mul_smul_comm, hsy]
      simpa [Cα, Eα, centralProj, map_mul] using congrArg (tensorAction (d := d + 1)) h1
    have hsubH : (T - cν • 1) * H = 0 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hcν, sub_self]
    calc R * Eα * Phw
        = Cα * ((T - cν • 1) * ((Cα * Eα) * Phw)) := by simp only [R, Matrix.mul_assoc]
      _ = Cα * ((T - cν • 1) * H) := by rw [hCE]
      _ = 0 := by rw [hsubH, Matrix.mul_zero]
  have hR_Phw : R * Phw = 0 :=
    @residual_mul_highest_weight_proj t N p d ht η hηcol α ν cν hRcommS hR_Eα_Phw
  set Eη := tensorAction (d := d) (youngIdempotent η)
  have hR_hw_lift : R * liftCoh ht (youngWeightMat (d := d) η m0) = 0 := by
    have hCηEη : Cη * Eη = Eη := by
      have h1 : centralIdempotent η * youngIdempotent η = youngIdempotent η := by
        have hsy := centralIdempotent_mul_apply η η ⟨youngSymmetrizer η, ⟨1, by simp⟩⟩
        simp only [↓reduceIte, one_smul] at hsy
        unfold youngIdempotent; rw [mul_smul_comm, hsy]
      simpa [Cη, Eη, centralProj, map_mul] using congrArg (tensorAction (d := d)) h1
    have hprod : Phw * liftCoh ht Eη = liftCoh ht (youngWeightMat (d := d) η m0) := by
      rw [branchLift_mul_liftCoh ht A_hw Eη hAhw_comm]
      congr 1
      calc A_hw * Eη = weightProj (d := d) m0 * (Cη * Eη) := by simp only [A_hw, Matrix.mul_assoc]
        _ = weightProj (d := d) m0 * Eη := by rw [hCηEη]
        _ = youngWeightMat (d := d) η m0 := (tensorAction_mul_weightProj_comm
          (youngIdempotent η) m0).symm
    calc R * liftCoh ht (youngWeightMat (d := d) η m0)
        = R * (Phw * liftCoh ht Eη) := by rw [← hprod]
      _ = (R * Phw) * liftCoh ht Eη := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hR_Phw, Matrix.zero_mul]
  have hR_comm_diag : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      tensorMat (fun _ : Fin N => blockDiagLast M) * R = R *
        tensorMat (fun _ : Fin N => blockDiagLast M) := by
    intro M
    have hCαM : tensorMat (fun _ : Fin N => blockDiagLast M) * Cα = Cα *
      tensorMat (fun _ : Fin N => blockDiagLast M) :=
      (tensorAction_mul_tensorMat (centralIdempotent α) (blockDiagLast M)).symm
    have hsub : tensorMat (fun _ : Fin N => blockDiagLast M) * (T - cν • 1) =
        (T - cν • 1) * tensorMat (fun _ : Fin N => blockDiagLast M) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, insLastMat_comm_blockDiagLast, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    calc tensorMat (fun _ => blockDiagLast M) * (Cα * (T - cν • 1) * Cα)
        = (tensorMat (fun _ => blockDiagLast M) * Cα) * (T - cν • 1) * Cα :=
          by simp only [Matrix.mul_assoc]
      _ = Cα * (tensorMat (fun _ => blockDiagLast M) * (T - cν • 1)) * Cα :=
        by rw [hCαM]; simp only [Matrix.mul_assoc]
      _ = Cα * (T - cν • 1) * (tensorMat (fun _ => blockDiagLast M) * Cα) :=
        by rw [hsub]; simp only [Matrix.mul_assoc]
      _ = Cα * (T - cν • 1) * Cα * tensorMat (fun _ => blockDiagLast M) :=
        by rw [hCαM]; simp only [Matrix.mul_assoc]
  have hR_Eη : R * liftCoh ht Eη = 0 :=
    @residual_mul_lift_eq_zero t N p d ht η hηcol α ν cν hR_hw_lift hR_comm_diag
  have hR_Cη : R * liftCoh ht Cη = 0 := by
    have havg := congrArg (tensorAction (d := d)) (avg_conj_youngIdempotent η)
    simp only [map_smul, map_sum, map_mul, tensorAction_single, one_smul] at havg
    have hsum0 : R * liftCoh ht ((t.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin t),
          permTensorMat (d := d) σ * Eη * permTensorMat (d := d) σ⁻¹) = 0 := by
      rw [liftCoh_smul, liftCoh_sum, Matrix.mul_smul, Matrix.mul_sum, smul_eq_zero]; right
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hconj : liftCoh ht (permTensorMat (d := d) σ * Eη * permTensorMat (d := d) σ⁻¹) =
          permTensorMat (d := d + 1) (blockPerm ht σ 1) * liftCoh ht Eη *
            permTensorMat (d := d + 1) (blockPerm ht σ⁻¹ 1) := by
        rw [permTensorMat_blockPerm_mul_liftCoh, liftCoh_mul_permTensorMat_blockPerm]
      rw [hconj]
      calc R * (permTensorMat (blockPerm ht σ 1) * liftCoh ht Eη *
        permTensorMat (blockPerm ht σ⁻¹ 1))
          = permTensorMat (blockPerm ht σ 1) * (R * liftCoh ht Eη) *
            permTensorMat (blockPerm ht σ⁻¹ 1) := by
            rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, ← hRcommS]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hR_Eη, Matrix.mul_zero, Matrix.zero_mul]
    rw [havg, liftCoh_smul, Matrix.mul_smul, smul_eq_zero] at hsum0
    exact hsum0.resolve_left (inv_ne_zero (spechtChar_one_ne_zero' η))
  have hR_Pη : R * Pη = 0 := by
    unfold Pη branchLift
    rw [Matrix.mul_smul, Matrix.mul_sum, smul_eq_zero]; right
    refine Finset.sum_eq_zero fun π _ => ?_
    calc R * (permTensorMat π * liftCoh ht Cη * permTensorMat π⁻¹)
        = permTensorMat π * (R * liftCoh ht Cη) * permTensorMat π⁻¹ := by
          rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, ← hRcommS]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hR_Cη, Matrix.mul_zero, Matrix.zero_mul]
  have h1 : R * Pη = Cα * T * Pη - cν • (Cα * Pη) := by
    have hTCα : T * Cα = Cα * T := (insLastMat_comm_tensorAction ν (centralIdempotent α)).symm
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one]
    rw [Matrix.mul_assoc Cα T Cα, hTCα, ← Matrix.mul_assoc Cα Cα T,
      show Cα * Cα = Cα from centralProj_mul_self α]
  exact sub_eq_zero.1 (h1.symm.trans hR_Pη)

private theorem eigenW_lastConst_eq_insLastMat {N p d : ℕ} (α : Nat.Partition N)
    (ν : Nat.Partition (N + p)) (v : (Fin N → Fin (d + 1)) → ℂ) :
    eigenW v (Pi.single (fun _ : Fin p => Fin.last d) 1) α ν =
      star v ⬝ᵥ ((centralProj (d := d + 1) α * insLastMat (N := N) (p := p) (d := d) ν *
        centralProj (d := d + 1) α) *ᵥ v) := by
  set wy : (Fin p → Fin (d + 1)) → ℂ := Pi.single (fun _ : Fin p => Fin.last d) 1
  set Cα := centralProj (d := d + 1) α
  have h1 : star v ⬝ᵥ ((Cα * insLastMat (N := N) (p := p) (d := d) ν * Cα) *ᵥ v) =
      star (Cα *ᵥ v) ⬝ᵥ (insLastMat (N := N) (p := p) (d := d) ν *ᵥ (Cα *ᵥ v)) := by
    symm
    rw [Matrix.star_mulVec, centralProj_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [h1]
  have h2 : eigenW v wy α ν =
      star (prodT (Cα *ᵥ v) wy) ⬝ᵥ (centralProj (d := d + 1) ν *ᵥ prodT (Cα *ᵥ v) wy) := by
    unfold eigenW
    have halg : blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α) * centralIdempotent ν =
        blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α) * centralIdempotent ν *
          blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α) := by
      rw [mul_assoc, ← centralIdempotent_mul_comm ν, ← mul_assoc, ← map_mul,
        centralIdempotent_mul_self]
    rw [halg, map_mul, map_mul,
      star_dotProduct_mul_mul_mulVec _ _
        (tensorAction_blockLeftAlg_centralIdempotent_conjTranspose α),
      tensorAction_blockLeftAlg_mulVec_prodT]
    rfl
  rw [h2]
  set u := Cα *ᵥ v
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply]
  rw [sum_fin_addCases]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin p => Fin.last d)]
  · simp only [prodT, wy, Pi.single_apply, ↓reduceIte, mul_one,
      show (Fin.addCases F (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d +
        1)) ∘ Fin.castAdd p = F from
        funext fun i => by simp,
      show (Fin.addCases F (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d +
        1)) ∘ Fin.natAdd N =
        (fun _ : Fin p => Fin.last d) from funext fun j => by simp]
    congr 1
    rw [sum_fin_addCases]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin p => Fin.last d)]
    · simp only [↓reduceIte, mul_one, insLastMat, Matrix.of_apply,
        show (Fin.addCases G (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d +
          1)) ∘ Fin.castAdd p = G from
          funext fun i => by simp,
        show (Fin.addCases G (fun _ : Fin p => Fin.last d) : Fin (N + p) → Fin (d +
          1)) ∘ Fin.natAdd N =
          (fun _ : Fin p => Fin.last d) from funext fun j => by simp]
    · intro g2 _ hne
      simp only [hne, ↓reduceIte, mul_zero,
        show (Fin.addCases G g2 : Fin (N + p) → Fin (d + 1)) ∘ Fin.natAdd N =
          g2 from funext fun j => by simp]
    · simp
  · intro g1 _ hne
    simp only [prodT, wy, Pi.single_apply, hne, ↓reduceIte, mul_zero, star_zero, zero_mul,
      show (Fin.addCases F g1 : Fin (N + p) → Fin (d + 1)) ∘ Fin.natAdd N =
        g1 from funext fun j => by simp]
  · simp

open Classical in
open scoped Classical ComplexOrder in
private theorem branch_comparison_scalar :
    ∀ {t : ℕ},
    ∀ {N : ℕ},
    ∀ {p : ℕ},
    ∀ {d : ℕ},
    ∀ (ht : t ≤ N),
    ∀ (η : Nat.Partition t),
    ∀ (_hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d),
    ∀ (α : Nat.Partition N),
    ∀ (_hhor_ηα : IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition α)),
    ∀ (ν : Nat.Partition (N + p)),
    let T := insLastMat (N := N) (p := p) (d := d) ν
    let Cα := centralProj (d := d + 1) α
    let Cη := centralProj (d := d) η
    let Pη := branchLift ht Cη
    ∀ (cν : ℂ),
    ∀ (_hmain_c : Cα * T * Pη = cν • (Cα * Pη)),
    ∀ (_htr_RHS : Matrix.trace (Cα * Pη) = (spechtChar α 1 / spechtChar η 1) * Matrix.trace Cη),
    ∀ (_htr_RHS_ne : Matrix.trace (Cα * Pη) ≠ 0),
    ∀ (_htr_LHS : Matrix.trace (Cα * T * Pη) =
      (N.factorial : ℂ) / (t.factorial * (N - t).factorial : ℕ) *
        ((t.factorial * (N + p - t).factorial : ℕ) * Matrix.trace Cη /
          ((N + p).factorial * spechtChar η 1 ^ 2) *
          (spechtChar ν 1 * LinearMap.trace ℂ (spechtSpace ν)
            (spechtAct ν (blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
              centralIdempotent ν * symIdemTail (ht.trans (Nat.le_add_right N p)) *
              blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α)))))),
    cν =
    if IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition ν) ∧
        YoungDiagram.ofPartition α ≤ YoungDiagram.ofPartition ν then
      (spechtChar ν 1 / (((N + p).choose p : ℕ) : ℂ) / spechtChar α 1) *
        ((sliceWeight ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition α).cells)
            ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition η).cells) : ℚ) : ℂ)
    else 0 := by
  classical
  intro t N p d ht η hηcol α hhor_ηα ν T Cα Cη Pη cν hmain_c htr_RHS htr_RHS_ne htr_LHS
  have htr_eq := congrArg Matrix.trace hmain_c
  rw [Matrix.trace_smul, smul_eq_mul, htr_LHS] at htr_eq
  split_ifs with hcond
  · obtain ⟨hhor_ην, hαν⟩ := hcond
    set P_alg := blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
      centralIdempotent ν * symIdemTail (ht.trans (Nat.le_add_right N p))
    have hP_idem : P_alg * P_alg = P_alg := by
      simp only [P_alg]
      rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm ν _).symm
        (symIdemTail_mul_comm_blockLeftAlg _ _) (centralIdempotent_mul_comm ν _),
        ← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self, symIdemTail_mul_self]
    have htr_P : LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν P_alg) = spechtChar η 1 := by
      have hPe : P_alg = (blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
          symIdemTail (ht.trans (Nat.le_add_right N p))) * centralIdempotent ν := by
        simp only [P_alg, mul_assoc, ← centralIdempotent_mul_comm]
      rw [hPe, spechtAct_mul, spechtAct_centralIdempotent, ite_eq_left rfl, one_smul,
        LinearMap.comp_id, trace_blockLeftAlg_centralIdempotent_mul_symIdemTail,
          ite_eq_left hhor_ην]
    have hslice := pieri_slice_alg_id_tail ht (Nat.le_add_right N p) η α ν hhor_ην hhor_ηα.1 hαν
    have htr_slice : LinearMap.trace ℂ (spechtSpace ν)
          (spechtAct ν (P_alg * blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α))) =
        ((sliceWeight ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition α).cells)
            ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition η).cells) /
            ((((N + p) - t).choose ((N + p) - N) : ℕ) : ℚ) : ℚ) : ℂ) * spechtChar η 1 := by
      calc LinearMap.trace ℂ (spechtSpace ν)
            (spechtAct ν (P_alg * blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α)))
          = LinearMap.trace ℂ (spechtSpace ν)
              (spechtAct ν (P_alg * P_alg * blockLeftAlg (Nat.le_add_right N p)
                (centralIdempotent α))) := by
            rw [hP_idem]
        _ = LinearMap.trace ℂ (spechtSpace ν)
              (spechtAct ν (P_alg * blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α) *
                P_alg)) := by
            rw [mul_assoc P_alg P_alg, spechtAct_mul, LinearMap.trace_comp_comm',
              ← spechtAct_mul, ← mul_assoc]
        _ = _ := by rw [hslice, spechtAct_smul, map_smul, smul_eq_mul, htr_P]
    rw [htr_slice, htr_RHS] at htr_eq
    have hsubp : N + p - N = p := Nat.add_sub_cancel_left N p
    have hchoose_eq : ((N + p - t).choose p * (N - t).factorial * p.factorial : ℕ) = (N +
      p - t).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show p ≤ N + p - t by omega)
      have h2 : N + p - t - p = N - t := by omega
      rw [h2] at h1; linarith
    have hchoose_np : ((N + p).choose p * N.factorial * p.factorial : ℕ) = (N + p).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left p N)
      rw [Nat.add_sub_cancel] at h1; linarith
    have hchoose_eqC : ((((N + p - t).choose p : ℕ) : ℂ) * ((N - t).factorial : ℂ) *
      (p.factorial : ℂ)) =
        ((N + p - t).factorial : ℂ) := by exact_mod_cast hchoose_eq
    have hchoose_npC : ((((N + p).choose p : ℕ) : ℂ) * (N.factorial : ℂ) * (p.factorial : ℂ)) =
        ((N + p).factorial : ℂ) := by exact_mod_cast hchoose_np
    rw [hsubp, Rat.cast_div, Rat.cast_natCast] at htr_eq
    have hfac_ne : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hNt_ne : ((N - t).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hNpt_ne : ((N + p - t).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hNp_ne : ((N + p).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hN_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hp_ne : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hch1_ne : (((N + p - t).choose p : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    have hch2_ne : (((N + p).choose p : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left p N)).ne'
    have hfα_ne : spechtChar α 1 ≠ 0 := spechtChar_one_ne_zero' α
    have hfη_ne : spechtChar η 1 ≠ 0 := spechtChar_one_ne_zero' η
    have htrCη_ne : Matrix.trace Cη ≠ 0 := trace_centralProj_ne_zero η hηcol
    have hcancel : cν * ((spechtChar α 1 / spechtChar η 1) * Matrix.trace Cη) =
        ((spechtChar ν 1 / (((N + p).choose p : ℕ) : ℂ) / spechtChar α 1) *
          ((sliceWeight ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition α).cells)
              ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition η).cells) : ℚ) :
                ℂ)) *
        ((spechtChar α 1 / spechtChar η 1) * Matrix.trace Cη) := by
      rw [← htr_eq, Nat.cast_mul, Nat.cast_mul, ← hchoose_eqC, ← hchoose_npC]
      field_simp [hfac_ne, hNt_ne, hNpt_ne, hNp_ne, hN_ne, hp_ne, hch1_ne, hch2_ne, hfα_ne,
        hfη_ne, htrCη_ne]
    exact mul_right_cancel₀ (mul_ne_zero (div_ne_zero hfα_ne hfη_ne) htrCη_ne) hcancel
  · by_cases hhor_ην : IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition ν)
    · have hnot_le : ¬ YoungDiagram.ofPartition α ≤ YoungDiagram.ofPartition ν :=
        fun h => hcond ⟨hhor_ην, h⟩
      have hnot_hor : ¬ IsHorizStripOver (YoungDiagram.ofPartition α)
        (YoungDiagram.ofPartition ν) :=
        fun h => hnot_le h.1
      have hCαT0 : Cα * T * Cα = 0 := by
        refine matrix_eq_of_quad_eq _ 0 fun v => ?_
        rw [Matrix.zero_mulVec, dotProduct_zero]
        set wy : (Fin p → Fin (d + 1)) → ℂ := Pi.single (fun _ : Fin p => Fin.last d) 1
        have hwy : IsSymT wy := fun τ g => by
          simp only [wy, Pi.single_apply]
          have hiff : g ∘ ⇑τ = (fun _ : Fin p => Fin.last d) ↔ g =
            (fun _ : Fin p => Fin.last d) := by
            constructor
            · intro h; funext j; have := congrFun h (τ⁻¹ j); simpa using this
            · intro h; rw [h]; rfl
          simp only [hiff]
        rw [← eigenW_lastConst_eq_insLastMat α ν v]
        exact eigenW_eq_zero_of_not_horiz v wy hwy hnot_hor
      have hzero : Cα * T * Pη = 0 := by
        have h1 : Cα * T = Cα * T * Cα := by
          rw [Matrix.mul_assoc,
            show T * Cα = Cα * T from (insLastMat_comm_tensorAction ν (centralIdempotent α)).symm,
            ← Matrix.mul_assoc, show Cα * Cα = Cα from centralProj_mul_self α]
        rw [h1, hCαT0, Matrix.zero_mul]
      have htr0 : Matrix.trace (Cα * T * Pη) = 0 := by rw [hzero, Matrix.trace_zero]
      rw [htr_LHS] at htr0
      rw [htr0] at htr_eq
      exact (mul_eq_zero.1 htr_eq.symm).resolve_right htr_RHS_ne
    · set P_alg := blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
        centralIdempotent ν * symIdemTail (ht.trans (Nat.le_add_right N p))
      have hP_zero : P_alg = 0 := by
        have hP_idem : P_alg * P_alg = P_alg := by
          simp only [P_alg]
          rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm ν _).symm
            (symIdemTail_mul_comm_blockLeftAlg _ _) (centralIdempotent_mul_comm ν _),
            ← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self,
              symIdemTail_mul_self]
        have hP_star : starAlg P_alg = P_alg := by
          have hPe : P_alg = (blockLeftAlg (ht.trans (Nat.le_add_right N p))
            (centralIdempotent η) *
              symIdemTail (ht.trans (Nat.le_add_right N p))) * centralIdempotent ν := by
            simp only [P_alg, mul_assoc, ← centralIdempotent_mul_comm]
          rw [hPe, starAlg_mul, starAlg_mul, starAlg_centralIdempotent, starAlg_symIdemTail,
            starAlg_blockLeftAlg, starAlg_centralIdempotent, symIdemTail_mul_comm_blockLeftAlg,
            ← centralIdempotent_mul_comm]
        refine eq_zero_of_herm_idem_of_trace_zero P_alg hP_idem hP_star fun β => ?_
        have hPe : P_alg = (blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
            symIdemTail (ht.trans (Nat.le_add_right N p))) * centralIdempotent ν := by
          simp only [P_alg, mul_assoc, ← centralIdempotent_mul_comm]
        rw [hPe, spechtAct_mul, spechtAct_centralIdempotent]
        by_cases hβ : ν = β
        · subst hβ; rw [ite_eq_left rfl, one_smul, LinearMap.comp_id,
            trace_blockLeftAlg_centralIdempotent_mul_symIdemTail, ite_eq_right hhor_ην]
        · rw [ite_eq_right hβ, zero_smul, LinearMap.comp_zero, map_zero]
      have hsz : spechtAct ν (0 : MonoidAlgebra ℂ (Perm (Fin (N + p)))) = 0 := by
        ext ⟨x, hx⟩; simp [spechtAct]
      rw [hP_zero, zero_mul, hsz, LinearMap.map_zero, mul_zero, mul_zero, mul_zero] at htr_eq
      exact (mul_eq_zero.1 htr_eq.symm).resolve_right htr_RHS_ne

open scoped Classical in
/-- **Pointwise Formula (1)**: on the `(α, η)` branching isotypic space
`centralProj α * branchLift ht (centralProj η)`, the `Fin.last d`-insertion operator `insLastMat ν`
acts as the exact scalar `(f^ν / (C(N + p, p) * f^α)) * w(ν \ α, ν \ η)` (or `0` when `¬
(IsHorizStripOver η ν ∧ α ≤ ν)`). -/
private theorem centralProj_mul_insLastMat_mul_branchLift {t N p d : ℕ} (ht : t ≤ N)
    (η : Nat.Partition t) (hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d)
    (α : Nat.Partition N)
    (hhor_ηα : IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition α))
    (ν : Nat.Partition (N + p)) :
    centralProj (d := d + 1) α * insLastMat (N := N) (p := p) (d := d) ν *
        branchLift ht (centralProj (d := d) η) =
      (if IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition ν) ∧
          YoungDiagram.ofPartition α ≤ YoungDiagram.ofPartition ν then
        (spechtChar ν 1 / (((N + p).choose p : ℕ) : ℂ) / spechtChar α 1) *
          ((sliceWeight ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition α).cells)
              ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition η).cells) : ℚ) : ℂ)
      else 0) • (centralProj (d := d + 1) α * branchLift ht (centralProj (d := d) η)) := by
  set T := insLastMat (N := N) (p := p) (d := d) ν
  set Cα := centralProj (d := d + 1) α
  set Cη := centralProj (d := d) η
  set Pη := branchLift ht Cη
  have hCη_comm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * Cη = Cη * permTensorMat (d :=
    d) σ := fun σ => by
    have := centralIdempotent_mul_comm η (MonoidAlgebra.single σ (1 : ℂ))
    simpa [Cη, centralProj, map_mul, tensorAction_single] using congrArg (tensorAction (d :=
      d)) this
  obtain ⟨cν, hmain_c⟩ := centralProj_mul_insLastMat_mul_branchLift_exists ht η hηcol α hhor_ηα ν
  have htr_RHS : Matrix.trace (Cα * Pη) = (spechtChar α 1 / spechtChar η 1) * Matrix.trace Cη := by
    rw [trace_centralProj_mul_branchLift ht η α Cη hCη_comm (centralProj_mul_self η),
      ite_eq_left hhor_ηα]
  have htr_RHS_ne : Matrix.trace (Cα * Pη) ≠ 0 := by
    rw [htr_RHS]
    exact mul_ne_zero (div_ne_zero (spechtChar_one_ne_zero' α) (spechtChar_one_ne_zero' η))
      (trace_centralProj_ne_zero η hηcol)
  have htr_LHS : Matrix.trace (Cα * T * Pη) =
      (((N.factorial : ℂ) / ((t.factorial * (N - t).factorial : ℕ) : ℂ))) *
        Matrix.trace (tensorAction (d := d + 1)
          (centralIdempotent ν * blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α)) *
          liftCoh (ht.trans (Nat.le_add_right N p)) Cη) := by
    unfold Pη branchLift
    rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
    have hterm : ∀ π : Perm (Fin N),
        Matrix.trace (Cα * T * (permTensorMat (d := d + 1) π * liftCoh ht Cη *
          permTensorMat (d := d + 1) π⁻¹)) =
        Matrix.trace (Cα * T * liftCoh ht Cη) := fun π => by
      have hcomm : permTensorMat (d := d + 1) π * (Cα * T) = (Cα * T) * permTensorMat (d := d +
        1) π := by
        have hC : permTensorMat (d := d + 1) π * Cα = Cα * permTensorMat (d := d + 1) π := by
          have := centralIdempotent_mul_comm α (MonoidAlgebra.single π (1 : ℂ))
          simpa [Cα, centralProj, map_mul, tensorAction_single] using congrArg (tensorAction
            (d := d + 1)) this
        rw [← Matrix.mul_assoc, hC, Matrix.mul_assoc, insLastMat_comm_permTensorMat,
          ← Matrix.mul_assoc]
      calc Matrix.trace (Cα * T * (permTensorMat π * liftCoh ht Cη * permTensorMat π⁻¹))
          = Matrix.trace ((Cα * T * permTensorMat π * liftCoh ht Cη) * permTensorMat π⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (permTensorMat π⁻¹ * (permTensorMat π * (Cα * T) * liftCoh ht Cη)) := by
            rw [Matrix.trace_mul_comm, ← hcomm]
        _ = Matrix.trace (Cα * T * liftCoh ht Cη) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
              permTensorMat_one, Matrix.one_mul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      smul_eq_mul, ← trace_centralProj_mul_insLastMat_mul_liftCoh ht α ν Cη]
    ring
  rw [trace_tensorAction_mul_liftCoh (ht.trans (Nat.le_add_right N p)) η Cη hCη_comm
    (centralProj_mul_self η)] at htr_LHS
  have htr_only : ∑ β : Nat.Partition (N + p), spechtChar β 1 *
        LinearMap.trace ℂ (spechtSpace β)
          (spechtAct β (blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
            symIdemTail (ht.trans (Nat.le_add_right N p)) *
            (centralIdempotent ν * blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α)))) =
      spechtChar ν 1 *
        LinearMap.trace ℂ (spechtSpace ν)
          (spechtAct ν (blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
            centralIdempotent ν * symIdemTail (ht.trans (Nat.le_add_right N p)) *
            blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α))) := by
    rw [Finset.sum_eq_single ν]
    · congr 2
      have hre : blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
            symIdemTail (ht.trans (Nat.le_add_right N p)) *
            (centralIdempotent ν * blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α)) =
          blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
            centralIdempotent ν * symIdemTail (ht.trans (Nat.le_add_right N p)) *
            blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α) := by
        rw [← mul_assoc _ (centralIdempotent ν),
          mul_assoc (blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η)),
          centralIdempotent_mul_comm ν (symIdemTail _)]
        simp only [mul_assoc]
      rw [hre]
    · intro β _ hne
      have h0 : LinearMap.trace ℂ (spechtSpace β)
          (spechtAct β (blockLeftAlg (ht.trans (Nat.le_add_right N p)) (centralIdempotent η) *
            symIdemTail (ht.trans (Nat.le_add_right N p)) *
            (centralIdempotent ν * blockLeftAlg (Nat.le_add_right N p) (centralIdempotent α)))) =
              0 := by
        rw [spechtAct_mul, spechtAct_mul, spechtAct_mul, spechtAct_centralIdempotent,
          ite_eq_right (Ne.symm hne), zero_smul, LinearMap.zero_comp, LinearMap.comp_zero, map_zero]
      rw [h0, mul_zero]
    · simp
  rw [htr_only] at htr_LHS
  have hcν_eq : cν =
      if IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition ν) ∧
          YoungDiagram.ofPartition α ≤ YoungDiagram.ofPartition ν then
        (spechtChar ν 1 / (((N + p).choose p : ℕ) : ℂ) / spechtChar α 1) *
          ((sliceWeight ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition α).cells)
              ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition η).cells) : ℚ) : ℂ)
      else 0 :=
    @branch_comparison_scalar t N p d ht η hηcol α hhor_ηα ν cν hmain_c htr_RHS htr_RHS_ne htr_LHS
  rw [← hcν_eq]; exact hmain_c

open Classical in
/-- Vector corollary of Pointwise Formula (1): if `v` lies in the `(α, η)` branching isotypic space,
then `eigenW v (Pi.single (const (Fin.last d)) 1) α ν` equals the exact slice-weight scalar
times `‖v‖²`. -/
private theorem eigenW_lastConst_of_branchLift {t N p d : ℕ} (ht : t ≤ N)
    (η : Nat.Partition t) (hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ d)
    (α : Nat.Partition N)
    (hhor_ηα : IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition α))
    (ν : Nat.Partition (N + p))
    (v : (Fin N → Fin (d + 1)) → ℂ)
    (hvα : centralProj (d := d + 1) α *ᵥ v = v)
    (hvη : branchLift ht (centralProj (d := d) η) *ᵥ v = v) :
    eigenW v (Pi.single (fun _ : Fin p => Fin.last d) 1) α ν =
      (if IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition ν) ∧
          YoungDiagram.ofPartition α ≤ YoungDiagram.ofPartition ν then
        (spechtChar ν 1 / (((N + p).choose p : ℕ) : ℂ) / spechtChar α 1) *
          ((sliceWeight ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition α).cells)
              ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition η).cells) : ℚ) : ℂ)
      else 0) * (star v ⬝ᵥ v) := by
  have heig : eigenW v (Pi.single (fun _ : Fin p => Fin.last d) 1) α ν =
      star v ⬝ᵥ ((centralProj (d := d + 1) α * insLastMat (N := N) (p := p) (d := d) ν *
        branchLift ht (centralProj (d := d) η)) *ᵥ v) := by
    rw [eigenW_lastConst_eq_insLastMat α ν v]
    conv_lhs => rw [← Matrix.mulVec_mulVec, hvα]
    conv_rhs => rw [← Matrix.mulVec_mulVec, hvη]
  rw [heig, centralProj_mul_insLastMat_mul_branchLift ht η hηcol α hhor_ηα ν,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, hvη, hvα]

end CoherentBranchingPart2

/-! #### Part 2.3: Coherent evaluation, dual branching, and triangular inversion -/

section CoherentEvalAndInversion

/-- Generalization of `sliceWeight_eq_zero_of_not_isLegalRemoval` to any legal removal `R`:
if `S ⊆ R`, `IsLegalRemoval γ R`, and `¬ IsLegalRemoval γ S`, then `sliceWeight S R = 0`. -/
theorem sliceWeight_eq_zero_of_not_isLegalRemoval_subset {γ : YoungDiagram}
    {S R : Finset (ℕ × ℕ)} (hSR : S ⊆ R) (hR : IsLegalRemoval γ R) (hnot : ¬ IsLegalRemoval γ S) :
    sliceWeight S R = 0 := by
  have hSsubγ : S ⊆ γ.cells := by
    obtain ⟨μ, _, hsd⟩ := hR
    rw [hsd] at hSR
    exact hSR.trans Finset.sdiff_subset
  have hS_full : S ⊆ fullStrip γ := hSR.trans (subset_fullStrip_of_isLegalRemoval hR)
  have hnotDC : ¬ IsLowerSet ((γ.cells \ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro hDC
    apply hnot
    let μ : YoungDiagram :=
      { cells := γ.cells \ S
        isLowerSet := hDC }
    have hμle : μ ≤ γ := by
      intro x hx; exact (Finset.mem_sdiff.1 ((YoungDiagram.mem_cells _).1 hx)).1
    have hsdiff : S = γ.cells \ μ.cells := by
      ext x; simp only [μ, Finset.mem_sdiff]
      exact ⟨fun hxS => ⟨hSsubγ hxS, fun h => h.2 hxS⟩,
        fun ⟨hxγ, h⟩ => by by_contra hxS; exact h ⟨hxγ, hxS⟩⟩
    have hhor : IsHorizStripOver μ γ := by
      refine ⟨hμle, fun x hx y hy hycol => ?_⟩
      rw [← hsdiff] at hx hy
      have hxF := hS_full hx
      have hyF := hS_full hy
      simp only [fullStrip, Finset.mem_image, Finset.mem_range] at hxF hyF
      obtain ⟨jx, _, rfl⟩ := hxF
      obtain ⟨jy, _, rfl⟩ := hyF
      simp only at hycol
      subst hycol; rfl
    exact ⟨μ, hhor, hsdiff⟩
  -- Since `γ.cells \ S` is not a lower set, there exist `a ≤ b` with `b ∈ γ \ S` and `a ∉ γ \ S`.
  -- Then `a ∈ S`, and taking minimal `b` above `a` gives `b = (a.1, a.2 + 1) ∈ R \ S`.
  have hex : ∃ a ∈ S, (a.1, a.2 + 1) ∈ R \ S := by
    by_contra hnone
    push Not at hnone
    apply hnotDC
    intro b a hab hb
    have hb_mem : b ∈ γ.cells \ S := Finset.mem_coe.1 hb
    obtain ⟨hbγ, hbS⟩ := Finset.mem_sdiff.1 hb_mem
    have haγ : a ∈ γ.cells :=
      (YoungDiagram.mem_cells _).2 (γ.isLowerSet hab ((YoungDiagram.mem_cells _).1 hbγ))
    refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨haγ, fun haS => ?_⟩)
    have haF := hS_full haS
    simp only [fullStrip, Finset.mem_image, Finset.mem_range] at haF
    obtain ⟨j, hj, hjeq⟩ := haF
    have ha1 : a.1 = γ.colLen j - 1 := by rw [← hjeq]
    have ha2 : a.2 = j := by rw [← hjeq]
    have hpos : 0 < γ.colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
    have hb1_le : b.1 ≤ a.1 := by
      have hb_col : b.1 < γ.colLen b.2 := (YoungDiagram.mem_iff_lt_colLen).1
        ((YoungDiagram.mem_cells _).1 hbγ)
      have hanti : γ.colLen b.2 ≤ γ.colLen a.2 := γ.colLen_anti a.2 b.2 hab.2
      rw [ha2] at hanti
      omega
    have hb1_eq : b.1 = a.1 := le_antisymm hb1_le hab.1
    have hb2_gt : a.2 < b.2 := by
      rcases eq_or_lt_of_le hab.2 with heq | hlt
      · exfalso; exact hbS (by have : b = a := Prod.ext hb1_eq heq.symm; rwa [this])
      · exact hlt
    have hstepγ : (a.1, a.2 + 1) ∈ γ.cells :=
      (YoungDiagram.mem_cells _).2 (γ.isLowerSet (show (a.1, a.2 + 1) ≤ b from ⟨hb1_eq.ge, hb2_gt⟩)
        ((YoungDiagram.mem_cells _).1 hbγ))
    -- Walk right from `a.2` to `b.2`: there is a first step leaving `S`.
    have hwalk : ∀ m, a.2 + m ≤ b.2 → (a.1, a.2 + m) ∈ S := by
      intro m hm
      induction m with
      | zero => simpa using haS
      | succ m ih =>
        have hcur : (a.1, a.2 + m) ∈ S := ih (by omega)
        have hnxtγ : (a.1, a.2 + m + 1) ∈ γ.cells :=
          (YoungDiagram.mem_cells _).2 (γ.isLowerSet (show (a.1, a.2 + m + 1) ≤
            b from ⟨hb1_eq.ge, by omega⟩)
            ((YoungDiagram.mem_cells _).1 hbγ))
        have hnxtR : (a.1, a.2 + m + 1) ∈ R := by
          -- Since `(a.1, a.2 + m) ∈ S ⊆ R` and `γ \ R` is downward closed, `(a.1, a.2 + m +
          -- 1) ∉ γ \ R`.
          obtain ⟨μR, hμR_hor, hμR_sdiff⟩ := hR
          by_contra hnotR
          have hmem_μR : (a.1, a.2 + m + 1) ∈ μR.cells := by
            by_contra h1
            exact hnotR (hμR_sdiff ▸ Finset.mem_sdiff.2 ⟨hnxtγ, h1⟩)
          have hcur_μR : (a.1, a.2 + m) ∈ μR.cells :=
            (YoungDiagram.mem_cells _).2 (μR.isLowerSet
              (show (a.1, a.2 + m) ≤ (a.1, a.2 + m + 1) from ⟨le_rfl, Nat.le_succ _⟩)
              ((YoungDiagram.mem_cells _).1 hmem_μR))
          have hcur_not : (a.1, a.2 + m) ∉ μR.cells :=
            (Finset.mem_sdiff.1 (hμR_sdiff.symm ▸ hSR hcur)).2
          exact hcur_not hcur_μR
        by_contra hnxtS
        exact hnone (a.1, a.2 + m) hcur (Finset.mem_sdiff.2 ⟨hnxtR, hnxtS⟩)
    have hb_in_S : b ∈ S := by
      have h := hwalk (b.2 - a.2) (by omega)
      have heq : (a.1, a.2 + (b.2 - a.2)) = b := Prod.ext hb1_eq.symm (by omega)
      rwa [heq] at h
    exact hbS hb_in_S
  obtain ⟨a, haS, hy⟩ := hex
  unfold sliceWeight
  refine Finset.prod_eq_zero haS (Finset.prod_eq_zero hy ?_)
  have hdiff : (boxContent a : ℚ) - (boxContent (a.1, a.2 + 1) : ℚ) = -1 := by
    simp only [boxContent]; push_cast; ring
  rw [hdiff]; norm_num

/-- Left inverse `B * C = I` on `T.powerset` (from `cohMatC_mul_cohMatB` +
`Matrix.mul_eq_one_comm`). -/
private theorem cohMatB_mul_cohMatC (q p : ℕ) {T R : Finset (ℕ × ℕ)} (hRT : R ⊆ T)
    (hInj : Set.InjOn boxContent (T : Set (ℕ × ℕ))) (hTp : T.card ≤ p)
    (hpos : ∀ x ∈ T, (0 : ℤ) < (q : ℤ) - 1 + boxContent x) :
    ∑ K ∈ T.powerset, cohMatB q p T K * cohMatC q p K R = if T = R then 1 else 0 := by
  let I := {X : Finset (ℕ × ℕ) // X ∈ T.powerset}
  let mC : Matrix I I ℚ := Matrix.of fun X Y => cohMatC q p X.val Y.val
  let mB : Matrix I I ℚ := Matrix.of fun X Y => cohMatB q p X.val Y.val
  have hCB : mC * mB = 1 := by
    ext X Y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [mC, mB, Matrix.of_apply]
    by_cases hYX : Y.val ⊆ X.val
    · have hXT : X.val ⊆ T := Finset.mem_powerset.1 X.property
      have hsum : ∑ Z : I, cohMatC q p X.val Z.val * cohMatB q p Z.val Y.val =
          ∑ Z ∈ X.val.powerset, cohMatC q p X.val Z * cohMatB q p Z Y.val := by
        have hcoe : ∑ Z : I, cohMatC q p X.val Z.val * cohMatB q p Z.val Y.val =
            ∑ Z ∈ T.powerset, cohMatC q p X.val Z * cohMatB q p Z Y.val := by
          rw [Finset.univ_eq_attach, Finset.sum_attach (s := T.powerset)
            (f := fun Z => cohMatC q p X.val Z * cohMatB q p Z Y.val)]
        rw [hcoe]
        symm
        refine Finset.sum_subset (Finset.powerset_mono.2 hXT) fun Z _ hZX => ?_
        have hnot : ¬ Z ⊆ X.val := fun h => hZX (Finset.mem_powerset.2 h)
        simp [cohMatC, hnot]
      rw [hsum, cohMatC_mul_cohMatB q p hYX (hInj.mono (Finset.coe_subset.2 hXT))
        ((Finset.card_le_card hXT).trans hTp) (fun x hx => hpos x (hXT hx))]
      by_cases hXY : X = Y
      · subst hXY; simp
      · have hne : X.val ≠ Y.val := fun h => hXY (Subtype.ext h)
        simp [hXY, hne]
    · have hne : X ≠ Y := fun h => hYX (h ▸ Subset.refl _)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun Z _ => ?_
      by_cases hZX : Z.val ⊆ X.val
      · have hnot : ¬ Y.val ⊆ Z.val := fun h => hYX (h.trans hZX)
        simp [cohMatB, hnot]
      · simp [cohMatC, hZX]
  have hdet : IsUnit mC.det :=
    isUnit_iff_ne_zero.2 fun h0 => by
      have := congrArg Matrix.det hCB
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
  have hmB : mB = mC⁻¹ := by
    rw [← Matrix.one_mul mB, ← Matrix.nonsing_inv_mul mC hdet, Matrix.mul_assoc, hCB,
      Matrix.mul_one]
  have hBC : mB * mC = 1 := by rw [hmB, Matrix.nonsing_inv_mul mC hdet]
  have hent := congrFun (congrFun hBC ⟨T, Finset.mem_powerset.2 (Subset.refl T)⟩)
    ⟨R, Finset.mem_powerset.2 hRT⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  simp only [mB, mC, Matrix.of_apply, Subtype.mk.injEq] at hent
  rw [Finset.univ_eq_attach, Finset.sum_attach (s := T.powerset)
    (f := fun K => cohMatB q p T K * cohMatC q p K R)] at hent
  exact hent

/-- Row sum of `cohMatC` equals `1`: `∑_{S ⊆ R} C_{R, S} = 1`. -/
private theorem sum_cohMatC_eq_one (q p : ℕ) {R : Finset (ℕ × ℕ)}
    (hInj : Set.InjOn boxContent (R : Set (ℕ × ℕ))) (hRp : R.card ≤ p)
    (hpos : ∀ x ∈ R, (0 : ℤ) < (q : ℤ) - 1 + boxContent x) :
    ∑ S ∈ R.powerset, cohMatC q p R S = 1 := by
  have hB1 : ∀ S ∈ R.powerset, ∑ K ∈ S.powerset, cohMatB q p S K = 1 := by
    intro S hS
    have hSR : S ⊆ R := Finset.mem_powerset.1 hS
    have h := sum_cohMatB_mul_sliceWeight q p (J := ∅) (S := S)
      (hInj.mono (Finset.coe_subset.2 hSR)) ((Finset.card_le_card hSR).trans hRp)
    simp only [Finset.empty_subset, ↓reduceIte, sliceWeight, Finset.prod_empty, Finset.card_empty,
      Nat.descFactorial_zero, Nat.cast_one, mul_one, div_one] at h
    exact h
  calc ∑ S ∈ R.powerset, cohMatC q p R S
      = ∑ S ∈ R.powerset, cohMatC q p R S * ∑ K ∈ S.powerset, cohMatB q p S K :=
        Finset.sum_congr rfl fun S hS => by rw [hB1 S hS, mul_one]
    _ = ∑ S ∈ R.powerset, ∑ K ∈ R.powerset, cohMatC q p R S * cohMatB q p S K := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_subset (Finset.powerset_mono.2
          (Finset.mem_powerset.1 hS)) fun K _ hKS => ?_
        have hnot : ¬ K ⊆ S := fun h => hKS (Finset.mem_powerset.2 h)
        simp [cohMatB, hnot]
    _ = ∑ K ∈ R.powerset, ∑ S ∈ R.powerset, cohMatC q p R S * cohMatB q p S K := Finset.sum_comm
    _ = ∑ K ∈ R.powerset, (if R = K then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun K hK =>
          cohMatC_mul_cohMatB q p (Finset.mem_powerset.1 hK) hInj hRp hpos
    _ = 1 := by simp

/-- Adding `s - t` full columns of height `d` to `compDiag η t d` multiplies `schurPoly` by
`(∏ i, x i)^(s - t)`. -/
private theorem schurPoly_compDiag_add_cols {d t s : ℕ} (η : YoungDiagram) (hts : t ≤ s)
    (_hcol : η.colLen 0 ≤ d) (hcard : η.card = t) (x : Fin d → ℝ) :
    (∏ i : Fin d, x i) ^ (s - t) * schurPoly (compDiag η t d) x =
      schurPoly (compDiag η s d) x := by
  set k := s - t
  set μ := compDiag η t d
  set μ' := compDiag η s d
  have hηrow : ∀ i, η.rowLen i ≤ t := fun i => hcard ▸ rowLen_le_card η i
  have hrow_eq : ∀ j : Fin d, μ'.rowLen j.val = k + μ.rowLen j.val := by
    intro j
    rw [compDiag_rowLen, compDiag_rowLen]
    simp only [compRows, j.isLt, ↓reduceIte]
    have := hηrow (d - 1 - j.val); omega
  let X : Fin d → MvPolynomial (Fin d) ℝ := MvPolynomial.X
  have halt : alternantMatrix μ' X = Matrix.diagonal (fun i => X i ^ k) * alternantMatrix μ X := by
    apply Matrix.ext; intro i j
    simp only [alternantMatrix, Matrix.of_apply, Matrix.diagonal_mul, hrow_eq j, pow_add]
    ring
  have hdet_eq : (alternantMatrix μ' X).det = (∏ i : Fin d, X i) ^ k *
    (alternantMatrix μ X).det := by
    rw [halt, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow]
  have hmul : ((∏ i : Fin d, X i) ^ k * schurPoly μ X) * (vandermondeRev X).det =
      schurPoly μ' X * (vandermondeRev X).det := by
    rw [mul_assoc, schurPoly_mul_vandermonde μ (compDiag_colLen_le _ _ _),
      schurPoly_mul_vandermonde μ' (compDiag_colLen_le _ _ _), hdet_eq]
  have hvd_ne : (vandermondeRev X).det ≠ 0 := by
    intro h0
    let ev : MvPolynomial (Fin d) ℝ →+* ℝ := MvPolynomial.eval (fun i : Fin d => (i : ℝ))
    have hev0 : (vandermondeRev (fun i : Fin d => (i : ℝ))).det = 0 := by
      have h1 := congrArg ev h0
      rw [map_zero, RingHom.map_det] at h1
      convert h1 using 2
      ext i j; simp [vandermondeRev, ev, X]
    have hsub : vandermondeRev (fun i : Fin d => (i : ℝ)) =
        (Matrix.vandermonde (fun i : Fin d => (i : ℝ))).submatrix id Fin.revPerm := by
      ext i j; simp only [vandermondeRev, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
        Matrix.vandermonde_apply, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
    rw [hsub, Matrix.det_permute', Matrix.det_vandermonde] at hev0
    have hprod_ne : ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((j : ℝ) - (i : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.1 (Finset.mem_Ioi.1 hj)
      have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hlt
      linarith
    have hsgn_ne : ((Perm.sign (Fin.revPerm : Perm (Fin d)) : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm : Perm (Fin d))) with h | h <;> simp [h]
    exact mul_ne_zero hsgn_ne hprod_ne hev0
  have hpoly : (∏ i : Fin d, X i) ^ k * schurPoly μ X = schurPoly μ' X :=
    mul_right_cancel₀ hvd_ne hmul
  have hev := congrArg (MvPolynomial.eval x) hpoly
  simpa [map_mul, map_pow, map_prod, map_schurPoly, X] using hev

/-- Schur's lemma on `(ℂ^d)^{⊗ M}`: any matrix `X` commuting with `permTensorMat σ` (all `σ ∈ S_M`)
and `tensorMat (fun _ => U)` (all unitary `U ∈ U(d)`) acts as a scalar on each `centralProj α`
(`α.colLen 0 ≤ d`). -/
private theorem comm_perm_unitary_mul_centralProj {M d : ℕ}
    (X : Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ)
    (hperm : ∀ σ : Perm (Fin M), permTensorMat (d := d) σ * X = X * permTensorMat (d := d) σ)
    (hunit : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorMat (fun _ : Fin M => (U : Matrix (Fin d) (Fin d) ℂ)) * X =
        X * tensorMat (fun _ : Fin M => (U : Matrix (Fin d) (Fin d) ℂ)))
    (α : Nat.Partition M) (hαcol : (YoungDiagram.ofPartition α).colLen 0 ≤ d) :
    ∃ c : ℂ, X * centralProj (d := d) α = c • centralProj (d := d) α := by
  -- Step 1: Extend commutation from unitary `U` to all `A : Matrix (Fin d) (Fin d) ℂ`
  have hmat : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      tensorMat (fun _ : Fin M => A) * X = X * tensorMat (fun _ : Fin M => A) := by
    intro A
    ext f g
    have hpoly : ∀ B : Matrix (Fin d) (Fin d) ℂ,
        (tensorMat (fun _ : Fin M => B) * X - X * tensorMat (fun _ : Fin M => B)) f g =
        ∑ a : Fin M → Fin d, ∑ b : Fin M → Fin d,
          ((if a = f then X b g else 0) - (if b = g then X f a else 0)) *
            tensorMat (fun _ : Fin M => B) a b := fun B => by
      simp only [Matrix.sub_apply, Matrix.mul_apply, sub_mul, ite_mul, zero_mul,
        Finset.sum_sub_distrib]
      congr 1
      · symm
        rw [Finset.sum_eq_single f]
        · exact Finset.sum_congr rfl fun b _ => by simp [mul_comm]
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
        · simp
      · symm
        rw [Finset.sum_comm, Finset.sum_eq_single g]
        · exact Finset.sum_congr rfl fun a _ => by simp
        · intro b _ hb; exact Finset.sum_eq_zero fun a _ => by simp [hb]
        · simp
    have h0 := tensorPoly_eq_zero_of_unitary
      (Matrix.of fun a b => (if a = f then X b g else 0) - (if b = g then X f a else 0))
      (fun U hU => by
        have h1 : ((tensorMat (fun _ : Fin M => U)) * X - X *
          tensorMat (fun _ : Fin M => U)) f g = 0 := by
          have := congrFun (congrFun (sub_eq_zero.2 (hunit ⟨U, hU⟩)) f) g
          exact this
        simp only [Matrix.of_apply]
        rwa [hpoly] at h1) A
    simp only [Matrix.of_apply] at h0
    rw [← hpoly] at h0
    exact sub_eq_zero.1 h0
  -- Step 2: `X` commutes with `weightProj m` for every content `m`
  have hW : ∀ m : Fin d → ℕ, weightProj (d := d) m * X = X * weightProj (d := d) m := by
    intro m
    ext f g
    simp only [weightProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hfg : fillContent f = fillContent g
    · rw [hfg]; split_ifs <;> ring
    · have hex : ∃ a : Fin d, fillContent f a ≠ fillContent g a := by
        by_contra h; push Not at h; exact hfg (funext h)
      obtain ⟨a, ha⟩ := hex
      let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j => if j = a then (2 : ℂ) else 1
      have hD := congrFun (congrFun (hmat D) f) g
      have htmD : ∀ h : Fin M → Fin d,
          tensorMat (fun _ : Fin M => D) h h = (2 : ℂ) ^ fillContent h a := fun h => by
        simp only [tensorMat, D, Matrix.diagonal_apply, ↓reduceIte, Finset.prod_ite,
          Finset.prod_const_one, mul_one, Finset.prod_const, fillContent]
      rw [tensorMat_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hD
      have hDf : (∏ k : Fin M, (if f k = a then (2 : ℂ) else 1)) = (2 : ℂ) ^ fillContent f a := by
        simp [Finset.prod_ite, fillContent]
      have hDg : (∏ k : Fin M, (if g k = a then (2 : ℂ) else 1)) = (2 : ℂ) ^ fillContent g a := by
        simp [Finset.prod_ite, fillContent]
      rw [hDf, hDg] at hD
      have hpow_ne : (2 : ℂ) ^ fillContent f a ≠ (2 : ℂ) ^ fillContent g a := by
        intro heq
        have hnat : (2 : ℕ) ^ fillContent f a = (2 : ℕ) ^ fillContent g a := by exact_mod_cast heq
        exact ha ((Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hnat)
      have hX0 : X f g = 0 := by
        have hsub : ((2 : ℂ) ^ fillContent f a - (2 : ℂ) ^ fillContent g a) * X f g = 0 := by
          linear_combination hD
        exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hpow_ne)
      rw [hX0]; split_ifs <;> simp
  -- Step 3: `X` commutes with `tensorAction z` for all `z`
  have hTA : ∀ z : MonoidAlgebra ℂ (Perm (Fin M)),
      tensorAction (d := d) z * X = X * tensorAction (d := d) z := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, Matrix.add_mul, Matrix.mul_add, hx, hy]
    | single σ r =>
      rw [tensorAction_single, Matrix.smul_mul, Matrix.mul_smul, hperm σ]
  -- Step 4: Rank-1 idempotent `H := youngWeightMat α m0`
  set f0 := hwFill α d hαcol
  set m0 := fillContent f0
  set H := youngWeightMat (d := d) α m0
  set Eα := tensorAction (d := d) (youngIdempotent α)
  set Cα := centralProj (d := d) α
  have hH_idem : H * H = H := by
    calc H * H = Eα * (weightProj (d := d) m0 * Eα) * weightProj (d := d) m0 := by
          simp only [H, youngWeightMat, Eα, Matrix.mul_assoc]
      _ = (Eα * Eα) * (weightProj (d := d) m0 * weightProj (d := d) m0) := by
          rw [← tensorAction_mul_weightProj_comm]; simp only [Matrix.mul_assoc]; rfl
      _ = H := by rw [← map_mul, youngIdempotent_mul_self, weightProj_mul_self]; rfl
  have hH_tr : Matrix.trace H = 1 := trace_youngWeightMat_hwFill α hαcol
  have hXH : X * H = H * X := by
    calc X * H = (X * Eα) * weightProj (d := d) m0 := by simp only [H, youngWeightMat, Eα,
      Matrix.mul_assoc]
      _ = Eα * (X * weightProj (d := d) m0) := by rw [← hTA (youngIdempotent α), Matrix.mul_assoc]
      _ = H * X := by rw [← hW m0, ← Matrix.mul_assoc]; rfl
  obtain ⟨c, hc⟩ := rankOne_idem_comm_eq_smul H X hH_idem hH_tr hXH
  refine ⟨c, ?_⟩
  -- Step 5: `R := Cα * (X - c • 1) * Cα` vanishes on `H`, hence on `Eα`, hence on `Cα`
  set R := Cα * (X - c • (1 : Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ)) * Cα
  have hR_comm_mat : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      tensorMat (fun _ : Fin M => A) * R = R * tensorMat (fun _ : Fin M => A) := fun A => by
    have hCA : tensorMat (fun _ : Fin M => A) * Cα = Cα * tensorMat (fun _ : Fin M => A) :=
      (tensorAction_mul_tensorMat (centralIdempotent α) A).symm
    have hsub : tensorMat (fun _ : Fin M => A) * (X - c • 1) =
        (X - c • 1) * tensorMat (fun _ : Fin M => A) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hmat A, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    calc tensorMat (fun _ => A) * (Cα * (X - c • 1) * Cα)
        = (tensorMat (fun _ => A) * Cα) * (X - c • 1) * Cα := by simp only [Matrix.mul_assoc]
      _ = Cα * (tensorMat (fun _ => A) * (X - c • 1)) * Cα :=
        by rw [hCA]; simp only [Matrix.mul_assoc]
      _ = Cα * (X - c • 1) * (tensorMat (fun _ => A) * Cα) :=
        by rw [hsub]; simp only [Matrix.mul_assoc]
      _ = Cα * (X - c • 1) * Cα * tensorMat (fun _ => A) :=
        by rw [hCA]; simp only [Matrix.mul_assoc]
  have hR_comm_perm : ∀ σ : Perm (Fin M), permTensorMat (d := d) σ * R = R * permTensorMat (d :=
    d) σ := fun σ => by
    have hCσ : permTensorMat (d := d) σ * Cα = Cα * permTensorMat (d := d) σ := by
      have := congrArg (tensorAction (d := d)) (centralIdempotent_mul_comm α
        (MonoidAlgebra.single σ (1 : ℂ)))
      simpa [Cα, centralProj, map_mul, tensorAction_single] using this
    have hsub : permTensorMat (d := d) σ * (X - c • 1) = (X - c • 1) * permTensorMat (d :=
      d) σ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hperm σ, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    calc permTensorMat σ * (Cα * (X - c • 1) * Cα)
        = (permTensorMat σ * Cα) * (X - c • 1) * Cα := by simp only [Matrix.mul_assoc]
      _ = Cα * (permTensorMat σ * (X - c • 1)) * Cα := by rw [hCσ]; simp only [Matrix.mul_assoc]
      _ = Cα * (X - c • 1) * (permTensorMat σ * Cα) := by rw [hsub]; simp only [Matrix.mul_assoc]
      _ = Cα * (X - c • 1) * Cα * permTensorMat σ := by rw [hCσ]; simp only [Matrix.mul_assoc]
  have hCE : Cα * Eα = Eα := by
    have h1 : centralIdempotent α * youngIdempotent α = youngIdempotent α := by
      have hsy := centralIdempotent_mul_apply α α ⟨youngSymmetrizer α, ⟨1, by simp⟩⟩
      simp only [↓reduceIte, one_smul] at hsy
      unfold youngIdempotent; rw [mul_smul_comm, hsy]
    simpa [Cα, Eα, centralProj, map_mul] using congrArg (tensorAction (d := d)) h1
  have hRH : R * H = 0 := by
    have hsubH : (X - c • 1) * H = 0 := by rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      hc, sub_self]
    have hCH : Cα * H = H := by
      calc Cα * H = (Cα * Eα) * weightProj (d := d) m0 := by simp only [H, youngWeightMat, Eα,
        Matrix.mul_assoc]
        _ = H := by rw [hCE]; rfl
    calc R * H = Cα * ((X - c • 1) * (Cα * H)) := by simp only [R, Matrix.mul_assoc]
      _ = Cα * ((X - c • 1) * H) := by rw [hCH]
      _ = 0 := by rw [hsubH, Matrix.mul_zero]
  have hRE : R * Eα = 0 := by
    have hBN : ∀ (r : Fin M → Fin d) (A : Matrix (Fin d) (Fin d) ℂ),
        ∑ h : Fin M → Fin d, (R * Eα) r h * tensorMat (fun _ : Fin M => A) h f0 = 0 := by
      intro r A
      have h1 : ∑ h : Fin M → Fin d, (R * Eα) r h * tensorMat (fun _ : Fin M => A) h f0 =
          ((R * Eα) * tensorMat (fun _ : Fin M => A)) r f0 :=
        (Matrix.mul_apply (M := R * Eα) (N := tensorMat (fun _ : Fin M => A))).symm
      rw [h1, Matrix.mul_assoc, tensorAction_mul_tensorMat, ← Matrix.mul_assoc, ← hR_comm_mat A,
        Matrix.mul_assoc]
      have hvec : (R * Eα) *ᵥ Pi.single f0 1 = 0 := by
        have hW1 : Eα *ᵥ Pi.single f0 1 = H *ᵥ Pi.single f0 1 := by
          funext h
          simp only [H, youngWeightMat, Eα, weightProj, Matrix.mul_diagonal, Matrix.mulVec,
            dotProduct,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
          rw [ite_eq_left rfl]
        rw [← Matrix.mulVec_mulVec, hW1, Matrix.mulVec_mulVec, hRH, Matrix.zero_mulVec]
      have h2 := congrFun (show (tensorMat (fun _ : Fin M => A) * (R * Eα)) *ᵥ Pi.single f0 1 = 0 by
        rw [← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_zero]) r
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
    have hBA := mul_tensorAction_rowSym_eq_zero α hαcol (R * Eα) hBN
    have hE2 : (R * Eα) * Eα = R * Eα := by
      rw [Matrix.mul_assoc, ← map_mul, youngIdempotent_mul_self]
    rw [← hE2, Matrix.mul_assoc, tensorAction_youngIdempotent_mul_rowSym, Matrix.mul_smul,
      hE2] at hBA
    exact (smul_eq_zero.1 hBA).resolve_left
      (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (YoungTab.one_mem_rowStab _)))
  have hR0 : R = 0 := by
    have havg := congrArg (tensorAction (d := d)) (avg_conj_youngIdempotent α)
    simp only [map_smul, map_sum, map_mul, tensorAction_single, one_smul] at havg
    have hsum0 : R * ((M.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin M),
          permTensorMat (d := d) σ * Eα * permTensorMat (d := d) σ⁻¹) = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_sum, smul_eq_zero]; right
      refine Finset.sum_eq_zero fun σ _ => ?_
      calc R * (permTensorMat σ * Eα * permTensorMat σ⁻¹)
          = (R * permTensorMat σ) * Eα * permTensorMat σ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = permTensorMat σ * (R * Eα) * permTensorMat σ⁻¹ := by
            rw [← hR_comm_perm σ]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hRE, Matrix.mul_zero, Matrix.zero_mul]
    rw [havg, Matrix.mul_smul, smul_eq_zero] at hsum0
    have hRC : R * Cα = R := by
      simp only [R, Matrix.mul_assoc]; rw [show Cα * Cα = Cα from centralProj_mul_self α]
    rw [← centralProj, hRC] at hsum0
    exact hsum0.resolve_left (inv_ne_zero (spechtChar_one_ne_zero' α))
  have hXC : Cα * X = X * Cα := hTA (centralIdempotent α)
  have hReq : R = X * Cα - c • Cα := by
    simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hXC, Matrix.mul_assoc, show Cα * Cα = Cα from centralProj_mul_self α]
  exact sub_eq_zero.1 (hReq.symm.trans hR0)

/-- The cardinality of `compDiag η s d` when `η.colLen 0 ≤ d` and `η.card ≤ s`. -/
theorem compDiag_card_eq {d s : ℕ} (η : YoungDiagram) (hcol : η.colLen 0 ≤ d)
    (hle : η.card ≤ s) : (compDiag η s d).card = s * d - η.card := by
  have hrow_le : ∀ i, η.rowLen i ≤ s := fun i => (rowLen_le_card η i).trans hle
  have hsum_card : ∀ (μ : YoungDiagram), μ.colLen 0 ≤ d → μ.card = ∑ i ∈ range d, μ.rowLen i := by
    intro μ hμcol
    have hcells : μ.cells = (range d).biUnion fun i => (range (μ.rowLen i)).image fun j => (i,
      j) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hj
        have hi : i < μ.colLen 0 := by
          by_contra hc; rw [(YoungAux.rowLen_eq_zero_iff μ i).2
            (not_lt.1 hc)] at hj; exact Nat.not_lt_zero _ hj
        exact ⟨i, lt_of_lt_of_le hi hμcol, j, hj, rfl, rfl⟩
      · rintro ⟨i', _, j', hj', rfl, rfl⟩; exact hj'
    rw [YoungDiagram.card, hcells, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
    · intro i _ i' _ hii'
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro c hc1 hc2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hc1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.1 hc2
      exact hii' (Prod.mk.inj heq).1.symm
  have hsum_η : ∑ i ∈ range d, η.rowLen i = η.card := (hsum_card η hcol).symm
  have hsum_c : (compDiag η s d).card = ∑ i ∈ range d, (compDiag η s d).rowLen i :=
    hsum_card (compDiag η s d) (compDiag_colLen_le η s d)
  rw [hsum_c]
  have h2 : ∑ i ∈ range d, (compDiag η s d).rowLen i = ∑ i ∈ range d, (s - η.rowLen (d - 1 - i)) :=
    Finset.sum_congr rfl fun i hi => by
      rw [compDiag_rowLen]; simp [compRows, Finset.mem_range.1 hi]
  rw [h2, Finset.sum_range_reflect (fun i => s - η.rowLen i) d]
  have h3 : (∑ i ∈ range d, (s - η.rowLen i)) + ∑ i ∈ range d, η.rowLen i = s * d := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i ∈ range d, (s - η.rowLen i) + η.rowLen i = s := fun i _ =>
      Nat.sub_add_cancel (hrow_le i)
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  rw [hsum_η] at h3
  omega

/-- Counting `Fin.last (n + 1)` entries in a nonzero entry `PsiM F b ≠ 0`:
`# {k | F k = Fin.last (n + 1)} = # {l | (b l).1 < n + 1}`. -/
private theorem fillContent_last_of_PsiM_ne_zero {s n : ℕ} {F : Fin (s * (n + 1)) → Fin (n + 2)}
    {b : Fin s → Fin (n + 2)} (hPsi : PsiM (s := s) (n := n) F b ≠ 0) :
    fillContent F (Fin.last (n + 1)) = (univ.filter fun l : Fin s => (b l).val < n + 1).card := by
  have heps : ∀ l : Fin s, Function.Bijective
      (Fin.cons (b l) (fun y : Fin (n + 1) => F (eB (l, y))) : Fin (n + 2) → Fin (n + 2)) := by
    intro l
    have hne : epsLC (b l) (fun y => F (eB (l, y))) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 hPsi l (Finset.mem_univ l)
    by_contra hnot
    exact hne (by unfold epsLC sgnC; rw [dite_eq_right hnot])
  have hblock : ∀ l : Fin s,
      (univ.filter fun y : Fin (n + 1) => F (eB (l, y)) = Fin.last (n + 1)).card =
        if (b l).val < n + 1 then 1 else 0 := by
    intro l
    obtain ⟨hbl_not, hinj⟩ := (bijective_cons_iff (b l) (fun y => F (eB (l, y)))).1 (heps l)
    by_cases hlt : (b l).val < n + 1
    · rw [ite_eq_left hlt]
      have hne_last : b l ≠ Fin.last (n + 1) := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      obtain ⟨x, hx⟩ := (heps l).2 (Fin.last (n + 1))
      cases x using Fin.cases with
      | zero => exact absurd (by simpa using hx) hne_last
      | succ y0 =>
        have hy0 : F (eB (l, y0)) = Fin.last (n + 1) := by simpa using hx
        have hset : (univ.filter fun y : Fin (n + 1) => F (eB (l, y)) = Fin.last (n + 1)) =
          {y0} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hinj (h.trans hy0.symm), fun h => h ▸ hy0⟩
        rw [hset, Finset.card_singleton]
    · rw [ite_eq_right hlt]
      have hbl_eq : b l = Fin.last (n + 1) := Fin.ext (by have := (b l).isLt; simp; omega)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      exact hbl_not ⟨y, hy.trans hbl_eq.symm⟩
  unfold fillContent
  have hbij : (univ.filter fun k : Fin (s * (n + 1)) => F k = Fin.last (n + 1)).card =
      ∑ l : Fin s, (univ.filter fun y : Fin (n + 1) => F (eB (l, y)) = Fin.last (n + 1)).card := by
    have h1 : (univ.filter fun k : Fin (s * (n + 1)) => F k = Fin.last (n + 1)).card =
        (univ.filter fun p : Fin s × Fin (n + 1) => F (eB p) = Fin.last (n + 1)).card :=
      Finset.card_bij (fun k _ => eB.symm k)
        (fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.1 hk).2⟩)
        (fun _ _ _ _ h => eB.symm.injective h)
        (fun p hp => ⟨eB p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩,
          by simp⟩)
    rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hbij]
  simp_rw [hblock, Finset.sum_boole, Nat.cast_id]

/-- `branchLift ht 1` is the diagonal projection onto tuples with `N - t` copies of `Fin.last d`. -/
private theorem branchLift_one_apply {t N d : ℕ} (ht : t ≤ N) (F G : Fin N → Fin (d + 1)) :
    branchLift ht (1 : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) F G =
      if F = G ∧ fillContent F (Fin.last d) = N - t then 1 else 0 := by
  have hlin : ∀ {ι : Type} (S : Finset ι) (f : ι → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ),
      branchLift ht (∑ m ∈ S, f m) = ∑ m ∈ S, branchLift ht (f m) := by
    intro ι S f
    unfold branchLift
    simp_rw [liftCoh_sum, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm, Finset.smul_sum]
  have hone' : (1 : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) =
      ∑ m : Fin d → Fin (t + 1), weightProj (d := d) (fun a => (m a).val) := by
    ext f g
    rw [Matrix.one_apply, Matrix.sum_apply]
    let mf : Fin d → Fin (t + 1) := fun a => ⟨fillContent f a, Nat.lt_succ_of_le (by
      have := Finset.card_filter_le (univ : Finset (Fin t)) (fun i => f i = a)
      simpa [fillContent] using this)⟩
    by_cases hfg : f = g
    · subst hfg
      rw [ite_eq_left rfl, Finset.sum_eq_single mf]
      · simp [weightProj, mf]
      · intro m _ hm
        have hne : fillContent f ≠ fun a => (m a).val := fun h => hm (funext fun a => Fin.ext
          (congrFun h a).symm)
        simp [weightProj, hne]
      · simp
    · rw [ite_eq_right hfg]
      symm
      exact Finset.sum_eq_zero fun m _ => by simp [weightProj, hfg]
  rw [hone', hlin Finset.univ, Matrix.sum_apply]
  simp_rw [branchLift_weightProj, weightProj, Matrix.diagonal_apply]
  by_cases hFG : F = G
  · subst hFG
    by_cases hlast : fillContent F (Fin.last d) = N - t
    · rw [ite_eq_left ⟨rfl, hlast⟩]
      have hsum_low : ∑ a : Fin d, fillContent F a.castSucc = t := by
        have htot : ∑ v : Fin (d + 1), fillContent F v = N := by
          simp only [fillContent]
          have h1 : ∑ v : Fin (d + 1), (univ.filter fun i : Fin N => F i = v).card =
              (univ : Finset (Fin N)).card := by
            rw [← Finset.card_biUnion (fun a _ b _ hab => by
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro i ha hb
              exact hab ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2))]
            congr 1; ext i; simp
          simpa using h1
        rw [Fin.sum_univ_castSucc, hlast] at htot
        omega
      let mF : Fin d → Fin (t + 1) := fun a => ⟨fillContent F a.castSucc, Nat.lt_succ_of_le (by
        have hle := Finset.single_le_sum (f := fun a : Fin d => fillContent F a.castSucc)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        omega)⟩
      rw [Finset.sum_eq_single mF]
      · have hsnoc : fillContent F = Fin.snoc (α := fun _ => ℕ) (fun a => (mF a).val) (N - t) := by
          funext v; refine Fin.lastCases ?_ (fun a => ?_) v
          · simp [hlast]
          · simp [mF]
        simp [hsnoc]
      · intro m _ hm
        have hne : fillContent F ≠ Fin.snoc (α := fun _ => ℕ) (fun a => (m a).val) (N - t) :=
            fun h =>
          hm (funext fun a => Fin.ext (by
            have heq := congrFun h a.castSucc
            simpa [mF] using heq.symm))
        simp [hne]
      · simp
    · rw [ite_eq_right (fun h => hlast h.2)]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : fillContent F ≠ Fin.snoc (α := fun _ => ℕ) (fun a => (m a).val) (N - t) := fun h =>
        hlast (by have := congrFun h (Fin.last d); simpa using this)
      simp [hne]
  · rw [ite_eq_right (fun h => hFG h.1)]
    exact Finset.sum_eq_zero fun m _ => by simp [hFG]

private theorem blockDiagLast_castSucc_castSucc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin d) : blockDiagLast A a.castSucc b.castSucc = A a b := by
  simp [blockDiagLast, a.isLt, b.isLt]

private theorem blockDiagLast_castSucc_last {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (a : Fin d) :
    blockDiagLast A a.castSucc (Fin.last d) = 0 := by
  simp [blockDiagLast, a.isLt]

private theorem blockDiagLast_last_castSucc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (b : Fin d) :
    blockDiagLast A (Fin.last d) b.castSucc = 0 := by
  simp [blockDiagLast, (Fin.castSucc_ne_last b)]

private theorem blockDiagLast_last_last {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    blockDiagLast A (Fin.last d) (Fin.last d) = 1 := by
  simp [blockDiagLast]

open scoped ComplexOrder in
open scoped Classical in
private theorem branchLift_one_mul_Psi :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    let N := s * (n + 1)
    let M := N - t
    ∀ (hM : M ≤ N),
    ∀ (_hNsubM : N - M = t),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    branchLift (d := n + 1) hM (1 : Matrix (Fin M → Fin (n + 1)) _ ℂ) * (PsiM (s := s) (n := n) *
      Pη) =
    PsiM (s := s) (n := n) * Pη := by
  classical
  intro s n t ht η N M hM hNsubM Cη Pη
  ext F G
  rw [Matrix.mul_apply, Finset.sum_eq_single F]
  · rw [branchLift_one_apply, hNsubM]
    by_cases hlast : fillContent F (Fin.last (n + 1)) = t
    · rw [ite_eq_left ⟨rfl, hlast⟩, one_mul]
    · rw [ite_eq_right (fun h => hlast h.2), zero_mul]
      symm
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hPsi0 : PsiM (s := s) (n := n) F b = 0
      · rw [hPsi0, zero_mul]
      · have hbc := fillContent_last_of_PsiM_ne_zero hPsi0
        by_cases hP0 : Pη b G = 0
        · rw [hP0, mul_zero]
        · exfalso; apply hlast; rw [hbc]
          simp only [Pη, branchLift, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hP0
          obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hP0)
          have hent : (permTensorMat (d := n + 2) π * liftCoh ht Cη * permTensorMat (d := n +
            2) π⁻¹) b G =
              liftCoh ht Cη (b ∘ ⇑π) (G ∘ ⇑π) := by
            simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single (G ∘ ⇑π)]
            · have hEq : G = (G ∘ ⇑π) ∘ ⇑π⁻¹ := funext fun x => by simp
              rw [ite_eq_left hEq]
            · intro H _ hH
              have hne : G ≠ H ∘ ⇑π⁻¹ := fun h => hH (by rw [h]; funext x; simp)
              rw [ite_eq_right hne]
            · simp
          rw [hent] at hπ
          have hcond : (∀ i : Fin t, (b (π (blockEquiv ht (Sum.inl i)))).val < n + 1) ∧
              (∀ j : Fin (s - t), b (π (blockEquiv ht (Sum.inr j))) = Fin.last (n + 1)) := by
            by_contra hnc
            exact hπ (liftCoh_eq_zero_of_not_embed ht Cη (b ∘ ⇑π) (G ∘ ⇑π) hnc)
          symm
          rw [← Fintype.card_fin t]
          refine Finset.card_bij (fun (i : Fin t) _ => π (blockEquiv ht (Sum.inl i)))
            (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hcond.1 i⟩)
            (fun i₁ _ i₂ _ h => Sum.inl.inj ((blockEquiv ht).injective (π.injective h)))
            (fun l hl => ?_)
          have hlt := (Finset.mem_filter.1 hl).2
          cases hu : (blockEquiv ht).symm (π⁻¹ l) with
          | inl i =>
            exact ⟨i, Finset.mem_univ _, by rw [← hu, Equiv.apply_symm_apply]; simp⟩
          | inr j =>
            have h2 : π (blockEquiv ht (Sum.inr j)) = l := by
              rw [← hu, Equiv.apply_symm_apply]
              simp
            have := hcond.2 j; rw [h2] at this; rw [this] at hlt; simp at hlt
  · intro H _ hH; rw [branchLift_one_apply, ite_eq_right (fun h => hH h.1.symm), zero_mul]
  · simp

open scoped Classical in
private theorem branchLift_operator_commutes_with_unitary :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    let N := s * (n + 1)
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    let X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
      PsiMᴴ
    ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
    tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * X =
      X * tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n +
        1)) ℂ)) := by
  classical
  intro s n t ht η N Cη Pη X U
  set Um : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U.val
  have hUm_u : Umᴴ * Um = 1 := by have := U.property.1; rwa [Matrix.star_eq_conjTranspose] at this
  have hUm_u' : Um * Umᴴ = 1 := by have := U.property.2; rwa [Matrix.star_eq_conjTranspose] at this
  have hBD_conj : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (blockDiagLast A)ᴴ = blockDiagLast Aᴴ := fun A => by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [Matrix.conjTranspose_apply, blockDiagLast_last_last]
    · simp [Matrix.conjTranspose_apply, blockDiagLast_last_castSucc, blockDiagLast_castSucc_last]
    · simp [Matrix.conjTranspose_apply, blockDiagLast_last_castSucc, blockDiagLast_castSucc_last]
    · simp [Matrix.conjTranspose_apply, blockDiagLast_castSucc_castSucc]
  have hBD_mul : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      blockDiagLast A * blockDiagLast B = blockDiagLast (A * B) := fun A B => by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [blockDiagLast_last_castSucc, blockDiagLast_last_last]
    · simp [blockDiagLast_last_castSucc, blockDiagLast_last_last, blockDiagLast_castSucc_castSucc]
    · simp [blockDiagLast_castSucc_castSucc, blockDiagLast_castSucc_last, blockDiagLast_last_last]
    · simp [blockDiagLast_castSucc_castSucc, blockDiagLast_castSucc_last,
        blockDiagLast_last_castSucc,
        Matrix.mul_apply]
  have hBD_one : blockDiagLast (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [blockDiagLast_last_last]
    · simp [blockDiagLast_last_castSucc, (Fin.castSucc_ne_last b).symm]
    · simp [blockDiagLast_castSucc_last, Fin.castSucc_ne_last a]
    · simp [blockDiagLast_castSucc_castSucc, Matrix.one_apply, Fin.castSucc_inj]
  let Ub : Matrix.unitaryGroup (Fin (n + 2)) ℂ :=
    ⟨blockDiagLast Um, by
      constructor
      · rw [Matrix.star_eq_conjTranspose, hBD_conj, hBD_mul, hUm_u, hBD_one]
      · rw [Matrix.star_eq_conjTranspose, hBD_conj, hBD_mul, hUm_u', hBD_one]⟩
  have hPsiU := tensorMat_mul_PsiM_of_unitary (s := s) (n := n) Ub
  have hmap_bd : (blockDiagLast Um).map (starRingEnd ℂ) =
    blockDiagLast (Um.map (starRingEnd ℂ)) := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [blockDiagLast_last_last]
    · simp [blockDiagLast_last_castSucc]
    · simp [blockDiagLast_castSucc_last]
    · simp [blockDiagLast_castSucc_castSucc]
  have hPη_comm : tensorMat (fun _ : Fin s => blockDiagLast (Um.map (starRingEnd ℂ))) * Pη =
      Pη * tensorMat (fun _ : Fin s => blockDiagLast (Um.map (starRingEnd ℂ))) := by
    unfold Pη branchLift
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun π _ => ?_
    have hC_comm : tensorMat (fun _ : Fin t => Um.map (starRingEnd ℂ)) * Cη =
        Cη * tensorMat (fun _ : Fin t => Um.map (starRingEnd ℂ)) :=
      (tensorAction_mul_tensorMat (centralIdempotent η) _).symm
    have hcomm_p : ∀ ρ : Perm (Fin s),
        tensorMat (fun _ : Fin s => blockDiagLast (Um.map (starRingEnd ℂ))) * permTensorMat ρ =
          permTensorMat ρ * tensorMat (fun _ : Fin s => blockDiagLast (Um.map
            (starRingEnd ℂ))) := fun ρ => by
      have := tensorAction_mul_tensorMat (d := n + 2) (MonoidAlgebra.single ρ (1 : ℂ))
        (blockDiagLast (Um.map (starRingEnd ℂ)))
      simpa [tensorAction_single] using this.symm
    calc tensorMat (fun _ => blockDiagLast (Um.map (starRingEnd ℂ))) *
          (permTensorMat π * liftCoh ht Cη * permTensorMat π⁻¹)
        = permTensorMat π * (tensorMat (fun _ => blockDiagLast (Um.map (starRingEnd ℂ))) *
            liftCoh ht Cη) * permTensorMat π⁻¹ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm_p π]; simp only [Matrix.mul_assoc]
      _ = permTensorMat π * (liftCoh ht Cη *
            tensorMat (fun _ => blockDiagLast (Um.map (starRingEnd ℂ)))) * permTensorMat π⁻¹ := by
          rw [tensorMat_blockDiagLast_mul_liftCoh, hC_comm, ← liftCoh_mul_tensorMat_blockDiagLast]
      _ = permTensorMat π * liftCoh ht Cη * permTensorMat π⁻¹ *
            tensorMat (fun _ => blockDiagLast (Um.map (starRingEnd ℂ))) := by
          simp only [Matrix.mul_assoc, hcomm_p π⁻¹]
  have hTU_unit : (tensorMat (fun _ : Fin N => blockDiagLast Um)) *
      (tensorMat (fun _ : Fin N => blockDiagLast Um))ᴴ = 1 := by
    rw [← tensorMat_conjTranspose, tensorMat_mul]
    have : (fun _ : Fin N => blockDiagLast Um * (blockDiagLast Um)ᴴ) = fun _ => 1 := by
      funext _; rw [hBD_conj, hBD_mul, hUm_u', hBD_one]
    rw [this, tensorMat_one]
  have hTUs_unit : tensorMat (fun _ : Fin s => blockDiagLast (Um.map (starRingEnd ℂ))) *
      (tensorMat (fun _ : Fin s => blockDiagLast (Um.map (starRingEnd ℂ))))ᴴ = 1 := by
    rw [← tensorMat_conjTranspose, tensorMat_mul]
    have hbar_u : Um.map (starRingEnd ℂ) * (Um.map (starRingEnd ℂ))ᴴ = 1 := by
      have h := congrArg (Matrix.map · (starRingEnd ℂ)) hUm_u'
      have h1 : (Um * Umᴴ).map (starRingEnd ℂ) = Um.map (starRingEnd ℂ) *
        (Um.map (starRingEnd ℂ))ᴴ := by
        ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have h2 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).map (starRingEnd ℂ) = 1 := by
        ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      rwa [h1, h2] at h
    have : (fun _ : Fin s => blockDiagLast (Um.map (starRingEnd ℂ)) *
          (blockDiagLast (Um.map (starRingEnd ℂ)))ᴴ) = fun _ => 1 := by
      funext _; rw [hBD_conj, hBD_mul, hbar_u, hBD_one]
    rw [this, tensorMat_one]
  have hdet : ((Ub : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).det ^ s) *
      star ((Ub : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).det ^ s) = 1 := by
    rw [star_pow, ← mul_pow, ← Matrix.det_conjTranspose, ← Matrix.det_mul]
    have hUU : (Ub : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) *
        (Ub : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)ᴴ = 1 := by
      have := Ub.property.2; rwa [Matrix.star_eq_conjTranspose] at this
    rw [hUU, Matrix.det_one, one_pow]
  have hconj_eq : tensorMat (fun _ : Fin N => blockDiagLast Um) * X *
      (tensorMat (fun _ : Fin N => blockDiagLast Um))ᴴ = X := by
    have h1 : tensorMat (fun _ : Fin N => blockDiagLast Um) * X *
          (tensorMat (fun _ : Fin N => blockDiagLast Um))ᴴ =
        (tensorMat (fun _ : Fin N => (Ub : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) * PsiM (s :=
          s) (n := n)) * Pη *
          (tensorMat (fun _ : Fin N => (Ub : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) *
            PsiM (s := s) (n := n))ᴴ := by
      simp only [X, Ub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hPsiU, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
    simp only [Ub, hmap_bd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm (star _), show (blockDiagLast Um).det ^ s *
      star ((blockDiagLast Um).det ^ s) = 1 from hdet,
      one_smul, ← Matrix.mul_assoc (tensorMat (fun _ : Fin s => blockDiagLast (Um.map
        (starRingEnd ℂ)))) Pη,
      hPη_comm, Matrix.mul_assoc Pη, ← Matrix.mul_assoc (tensorMat
        (fun _ : Fin s => blockDiagLast (Um.map (starRingEnd ℂ)))),
      hTUs_unit, Matrix.one_mul]
    simp only [X, Matrix.mul_assoc]
  have hTU_lunit : (tensorMat (fun _ : Fin N => blockDiagLast Um))ᴴ *
      tensorMat (fun _ : Fin N => blockDiagLast Um) = 1 := by
    rw [← tensorMat_conjTranspose, tensorMat_mul]
    have : (fun _ : Fin N => (blockDiagLast Um)ᴴ * blockDiagLast Um) = fun _ => 1 := by
      funext _; rw [hBD_conj, hBD_mul, hUm_u, hBD_one]
    rw [this, tensorMat_one]
  calc tensorMat (fun _ => blockDiagLast Um) * X
      = (tensorMat (fun _ => blockDiagLast Um) * X) *
          ((tensorMat (fun _ => blockDiagLast Um))ᴴ * tensorMat (fun _ => blockDiagLast Um)) := by
        rw [hTU_lunit, Matrix.mul_one]
    _ = (tensorMat (fun _ => blockDiagLast Um) * X *
          (tensorMat (fun _ => blockDiagLast Um))ᴴ) * tensorMat (fun _ => blockDiagLast Um) := by
        simp only [Matrix.mul_assoc]
    _ = X * tensorMat (fun _ => blockDiagLast Um) := by rw [hconj_eq]

open scoped Classical in
private theorem branchLift_average_commutes_with_unitary :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    let N := s * (n + 1)
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    let X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
      PsiMᴴ
    let Xavg : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ :=
        (N.factorial : ℂ)⁻¹ • ∑ π : Perm (Fin N),
          permTensorMat (d := n + 2) π * X * permTensorMat (d := n + 2) π⁻¹
    ∀ (_hXU : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
          tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *
            X =
            X * tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n +
              1)) ℂ))),
    ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
    tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * Xavg =
      Xavg * tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n +
        1)) ℂ)) := by
  classical
  intro s n t ht η N Cη Pη X Xavg hXU U
  set Um : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U.val
  have hcomm_p : ∀ π : Perm (Fin N),
      tensorMat (fun _ : Fin N => blockDiagLast Um) * permTensorMat π =
        permTensorMat π * tensorMat (fun _ : Fin N => blockDiagLast Um) := fun π => by
    have := tensorAction_mul_tensorMat (d := n + 2) (MonoidAlgebra.single π (1 : ℂ))
      (blockDiagLast Um)
    simpa [tensorAction_single] using this.symm
  simp only [Xavg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun π _ => ?_
  calc tensorMat (fun _ => blockDiagLast Um) * (permTensorMat π * X * permTensorMat π⁻¹)
      = permTensorMat π * (tensorMat (fun _ => blockDiagLast Um) * X) * permTensorMat π⁻¹ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm_p π]; simp only [Matrix.mul_assoc]
    _ = permTensorMat π * (X * tensorMat (fun _ => blockDiagLast Um)) * permTensorMat π⁻¹ := by
        rw [hXU U]
    _ = permTensorMat π * X * permTensorMat π⁻¹ * tensorMat (fun _ => blockDiagLast Um) := by
        simp only [Matrix.mul_assoc, hcomm_p π⁻¹]

open scoped Classical in
private theorem branchLift_reduction_commutes_with_permutation :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    let N := s * (n + 1)
    let M := N - t
    ∀ (hM : M ≤ N),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    let X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
      PsiMᴴ
    let Xavg : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ :=
        (N.factorial : ℂ)⁻¹ • ∑ π : Perm (Fin N),
          permTensorMat (d := n + 2) π * X * permTensorMat (d := n + 2) π⁻¹
    ∀ (_hXavg_perm : ∀ ρ : Perm (Fin N), permTensorMat (d := n + 2) ρ * Xavg =
          Xavg * permTensorMat (d := n + 2) ρ),
    let Xred : Matrix (Fin M → Fin (n + 1)) (Fin M → Fin (n + 1)) ℂ :=
        Matrix.of fun f g => Xavg (embedLast hM f) (embedLast hM g)
    ∀ σ : Perm (Fin M), permTensorMat (d := n + 1) σ * Xred =
    Xred * permTensorMat (d := n + 1) σ := by
  classical
  intro s n t ht η N M hM Cη Pη X Xavg hXavg_perm Xred σ
  ext f g
  rw [permTensorMat_mul_apply', mul_permTensorMat_apply']
  simp only [Xred, Matrix.of_apply]
  have h1 := congrFun (congrFun (hXavg_perm (blockPerm hM σ 1)) (embedLast hM f)) (embedLast hM g)
  rw [permTensorMat_mul_apply', mul_permTensorMat_apply'] at h1
  have hL : embedLast hM f ∘ ⇑(blockPerm hM σ 1) = embedLast hM (f ∘ ⇑σ) := by
    funext x; obtain ⟨u, rfl⟩ := (blockEquiv hM).surjective x
    cases u with
    | inl i => simp [embedLast, blockPerm, Equiv.permCongr_apply]
    | inr j => simp [embedLast, blockPerm, Equiv.permCongr_apply]
  have hR : embedLast hM g ∘ ⇑(blockPerm hM σ 1)⁻¹ = embedLast hM (g ∘ ⇑σ⁻¹) := by
    have hinv : (blockPerm hM σ 1)⁻¹ = blockPerm hM σ⁻¹ 1 := by
      refine Equiv.ext fun x => (blockPerm hM σ 1).injective ?_
      rw [Perm.inv_def, Equiv.apply_symm_apply]
      obtain ⟨u, rfl⟩ := (blockEquiv hM).surjective x
      cases u with
      | inl i => simp [blockPerm]
      | inr j => simp [blockPerm]
    rw [hinv]
    funext x; obtain ⟨u, rfl⟩ := (blockEquiv hM).surjective x
    cases u with
    | inl i => simp [embedLast, blockPerm]
    | inr j => simp [embedLast, blockPerm]
  rwa [hL, hR] at h1

open scoped Classical in
private theorem branchLift_reduction_commutes_with_unitary :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    let N := s * (n + 1)
    let M := N - t
    ∀ (hM : M ≤ N),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    let X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
      PsiMᴴ
    let Xavg : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ :=
        (N.factorial : ℂ)⁻¹ • ∑ π : Perm (Fin N),
          permTensorMat (d := n + 2) π * X * permTensorMat (d := n + 2) π⁻¹
    ∀ (_hXavgU : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
          tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *
            Xavg =
            Xavg * tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n +
              1)) ℂ))),
    let Xred : Matrix (Fin M → Fin (n + 1)) (Fin M → Fin (n + 1)) ℂ :=
        Matrix.of fun f g => Xavg (embedLast hM f) (embedLast hM g)
    ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
    tensorMat (fun _ : Fin M => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * Xred =
      Xred * tensorMat (fun _ : Fin M => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  classical
  intro s n t ht η N M hM Cη Pη X Xavg hXavgU Xred U
  set Um : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U.val
  ext f g
  have h1 := congrFun (congrFun (hXavgU U) (embedLast hM f)) (embedLast hM g)
  have hBD_embL : ∀ (a : Fin M → Fin (n + 1)) (H : Fin N → Fin (n + 2)),
      tensorMat (fun _ : Fin N => blockDiagLast Um) (embedLast hM a) H =
        if h : (∀ i : Fin M, (H (blockEquiv hM (Sum.inl i))).val < n + 1) ∧
               (∀ j : Fin (N - M), H (blockEquiv hM (Sum.inr j)) = Fin.last (n + 1)) then
          tensorMat (fun _ : Fin M => Um) a (fun i => ⟨(H (blockEquiv hM (Sum.inl i))).val, h.1 i⟩)
        else 0 := fun a H => by
    have hprod : tensorMat (fun _ : Fin N => blockDiagLast Um) (embedLast hM a) H =
        (∏ i : Fin M, blockDiagLast Um (a i).castSucc (H (blockEquiv hM (Sum.inl i)))) *
        (∏ j : Fin (N - M), blockDiagLast Um (Fin.last (n +
          1)) (H (blockEquiv hM (Sum.inr j)))) := by
      unfold tensorMat
      rw [← Fintype.prod_equiv (blockEquiv hM) _ _ (fun _ => rfl), Fintype.prod_sum_type]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by simp [embedLast]
      · exact Finset.prod_congr rfl fun j _ => by simp [embedLast]
    rw [hprod]
    split_ifs with h
    · have hR1 : ∏ j : Fin (N - M), blockDiagLast Um (Fin.last (n +
        1)) (H (blockEquiv hM (Sum.inr j))) = 1 :=
        Finset.prod_eq_one fun j _ => by rw [h.2 j]; simp [blockDiagLast]
      rw [hR1, mul_one]; unfold tensorMat
      refine Finset.prod_congr rfl fun i _ => ?_
      have hH : H (blockEquiv hM (Sum.inl i)) = (⟨(H (blockEquiv hM (Sum.inl i))).val,
        h.1 i⟩ : Fin (n + 1)).castSucc :=
        Fin.ext rfl
      rw [hH, blockDiagLast_castSucc_castSucc]
    · by_cases h1 : ∀ i : Fin M, (H (blockEquiv hM (Sum.inl i))).val < n + 1
      · have h2 : ¬ ∀ j : Fin (N - M), H (blockEquiv hM (Sum.inr j)) = Fin.last (n + 1) :=
          fun h2 => h ⟨h1, h2⟩
        push Not at h2; obtain ⟨j, hj⟩ := h2
        have h0 : blockDiagLast Um (Fin.last (n + 1)) (H (blockEquiv hM (Sum.inr j))) = 0 := by
          have hlt : (H (blockEquiv hM (Sum.inr j))).val < n + 1 := by
            have := (H (blockEquiv hM (Sum.inr j))).isLt
            by_contra hge; exact hj (Fin.ext (by simp; omega))
          have hH : H (blockEquiv hM (Sum.inr j)) = (⟨(H (blockEquiv hM (Sum.inr j))).val,
            hlt⟩ : Fin (n + 1)).castSucc :=
            Fin.ext rfl
          rw [hH, blockDiagLast_last_castSucc]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
      · push Not at h1; obtain ⟨i, hi⟩ := h1
        have hH : H (blockEquiv hM (Sum.inl i)) = Fin.last (n + 1) :=
          Fin.ext (by have := (H (blockEquiv hM (Sum.inl i))).isLt; simp; omega)
        have h0 : blockDiagLast Um (a i).castSucc (H (blockEquiv hM (Sum.inl i))) = 0 := by
          rw [hH, blockDiagLast_castSucc_last]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  have hBD_embR : ∀ (H : Fin N → Fin (n + 2)) (b : Fin M → Fin (n + 1)),
      tensorMat (fun _ : Fin N => blockDiagLast Um) H (embedLast hM b) =
        if h : (∀ i : Fin M, (H (blockEquiv hM (Sum.inl i))).val < n + 1) ∧
               (∀ j : Fin (N - M), H (blockEquiv hM (Sum.inr j)) = Fin.last (n + 1)) then
          tensorMat (fun _ : Fin M => Um) (fun i => ⟨(H (blockEquiv hM (Sum.inl i))).val, h.1 i⟩) b
        else 0 := fun H b => by
    have hprod : tensorMat (fun _ : Fin N => blockDiagLast Um) H (embedLast hM b) =
        (∏ i : Fin M, blockDiagLast Um (H (blockEquiv hM (Sum.inl i))) (b i).castSucc) *
        (∏ j : Fin (N - M), blockDiagLast Um (H (blockEquiv hM (Sum.inr j))) (Fin.last (n +
          1))) := by
      unfold tensorMat
      rw [← Fintype.prod_equiv (blockEquiv hM) _ _ (fun _ => rfl), Fintype.prod_sum_type]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by simp [embedLast]
      · exact Finset.prod_congr rfl fun j _ => by simp [embedLast]
    rw [hprod]
    split_ifs with h
    · have hR1 : ∏ j : Fin (N - M), blockDiagLast Um (H (blockEquiv hM (Sum.inr j))) (Fin.last
        (n + 1)) = 1 :=
        Finset.prod_eq_one fun j _ => by rw [h.2 j, blockDiagLast_last_last]
      rw [hR1, mul_one]; unfold tensorMat
      refine Finset.prod_congr rfl fun i _ => ?_
      have hH : H (blockEquiv hM (Sum.inl i)) = (⟨(H (blockEquiv hM (Sum.inl i))).val,
        h.1 i⟩ : Fin (n + 1)).castSucc :=
        Fin.ext rfl
      rw [hH, blockDiagLast_castSucc_castSucc]
    · by_cases h1 : ∀ i : Fin M, (H (blockEquiv hM (Sum.inl i))).val < n + 1
      · have h2 : ¬ ∀ j : Fin (N - M), H (blockEquiv hM (Sum.inr j)) = Fin.last (n + 1) :=
          fun h2 => h ⟨h1, h2⟩
        push Not at h2; obtain ⟨j, hj⟩ := h2
        have h0 : blockDiagLast Um (H (blockEquiv hM (Sum.inr j))) (Fin.last (n + 1)) = 0 := by
          have hlt : (H (blockEquiv hM (Sum.inr j))).val < n + 1 := by
            have := (H (blockEquiv hM (Sum.inr j))).isLt
            by_contra hge; exact hj (Fin.ext (by simp; omega))
          have hH : H (blockEquiv hM (Sum.inr j)) = (⟨(H (blockEquiv hM (Sum.inr j))).val,
            hlt⟩ : Fin (n + 1)).castSucc :=
            Fin.ext rfl
          rw [hH, blockDiagLast_castSucc_last]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
      · push Not at h1; obtain ⟨i, hi⟩ := h1
        have hH : H (blockEquiv hM (Sum.inl i)) = Fin.last (n + 1) :=
          Fin.ext (by have := (H (blockEquiv hM (Sum.inl i))).isLt; simp; omega)
        have h0 : blockDiagLast Um (H (blockEquiv hM (Sum.inl i))) (b i).castSucc = 0 := by
          rw [hH, blockDiagLast_last_castSucc]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  rw [Matrix.mul_apply, Matrix.mul_apply] at h1
  rw [sum_embedLast_of_support hM _ (fun H hH => by rw [hBD_embL f H, dite_eq_right hH,
    zero_mul])] at h1
  rw [sum_embedLast_of_support hM _ (fun H hH => by rw [hBD_embR H g, dite_eq_right hH,
    mul_zero])] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  convert h1 using 1
  · refine Finset.sum_congr rfl fun h _ => ?_
    have hh : (∀ i : Fin M, (embedLast hM h (blockEquiv hM (Sum.inl i))).val < n + 1) ∧
        (∀ j : Fin (N - M), embedLast hM h (blockEquiv hM (Sum.inr j)) = Fin.last (n + 1)) :=
      ⟨fun i => by simp [embedLast, (h i).isLt], fun j => by simp [embedLast]⟩
    rw [hBD_embL f (embedLast hM h), dite_eq_left hh]
    congr 1; congr 1; funext i; ext; simp [embedLast]
  · refine Finset.sum_congr rfl fun h _ => ?_
    have hh : (∀ i : Fin M, (embedLast hM h (blockEquiv hM (Sum.inl i))).val < n + 1) ∧
        (∀ j : Fin (N - M), embedLast hM h (blockEquiv hM (Sum.inr j)) = Fin.last (n + 1)) :=
      ⟨fun i => by simp [embedLast, (h i).isLt], fun j => by simp [embedLast]⟩
    rw [hBD_embR (embedLast hM h) g, dite_eq_left hh]
    congr 1; congr 1; funext i; ext; simp [embedLast]

open scoped Classical in
private theorem branchLift_trace_average :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    let N := s * (n + 1)
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    let X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
      PsiMᴴ
    let Xavg : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ :=
        (N.factorial : ℂ)⁻¹ • ∑ π : Perm (Fin N),
          permTensorMat (d := n + 2) π * X * permTensorMat (d := n + 2) π⁻¹
    ∀ (xW : Fin (n + 1) → ℂ),
    let D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.diagonal (Fin.snoc xW 1)
    Matrix.trace (tensorMat (fun _ : Fin N => D) * X) =
    Matrix.trace (tensorMat (fun _ : Fin N => D) * Xavg) := by
  classical
  intro s n t ht η N Cη Pη X Xavg xW D
  simp only [Xavg, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ π : Perm (Fin N),
      Matrix.trace (tensorMat (fun _ : Fin N => D) * (permTensorMat π * X *
        permTensorMat π⁻¹)) =
      Matrix.trace (tensorMat (fun _ : Fin N => D) * X) := fun π => by
    have hDp : tensorMat (fun _ : Fin N => D) * permTensorMat π =
        permTensorMat π * tensorMat (fun _ : Fin N => D) := by
      have := tensorAction_mul_tensorMat (d := n + 2) (MonoidAlgebra.single π (1 : ℂ)) D
      simpa [tensorAction_single] using this.symm
    calc Matrix.trace (tensorMat (fun _ => D) * (permTensorMat π * X * permTensorMat π⁻¹))
        = Matrix.trace ((permTensorMat π * (tensorMat (fun _ => D) * X)) *
          permTensorMat π⁻¹) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDp]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (permTensorMat π⁻¹ * (permTensorMat π * (tensorMat (fun _ => D) * X))) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (tensorMat (fun _ => D) * X) := by
          rw [← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel, permTensorMat_one,
            Matrix.one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)),
      one_mul]

open scoped Classical ComplexOrder in
private theorem branchLift_other_block_annihilates_Psi :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    ∀ (ηc : (s * (n + 1) - t).Partition),
    let N := s * (n + 1)
    let M := N - t
    ∀ (hM : M ≤ N),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    let X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
      PsiMᴴ
    let Xavg : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ :=
        (N.factorial : ℂ)⁻¹ • ∑ π : Perm (Fin N),
          permTensorMat (d := n + 2) π * X * permTensorMat (d := n + 2) π⁻¹
    ∀ (_hXavg_perm : ∀ ρ : Perm (Fin N), permTensorMat (d := n + 2) ρ * Xavg =
          Xavg * permTensorMat (d := n + 2) ρ),
    let Xred : Matrix (Fin M → Fin (n + 1)) (Fin M → Fin (n + 1)) ℂ :=
        Matrix.of fun f g => Xavg (embedLast hM f) (embedLast hM g)
    ∀ (cα : M.Partition → ℂ),
    ∀ (_hcα : ∀ (α : M.Partition), Xred * centralProj α = cα α • centralProj α),
    ∀ (_hcα_zero : ∀ α : Nat.Partition M, (YoungDiagram.ofPartition α).colLen 0 ≤ n + 1 →
          α ≠ ηc → cα α = 0),
    ∀ α : Nat.Partition M, α ≠ ηc →
    branchLift (d := n + 1) hM (centralProj (d := n + 1) α) * PsiM (s := s) (n := n) * Pη = 0 := by
  classical
  intro s n t ht η ηc N M hM Cη Pη X Xavg hXavg_perm Xred cα hcα hcα_zero α hαne
  by_cases hαcol : (YoungDiagram.ofPartition α).colLen 0 ≤ n + 1
  · set Pα := branchLift (d := n + 1) hM (centralProj (d := n + 1) α)
    have hPαH : Pαᴴ = Pα := by
      simp only [Pα, branchLift, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_mul, permTensorMat_conjTranspose, inv_inv, star_inv₀, star_natCast]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      have hlc : (liftCoh hM (centralProj (d := n + 1) α))ᴴ = liftCoh hM (centralProj (d := n +
        1) α) := by
        ext F G; simp only [Matrix.conjTranspose_apply, liftCoh, Matrix.of_apply]
        split_ifs with h1 h2 h2
        · exact congrFun (congrFun (centralProj_conjTranspose (d := n + 1) α) _) _
        · simp
        · simp
        · simp
      simp only [hlc, Matrix.mul_assoc]
    have hPηH : Pηᴴ = Pη := by
      simp only [Pη, branchLift, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_mul, permTensorMat_conjTranspose, inv_inv, star_inv₀, star_natCast]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      have hlc : (liftCoh ht Cη)ᴴ = liftCoh ht Cη := by
        ext F G; simp only [Matrix.conjTranspose_apply, liftCoh, Matrix.of_apply]
        split_ifs with h1 h2 h2
        · exact congrFun (congrFun (centralProj_conjTranspose (d := n + 1) η) _) _
        · simp
        · simp
        · simp
      simp only [hlc, Matrix.mul_assoc]
    have hPα2 : Pα * Pα = Pα := by
      rw [branchLift_mul hM _ _ (fun σ => by
        have := congrArg (tensorAction (d := n + 1)) (centralIdempotent_mul_comm α
          (MonoidAlgebra.single σ (1 : ℂ)))
        simpa [centralProj, map_mul, tensorAction_single] using this), centralProj_mul_self α]
    have hPη2 : Pη * Pη = Pη := by
      rw [branchLift_mul ht _ _ (fun σ => by
        have := congrArg (tensorAction (d := n + 1)) (centralIdempotent_mul_comm η
          (MonoidAlgebra.single σ (1 : ℂ)))
        simpa [Cη, centralProj, map_mul, tensorAction_single] using this), centralProj_mul_self η]
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, Matrix.trace_mul_comm]
    have h1 : (Pα * PsiM (s := s) (n := n) * Pη) * (Pα * PsiM (s := s) (n := n) * Pη)ᴴ = Pα *
      X * Pα := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPαH, hPηH]
      simp only [X, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pη Pη, hPη2]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPα2]
    -- Compute `trace (Pα * X) = C(N, M) * cα α * trace (centralProj α) = 0`!
    have htr0 : Matrix.trace (Pα * X) =
        ((N.factorial : ℂ) / ((M.factorial * (N - M).factorial : ℕ) : ℂ)) *
          Matrix.trace (Xred * centralProj (d := n + 1) α) := by
      -- Same averaging as in `hchar` at `xW = 1`!
      have hPα_avg : Matrix.trace (Pα * X) = Matrix.trace (Pα * Xavg) := by
        simp only [Xavg, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
        have ht1 : ∀ π : Perm (Fin N),
            Matrix.trace (Pα * (permTensorMat π * X * permTensorMat π⁻¹)) = Matrix.trace (Pα *
              X) := fun π => by
          have hBp := branchLift_comm_permTensorMat hM (centralProj (d := n + 1) α) π
          calc Matrix.trace (Pα * (permTensorMat π * X * permTensorMat π⁻¹))
              = Matrix.trace ((permTensorMat π * (Pα * X)) * permTensorMat π⁻¹) := by
                rw [← Matrix.mul_assoc Pα, ← Matrix.mul_assoc Pα, show Pα * permTensorMat π =
                  permTensorMat π * Pα from hBp.symm]
                simp only [Matrix.mul_assoc]
            _ = Matrix.trace (permTensorMat π⁻¹ * (permTensorMat π * (Pα * X))) :=
              Matrix.trace_mul_comm _ _
            _ = _ := by rw [← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
              permTensorMat_one, Matrix.one_mul]
        simp_rw [ht1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2
            (Nat.factorial_ne_zero N)), one_mul]
      rw [hPα_avg]
      unfold Pα branchLift
      rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
      have ht2 : ∀ π : Perm (Fin N),
          Matrix.trace (permTensorMat π * liftCoh hM (centralProj (d := n + 1) α) *
            permTensorMat π⁻¹ * Xavg) =
          Matrix.trace (liftCoh hM (centralProj (d := n + 1) α) * Xavg) := fun π => by
        calc Matrix.trace (permTensorMat π * liftCoh hM (centralProj α) * permTensorMat π⁻¹ *
          Xavg)
            = Matrix.trace ((permTensorMat π * (liftCoh hM (centralProj α) * Xavg)) *
              permTensorMat π⁻¹) := by
              rw [Matrix.mul_assoc _ (permTensorMat π⁻¹) Xavg,
                hXavg_perm π⁻¹]; simp only [Matrix.mul_assoc]
          _ = Matrix.trace (permTensorMat π⁻¹ * (permTensorMat π *
            (liftCoh hM (centralProj α) * Xavg))) :=
              Matrix.trace_mul_comm _ _
          _ = _ := by rw [← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
            permTensorMat_one, Matrix.one_mul]
      simp_rw [ht2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, smul_eq_mul]
      have hl : Matrix.trace (liftCoh hM (centralProj (d := n + 1) α) * Xavg) =
          Matrix.trace (Xred * centralProj (d := n + 1) α) := by
        rw [Matrix.trace_mul_comm Xred]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [sum_embedLast_of_support hM _ (fun F hF => Finset.sum_eq_zero fun H _ => by
          rw [liftCoh_eq_zero_of_not_embed hM _ F H hF, zero_mul])]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [sum_embedLast_of_support hM _ (fun H hH => by
          have h0 : liftCoh hM (centralProj (d := n + 1) α) (embedLast hM f) H = 0 := by
            unfold liftCoh
            have hem : (∀ i : Fin M, (embedLast hM f (blockEquiv hM (Sum.inl i))).val < n + 1) ∧
                (∀ j : Fin (N - M), embedLast hM f (blockEquiv hM (Sum.inr j)) = Fin.last (n +
                  1)) :=
              ⟨fun i => by simpa [embedLast] using Nat.lt_succ_iff.1 (f i).isLt,
                fun j => by simp [embedLast]⟩
            rw [Matrix.of_apply, dite_eq_left hem, dite_eq_right hH]
          rw [h0, zero_mul])]
        refine Finset.sum_congr rfl fun g _ => by rw [liftCoh_embedLast]; rfl
      rw [hl]; ring
    rw [htr0, hcα α, hcα_zero α hαcol hαne, zero_smul, Matrix.trace_zero, mul_zero]
  · have h0 : centralProj (d := n + 1) α = 0 := centralProj_eq_zero_of_lt_colLen α
      (not_le.1 hαcol)
    rw [h0]
    have hbl0 : branchLift (d := n + 1) hM (0 : Matrix (Fin M → Fin (n + 1)) _ ℂ) = 0 := by
      have hlc0 : liftCoh hM (0 : Matrix (Fin M → Fin (n + 1)) _ ℂ) = 0 := by
        ext F G; simp [liftCoh]
      unfold branchLift; rw [hlc0]; simp
    rw [hbl0, Matrix.zero_mul, Matrix.zero_mul]

open scoped Classical in
private theorem branchLift_reduced_other_coefficient_eq_zero :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (_ht : t ≤ s),
    ∀ (η : t.Partition),
    ∀ (_hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ n + 1),
    ∀ (ηc : (s * (n + 1) - t).Partition),
    ∀ (_hηc : YoungDiagram.ofPartition ηc = compDiag (YoungDiagram.ofPartition η) s (n + 1)),
    let N := s * (n + 1)
    let M := N - t
    ∀ (cα : M.Partition → ℂ),
    ∀ (_hchar : ∀ xW : Fin (n + 1) → ℂ,
          ∑ α : Nat.Partition M, (cα α * spechtChar α 1) *
            schurPoly (YoungDiagram.ofPartition α) xW =
            ((((M.factorial * (N - M).factorial : ℕ) : ℂ) / (N.factorial : ℂ)) *
              ((s.factorial : ℂ) / ((t.factorial * (s - t).factorial : ℕ) : ℂ)) *
              (((n + 1).factorial : ℂ) ^ s) * spechtChar η 1) *
              ((∏ j : Fin (n + 1), xW j) ^ (s - t) * schurPoly (YoungDiagram.ofPartition η)
                (xcomp xW))),
    ∀ α : Nat.Partition M, (YoungDiagram.ofPartition α).colLen 0 ≤ n + 1 →
    α ≠ ηc → cα α = 0 := by
  classical
  intro s n t ht η hηcol ηc hηc N M cα hchar α hαcol hαne
  set c0R : ℝ := ((((M.factorial * (N - M).factorial : ℕ) : ℝ) / (N.factorial : ℝ)) *
    ((s.factorial : ℝ) / ((t.factorial * (s - t).factorial : ℕ) : ℝ)) *
    (((n + 1).factorial : ℝ) ^ s) * (Module.finrank ℂ (spechtSpace η) : ℝ))
  have hreal : ∀ x : Fin (n + 1) → ℝ,
      ∑ β : Nat.Partition M, ((schurPoly (YoungDiagram.ofPartition β) x : ℝ) : ℂ) * (cα β *
        spechtChar β 1) =
        ((c0R * schurPoly (YoungDiagram.ofPartition ηc) x : ℝ) : ℂ) := by
    intro x
    have hc := hchar (fun i => (x i : ℂ))
    simp_rw [schurPoly_ofReal, xcomp_ofReal, schurPoly_ofReal] at hc
    have hprod_ofReal : (∏ j : Fin (n + 1), (x j : ℂ)) ^ (s - t) = (((∏ j : Fin (n + 1),
      x j) ^ (s - t) : ℝ) : ℂ) := by
      simp
    rw [hprod_ofReal, ← Complex.ofReal_mul,
      schurPoly_xcomp (YoungDiagram.ofPartition η) t hηcol (YoungDiagram.card_ofPartition η),
      schurPoly_compDiag_add_cols (YoungDiagram.ofPartition η) ht hηcol
        (YoungDiagram.card_ofPartition η) x,
      ← hηc, spechtChar_one_eq_natCast η] at hc
    have hsum_comm : ∑ β : Nat.Partition M, ((schurPoly (YoungDiagram.ofPartition β) x : ℝ) : ℂ) *
          (cα β * spechtChar β 1) =
        ∑ β : Nat.Partition M, (cα β * spechtChar β 1) *
          ((schurPoly (YoungDiagram.ofPartition β) x : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun β _ => mul_comm _ _
    rw [hsum_comm, hc]
    simp only [c0R]; push_cast; rfl
  have hneq_yd : YoungDiagram.ofPartition α ≠ YoungDiagram.ofPartition ηc :=
    fun h => hαne (ofPartition_injective h)
  have hηc_col : (YoungDiagram.ofPartition ηc).colLen 0 ≤ n + 1 := by
    rw [hηc]; exact compDiag_colLen_le _ s (n + 1)
  have hre := coeff_eq_zero_of_sum_schurPoly (fun β => (cα β * spechtChar β 1).re)
    (YoungDiagram.ofPartition ηc) hηc_col c0R (fun x => by
      have := congrArg Complex.re (hreal x)
      rw [Complex.ofReal_re, Complex.re_sum] at this
      simp only [Complex.re_ofReal_mul] at this
      rw [← this]; exact Finset.sum_congr rfl fun β _ => mul_comm _ _) α hαcol hneq_yd
  have him := coeff_eq_zero_of_sum_schurPoly (fun β => (cα β * spechtChar β 1).im)
    (YoungDiagram.ofPartition ηc) hηc_col 0 (fun x => by
      have := congrArg Complex.im (hreal x)
      rw [Complex.ofReal_im, Complex.im_sum] at this
      simp only [Complex.im_ofReal_mul] at this
      rw [zero_mul, ← this]; exact Finset.sum_congr rfl fun β _ => mul_comm _ _) α hαcol hneq_yd
  have hmul0 : cα α * spechtChar α 1 = 0 := Complex.ext hre him
  exact (mul_eq_zero.1 hmul0).resolve_right (spechtChar_one_ne_zero' α)

open scoped Classical in
private theorem branchLift_trace_character_sum :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    let N := s * (n + 1)
    let M := N - t
    ∀ (hM : M ≤ N),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    ∀ (_hsum_Pα : ∑ α : Nat.Partition M, branchLift (d := n + 1) hM (centralProj (d := n + 1) α) =
          branchLift (d := n + 1) hM (1 : Matrix (Fin M → Fin (n + 1)) _ ℂ)),
    let X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
      PsiMᴴ
    let Xavg : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ :=
        (N.factorial : ℂ)⁻¹ • ∑ π : Perm (Fin N),
          permTensorMat (d := n + 2) π * X * permTensorMat (d := n + 2) π⁻¹
    ∀ (_hXavg_perm : ∀ ρ : Perm (Fin N), permTensorMat (d := n + 2) ρ * Xavg =
          Xavg * permTensorMat (d := n + 2) ρ),
    let Xred : Matrix (Fin M → Fin (n + 1)) (Fin M → Fin (n + 1)) ℂ :=
        Matrix.of fun f g => Xavg (embedLast hM f) (embedLast hM g)
    ∀ (_hXred_perm : ∀ σ : Perm (Fin M), permTensorMat (d := n + 1) σ * Xred =
          Xred * permTensorMat (d := n + 1) σ),
    ∀ (cα : M.Partition → ℂ),
    ∀ (_hcα : ∀ (α : M.Partition), Xred * centralProj α = cα α • centralProj α),
    ∀ (xW : Fin (n + 1) → ℂ),
    let D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.diagonal (Fin.snoc xW 1)
    ∀ (_hbl1_X : branchLift (d := n + 1) hM (1 : Matrix (Fin M → Fin (n + 1)) _ ℂ) * X = X),
    Matrix.trace (tensorMat (fun _ : Fin N => D) * X) =
    ((N.factorial : ℂ) / ((M.factorial * (N - M).factorial : ℕ) : ℂ)) *
      ∑ α : Nat.Partition M, (cα α * spechtChar α 1) * schurPoly
        (YoungDiagram.ofPartition α) xW := by
  classical
  intro s n t ht η N M hM Cη Pη hsum_Pα X Xavg hXavg_perm Xred hXred_perm cα hcα xW D hbl1_X
  conv_lhs => rw [← hbl1_X, ← hsum_Pα]
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ α : Nat.Partition M,
      Matrix.trace (tensorMat (fun _ : Fin N => D) * (branchLift (d := n +
        1) hM (centralProj (d := n + 1) α) * X)) =
      ((N.factorial : ℂ) / ((M.factorial * (N - M).factorial : ℕ) : ℂ)) *
        ((cα α * spechtChar α 1) * schurPoly (YoungDiagram.ofPartition α) xW) := by
    intro α
    have hPα_avg : Matrix.trace (tensorMat (fun _ : Fin N => D) *
          (branchLift (d := n + 1) hM (centralProj (d := n + 1) α) * X)) =
        Matrix.trace (tensorMat (fun _ : Fin N => D) *
          (branchLift (d := n + 1) hM (centralProj (d := n + 1) α) * Xavg)) := by
      simp only [Xavg, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
      have ht1 : ∀ π : Perm (Fin N),
          Matrix.trace (tensorMat (fun _ : Fin N => D) *
            (branchLift (d := n + 1) hM (centralProj (d := n + 1) α) * (permTensorMat π * X *
              permTensorMat π⁻¹))) =
          Matrix.trace (tensorMat (fun _ : Fin N => D) *
            (branchLift (d := n + 1) hM (centralProj (d := n + 1) α) * X)) := fun π => by
        have hDp : tensorMat (fun _ : Fin N => D) * permTensorMat π =
            permTensorMat π * tensorMat (fun _ : Fin N => D) := by
          have := tensorAction_mul_tensorMat (d := n + 2) (MonoidAlgebra.single π (1 : ℂ)) D
          simpa [tensorAction_single] using this.symm
        have hBp := branchLift_comm_permTensorMat hM (centralProj (d := n + 1) α) π
        calc Matrix.trace (tensorMat (fun _ => D) * (branchLift hM (centralProj α) *
          (permTensorMat π * X * permTensorMat π⁻¹)))
            = Matrix.trace ((permTensorMat π * (tensorMat (fun _ => D) *
              (branchLift hM (centralProj α) * X))) * permTensorMat π⁻¹) := by
              rw [← Matrix.mul_assoc (branchLift _ _) (permTensorMat π * X),
                ← Matrix.mul_assoc (branchLift _ _) (permTensorMat π) X, ← hBp,
                Matrix.mul_assoc (permTensorMat π) (branchLift _ _) X,
                ← Matrix.mul_assoc (tensorMat _), ← Matrix.mul_assoc (tensorMat _), hDp]
              simp only [Matrix.mul_assoc]
          _ = Matrix.trace (permTensorMat π⁻¹ * (permTensorMat π * (tensorMat (fun _ => D) *
            (branchLift hM (centralProj α) * X)))) :=
              Matrix.trace_mul_comm _ _
          _ = _ := by rw [← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
            permTensorMat_one, Matrix.one_mul]
      simp_rw [ht1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        smul_eq_mul]
      have hNf : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
      field_simp [hNf]
    rw [hPα_avg]
    unfold branchLift
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_smul,
      Matrix.trace_sum]
    have ht2 : ∀ π : Perm (Fin N),
        Matrix.trace (tensorMat (fun _ : Fin N => D) *
          (permTensorMat π * liftCoh hM (centralProj (d := n + 1) α) * permTensorMat π⁻¹ *
            Xavg)) =
        Matrix.trace (tensorMat (fun _ : Fin N => D) * (liftCoh hM (centralProj (d := n +
          1) α) * Xavg)) := fun π => by
      have hDp : tensorMat (fun _ : Fin N => D) * permTensorMat π =
          permTensorMat π * tensorMat (fun _ : Fin N => D) := by
        have := tensorAction_mul_tensorMat (d := n + 2) (MonoidAlgebra.single π (1 : ℂ)) D
        simpa [tensorAction_single] using this.symm
      calc Matrix.trace (tensorMat (fun _ => D) * (permTensorMat π *
        liftCoh hM (centralProj α) * permTensorMat π⁻¹ * Xavg))
          = Matrix.trace ((permTensorMat π * (tensorMat (fun _ => D) *
            (liftCoh hM (centralProj α) * Xavg))) * permTensorMat π⁻¹) := by
            rw [Matrix.mul_assoc _ (permTensorMat π⁻¹) Xavg, hXavg_perm π⁻¹,
              ← Matrix.mul_assoc (permTensorMat π * liftCoh hM (centralProj α)) Xavg,
              ← Matrix.mul_assoc (tensorMat _), ← Matrix.mul_assoc (tensorMat _),
              ← Matrix.mul_assoc (tensorMat _) (permTensorMat π), hDp]
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (permTensorMat π⁻¹ * (permTensorMat π * (tensorMat (fun _ => D) *
          (liftCoh hM (centralProj α) * Xavg)))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by rw [← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
          permTensorMat_one, Matrix.one_mul]
    simp_rw [ht2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul]
    -- Compute `trace (tensorMat D * (liftCoh hM (centralProj α) * Xavg))`
    have htr_red : Matrix.trace (tensorMat (fun _ : Fin N => D) *
          (liftCoh hM (centralProj (d := n + 1) α) * Xavg)) =
        Matrix.trace (tensorMat (fun _ : Fin M => Matrix.diagonal xW) * (Xred *
          centralProj (d := n + 1) α)) := by
      have hCX_comm : centralProj (d := n + 1) α * Xred = Xred * centralProj (d := n +
        1) α := by
        have hTA : ∀ z : MonoidAlgebra ℂ (Perm (Fin M)),
            tensorAction (d := n + 1) z * Xred = Xred * tensorAction (d := n + 1) z := by
          intro z
          induction z using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => rw [map_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
          | single σ r => rw [tensorAction_single, Matrix.smul_mul, Matrix.mul_smul,
              hXred_perm σ]
        exact hTA (centralIdempotent α)
      rw [← hCX_comm]
      simp only [Matrix.trace, Matrix.diag]
      rw [sum_embedLast_of_support hM _ (fun F hF => by
        rw [tensorMat_diagonal, Matrix.diagonal_mul]
        have h0 : (liftCoh hM (centralProj (d := n + 1) α) * Xavg) F F = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun H _ => by
            rw [liftCoh_eq_zero_of_not_embed hM _ F H hF, zero_mul]
        simp [h0])]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [tensorMat_diagonal, Matrix.diagonal_mul, tensorMat_diagonal, Matrix.diagonal_mul]
      have hprodD : ∏ k : Fin N, (Fin.snoc xW (1 : ℂ) : Fin (n + 2) → ℂ) (embedLast hM f k) =
        ∏ i : Fin M, xW (f i) := by
        rw [← Fintype.prod_equiv (blockEquiv hM) _ _ (fun _ => rfl), Fintype.prod_sum_type]
        have h1 : ∏ i : Fin M, (Fin.snoc xW (1 : ℂ) : Fin (n + 2) →
          ℂ) (embedLast hM f (blockEquiv hM (Sum.inl i))) =
            ∏ i : Fin M, xW (f i) := Finset.prod_congr rfl fun i _ => by simp [embedLast]
        have h2 : ∏ j : Fin (N - M), (Fin.snoc xW (1 : ℂ) : Fin (n + 2) →
          ℂ) (embedLast hM f (blockEquiv hM (Sum.inr j))) = 1 :=
          Finset.prod_eq_one fun j _ => by simp [embedLast]
        rw [h1, h2, mul_one]
      rw [hprodD]
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply,
        sum_embedLast_of_support hM _ (fun H hH => by
          have h0 : liftCoh hM (centralProj (d := n + 1) α) (embedLast hM f) H = 0 := by
            unfold liftCoh
            have hem : (∀ i : Fin M, (embedLast hM f (blockEquiv hM (Sum.inl i))).val < n + 1) ∧
                (∀ j : Fin (N - M), embedLast hM f (blockEquiv hM (Sum.inr j)) =
                  Fin.last (n + 1)) :=
              ⟨fun i => by simpa [embedLast] using Nat.lt_succ_iff.1 (f i).isLt,
                fun j => by simp [embedLast]⟩
            rw [Matrix.of_apply, dite_eq_left hem, dite_eq_right hH]
          rw [h0, zero_mul])]
      refine Finset.sum_congr rfl fun g _ => by rw [liftCoh_embedLast]; rfl
    rw [htr_red, hcα α, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show centralProj (d := n + 1) α = tensorAction (centralIdempotent α) from rfl,
      trace_diag_mul_tensorAction]
    simp_rw [trace_spechtAct_centralIdempotent]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

open scoped Classical in
private theorem branchLift_trace_schur :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {t : ℕ},
    ∀ (ht : t ≤ s),
    ∀ (η : t.Partition),
    let N := s * (n + 1)
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    let X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
      PsiMᴴ
    ∀ (xW : Fin (n + 1) → ℂ),
    let D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.diagonal (Fin.snoc xW 1)
    Matrix.trace (tensorMat (fun _ : Fin N => D) * X) =
    ((s.factorial : ℂ) / ((t.factorial * (s - t).factorial : ℕ) : ℂ)) *
      (((n + 1).factorial : ℂ) ^ s) * spechtChar η 1 *
      ((∏ j : Fin (n + 1), xW j) ^ (s - t) * schurPoly (YoungDiagram.ofPartition η)
        (xcomp xW)) := by
  classical
  intro s n t ht η N Cη Pη X xW D
  have h1 : Matrix.trace (tensorMat (fun _ : Fin N => D) * X) =
      (((n + 1).factorial : ℂ) ^ s) *
        Matrix.trace (tensorMat (fun _ : Fin s => Matrix.diagonal (xcomp (Fin.snoc xW 1))) *
          Pη) := by
    calc Matrix.trace (tensorMat (fun _ : Fin N => D) * (PsiM * Pη * PsiMᴴ))
        = Matrix.trace ((tensorMat (fun _ : Fin N => D) * PsiM * Pη) * PsiMᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (PsiMᴴ * (tensorMat (fun _ : Fin N => D) * PsiM * Pη)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((PsiMᴴ * tensorMat (fun _ : Fin N => D) * PsiM) * Pη) := by
          simp only [Matrix.mul_assoc]
      _ = (((n + 1).factorial : ℂ) ^ s) *
            Matrix.trace (tensorMat (fun _ : Fin s => Matrix.diagonal (xcomp
              (Fin.snoc xW 1))) * Pη) := by
          rw [PsiM_conjTranspose_mul_diag_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h1]
  -- Compute `trace (tensorMat (diag (xcomp (snoc xW 1))) * Pη)`
  have hxcomp_last : xcomp (Fin.snoc (α := fun _ => ℂ) xW (1 : ℂ)) (Fin.last (n + 1)) =
    ∏ j : Fin (n + 1), xW j := by
    unfold xcomp
    have hL : ∏ i ∈ Finset.univ.erase (Fin.last (n + 1)), Fin.snoc (α :=
      fun _ => ℂ) xW (1 : ℂ) i =
        ∏ i : Fin (n + 2), (if i = Fin.last (n + 1) then (1 : ℂ) else Fin.snoc (α :=
          fun _ => ℂ) xW 1 i) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      congr 1; ext i; simp
    rw [hL, Fin.prod_univ_castSucc, ite_eq_left rfl, mul_one]
    refine Finset.prod_congr rfl fun j _ => by simp [Fin.castSucc_ne_last]
  have hxcomp_cast : ∀ j : Fin (n + 1), xcomp (Fin.snoc (α :=
    fun _ => ℂ) xW (1 : ℂ)) j.castSucc = xcomp xW j := fun j => by
    unfold xcomp
    have hL : ∏ i ∈ Finset.univ.erase j.castSucc, Fin.snoc (α := fun _ => ℂ) xW (1 : ℂ) i =
        ∏ i : Fin (n + 2), (if i = j.castSucc then (1 : ℂ) else Fin.snoc (α :=
          fun _ => ℂ) xW 1 i) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      congr 1; ext i; simp
    have hR : ∏ i ∈ Finset.univ.erase j, xW i =
        ∏ i : Fin (n + 1), (if i = j then (1 : ℂ) else xW i) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      congr 1; ext i; simp
    rw [hL, hR, Fin.prod_univ_castSucc, ite_eq_right (Fin.castSucc_ne_last j).symm,
      Fin.snoc_last, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.castSucc_inj]
  -- Expand `Pη = branchLift ht Cη`
  have htr_Pη : Matrix.trace (tensorMat (fun _ : Fin s => Matrix.diagonal (xcomp
    (Fin.snoc xW 1))) * Pη) =
      ((s.factorial : ℂ) / ((t.factorial * (s - t).factorial : ℕ) : ℂ)) *
        ((∏ j : Fin (n + 1), xW j) ^ (s - t) *
          (spechtChar η 1 * schurPoly (YoungDiagram.ofPartition η) (xcomp xW))) := by
    unfold Pη branchLift
    rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
    have htp : ∀ π : Perm (Fin s),
        Matrix.trace (tensorMat (fun _ : Fin s => Matrix.diagonal (xcomp (Fin.snoc xW 1))) *
          (permTensorMat π * liftCoh ht Cη * permTensorMat π⁻¹)) =
        Matrix.trace (tensorMat (fun _ : Fin s => Matrix.diagonal (xcomp (Fin.snoc xW 1))) *
          liftCoh ht Cη) := fun π => by
      have hDp : tensorMat (fun _ : Fin s => Matrix.diagonal (xcomp (Fin.snoc xW 1))) *
        permTensorMat π =
          permTensorMat π * tensorMat (fun _ : Fin s => Matrix.diagonal (xcomp
            (Fin.snoc xW 1))) := by
        have := tensorAction_mul_tensorMat (d := n + 2) (MonoidAlgebra.single π (1 : ℂ))
          (Matrix.diagonal (xcomp (Fin.snoc xW 1)))
        simpa [tensorAction_single] using this.symm
      calc Matrix.trace (tensorMat (fun _ => Matrix.diagonal (xcomp (Fin.snoc xW 1))) *
              (permTensorMat π * liftCoh ht Cη * permTensorMat π⁻¹))
          = Matrix.trace ((permTensorMat π * (tensorMat (fun _ => Matrix.diagonal (xcomp
            (Fin.snoc xW 1))) *
              liftCoh ht Cη)) * permTensorMat π⁻¹) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDp]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace (permTensorMat π⁻¹ * (permTensorMat π *
              (tensorMat (fun _ => Matrix.diagonal (xcomp (Fin.snoc xW 1))) *
                liftCoh ht Cη))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by rw [← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
          permTensorMat_one, Matrix.one_mul]
    simp_rw [htp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul]
    have hlift : Matrix.trace (tensorMat (fun _ : Fin s => Matrix.diagonal (xcomp
      (Fin.snoc xW 1))) *
          liftCoh ht Cη) =
        (∏ j : Fin (n + 1), xW j) ^ (s - t) *
          Matrix.trace (tensorMat (fun _ : Fin t => Matrix.diagonal (xcomp xW)) * Cη) := by
      simp only [Matrix.trace, Matrix.diag, tensorMat_diagonal, Matrix.diagonal_mul]
      rw [sum_embedLast_of_support ht _ (fun F hF => by
        rw [liftCoh_eq_zero_of_not_embed ht Cη F F hF, mul_zero])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [liftCoh_embedLast, ← Fintype.prod_equiv (blockEquiv ht) _ _ (fun _ => rfl),
        Fintype.prod_sum_type]
      have hL : ∏ i : Fin t, xcomp (Fin.snoc xW (1 : ℂ)) (embedLast ht f (blockEquiv ht
        (Sum.inl i))) =
          ∏ i : Fin t, xcomp xW (f i) :=
        Finset.prod_congr rfl fun i _ => by simp [embedLast, hxcomp_cast]
      have hR : ∏ j : Fin (s - t), xcomp (Fin.snoc xW (1 : ℂ)) (embedLast ht f (blockEquiv ht
        (Sum.inr j))) =
          (∏ j : Fin (n + 1), xW j) ^ (s - t) := by
        simp [embedLast, hxcomp_last]
      rw [hL, hR]; ring
    rw [hlift, show Cη = tensorAction (centralIdempotent η) from rfl,
      trace_diag_mul_tensorAction]
    simp_rw [trace_spechtAct_centralIdempotent]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [htr_Pη]; ring

/-- **Dual branching theorem**: if `v` lies in the `(ℂ^{n+1})`-branching subspace
`branchLift ht (centralProj η)` (`t ≤ s`, `η.colLen 0 ≤ n + 1`), then `dualTN v` lies in
`branchLift hM (centralProj ηc)` where `M = s * (n + 1) - t` and `ofPartition ηc = compDiag η
s (n + 1)`. -/
private theorem branchLift_mulVec_dualTN {s n t : ℕ} (ht : t ≤ s)
    (η : Nat.Partition t) (hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ n + 1)
    (ηc : Nat.Partition (s * (n + 1) - t))
    (hηc : YoungDiagram.ofPartition ηc = compDiag (YoungDiagram.ofPartition η) s (n + 1))
    (v : (Fin s → Fin (n + 2)) → ℂ)
    (hv : branchLift (d := n + 1) ht (centralProj (d := n + 1) η) *ᵥ v = v) :
    branchLift (d := n + 1) (Nat.sub_le (s * (n + 1)) t) (centralProj (d := n + 1) ηc) *ᵥ dualTN v =
      dualTN v := by
  let N := s * (n + 1)
  let M := N - t
  have hM : M ≤ N := Nat.sub_le N t
  have hNsubM : N - M = t := by
    have hts : t ≤ N := ht.trans (Nat.le_mul_of_pos_right s (Nat.succ_pos n))
    omega
  set Cη := centralProj (d := n + 1) η
  set Pη := branchLift (d := n + 1) ht Cη
  set Pηc := branchLift (d := n + 1) hM (centralProj (d := n + 1) ηc)
  -- `star (Pη *ᵥ v) = Pη *ᵥ star v` because `Pη` is real
  have hPη_real : ∀ F G, star (Pη F G) = Pη F G := fun F G => by
    simp only [Pη, branchLift, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, star_mul',
      star_inv₀, star_natCast, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (G ∘ ⇑π)]
    · have hEq : G = (G ∘ ⇑π) ∘ ⇑π⁻¹ := funext fun x => by simp
      rw [ite_eq_left hEq]
      simp only [liftCoh, Matrix.of_apply]
      split_ifs <;> simp [Cη, star_centralProj_apply]
    · intro H _ hH
      have hne : G ≠ H ∘ ⇑π⁻¹ := fun h => hH (by rw [h]; funext x; simp)
      rw [ite_eq_right hne]
    · simp
  have hstar_v : Pη *ᵥ star v = star v := by
    conv_rhs => rw [← hv]
    funext F
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', hPη_real]
  -- Support of `PsiM * Pη`: every nonzero row `F` has `fillContent F (Fin.last (n + 1)) = t`
  have hbl1_Psi : branchLift (d := n + 1) hM (1 : Matrix (Fin M → Fin (n + 1)) _ ℂ) * (PsiM (s :=
    s) (n := n) * Pη) =
      PsiM (s := s) (n := n) * Pη :=
    @branchLift_one_mul_Psi s n t ht η hM hNsubM
  -- `∑ α, branchLift hM (centralProj α) = branchLift hM 1`
  have hsum_Pα : ∑ α : Nat.Partition M, branchLift (d := n + 1) hM (centralProj (d := n + 1) α) =
      branchLift (d := n + 1) hM (1 : Matrix (Fin M → Fin (n + 1)) _ ℂ) := by
    have h1 : (∑ α : Nat.Partition M, centralProj (d := n + 1) α) = 1 := by
      simp only [centralProj, ← map_sum, sum_centralIdempotent, map_one]
    rw [← h1]
    unfold branchLift
    simp_rw [liftCoh_sum, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm, Finset.smul_sum]
  -- Now show `branchLift hM (centralProj α) * PsiM * Pη = 0` for every `α ≠ ηc`
  set X : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ := PsiM (s := s) (n := n) * Pη *
    PsiMᴴ
  set Xavg : Matrix (Fin N → Fin (n + 2)) (Fin N → Fin (n + 2)) ℂ :=
    (N.factorial : ℂ)⁻¹ • ∑ π : Perm (Fin N),
      permTensorMat (d := n + 2) π * X * permTensorMat (d := n + 2) π⁻¹
  have hXavg_perm : ∀ ρ : Perm (Fin N), permTensorMat (d := n + 2) ρ * Xavg =
      Xavg * permTensorMat (d := n + 2) ρ := by
    intro ρ
    simp only [Xavg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => ?_
    simp only [Equiv.coe_mulLeft]
    calc permTensorMat ρ * (permTensorMat π * X * permTensorMat π⁻¹)
        = permTensorMat (ρ * π) * X * permTensorMat π⁻¹ := by simp only [← Matrix.mul_assoc,
          ← permTensorMat_mul]
      _ = permTensorMat (ρ * π) * X * (permTensorMat (ρ * π)⁻¹ * permTensorMat ρ) := by
          congr 1; rw [← permTensorMat_mul, _root_.mul_inv_rev, mul_assoc π⁻¹ ρ⁻¹ ρ,
            inv_mul_cancel, mul_one]
      _ = permTensorMat (ρ * π) * X * permTensorMat (ρ * π)⁻¹ * permTensorMat ρ :=
        by simp only [Matrix.mul_assoc]
  -- `X` commutes with `tensorMat (blockDiagLast U)` for all unitary `U ∈ U(n + 1)`
  have hXU : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * X =
        X * tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n +
          1)) ℂ)) :=
    @branchLift_operator_commutes_with_unitary s n t ht η
  have hXavgU : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * Xavg =
        Xavg * tensorMat (fun _ : Fin N => blockDiagLast (U : Matrix (Fin (n + 1)) (Fin (n +
          1)) ℂ)) :=
    @branchLift_average_commutes_with_unitary s n t ht η hXU
  -- Reduce `Xavg` to `Xred` on `Fin M → Fin (n + 1)`
  let Xred : Matrix (Fin M → Fin (n + 1)) (Fin M → Fin (n + 1)) ℂ :=
    Matrix.of fun f g => Xavg (embedLast hM f) (embedLast hM g)
  have hXred_perm : ∀ σ : Perm (Fin M), permTensorMat (d := n + 1) σ * Xred =
      Xred * permTensorMat (d := n + 1) σ :=
    @branchLift_reduction_commutes_with_permutation s n t ht η hM hXavg_perm
  have hXred_unit : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      tensorMat (fun _ : Fin M => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * Xred =
        Xred * tensorMat (fun _ : Fin M => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :=
    @branchLift_reduction_commutes_with_unitary s n t ht η hM hXavgU
  -- For each `α : Nat.Partition M`, get scalar `cα` with `Xred * centralProj α = cα •
  -- centralProj α`
  have hsc : ∀ α : Nat.Partition M, ∃ cα : ℂ, Xred * centralProj (d := n + 1) α = cα •
    centralProj (d := n + 1) α := by
    intro α
    by_cases hαcol : (YoungDiagram.ofPartition α).colLen 0 ≤ n + 1
    · exact comm_perm_unitary_mul_centralProj Xred hXred_perm hXred_unit α hαcol
    · exact ⟨0, by rw [centralProj_eq_zero_of_lt_colLen α (not_le.1 hαcol), Matrix.mul_zero,
        smul_zero]⟩
  choose cα hcα using hsc
  -- Character identity for all `xW : Fin (n + 1) → ℂ`
  have hchar : ∀ xW : Fin (n + 1) → ℂ,
      ∑ α : Nat.Partition M, (cα α * spechtChar α 1) * schurPoly (YoungDiagram.ofPartition α) xW =
        ((((M.factorial * (N - M).factorial : ℕ) : ℂ) / (N.factorial : ℂ)) *
          ((s.factorial : ℂ) / ((t.factorial * (s - t).factorial : ℕ) : ℂ)) *
          (((n + 1).factorial : ℂ) ^ s) * spechtChar η 1) *
          ((∏ j : Fin (n + 1), xW j) ^ (s - t) * schurPoly (YoungDiagram.ofPartition η)
            (xcomp xW)) := by
    intro xW
    set D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.diagonal (Fin.snoc xW 1)
    -- Step A: `trace (tensorMat D * X) = trace (tensorMat D * Xavg)`
    have htr_avg : Matrix.trace (tensorMat (fun _ : Fin N => D) * X) =
        Matrix.trace (tensorMat (fun _ : Fin N => D) * Xavg) :=
      @branchLift_trace_average s n t ht η xW
    -- Step B: LHS via `branchLift hM 1 * X = X` and `∑ α, branchLift hM (centralProj α) =
    -- branchLift hM 1`
    have hbl1_X : branchLift (d := n + 1) hM (1 : Matrix (Fin M → Fin (n + 1)) _ ℂ) * X = X := by
      simp only [X, ← Matrix.mul_assoc, hbl1_Psi]
    have htr_LHS : Matrix.trace (tensorMat (fun _ : Fin N => D) * X) =
        ((N.factorial : ℂ) / ((M.factorial * (N - M).factorial : ℕ) : ℂ)) *
          ∑ α : Nat.Partition M, (cα α * spechtChar α 1) *
            schurPoly (YoungDiagram.ofPartition α) xW :=
      @branchLift_trace_character_sum s n t ht η hM hsum_Pα hXavg_perm hXred_perm cα hcα xW hbl1_X
    -- Step C: RHS via `PsiM_conjTranspose_mul_diag_mul`
    have htr_RHS : Matrix.trace (tensorMat (fun _ : Fin N => D) * X) =
        ((s.factorial : ℂ) / ((t.factorial * (s - t).factorial : ℕ) : ℂ)) *
          (((n + 1).factorial : ℂ) ^ s) * spechtChar η 1 *
          ((∏ j : Fin (n + 1), xW j) ^ (s - t) * schurPoly (YoungDiagram.ofPartition η)
            (xcomp xW)) :=
      @branchLift_trace_schur s n t ht η xW
    have hfac_ne : ((N.factorial : ℂ) / ((M.factorial * (N - M).factorial : ℕ) : ℂ)) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.2 (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))
    have heq := htr_LHS.symm.trans htr_RHS
    have hinv := congrArg (((((M.factorial * (N - M).factorial : ℕ) : ℂ) / (N.factorial : ℂ))) *
      ·) heq
    have hcan : ((((M.factorial * (N - M).factorial : ℕ) : ℂ) / (N.factorial : ℂ))) *
        ((N.factorial : ℂ) / ((M.factorial * (N - M).factorial : ℕ) : ℂ)) = 1 := by
      have h1 : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2 : ((M.factorial * (N - M).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      field_simp
    rw [← mul_assoc, hcan, one_mul] at hinv
    rw [hinv]; ring
  -- Deduce `cα α = 0` for all `α ≠ ηc` with `α.colLen 0 ≤ n + 1` via
  -- `coeff_eq_zero_of_sum_schurPoly`
  have hcα_zero : ∀ α : Nat.Partition M, (YoungDiagram.ofPartition α).colLen 0 ≤ n + 1 →
      α ≠ ηc → cα α = 0 :=
    @branchLift_reduced_other_coefficient_eq_zero s n t ht η hηcol ηc hηc cα hchar
  -- For `α ≠ ηc`, `branchLift hM (centralProj α) * PsiM * Pη = 0`
  have hkill : ∀ α : Nat.Partition M, α ≠ ηc →
      branchLift (d := n + 1) hM (centralProj (d := n + 1) α) * PsiM (s := s) (n := n) * Pη =
        0 :=
    @branchLift_other_block_annihilates_Psi s n t ht η ηc hM hXavg_perm cα hcα hcα_zero
  -- Assemble `Pηc * PsiM * Pη = PsiM * Pη`
  have hmat_eq : Pηc * PsiM (s := s) (n := n) * Pη = PsiM (s := s) (n := n) * Pη := by
    calc Pηc * PsiM (s := s) (n := n) * Pη
        = ∑ α : Nat.Partition M,
            branchLift (d := n + 1) hM (centralProj (d := n + 1) α) * PsiM (s := s) (n := n) *
              Pη := by
          symm; rw [Finset.sum_eq_single ηc]
          · intro α _ hαne; exact hkill α hαne
          · simp
      _ = (∑ α : Nat.Partition M, branchLift (d := n + 1) hM (centralProj (d := n + 1) α)) *
            (PsiM (s := s) (n := n) * Pη) := by
          simp_rw [Matrix.mul_assoc]; rw [← Matrix.sum_mul]
      _ = PsiM (s := s) (n := n) * Pη := by rw [hsum_Pα, hbl1_Psi]
  rw [dualTN_eq_mulVec, show (fun b => star (v b)) = star v from rfl, ← hstar_v]
  change Pηc *ᵥ (PsiM (s := s) (n := n) *ᵥ (Pη *ᵥ star v)) = PsiM (s := s) (n :=
    n) *ᵥ (Pη *ᵥ star v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat_eq, ← Matrix.mulVec_mulVec]

/-- For `η ≤ α ≤ ν` with `IsHorizStripOver η ν`, the slice weight `w(ν \ α, ν \ η)` is
strictly positive. -/
private theorem sliceWeight_pos_of_isHorizStripOver {η α ν : YoungDiagram}
    (hηα : η ≤ α) (_hαν : α ≤ ν) (hhor : IsHorizStripOver η ν) :
    (0 : ℚ) < sliceWeight (ν.cells \ α.cells) (ν.cells \ η.cells) := by
  unfold sliceWeight
  refine Finset.prod_pos fun a ha => Finset.prod_pos fun b hb => ?_
  have ha_sdiff := Finset.mem_sdiff.1 ha
  have hb_sdiff := Finset.mem_sdiff.1 hb
  have hb_η : b ∈ ν.cells \ η.cells := hb_sdiff.1
  have hb_α : b ∈ α.cells := by
    by_contra hnot; exact hb_sdiff.2 (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hb_η).1, hnot⟩)
  have ha_η : a ∈ ν.cells \ η.cells := Finset.mem_sdiff.2
    ⟨ha_sdiff.1, fun h => ha_sdiff.2 (YoungDiagram.cells_subset_iff.2 hηα h)⟩
  have hcol_ne : a.2 ≠ b.2 := fun heq => hb_sdiff.2 (hhor.2 a ha_η b hb_η heq ▸ ha)
  have hrow_mono : ∀ x ∈ ν.cells \ η.cells, ∀ y ∈ ν.cells \ η.cells, x.2 < y.2 → y.1 ≤ x.1 := by
    intro x hx y hy hxy
    by_contra hgt; push Not at hgt
    have hmem_ν : (x.1, y.2) ∈ ν.cells := (YoungDiagram.mem_cells _).2
      (ν.isLowerSet (show (x.1, y.2) ≤ y from ⟨hgt.le, le_rfl⟩) ((YoungDiagram.mem_cells _).1
        (Finset.mem_sdiff.1 hy).1))
    have hnot_η : (x.1, y.2) ∉ η.cells := fun h =>
      (Finset.mem_sdiff.1 hx).2 ((YoungDiagram.mem_cells _).2
        (η.isLowerSet (show x ≤ (x.1, y.2) from ⟨le_rfl, hxy.le⟩) ((YoungDiagram.mem_cells _).1 h)))
    have heq := hhor.2 y hy (x.1, y.2) (Finset.mem_sdiff.2 ⟨hmem_ν, hnot_η⟩) rfl
    have : y.1 = x.1 := by simpa using congrArg Prod.fst heq
    omega
  set d : ℤ := boxContent a - boxContent b
  have hd_eq : (d : ℚ) = (boxContent a : ℚ) - (boxContent b : ℚ) := by simp [d]
  have hd_ne : d ≠ 0 ∧ d ≠ -1 := by
    rcases lt_or_gt_of_ne hcol_ne with hlt | hgt
    · have hr := hrow_mono a ha_η b hb_η hlt
      have hne_pair : ¬ (b.2 = a.2 + 1 ∧ b.1 = a.1) := by
        rintro ⟨hc, hr'⟩
        exact ha_sdiff.2 ((YoungDiagram.mem_cells _).2
          (α.isLowerSet (show a ≤ b from ⟨hr'.ge, by omega⟩) ((YoungDiagram.mem_cells _).1 hb_α)))
      simp only [d, boxContent]; omega
    · have hr := hrow_mono b hb_η a ha_η hgt
      simp only [d, boxContent]; omega
  rw [← hd_eq]
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd_ne.1
  have hfrac : (1 : ℚ) + 1 / (d : ℚ) = ((d + 1 : ℤ) : ℚ) / (d : ℚ) := by push_cast; field_simp
  rw [hfrac]
  rcases lt_or_gt_of_ne hd_ne.1 with hlt | hgt
  · exact div_pos_of_neg_of_neg (by exact_mod_cast (by omega : d + 1 < 0)) (by exact_mod_cast hlt)
  · exact div_pos (by exact_mod_cast (by omega : 0 < d + 1)) (by exact_mod_cast hgt)

/-- Telescoping product: `∏_{j < m} (1 + 1 / (z + j)) = (z + m) / z` when all `z + j ≠ 0`. -/
private theorem prod_range_one_add_inv (z : ℚ) (m : ℕ) (hz : ∀ j ≤ m, z + j ≠ 0) :
    ∏ j ∈ range m, (1 + 1 / (z + j)) = (z + m) / z := by
  induction m with
  | zero =>
    have h0 := hz 0 le_rfl; simp only [Nat.cast_zero, add_zero] at h0 ⊢; simp [div_self h0]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (fun j hj => hz j (hj.trans (Nat.le_succ m)))]
    have hm : z + (m : ℚ) ≠ 0 := hz m (Nat.le_succ m)
    have h0 : z ≠ 0 := by simpa using hz 0 (Nat.zero_le _)
    push_cast; field_simp; ring

open scoped Classical in
private theorem complement_removal_horizStrip :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    ∀ (_R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    let q := n + 2
    ∀ (_hγs : ∀ k, γd.rowLen k ≤ s),
    ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
    IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (compDiag γd s q) := by
  classical
  intro s n γ R γd q hγs X hX
  have hhor' := (isHorizStripOver_iff_rowLen (removeDiag γd X) γd).1
    (isHorizStripOver_removeDiag hX)
  rw [isHorizStripOver_iff_rowLen]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [compDiag_rowLen, compDiag_rowLen]; simp only [compRows]
    by_cases hi : i < n + 1
    · have hiq : i < q := by omega
      rw [ite_eq_left hi, ite_eq_left hiq]
      have hstep := hhor'.2 (n - i)
      have hidx1 : n + 1 - 1 - i = n - i := by omega
      have hidx2 : q - 1 - i = n - i + 1 := by omega
      rw [hidx1, hidx2]
      have := hγs (n - i + 1); omega
    · rw [ite_eq_right hi]; exact Nat.zero_le _
  · rw [compDiag_rowLen, compDiag_rowLen]; simp only [compRows]
    by_cases hi1 : i + 1 < q
    · have hi : i < n + 1 := by omega
      rw [ite_eq_left hi1, ite_eq_left hi]
      have hidx1 : q - 1 - (i + 1) = n - i := by omega
      have hidx2 : n + 1 - 1 - i = n - i := by omega
      rw [hidx1, hidx2]
      have := hhor'.1 (n - i); have := hγs (n - i); omega
    · rw [ite_eq_right hi1]; exact Nat.zero_le _

open scoped Classical in
private theorem complement_horizStrip_iff :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    ∀ (R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : γd.colLen 0 < n + 2),
    let q := n + 2
    ∀ (_hγs : ∀ k, γd.rowLen k ≤ s),
    ∀ (_hR_le_s : R.card ≤ s),
    ∀ (X Y : Finset (ℕ × ℕ)), IsLegalRemoval γd X → IsLegalRemoval γd Y →
    (IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (dualStripDiag γd s q Y) ↔ Y ⊆ X) := by
  classical
  intro s n γ R γd hγcol q hγs hR_le_s X Y hX hY
  have hhorX := (isHorizStripOver_iff_rowLen (removeDiag γd X) γd).1
    (isHorizStripOver_removeDiag hX)
  have hhorY := (isHorizStripOver_iff_rowLen (removeDiag γd Y) γd).1
    (isHorizStripOver_removeDiag hY)
  rw [isHorizStripOver_iff_rowLen]
  constructor
  · rintro ⟨_, h2⟩
    have hle_rm : removeDiag γd X ≤ removeDiag γd Y := by
      rw [le_iff_rowLen_le]
      intro r
      by_cases hr : r < n + 1
      · have hi := h2 (n - r)
        rw [dualStripDiag_rowLen, compDiag_rowLen] at hi
        simp only [compRows, show n - r + 1 < q by omega, show n - r < n + 1 by omega,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hi
        have h1 : q - 1 - (n - r + 1) = r := by omega
        have h3 : n + 1 - 1 - (n - r) = r := by omega
        rw [h1, h3] at hi
        have := hγs r; have := hhorX.1 r; have := hhorY.1 r; omega
      · have h0 : (removeDiag γd X).rowLen r = 0 := by
          have h1 := hhorX.1 r
          have h2 := (YoungAux.rowLen_eq_zero_iff γd r).2 (by omega)
          omega
        omega
    intro x hxY
    have hx_sdiff : x ∈ γd.cells \ (removeDiag γd Y).cells :=
      (sdiff_removeDiag_cells hY).symm ▸ hxY
    have hx_notX : x ∉ (removeDiag γd X).cells := fun h =>
      (Finset.mem_sdiff.1 hx_sdiff).2 (YoungDiagram.cells_subset_iff.2 hle_rm h)
    exact sdiff_removeDiag_cells hX ▸ Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx_sdiff).1,
      hx_notX⟩
  · intro hYX
    have hle_rm : removeDiag γd X ≤ removeDiag γd Y := by
      rw [← YoungDiagram.cells_subset_iff, removeDiag_cells hX, removeDiag_cells hY]
      exact Finset.sdiff_subset_sdiff Subset.rfl hYX
    have hle_row := (le_iff_rowLen_le _ _).1 hle_rm
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [compDiag_rowLen, dualStripDiag_rowLen]; simp only [compRows]
      by_cases hi : i < n + 1
      · rw [ite_eq_left hi, ite_eq_left (show i < q by omega)]
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte]; omega
        · rw [ite_eq_right hi0]
          have hidx1 : n + 1 - 1 - i = n - i := by omega
          have hidx2 : q - 1 - i = n - i + 1 := by omega
          rw [hidx1, hidx2]
          exact Nat.sub_le_sub_left ((hhorY.1 (n - i + 1)).trans (hhorX.2 (n - i))) s
      · rw [ite_eq_right hi]; exact Nat.zero_le _
    · rw [compDiag_rowLen, dualStripDiag_rowLen]; simp only [compRows]
      by_cases hi1 : i + 1 < q
      · have hi : i < n + 1 := by omega
        rw [ite_eq_left hi1, ite_eq_left hi, ite_eq_right (Nat.succ_ne_zero i)]
        have hidx1 : q - 1 - (i + 1) = n - i := by omega
        have hidx2 : n + 1 - 1 - i = n - i := by omega
        rw [hidx1, hidx2]
        have := hle_row (n - i); have := hγs (n - i); have := hhorY.1 (n - i); omega
      · rw [ite_eq_right hi1]; exact Nat.zero_le _

open scoped Classical in
private theorem complement_cells_diff :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    ∀ (_R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    let q := n + 2
    ∀ (_hγs : ∀ k, γd.rowLen k ≤ s),
    ∀ (X : Finset (ℕ × ℕ)),
    ∀ (Y : Finset (ℕ × ℕ)),
    ∀ (_hX : IsLegalRemoval γd X),
    ∀ (_hY : IsLegalRemoval γd Y),
    let φ : ℕ × ℕ → ℕ × ℕ := fun x => (q - 2 - x.1, s - 1 - x.2)
    ∀ (_hX_bd : ∀ x ∈ X, x.1 < q - 1 ∧ x.2 < s),
    (compDiag (removeDiag γd X) s (n + 1)).cells \
    (compDiag (removeDiag γd Y) s (n + 1)).cells = (X \ Y).image φ := by
  classical
  intro s n γ R γd q hγs X Y hX hY φ hX_bd
  have hXY_mem : ∀ x, x ∈ X \ Y ↔
      x.2 < (removeDiag γd Y).rowLen x.1 ∧ (removeDiag γd X).rowLen x.1 ≤ x.2 := fun x => by
    have hsd : (removeDiag γd Y).cells \ (removeDiag γd X).cells = X \ Y := by
      rw [removeDiag_cells hY, removeDiag_cells hX]
      ext c; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hcγ, hcY⟩, hnot⟩
        refine ⟨?_, hcY⟩
        by_contra hcX; exact hnot ⟨hcγ, hcX⟩
      · rintro ⟨hcX, hcY⟩
        have hcγ : c ∈ γd.cells := (Finset.mem_sdiff.1
          ((sdiff_removeDiag_cells hX).symm ▸ hcX)).1
        exact ⟨⟨hcγ, hcY⟩, fun h => h.2 hcX⟩
    rw [← hsd, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  ext ⟨i, j⟩
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    compDiag_rowLen, compRows, Finset.mem_image, Prod.mk.injEq, φ]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i < n + 1 := by by_contra hc; simp [hc] at h1
    rw [ite_eq_left hi] at h1 h2
    have hrmY := ((isHorizStripOver_iff_rowLen _ _).1 (isHorizStripOver_removeDiag hY)).1
      (n - i)
    have hrmX := ((isHorizStripOver_iff_rowLen _ _).1 (isHorizStripOver_removeDiag hX)).1
      (n - i)
    have hgs := hγs (n - i)
    have hidx : n + 1 - 1 - i = n - i := by omega
    rw [hidx] at h1 h2
    have hq_def : q = n + 2 := rfl
    have hmem_pair : (n - i, s - 1 - j) ∈ X \ Y := (hXY_mem (n - i, s - 1 - j)).2
      (show s - 1 - j < (removeDiag γd Y).rowLen (n - i) ∧ (removeDiag γd X).rowLen (n - i) ≤
        s - 1 - j by
        exact ⟨by omega, by omega⟩)
    exact ⟨(n - i, s - 1 - j), Finset.mem_sdiff.1 hmem_pair, by omega, by omega⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    have hxX := hx.1
    have hbd := hX_bd x hxX
    obtain ⟨hx1, hx2⟩ := (hXY_mem x).1 (Finset.mem_sdiff.2 hx)
    have hrmY := ((isHorizStripOver_iff_rowLen _ _).1 (isHorizStripOver_removeDiag hY)).1 x.1
    have hrmX := ((isHorizStripOver_iff_rowLen _ _).1 (isHorizStripOver_removeDiag hX)).1 x.1
    have hgs := hγs x.1
    have hq_def : q = n + 2 := rfl
    have hi : q - 2 - x.1 < n + 1 := by omega
    have hidx : n + 1 - 1 - (q - 2 - x.1) = x.1 := by omega
    simp only [ite_eq_left hi, hidx]
    exact ⟨by omega, by omega⟩

open scoped Classical in
private theorem complement_sliceWeight_ratio :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    ∀ (_R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : γd.colLen 0 < n + 2),
    ∀ (_hγrow : γd.rowLen 0 ≤ n + 2),
    let q := n + 2
    ∀ (_hγcard : γd.card = s),
    ∀ (X : Finset (ℕ × ℕ)),
    ∀ (Y : Finset (ℕ × ℕ)),
    ∀ (_hX : IsLegalRemoval γd X),
    ∀ (_hY : IsLegalRemoval γd Y),
    ∀ (_hYX : Y ⊆ X),
    let A := (dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells
    let Bx := (compDiag γd s q).cells \ (compDiag (removeDiag γd X) s (n + 1)).cells
    let By := (compDiag γd s q).cells \ (compDiag (removeDiag γd Y) s (n + 1)).cells
    ∀ (_hηX_le_μ : compDiag (removeDiag γd X) s (n + 1) ≤ compDiag γd s q),
    ∀ (_hηY_le_μ : compDiag (removeDiag γd Y) s (n + 1) ≤ compDiag γd s q),
    ∀ (_hsdiff_eq : ∀ (ηc_d : YoungDiagram), ηc_d ≤ compDiag γd s q →
            (((dualStripDiag γd s q Y).cells \ ηc_d.cells) \ A =
              (compDiag γd s q).cells \ ηc_d.cells)),
    ∀ (_hBy_split : By = Bx ∪ ((compDiag (removeDiag γd X) s (n + 1)).cells \
            (compDiag (removeDiag γd Y) s (n + 1)).cells)),
    ∀ (_hBy_disj : Disjoint Bx ((compDiag (removeDiag γd X) s (n + 1)).cells \
            (compDiag (removeDiag γd Y) s (n + 1)).cells)),
    let φ : ℕ × ℕ → ℕ × ℕ := fun x => (q - 2 - x.1, s - 1 - x.2)
    ∀ (_hX_bd : ∀ x ∈ X, x.1 < q - 1 ∧ x.2 < s),
    ∀ (_hdiff_img : (compDiag (removeDiag γd X) s (n + 1)).cells \
            (compDiag (removeDiag γd Y) s (n + 1)).cells = (X \ Y).image φ),
    sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd Y) s (n + 1)).cells) =
    sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n + 1)).cells) *
      (∏ x ∈ X \ Y, ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ) /
        (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) *
      (sliceWeight Y X)⁻¹ := by
  classical
  intro s n γ R γd hγcol hγrow q hγcard X Y hX hY hYX A Bx By hηX_le_μ hηY_le_μ hsdiff_eq
    hBy_split hBy_disj φ hX_bd hdiff_img
  -- First split `∏_{a ∈ A} ∏_{b ∈ By} = (∏_{a ∈ A} ∏_{b ∈ Bx}) * (∏_{x ∈ X \ Y} ∏_{a ∈ A}
  -- (1 + 1/(c(a) - c(φ x))))`
  have hsplit : sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd Y) s
    (n + 1)).cells) =
      sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
        1)).cells) *
        ∏ x ∈ X \ Y, ∏ a ∈ A, (1 + 1 / ((boxContent a : ℚ) - (boxContent (φ x) : ℚ))) := by
    unfold sliceWeight
    rw [hsdiff_eq _ hηY_le_μ, hsdiff_eq _ hηX_le_μ,
      show (compDiag γd s q).cells \ (compDiag (removeDiag γd Y) s (n + 1)).cells =
        By from rfl, hBy_split]
    simp_rw [Finset.prod_union hBy_disj]
    rw [Finset.prod_mul_distrib, hdiff_img]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_image fun x hx y hy h => ?_
    have hbx := hX_bd x (Finset.mem_sdiff.1 hx).1
    have hby := hX_bd y (Finset.mem_sdiff.1 hy).1
    have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
    exact Prod.ext (by omega) (by omega)
  rw [hsplit]
  -- Now evaluate `∏ a ∈ A, (1 + 1 / (c(a) - c(φ x)))` for each `x ∈ X \ Y`!
  have hA_split := dualStripDiag_sdiff hγcard hγcol hγrow hY
  have hA_disj : Disjoint ((range (q - Y.card)).image (fun k => ((0 : ℕ), s + k)))
      (Y.image (fun y => (q - 1 - y.1, s - 1 - y.2))) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 h2
    have hby := hX_bd y (hYX hy)
    have := (Prod.mk.inj heq).1; omega
  have hY_sq : Y.card ≤ q := (card_le_rowLen_of_isLegalRemoval hY).trans hγrow
  have hper_x : ∀ x ∈ X \ Y,
      ∏ a ∈ A, (1 + 1 / ((boxContent a : ℚ) - (boxContent (φ x) : ℚ))) =
        ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ) /
          (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) *
        (∏ y ∈ Y, (1 + 1 / ((boxContent y : ℚ) - (boxContent x : ℚ))))⁻¹ := by
    intro x hx
    have hbx := hX_bd x (Finset.mem_sdiff.1 hx).1
    have hφc : (boxContent (φ x) : ℚ) = (s : ℚ) - (q : ℚ) + 1 - (boxContent x : ℚ) := by
      have hz : boxContent (φ x) = (s : ℤ) - (q : ℤ) + 1 - boxContent x := by
        simp only [φ, boxContent]; omega
      exact_mod_cast hz
    have hAeq : A = (range (q - Y.card)).image (fun k => ((0 : ℕ), s + k)) ∪
        Y.image (fun y => (q - 1 - y.1, s - 1 - y.2)) := hA_split
    rw [hAeq, Finset.prod_union hA_disj]
    congr 1
    · -- Top row telescopes!
      rw [Finset.prod_image (fun _ _ _ _ h => by have := (Prod.mk.inj h).2; omega)]
      have htop_eq : ∏ j ∈ range (q - Y.card),
            (1 + 1 / ((boxContent (0, s + j) : ℚ) - (boxContent (φ x) : ℚ))) =
          ∏ j ∈ range (q - Y.card), (1 + 1 / ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) + j)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hφc]; simp only [boxContent]; push_cast; ring_nf
      rw [htop_eq, prod_range_one_add_inv _ (q - Y.card) (fun j _ => by
        have : (0 : ℤ) < (q : ℤ) - 1 + boxContent x := by simp [boxContent]; omega
        have : (0 : ℚ) < (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) + j := by
          have h1 : (0 : ℚ) < (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) := by exact_mod_cast this
          positivity
        exact this.ne')]
      congr 1
      have hz : ((q : ℤ) - 1 + boxContent x) + ((q - Y.card : ℕ) : ℤ) =
          (2 * (q : ℤ) - 1 - (Y.card : ℤ) + boxContent x) := by omega
      exact_mod_cast hz
    · -- Lower strip flips sign to `(1 + 1 / (c(y) - c(x)))⁻¹`!
      rw [Finset.prod_image (fun y₁ hy₁ y₂ hy₂ h => by
        have h1 := hX_bd y₁ (hYX hy₁); have h2 := hX_bd y₂ (hYX hy₂)
        have ha := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
        exact Prod.ext (by omega) (by omega)), ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun y hy => ?_
      have hby := hX_bd y (hYX hy)
      have hψc : (boxContent (q - 1 - y.1, s - 1 - y.2) : ℚ) =
        (s : ℚ) - (q : ℚ) - (boxContent y : ℚ) := by
        have hz : boxContent (q - 1 - y.1, s - 1 - y.2) = (s : ℤ) - (q : ℤ) - boxContent y := by
          simp only [boxContent]; omega
        exact_mod_cast hz
      rw [hψc, hφc]
      -- Show `c(y) - c(x) ≠ 0` and `c(y) - c(x) ≠ -1` (since `Y ⊆ X` are both legal removals!)
      have hxy_ne : y ≠ x := fun h => (Finset.mem_sdiff.1 hx).2 (h ▸ hy)
      have hc_ne : boxContent y ≠ boxContent x := fun h =>
        hxy_ne (boxContent_injOn_fullStrip γd (subset_fullStrip_of_isLegalRemoval hX (hYX hy))
          (subset_fullStrip_of_isLegalRemoval hX (Finset.mem_sdiff.1 hx).1) h)
      have hc_ne_m1 : boxContent y - boxContent x ≠ -1 := by
        intro h
        have hyF := subset_fullStrip_of_isLegalRemoval hX (hYX hy)
        have hxF := subset_fullStrip_of_isLegalRemoval hX (Finset.mem_sdiff.1 hx).1
        simp only [fullStrip, Finset.mem_image, Finset.mem_range] at hyF hxF
        obtain ⟨cy, hcy, rfl⟩ := hyF; obtain ⟨cx, hcx, rfl⟩ := hxF
        have hpy : 0 < γd.colLen cy := (YoungDiagram.mem_iff_lt_colLen).1
          ((YoungDiagram.mem_iff_lt_rowLen).2 hcy)
        have hpx : 0 < γd.colLen cx := (YoungDiagram.mem_iff_lt_colLen).1
          ((YoungDiagram.mem_iff_lt_rowLen).2 hcx)
        simp only [boxContent] at h
        have hlt : cy < cx := by
          by_contra hc; push Not at hc
          have := γd.colLen_anti cx cy hc; omega
        have hanti := γd.colLen_anti cy cx hlt.le
        have hcx_eq : cx = cy + 1 := by omega
        have hcol_eq : γd.colLen cx = γd.colLen cy := by omega
        -- Now `(γd.colLen cy - 1, cy) ∈ Y` and `(γd.colLen cy - 1, cy + 1) ∈ γd \ Y`,
        -- contradicting `removeDiag γd Y` lower set!
        have hx_in_rmY : (γd.colLen cx - 1, cx) ∈ (removeDiag γd Y).cells := by
          rw [removeDiag_cells hY]
          exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hX).symm ▸
            (Finset.mem_sdiff.1 hx).1)).1,
            (Finset.mem_sdiff.1 hx).2⟩
        have hy_in_rmY : (γd.colLen cy - 1, cy) ∈ (removeDiag γd Y).cells :=
          (YoungDiagram.mem_cells _).2 ((removeDiag γd Y).isLowerSet
            (show (γd.colLen cy - 1, cy) ≤ (γd.colLen cx - 1, cx) from ⟨by omega, by omega⟩)
            ((YoungDiagram.mem_cells _).1 hx_in_rmY))
        exact (Finset.mem_sdiff.1 (removeDiag_cells hY ▸ hy_in_rmY)).2 hy
      have hd1 : (boxContent y : ℚ) - (boxContent x : ℚ) ≠ 0 := by
        have : (boxContent y : ℤ) - boxContent x ≠ 0 := sub_ne_zero.2 hc_ne
        exact_mod_cast this
      have hd2 : (boxContent x : ℚ) - (boxContent y : ℚ) - 1 ≠ 0 := by
        have : (boxContent x : ℤ) - boxContent y - 1 ≠ 0 := by omega
        exact_mod_cast this
      have hsub_eq : (s : ℚ) - (q : ℚ) - (boxContent y : ℚ) - ((s : ℚ) - (q : ℚ) +
        1 - (boxContent x : ℚ)) =
          (boxContent x : ℚ) - (boxContent y : ℚ) - 1 := by ring
      rw [hsub_eq]
      have hd3 : (boxContent y : ℚ) - (boxContent x : ℚ) + 1 ≠ 0 := by
        intro h; apply hd2; linarith
      field_simp [hd1, hd2, hd3]; ring
  have hsw_inv : ∏ x ∈ X \ Y, (∏ y ∈ Y, (1 + 1 / ((boxContent y : ℚ) - (boxContent x : ℚ))))⁻¹ =
      (sliceWeight Y X)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_comm]; rfl
  rw [Finset.prod_congr rfl hper_x, Finset.prod_mul_distrib, hsw_inv]; ring

open scoped Classical in
private theorem complement_coherent_sliceWeight :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    let γd := YoungDiagram.ofPartition γ
    let q := n + 2
    ∀ (X : Finset (ℕ × ℕ)),
    ∀ (Y : Finset (ℕ × ℕ)),
    let A := (dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells
    ∀ (_hsw_ratio_Q : sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag
      (removeDiag γd Y) s (n + 1)).cells) =
            sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
              1)).cells) *
              (∏ x ∈ X \ Y, ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ) /
                (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) *
              (sliceWeight Y X)⁻¹),
    ∀ (_hsw_pos : sliceWeight Y X ≠ 0),
    ∀ (_hcoh_rel : cohMatC q q X Y = cohMatC q q Y Y * sliceWeight Y X *
            ∏ x ∈ X \ Y, ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) /
              (((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ))),
    ∀ (_hprod_cancel : (∏ x ∈ X \ Y, ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ) /
                (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) *
              (∏ x ∈ X \ Y, ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) /
                (((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ))) = 1),
    sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n + 1)).cells) *
      cohMatC q q Y Y =
    sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd Y) s (n + 1)).cells) *
      cohMatC q q X Y := by
  classical
  intro s n γ γd q X Y A hsw_ratio_Q hsw_pos hcoh_rel hprod_cancel
  rw [hsw_ratio_Q, hcoh_rel]
  have h3 : (sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s
    (n + 1)).cells) *
        (∏ x ∈ X \ Y, ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ) /
          (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) * (sliceWeight Y X)⁻¹) *
        (cohMatC q q Y Y * sliceWeight Y X *
          ∏ x ∈ X \ Y, ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) /
            (((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ))) =
      sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
        1)).cells) *
        cohMatC q q Y Y *
        ((sliceWeight Y X)⁻¹ * sliceWeight Y X) *
        ((∏ x ∈ X \ Y, ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ) /
            (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) *
          (∏ x ∈ X \ Y, ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) /
            (((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ)))) := by ring
  rw [h3, inv_mul_cancel₀ hsw_pos, mul_one, hprod_cancel, mul_one]

open scoped Classical in
private theorem dual_eigenWeight_sum :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    ∀ (μc : (s * (n + 1)).Partition),
    let γd := YoungDiagram.ofPartition γ
    let q := n + 2
    ∀ (X : Finset (ℕ × ℕ)),
    let tX := s - X.card
    ∀ (htX : tX ≤ s),
    ∀ (hrmX_card : (removeDiag γd X).card = tX),
    let ηX : Nat.Partition tX := (removeDiag γd X).toPartition hrmX_card
    let E := centralProj (d := n + 2) γ * branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX)
    ∀ (F0 : Fin s → Fin (n + 2)),
    let vX := E *ᵥ Pi.single F0 1
    ∀ (_hdual_μc : centralProj (d := n + 2) μc *ᵥ dualTN vX = dualTN vX),
    let wy : (Fin q → Fin (n + 2)) → ℂ := Pi.single (fun _ : Fin q => Fin.last (n + 1)) 1
    ∑ ν : Nat.Partition (s * (n + 1) + q), eigenW (dualTN vX) wy μc ν =
    star (dualTN vX) ⬝ᵥ dualTN vX := by
  classical
  intro s n γ μc γd q X tX htX hrmX_card ηX E F0 vX hdual_μc wy
  simp only [eigenW, ← dotProduct_sum, ← Matrix.sum_mulVec, ← map_sum, ← Finset.mul_sum,
    sum_centralIdempotent, mul_one, tensorAction_blockLeftAlg_mulVec_prodT]
  change star (prodT (dualTN vX) wy) ⬝ᵥ prodT (centralProj (d := n + 2) μc *ᵥ dualTN vX) wy = _
  rw [hdual_μc]
  simp only [dotProduct, Pi.star_apply, prodT, star_mul']
  rw [sum_fin_addCases]
  have hwy_norm : ∑ g : Fin q → Fin (n + 2), star (wy g) * wy g = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin q => Fin.last (n + 1))]
    · simp [wy]
    · intro g _ hne; simp [wy, hne]
    · simp
  have hfac : ∀ F : Fin (s * (n + 1)) → Fin (n + 2),
      ∑ g : Fin q → Fin (n + 2),
        star (dualTN vX (Fin.addCases F g ∘ Fin.castAdd q)) *
          star (wy (Fin.addCases F g ∘ Fin.natAdd (s * (n + 1)))) *
          (dualTN vX (Fin.addCases F g ∘ Fin.castAdd q) *
            wy (Fin.addCases F g ∘ Fin.natAdd (s * (n + 1)))) =
      star (dualTN vX F) * dualTN vX F * ∑ g : Fin q → Fin (n + 2), star (wy g) * wy g :=
        fun F => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h1 : Fin.addCases F g ∘ Fin.castAdd q = F := funext fun i => by simp
    have h2 : Fin.addCases F g ∘ Fin.natAdd (s * (n + 1)) = g := funext fun j => by simp
    rw [h1, h2]; ring
  simp_rw [hfac, hwy_norm, mul_one]

open scoped Classical in
private theorem dualTN_norm_ne_zero_of_column :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    let γd := YoungDiagram.ofPartition γ
    ∀ (X : Finset (ℕ × ℕ)),
    let tX := s - X.card
    ∀ (htX : tX ≤ s),
    ∀ (hrmX_card : (removeDiag γd X).card = tX),
    let ηX : Nat.Partition tX := (removeDiag γd X).toPartition hrmX_card
    let E := centralProj (d := n + 2) γ * branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX)
    ∀ (F0 : Fin s → Fin (n + 2)),
    let vX := E *ᵥ Pi.single F0 1
    ∀ (_hF0 : vX ≠ 0),
    star (dualTN vX) ⬝ᵥ dualTN vX ≠ 0 := by
  classical
  intro s n γ γd X tX htX hrmX_card ηX E F0 vX hF0
  have hvX_norm : star vX ⬝ᵥ vX ≠ 0 := by
    intro h0
    apply hF0
    funext F
    have hre := congrArg Complex.re h0
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hnn : ∀ G : Fin s → Fin (n + 2), 0 ≤ (star (vX G) * vX G).re := fun G => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have hF := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => hnn G)).1 hre F (Finset.mem_univ F)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_zero] at hF
    exact hF
  have hdual_norm : star (dualTN vX) ⬝ᵥ dualTN vX = (((n + 1).factorial : ℂ) ^ s) *
    (star vX ⬝ᵥ vX) := by
    rw [dualTN_eq_mulVec, show (fun b => star (vX b)) = star vX from rfl,
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, PsiM_conjTranspose_mul_self,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, star_star]; exact Finset.sum_congr rfl fun _ _ =>
      mul_comm _ _
  rw [hdual_norm]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) hvX_norm

open scoped Classical in
private theorem sum_cohMatC_of_legal_removal :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    ∀ (_R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : γd.colLen 0 < n + 2),
    ∀ (_hγrow : γd.rowLen 0 ≤ n + 2),
    let q := n + 2
    ∀ (X : Finset (ℕ × ℕ)) (_hX : IsLegalRemoval γd X),
    ∑ Y ∈ X.powerset.filter (IsLegalRemoval γd), ((cohMatC q q X Y : ℚ) : ℂ) = 1 := by
  classical
  intro s n γ R γd hγcol hγrow q X hX
  have hX_full := subset_fullStrip_of_isLegalRemoval hX
  have hInj : Set.InjOn boxContent (X : Set (ℕ × ℕ)) :=
    (boxContent_injOn_fullStrip γd).mono (Finset.coe_subset.2 hX_full)
  have hXq : X.card ≤ q := (card_le_rowLen_of_isLegalRemoval hX).trans hγrow
  have hpos : ∀ x ∈ X, (0 : ℤ) < (q : ℤ) - 1 + boxContent x := fun x hx => by
    have hxF := hX_full hx
    simp only [fullStrip, Finset.mem_image, Finset.mem_range] at hxF
    obtain ⟨j, _, rfl⟩ := hxF
    have hle := γd.colLen_anti 0 j (Nat.zero_le _)
    simp only [boxContent]; omega
  have h1 := sum_cohMatC_eq_one q q hInj hXq hpos
  rw [← Finset.sum_filter_add_sum_filter_not _ (IsLegalRemoval γd)] at h1
  have h0 : ∑ Y ∈ X.powerset.filter (fun Y => ¬ IsLegalRemoval γd Y), cohMatC q q X Y = 0 := by
    refine Finset.sum_eq_zero fun Y hY => ?_
    obtain ⟨hYX', hnot⟩ := Finset.mem_filter.1 hY
    have hYX := Finset.mem_powerset.1 hYX'
    simp only [cohMatC, hYX, ↓reduceIte, sliceWeight_eq_zero_of_not_isLegalRemoval_subset hYX
      hX hnot,
      zero_mul, zero_div]
  rw [h0, add_zero] at h1
  have hC := congrArg (fun r : ℚ => (r : ℂ)) h1
  simpa using hC

open scoped Classical in
private theorem dual_coherent_coefficient_eq :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    ∀ (μc : (s * (n + 1)).Partition),
    ∀ (_R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : γd.colLen 0 < n + 2),
    ∀ (_hγrow : γd.rowLen 0 ≤ n + 2),
    let q := n + 2
    ∀ (hdual_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          (dualStripDiag γd s q X).card = s * (n + 1) + q),
    let dualPart (Y : Finset (ℕ × ℕ)) (hY : IsLegalRemoval γd Y) : Nat.Partition (s * (n + 1) +
      q) :=
        (dualStripDiag γd s q Y).toPartition (hdual_card Y hY)
    let C' (X Y : Finset (ℕ × ℕ)) : ℂ :=
        if _hX : IsLegalRemoval γd X then
          if hY : IsLegalRemoval γd Y then
            if Y ⊆ X then
              (spechtChar (dualPart Y hY) 1 / (((s * (n + 1) +
                q).choose q : ℕ) : ℂ) / spechtChar μc 1) *
                ((sliceWeight ((dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells)
                  ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
                    1)).cells) : ℚ) : ℂ)
            else 0
          else 0
        else 0
    ∀ (_hratio : ∀ (X Y : Finset (ℕ × ℕ)) (_hX : IsLegalRemoval γd X) (_hY : IsLegalRemoval γd Y),
          Y ⊆ X → C' X Y * ((cohMatC q q Y Y : ℚ) : ℂ) = C' Y Y * ((cohMatC q q X Y : ℚ) : ℂ)),
    ∀ (_hsum_C' : ∀ (X : Finset (ℕ × ℕ)) (_hX : IsLegalRemoval γd X),
          ∑ Y ∈ X.powerset.filter (IsLegalRemoval γd), C' X Y = 1),
    ∀ (_hsum_coh : ∀ (X : Finset (ℕ × ℕ)) (_hX : IsLegalRemoval γd X),
          ∑ Y ∈ X.powerset.filter (IsLegalRemoval γd), ((cohMatC q q X Y : ℚ) : ℂ) = 1),
    ∀ m, ∀ (X : Finset (ℕ × ℕ)), X.card = m → IsLegalRemoval γd X →
    ∀ (Y : Finset (ℕ × ℕ)), IsLegalRemoval γd Y → C' X Y = ((cohMatC q q X Y : ℚ) : ℂ) := by
  classical
  intro s n γ μc R γd hγcol hγrow q hdual_card dualPart C' hratio hsum_C' hsum_coh m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro X hXm hX
    have hdiag_ne : ∀ (Y : Finset (ℕ × ℕ)), IsLegalRemoval γd Y →
      ((cohMatC q q Y Y : ℚ) : ℂ) ≠ 0 := by
      intro Y hY
      have hYq : Y.card ≤ q := (card_le_rowLen_of_isLegalRemoval hY).trans hγrow
      have hY_full := subset_fullStrip_of_isLegalRemoval hY
      have hpos : ∀ x ∈ Y, (0 : ℤ) < (q + q : ℤ) - (Y.card : ℤ) + boxContent x := fun x hx => by
        have hxF := hY_full hx
        simp only [fullStrip, Finset.mem_image, Finset.mem_range] at hxF
        obtain ⟨j, _, rfl⟩ := hxF
        have hle := γd.colLen_anti 0 j (Nat.zero_le _)
        simp only [boxContent]; omega
      have hq_ne : cohMatC q q Y Y ≠ 0 := by
        simp only [cohMatC, Subset.refl, ↓reduceIte, Finset.sdiff_self, Finset.prod_empty,
          mul_one]
        have hsw1 : sliceWeight Y Y = 1 := by simp [sliceWeight]
        rw [hsw1, one_mul]
        refine div_ne_zero (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hYq).ne')
          (Finset.prod_ne_zero_iff.2 fun x hx => by exact_mod_cast (hpos x hx).ne')
      exact_mod_cast hq_ne
    have hproper : ∀ Y ∈ X.powerset.filter (IsLegalRemoval γd), Y ≠ X →
        C' X Y = ((cohMatC q q X Y : ℚ) : ℂ) := by
      intro Y hY hYX_ne
      have hYX := Finset.mem_powerset.1 (Finset.mem_filter.1 hY).1
      have hY_leg := (Finset.mem_filter.1 hY).2
      have hcard_lt : Y.card < m := hXm ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨hYX, hYX_ne⟩)
      have hY_diag := ih Y.card hcard_lt Y rfl hY_leg Y hY_leg
      have hr := hratio X Y hX hY_leg hYX
      rw [hY_diag] at hr
      exact mul_right_cancel₀ (hdiag_ne Y hY_leg) (by linear_combination hr)
    have hdiag : C' X X = ((cohMatC q q X X : ℚ) : ℂ) := by
      have h1 := hsum_C' X hX
      have h2 := hsum_coh X hX
      have hmemX : X ∈ X.powerset.filter (IsLegalRemoval γd) :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Subset.refl X), hX⟩
      rw [← Finset.add_sum_erase _ _ hmemX] at h1 h2
      have herase : ∑ Y ∈ (X.powerset.filter (IsLegalRemoval γd)).erase X, C' X Y =
          ∑ Y ∈ (X.powerset.filter (IsLegalRemoval γd)).erase X, ((cohMatC q q X Y : ℚ) : ℂ) :=
        Finset.sum_congr rfl fun Y hY => hproper Y (Finset.mem_of_mem_erase hY)
          (Finset.ne_of_mem_erase hY)
      linear_combination h1 - h2 - herase
    intro Y hY
    by_cases hYX : Y ⊆ X
    · by_cases hEq : Y = X
      · subst hEq; exact hdiag
      · exact hproper Y (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hYX, hY⟩) hEq
    · simp [C', hX, hY, hYX, cohMatC]

open scoped Classical in
private theorem dual_eigenWeight_expansion :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : s.Partition),
    ∀ (μc : (s * (n + 1)).Partition),
    ∀ (_R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : γd.colLen 0 < n + 2),
    ∀ (_hγrow : γd.rowLen 0 ≤ n + 2),
    ∀ (_hμc : YoungDiagram.ofPartition μc = compDiag γd s (n + 2)),
    let q := n + 2
    ∀ (_hγcard : γd.card = s),
    ∀ (hdual_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          (dualStripDiag γd s q X).card = s * (n + 1) + q),
    ∀ (hηc_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          (compDiag (removeDiag γd X) s (n + 1)).card = s * (n + 1) - (s - X.card)),
    ∀ (_hhor_ηc_μc : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (compDiag γd s q)),
    ∀ (_hhor_ηc_ν_iff : ∀ (X Y : Finset (ℕ × ℕ)), IsLegalRemoval γd X → IsLegalRemoval γd Y →
          (IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (dualStripDiag γd s q Y) ↔
            Y ⊆ X)),
    let dualPart (Y : Finset (ℕ × ℕ)) (hY : IsLegalRemoval γd Y) : Nat.Partition (s * (n + 1) +
      q) :=
        (dualStripDiag γd s q Y).toPartition (hdual_card Y hY)
    let C' (X Y : Finset (ℕ × ℕ)) : ℂ :=
        if _hX : IsLegalRemoval γd X then
          if hY : IsLegalRemoval γd Y then
            if Y ⊆ X then
              (spechtChar (dualPart Y hY) 1 / (((s * (n + 1) +
                q).choose q : ℕ) : ℂ) / spechtChar μc 1) *
                ((sliceWeight ((dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells)
                  ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
                    1)).cells) : ℚ) : ℂ)
            else 0
          else 0
        else 0
    ∀ (X : Finset (ℕ × ℕ)),
    ∀ (hX : IsLegalRemoval γd X),
    let tX := s - X.card
    ∀ (htX : tX ≤ s),
    ∀ (hrmX_card : (removeDiag γd X).card = tX),
    let ηX : Nat.Partition tX := (removeDiag γd X).toPartition hrmX_card
    let E := centralProj (d := n + 2) γ * branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX)
    ∀ (F0 : Fin s → Fin (n + 2)),
    let vX := E *ᵥ Pi.single F0 1
    let ηcX : Nat.Partition (s * (n + 1) - tX) := (compDiag (removeDiag γd X) s (n +
      1)).toPartition (hηc_card X hX)
    ∀ (_hηcX : YoungDiagram.ofPartition ηcX = compDiag (removeDiag γd X) s (n + 1)),
    ∀ (_hdual_ηc : branchLift (d := n + 1) (Nat.sub_le (s * (n + 1)) tX) (centralProj (d := n +
      1) ηcX) *ᵥ dualTN vX =
            dualTN vX),
    ∀ (_hdual_μc : centralProj (d := n + 2) μc *ᵥ dualTN vX = dualTN vX),
    let wy : (Fin q → Fin (n + 2)) → ℂ := Pi.single (fun _ : Fin q => Fin.last (n + 1)) 1
    ∀ (_hwy_sym : IsSymT wy),
    ∀ (_hηcX_col : (YoungDiagram.ofPartition ηcX).colLen 0 ≤ n + 1),
    ∑ ν : Nat.Partition (s * (n + 1) + q), eigenW (dualTN vX) wy μc ν =
    (∑ Y ∈ X.powerset.filter (IsLegalRemoval γd), C' X Y) * (star (dualTN vX) ⬝ᵥ dualTN vX) := by
  classical
  intro s n γ μc R γd hγcol hγrow hμc q hγcard hdual_card hηc_card hhor_ηc_μc hhor_ηc_ν_iff
    dualPart C' X hX tX htX hrmX_card ηX E F0 vX ηcX hηcX hdual_ηc hdual_μc wy hwy_sym hηcX_col
  rw [Finset.sum_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun Y hY _ => dualPart Y
    (Finset.mem_filter.1 hY).2) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro Y₁ hY₁ _ Y₂ hY₂ _ heq
    have h1 := (Finset.mem_filter.1 hY₁).2
    have h2 := (Finset.mem_filter.1 hY₂).2
    have hyd : dualStripDiag γd s q Y₁ = dualStripDiag γd s q Y₂ := by
      have := congrArg YoungDiagram.ofPartition heq
      simpa [dualPart] using this
    have := congrArg (stripOfDualDiag γd s q) hyd
    rwa [stripOfDualDiag_dualStripDiag hγcard hγcol hγrow h1,
      stripOfDualDiag_dualStripDiag hγcard hγcol hγrow h2] at this
  · intro ν _ hν_ne
    have hhor_μν : IsHorizStripOver (YoungDiagram.ofPartition μc)
      (YoungDiagram.ofPartition ν) := by
      by_contra hc; exact hν_ne (eigenW_eq_zero_of_not_horiz _ wy hwy_sym hc)
    have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ q := by
      by_contra hc; exact hν_ne (eigenW_eq_zero_of_lt_colLen _ wy (not_le.1 hc))
    have hcard_sd : ((YoungDiagram.ofPartition ν).cells \ (compDiag γd s q).cells).card =
      q := by
      rw [← hμc, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor_μν.1)]
      have h1 := YoungDiagram.card_ofPartition ν
      have h2 := YoungDiagram.card_ofPartition μc
      simp only [YoungDiagram.card] at h1 h2; omega
    set Y := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
    have hY_leg : IsLegalRemoval γd Y :=
      stripOfDualDiag_isLegalRemoval hγcard hγcol hγrow (hμc ▸ hhor_μν) hνcol
    have hν_eq : YoungDiagram.ofPartition ν = dualStripDiag γd s q Y :=
      (dualStripDiag_stripOfDualDiag hγcard hγcol hγrow (hμc ▸ hhor_μν) hcard_sd hνcol).symm
    have heig := eigenW_lastConst_of_branchLift (Nat.sub_le (s * (n + 1)) tX) ηcX hηcX_col μc
      (by rw [hηcX, hμc]; exact hhor_ηc_μc X hX) ν (dualTN vX) hdual_μc hdual_ηc
    have hhor_ηcν : IsHorizStripOver (YoungDiagram.ofPartition ηcX)
      (YoungDiagram.ofPartition ν) := by
      by_contra hc
      rw [ite_eq_right (fun h => hc h.1), zero_mul] at heig
      exact hν_ne heig
    have hYX : Y ⊆ X := (hhor_ηc_ν_iff X Y hX hY_leg).1 (by rwa [← hηcX, ← hν_eq])
    refine ⟨Y, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hYX, hY_leg⟩, ?_, ?_⟩
    · intro h0; apply hν_ne
      rw [heig]
      have hνp : ν = dualPart Y hY_leg := ofPartition_injective (by rw [hν_eq]; simp [dualPart])
      have hc' : C' X Y = (spechtChar (dualPart Y hY_leg) 1 / (((s * (n + 1) +
        q).choose q : ℕ) : ℂ) / spechtChar μc 1) *
          ((sliceWeight ((dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells)
            ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
              1)).cells) : ℚ) : ℂ) := by
        simp [C', hX, hY_leg, hYX]
      rw [ite_eq_left ⟨hhor_ηcν, hhor_μν.1⟩, hηcX, hμc, hνp,
        show YoungDiagram.ofPartition (dualPart Y hY_leg) =
        dualStripDiag γd s q Y from YoungDiagram.ofPartition_toPartition _, ← hc', h0]
    · exact ofPartition_injective (by rw [hν_eq]; simp [dualPart]) |>.symm
  · intro Y hY _
    have hYX := Finset.mem_powerset.1 (Finset.mem_filter.1 hY).1
    have hY_leg := (Finset.mem_filter.1 hY).2
    have heig := eigenW_lastConst_of_branchLift (Nat.sub_le (s * (n + 1)) tX) ηcX hηcX_col μc
      (by rw [hηcX, hμc]; exact hhor_ηc_μc X hX) (dualPart Y hY_leg)
        (dualTN vX) hdual_μc hdual_ηc
    have hcond : IsHorizStripOver (YoungDiagram.ofPartition ηcX) (YoungDiagram.ofPartition
      (dualPart Y hY_leg)) ∧
        YoungDiagram.ofPartition μc ≤ YoungDiagram.ofPartition (dualPart Y hY_leg) := by
      rw [hηcX, hμc, show YoungDiagram.ofPartition (dualPart Y hY_leg) =
        dualStripDiag γd s q Y from
        YoungDiagram.ofPartition_toPartition _]
      exact ⟨(hhor_ηc_ν_iff X Y hX hY_leg).2 hYX, (dualStripDiag_isHorizStripOver hγcard
        hγcol hγrow hY_leg).1⟩
    rw [heig, ite_eq_left hcond]
    congr 1
    simp only [C', hX, hY_leg, hYX, ↓reduceDIte, ↓reduceIte, hηcX, hμc, q,
      show YoungDiagram.ofPartition (dualPart Y hY_leg) = dualStripDiag γd s q Y from
        YoungDiagram.ofPartition_toPartition _]

open scoped Classical ComplexOrder in
private theorem dual_coherent_row_ratio :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (μc : Nat.Partition (s * (n + 1))),
    ∀ (_R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2),
    ∀ (_hγrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2),
    let q := n + 2
    ∀ (_hγcard : γd.card = s),
    ∀ (_hγs : ∀ k, γd.rowLen k ≤ s),
    ∀ (hdual_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          (dualStripDiag γd s q X).card = s * (n + 1) + q),
    ∀ (_hhor_ηc_μc : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (compDiag γd s q)),
    let dualPart (Y : Finset (ℕ × ℕ)) (hY : IsLegalRemoval γd Y) : Nat.Partition (s * (n + 1) +
      q) :=
        (dualStripDiag γd s q Y).toPartition (hdual_card Y hY)
    let C' (X Y : Finset (ℕ × ℕ)) : ℂ :=
        if IsLegalRemoval γd X then
          if hY : IsLegalRemoval γd Y then
            if Y ⊆ X then
              (spechtChar (dualPart Y hY) 1 / (((s * (n + 1) +
                q).choose q : ℕ) : ℂ) / spechtChar μc 1) *
                ((sliceWeight ((dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells)
                  ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
                    1)).cells) : ℚ) : ℂ)
            else 0
          else 0
        else 0
    ∀ (X Y : Finset (ℕ × ℕ)) (_hX : IsLegalRemoval γd X) (_hY : IsLegalRemoval γd Y),
    Y ⊆ X → C' X Y * ((cohMatC q q Y Y : ℚ) : ℂ) = C' Y Y * ((cohMatC q q X Y : ℚ) : ℂ) := by
  classical
  intro s n γ μc R γd hγcol hγrow q hγcard hγs hdual_card hhor_ηc_μc dualPart C'
    X Y hX hY hYX
  simp only [C', hX, hY, hYX, Subset.refl, ↓reduceDIte, ↓reduceIte]
  set A := (dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells
  set Bx := (compDiag γd s q).cells \ (compDiag (removeDiag γd X) s (n + 1)).cells
  set By := (compDiag γd s q).cells \ (compDiag (removeDiag γd Y) s (n + 1)).cells
  have hηX_le_ηY : compDiag (removeDiag γd Y) s (n + 1) ≤ compDiag (removeDiag γd X) s (n +
    1) := by
    rw [le_iff_rowLen_le]; intro i
    rw [compDiag_rowLen, compDiag_rowLen]; simp only [compRows]
    by_cases hi : i < n + 1
    · rw [ite_eq_left hi, ite_eq_left hi]
      have hrm : removeDiag γd X ≤ removeDiag γd Y := by
        rw [← YoungDiagram.cells_subset_iff, removeDiag_cells hX, removeDiag_cells hY]
        exact Finset.sdiff_subset_sdiff Subset.rfl hYX
      have := (le_iff_rowLen_le _ _).1 hrm (n + 1 - 1 - i)
      omega
    · rw [ite_eq_right hi, ite_eq_right hi]
  have hηX_le_μ : compDiag (removeDiag γd X) s (n + 1) ≤ compDiag γd s q := (hhor_ηc_μc X hX).1
  have hηY_le_μ : compDiag (removeDiag γd Y) s (n + 1) ≤ compDiag γd s q := (hhor_ηc_μc Y hY).1
  have hμ_le_ν : compDiag γd s q ≤ dualStripDiag γd s q Y :=
    (dualStripDiag_isHorizStripOver hγcard hγcol hγrow hY).1
  have hsdiff_eq : ∀ (ηc_d : YoungDiagram), ηc_d ≤ compDiag γd s q →
      (((dualStripDiag γd s q Y).cells \ ηc_d.cells) \ A =
        (compDiag γd s q).cells \ ηc_d.cells) := by
    intro ηc_d hle
    ext c; simp only [A, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hcν, hcη⟩, hnot⟩
      refine ⟨?_, hcη⟩
      by_contra hcμ; exact hnot ⟨hcν, hcμ⟩
    · rintro ⟨hcμ, hcη⟩
      exact ⟨⟨YoungDiagram.cells_subset_iff.2 hμ_le_ν hcμ, hcη⟩, fun h => h.2 hcμ⟩
  have hBy_split : By = Bx ∪ ((compDiag (removeDiag γd X) s (n + 1)).cells \
      (compDiag (removeDiag γd Y) s (n + 1)).cells) := by
    ext c; simp only [By, Bx, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hcμ, hcY⟩
      by_cases hcX : c ∈ (compDiag (removeDiag γd X) s (n + 1)).cells
      · exact Or.inr ⟨hcX, hcY⟩
      · exact Or.inl ⟨hcμ, hcX⟩
    · rintro (⟨hcμ, hcX⟩ | ⟨hcX, hcY⟩)
      · exact ⟨hcμ, fun h => hcX (YoungDiagram.cells_subset_iff.2 hηX_le_ηY h)⟩
      · exact ⟨YoungDiagram.cells_subset_iff.2 hηX_le_μ hcX, hcY⟩
  have hBy_disj : Disjoint Bx ((compDiag (removeDiag γd X) s (n + 1)).cells \
      (compDiag (removeDiag γd Y) s (n + 1)).cells) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
  -- Identify `η_X^c \ η_Y^c = (X \ Y).image φ` where `φ x = (q - 2 - x.1, s - 1 - x.2)`
  let φ : ℕ × ℕ → ℕ × ℕ := fun x => (q - 2 - x.1, s - 1 - x.2)
  have hX_bd : ∀ x ∈ X, x.1 < q - 1 ∧ x.2 < s := fun x hx => by
    have hxγ : x ∈ γd.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hX).symm ▸ hx)).1
    have h1 : x.1 < γd.colLen 0 := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_cells _).1 hxγ)) (γd.colLen_anti 0 x.2 (Nat.zero_le _))
    have h2 : x.2 < γd.rowLen 0 := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).1
      ((YoungDiagram.mem_cells _).1 hxγ)) (γd.rowLen_anti 0 x.1 (Nat.zero_le _))
    have h3 : γd.rowLen 0 ≤ s := hγcard ▸ rowLen_le_card γd 0
    change γd.colLen 0 < n + 2 at hγcol
    dsimp [q]
    omega
  have hdiff_img : (compDiag (removeDiag γd X) s (n + 1)).cells \
      (compDiag (removeDiag γd Y) s (n + 1)).cells = (X \ Y).image φ :=
    @complement_cells_diff s n γ R hγs X Y hX hY hX_bd
  -- Compute the ratio `sliceWeight A (ν_Y \ η_Y^c) / sliceWeight A (ν_Y \ η_X^c)` in `ℚ`!
  have hsw_ratio_Q : sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag
    (removeDiag γd Y) s (n + 1)).cells) =
      sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
        1)).cells) *
        (∏ x ∈ X \ Y, ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ) /
          (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) *
        (sliceWeight Y X)⁻¹ :=
    @complement_sliceWeight_ratio s n γ R hγcol hγrow hγcard X Y hX hY hYX hηX_le_μ hηY_le_μ
      hsdiff_eq hBy_split hBy_disj hX_bd hdiff_img
  -- Convert `hsw_ratio_Q` into the desired product identity in `ℂ`!
  have hsw_pos : sliceWeight Y X ≠ 0 := by
    have hpos := sliceWeight_pos_of_isHorizStripOver
      (show removeDiag γd X ≤ removeDiag γd Y by
        rw [← YoungDiagram.cells_subset_iff, removeDiag_cells hX, removeDiag_cells hY]
        exact Finset.sdiff_subset_sdiff Subset.rfl hYX)
      (isHorizStripOver_removeDiag hY).1 (isHorizStripOver_removeDiag hX)
    have h1 : γd.cells \ (removeDiag γd Y).cells = Y := sdiff_removeDiag_cells hY
    have h2 : γd.cells \ (removeDiag γd X).cells = X := sdiff_removeDiag_cells hX
    rw [h1, h2] at hpos; exact hpos.ne'
  have hcoh_rel : cohMatC q q X Y = cohMatC q q Y Y * sliceWeight Y X *
      ∏ x ∈ X \ Y, ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) /
        (((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ)) := by
    simp only [cohMatC, hYX, Subset.refl, ↓reduceIte, Finset.sdiff_self, Finset.prod_empty,
      mul_one]
    have hswY : sliceWeight Y Y = 1 := by simp [sliceWeight]
    rw [hswY, one_mul]
    have h2q : (q + q : ℤ) = (2 * q : ℤ) := by omega
    simp_rw [h2q]; ring
  have hprod_cancel : (∏ x ∈ X \ Y, ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ) /
          (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) *
        (∏ x ∈ X \ Y, ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) /
          (((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun x hx => ?_
    have hbx := hX_bd x (Finset.mem_sdiff.1 hx).1
    have hY_sq : Y.card ≤ q := (card_le_rowLen_of_isLegalRemoval hY).trans hγrow
    have h1 : ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) ≠ 0 := by
      have : (0 : ℤ) < (q : ℤ) - 1 + boxContent x := by simp [boxContent]; omega
      exact_mod_cast this.ne'
    have h2 : ((((2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x : ℤ) : ℚ)) ≠ 0 := by
      have : (0 : ℤ) < (2 * q : ℤ) - 1 - (Y.card : ℤ) + boxContent x :=
        by simp [boxContent]; omega
      exact_mod_cast this.ne'
    field_simp
  have hQ : sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
    1)).cells) *
        cohMatC q q Y Y =
      sliceWeight A ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd Y) s (n +
        1)).cells) *
        cohMatC q q X Y :=
    @complement_coherent_sliceWeight s n γ X Y hsw_ratio_Q hsw_pos hcoh_rel hprod_cancel
  have hC := congrArg (fun r : ℚ => (r : ℂ)) hQ
  simp only [Rat.cast_mul] at hC
  linear_combination (spechtChar (dualPart Y hY) 1 / (((s * (n + 1) +
    q).choose q : ℕ) : ℂ) / spechtChar μc 1) * hC

open scoped Classical ComplexOrder in
private theorem dual_coherent_row_sum :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (μc : Nat.Partition (s * (n + 1))),
    ∀ (_R : Finset (ℕ × ℕ)),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2),
    ∀ (_hγrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2),
    ∀ (_hμc : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2)),
    let q := n + 2
    ∀ (_hγcard : γd.card = s),
    ∀ (hdual_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          (dualStripDiag γd s q X).card = s * (n + 1) + q),
    ∀ (_hηc_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          (compDiag (removeDiag γd X) s (n + 1)).card = s * (n + 1) - (s - X.card)),
    ∀ (_hhor_ηc_μc : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (compDiag γd s q)),
    ∀ (_hhor_ηc_ν_iff : ∀ (X Y : Finset (ℕ × ℕ)), IsLegalRemoval γd X → IsLegalRemoval γd Y →
          (IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (dualStripDiag γd s q Y) ↔
            Y ⊆ X)),
    let dualPart (Y : Finset (ℕ × ℕ)) (hY : IsLegalRemoval γd Y) : Nat.Partition (s * (n + 1) +
      q) :=
        (dualStripDiag γd s q Y).toPartition (hdual_card Y hY)
    let C' (X Y : Finset (ℕ × ℕ)) : ℂ :=
        if IsLegalRemoval γd X then
          if hY : IsLegalRemoval γd Y then
            if Y ⊆ X then
              (spechtChar (dualPart Y hY) 1 / (((s * (n + 1) +
                q).choose q : ℕ) : ℂ) / spechtChar μc 1) *
                ((sliceWeight ((dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells)
                  ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
                    1)).cells) : ℚ) : ℂ)
            else 0
          else 0
        else 0
    ∀ (X : Finset (ℕ × ℕ)) (_hX : IsLegalRemoval γd X),
    ∑ Y ∈ X.powerset.filter (IsLegalRemoval γd), C' X Y = 1 := by
  classical
  intro s n γ μc R γd hγcol hγrow hμc q hγcard hdual_card hηc_card hhor_ηc_μc hhor_ηc_ν_iff
    dualPart C' X hX
  set tX := s - X.card
  have htX : tX ≤ s := Nat.sub_le s X.card
  have hrmX_card : (removeDiag γd X).card = tX := by have := removeDiag_card hX; omega
  let ηX : Nat.Partition tX := (removeDiag γd X).toPartition hrmX_card
  have hηX : YoungDiagram.ofPartition ηX = removeDiag γd X :=
    YoungDiagram.ofPartition_toPartition hrmX_card
  have hηX_col : (YoungDiagram.ofPartition ηX).colLen 0 ≤ n + 1 := by
    rw [hηX]
    have hle := (isHorizStripOver_removeDiag hX).1
    have h1 := (le_iff_rowLen_le _ _).1 hle (γd.colLen 0)
    rw [(YoungAux.rowLen_eq_zero_iff γd _).2 le_rfl] at h1
    have h2 : (removeDiag γd X).colLen 0 ≤ γd.colLen 0 :=
      by rw [← YoungAux.rowLen_eq_zero_iff]; omega
    change γd.colLen 0 < n + 2 at hγcol
    omega
  have hηX_hor : IsHorizStripOver (YoungDiagram.ofPartition ηX) γd :=
    hηX ▸ isHorizStripOver_removeDiag hX
  -- Pick a nonzero vector `vX` in `centralProj γ * branchLift htX (centralProj ηX)`
  set E := centralProj (d := n + 2) γ * branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX)
  have hE_tr_ne : Matrix.trace E ≠ 0 := by
    rw [trace_centralProj_mul_branchLift htX ηX γ (centralProj (d := n + 1) ηX)
      (fun σ => by
        have := congrArg (tensorAction (d := n + 1)) (centralIdempotent_mul_comm ηX
          (MonoidAlgebra.single σ (1 : ℂ)))
        simpa [centralProj, map_mul, tensorAction_single] using this)
      (centralProj_mul_self ηX), ite_eq_left hηX_hor]
    exact mul_ne_zero (div_ne_zero (spechtChar_one_ne_zero' γ) (spechtChar_one_ne_zero' ηX))
      (trace_centralProj_ne_zero ηX hηX_col)
  have hex_F : ∃ F : Fin s → Fin (n + 2), E *ᵥ Pi.single F 1 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hE_tr_ne
    have hE0 : E = 0 := by
      ext G F
      have := congrFun (hall F) G
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    rw [hE0, Matrix.trace_zero]
  obtain ⟨F0, hF0⟩ := hex_F
  set vX := E *ᵥ Pi.single F0 1
  have hE_comm : centralProj (d := n + 2) γ * branchLift (d := n + 1) htX (centralProj (d :=
    n + 1) ηX) =
      branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX) * centralProj (d := n + 2) γ :=
    branchLift_comm_tensorAction htX (centralProj (d := n + 1) ηX) (centralIdempotent γ)
  have hPηX_idem : branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX) *
      branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX) =
      branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX) := by
    rw [branchLift_mul htX _ _ (fun σ => by
      have := congrArg (tensorAction (d := n + 1)) (centralIdempotent_mul_comm ηX
        (MonoidAlgebra.single σ (1 : ℂ)))
      simpa [centralProj, map_mul, tensorAction_single] using this), centralProj_mul_self ηX]
  have hvX_γ : centralProj (d := n + 2) γ *ᵥ vX = vX := by
    simp only [vX, E]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, centralProj_mul_self γ]
  have hvX_η : branchLift (d := n + 1) htX (centralProj (d := n + 1) ηX) *ᵥ vX = vX := by
    simp only [vX, E]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hE_comm,
      Matrix.mul_assoc, hPηX_idem]
  let ηcX : Nat.Partition (s * (n + 1) - tX) := (compDiag (removeDiag γd X) s (n +
    1)).toPartition (hηc_card X hX)
  have hηcX : YoungDiagram.ofPartition ηcX = compDiag (removeDiag γd X) s (n + 1) :=
    YoungDiagram.ofPartition_toPartition (hηc_card X hX)
  have hdual_ηc : branchLift (d := n + 1) (Nat.sub_le (s * (n + 1)) tX) (centralProj (d := n +
    1) ηcX) *ᵥ dualTN vX =
      dualTN vX :=
    branchLift_mulVec_dualTN htX ηX hηX_col ηcX (by rw [hηcX, hηX]) vX hvX_η
  have hdual_μc : centralProj (d := n + 2) μc *ᵥ dualTN vX = dualTN vX := by
    have hsum := congrArg (· *ᵥ dualTN vX) (sum_centralProj (n := s * (n + 1)) (d := n + 2))
    rw [Matrix.one_mulVec, Matrix.sum_mulVec] at hsum
    conv_rhs => rw [← hsum]
    rw [Finset.sum_eq_single μc]
    · intro μ _ hμne
      rw [← hvX_γ]
      exact centralProj_mulVec_dualTN γ μ (fun h => hμne (ofPartition_injective
        (h.trans hμc.symm))) vX
    · simp
  set wy : (Fin q → Fin (n + 2)) → ℂ := Pi.single (fun _ : Fin q => Fin.last (n + 1)) 1
  have hwy_sym : IsSymT wy := fun τ g => by
    simp only [wy, Pi.single_apply]
    have hiff : g ∘ ⇑τ = (fun _ : Fin q => Fin.last (n + 1)) ↔ g =
      (fun _ : Fin q => Fin.last (n + 1)) := by
      constructor
      · intro h; funext j; have := congrFun h (τ⁻¹ j); simpa using this
      · intro h; rw [h]; rfl
    simp only [hiff]
  -- Total sum `∑ ν, eigenW (dualTN vX) wy μc ν = ‖dualTN vX‖²`
  have htot : ∑ ν : Nat.Partition (s * (n + 1) + q), eigenW (dualTN vX) wy μc ν =
      star (dualTN vX) ⬝ᵥ dualTN vX :=
    @dual_eigenWeight_sum s n γ μc X htX hrmX_card F0 hdual_μc
  -- On the other hand, compute each summand via `eigenW_lastConst_of_branchLift`
  have hηcX_col : (YoungDiagram.ofPartition ηcX).colLen 0 ≤ n + 1 := by
    rw [hηcX]; exact compDiag_colLen_le _ s (n + 1)
  have hsum_eval : ∑ ν : Nat.Partition (s * (n + 1) + q), eigenW (dualTN vX) wy μc ν =
      (∑ Y ∈ X.powerset.filter (IsLegalRemoval γd), C' X Y) *
        (star (dualTN vX) ⬝ᵥ dualTN vX) :=
    @dual_eigenWeight_expansion s n γ μc R hγcol hγrow hμc hγcard hdual_card hηc_card
      hhor_ηc_μc hhor_ηc_ν_iff X hX htX hrmX_card F0 hηcX hdual_ηc hdual_μc hwy_sym hηcX_col
  have hnorm_ne : star (dualTN vX) ⬝ᵥ dualTN vX ≠ 0 :=
    @dualTN_norm_ne_zero_of_column s n γ X htX hrmX_card F0 hF0
  exact mul_right_cancel₀ hnorm_ne (by rw [one_mul, ← hsum_eval, htot])

/-- **Coherent dual branching eigenvalue equals `cohMatC q q R S`**:
for a legal removal `R` of `γd` (`γd.colLen 0 < n + 2`, `γd.rowLen 0 ≤ n + 2`),
`η := removeDiag γd R`, and any `v` fixed by `centralProj γ` and `branchLift ht (centralProj η)`,
`eigenW (dualTN v) w_y μc νS = cohMatC (n + 2) (n + 2) R S * ‖dualTN v‖²`. -/
private theorem dual_coh_coeff_eq_cohMatC {s n : ℕ} (γ : Nat.Partition s)
    (hγcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hγrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (μc : Nat.Partition (s * (n + 1)))
    (hμc : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (R : Finset (ℕ × ℕ)) (hR : IsLegalRemoval (YoungDiagram.ofPartition γ) R)
    (η : Nat.Partition (s - R.card))
    (hη : YoungDiagram.ofPartition η = removeDiag (YoungDiagram.ofPartition γ) R)
    (S : Finset (ℕ × ℕ)) (hS : IsLegalRemoval (YoungDiagram.ofPartition γ) S)
    (νS : Nat.Partition (s * (n + 1) + (n + 2)))
    (hνS : YoungDiagram.ofPartition νS = dualStripDiag (YoungDiagram.ofPartition γ) s (n + 2) S)
    (v : (Fin s → Fin (n + 2)) → ℂ)
    (hvγ : centralProj (d := n + 2) γ *ᵥ v = v)
    (hvη : branchLift (d := n + 1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η) *ᵥ v = v) :
    eigenW (dualTN v) (Pi.single (fun _ : Fin (n + 2) => Fin.last (n + 1)) 1) μc νS =
      ((cohMatC (n + 2) (n + 2) R S : ℚ) : ℂ) * (star (dualTN v) ⬝ᵥ dualTN v) := by
  classical
  set γd := YoungDiagram.ofPartition γ
  let q := n + 2
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hγs : ∀ k, γd.rowLen k ≤ s := fun k => hγcard ▸ rowLen_le_card γd k
  have hR_le_s : R.card ≤ s := by
    have := removeDiag_card hR; omega
  -- Helper: canonical partition for `dualStripDiag γd s q X` and `compDiag (removeDiag γd X)
  -- s (n + 1)`
  have hdual_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
      (dualStripDiag γd s q X).card = s * (n + 1) + q := fun X hX => by
    have hhor := dualStripDiag_isHorizStripOver hγcard hγcol hγrow hX
    have hsd := dualStripDiag_card_sdiff hγcard hγcol hγrow hX
    have hsub := YoungDiagram.cells_subset_iff.2 hhor.1
    have hcd := Finset.card_sdiff_of_subset hsub
    have hμcard : (compDiag γd s q).card = s * (n + 1) := by
      rw [compDiag_card_eq γd hγcol.le hγcard.le, hγcard,
        show s * q = s * (n + 1) + s by dsimp [q]; ring, Nat.add_sub_cancel]
    simp only [YoungDiagram.card] at hμcard ⊢; dsimp only [q] at hcd hsd hμcard ⊢; omega
  have hηc_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
      (compDiag (removeDiag γd X) s (n + 1)).card = s * (n + 1) - (s - X.card) := fun X hX => by
    have hrm_le : removeDiag γd X ≤ γd := (isHorizStripOver_removeDiag hX).1
    have hrm_col : (removeDiag γd X).colLen 0 ≤ n + 1 := by
      have h1 := (le_iff_rowLen_le _ _).1 hrm_le (γd.colLen 0)
      rw [(YoungAux.rowLen_eq_zero_iff γd _).2 le_rfl] at h1
      have h2 : (removeDiag γd X).colLen 0 ≤ γd.colLen 0 := by
        rw [← YoungAux.rowLen_eq_zero_iff]; omega
      omega
    have hrm_card : (removeDiag γd X).card = s - X.card := by
      have := removeDiag_card hX; omega
    rw [compDiag_card_eq _ hrm_col (by omega), hrm_card]
  have hhor_ηc_μc : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
      IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (compDiag γd s q) :=
    @complement_removal_horizStrip s n γ R hγs
  have hhor_ηc_ν_iff : ∀ (X Y : Finset (ℕ × ℕ)), IsLegalRemoval γd X → IsLegalRemoval γd Y →
      (IsHorizStripOver (compDiag (removeDiag γd X) s (n + 1)) (dualStripDiag γd s q Y) ↔
        Y ⊆ X) :=
    @complement_horizStrip_iff s n γ R hγcol hγs hR_le_s
  -- Define the scalar `C'(X, Y)` coming from `eigenW_lastConst_of_branchLift`
  let dualPart (Y : Finset (ℕ × ℕ)) (hY : IsLegalRemoval γd Y) : Nat.Partition (s * (n + 1) + q) :=
    (dualStripDiag γd s q Y).toPartition (hdual_card Y hY)
  let C' (X Y : Finset (ℕ × ℕ)) : ℂ :=
    if hX : IsLegalRemoval γd X then
      if hY : IsLegalRemoval γd Y then
        if Y ⊆ X then
          (spechtChar (dualPart Y hY) 1 / (((s * (n + 1) +
            q).choose q : ℕ) : ℂ) / spechtChar μc 1) *
            ((sliceWeight ((dualStripDiag γd s q Y).cells \ (compDiag γd s q).cells)
              ((dualStripDiag γd s q Y).cells \ (compDiag (removeDiag γd X) s (n +
                1)).cells) : ℚ) : ℂ)
        else 0
      else 0
    else 0
  -- Key Lemma A: for any legal `Y ⊆ X`, `C' X Y * cohMatC q q Y Y = C' Y Y * cohMatC q q X Y`
  have hratio : ∀ (X Y : Finset (ℕ × ℕ)) (hX : IsLegalRemoval γd X) (hY : IsLegalRemoval γd Y),
      Y ⊆ X → C' X Y * ((cohMatC q q Y Y : ℚ) : ℂ) = C' Y Y * ((cohMatC q q X Y : ℚ) : ℂ) :=
    @dual_coherent_row_ratio s n γ μc R hγcol hγrow hγcard hγs hdual_card hhor_ηc_μc
  -- Key Lemma B: row sum of `C' X Y` over legal `Y ⊆ X` equals `1`!
  have hsum_C' : ∀ (X : Finset (ℕ × ℕ)) (hX : IsLegalRemoval γd X),
      ∑ Y ∈ X.powerset.filter (IsLegalRemoval γd), C' X Y = 1 :=
    @dual_coherent_row_sum s n γ μc R hγcol hγrow hμc hγcard hdual_card hηc_card hhor_ηc_μc
      hhor_ηc_ν_iff
  -- Key Lemma C: row sum of `cohMatC q q X Y` over legal `Y ⊆ X` equals `1`!
  have hsum_coh : ∀ (X : Finset (ℕ × ℕ)) (hX : IsLegalRemoval γd X),
      ∑ Y ∈ X.powerset.filter (IsLegalRemoval γd), ((cohMatC q q X Y : ℚ) : ℂ) = 1 :=
    @sum_cohMatC_of_legal_removal s n γ R hγcol hγrow
  -- Key Lemma D: Strong induction on `X.card` proves `C' X Y = cohMatC q q X Y` for all legal
  -- `X, Y`!
  have hC'_eq : ∀ m, ∀ (X : Finset (ℕ × ℕ)), X.card = m → IsLegalRemoval γd X →
      ∀ (Y : Finset (ℕ × ℕ)), IsLegalRemoval γd Y → C' X Y = ((cohMatC q q X Y : ℚ) : ℂ) :=
    @dual_coherent_coefficient_eq s n γ μc R hγcol hγrow hdual_card hratio hsum_C' hsum_coh
  -- Finally apply `eigenW_lastConst_of_branchLift` to `dualTN v`!
  let ηcR : Nat.Partition (s * (n + 1) - (s - R.card)) :=
    (compDiag (removeDiag γd R) s (n + 1)).toPartition (hηc_card R hR)
  have hηcR : YoungDiagram.ofPartition ηcR = compDiag (removeDiag γd R) s (n + 1) :=
    YoungDiagram.ofPartition_toPartition (hηc_card R hR)
  have hη_col : (YoungDiagram.ofPartition η).colLen 0 ≤ n + 1 := by
    rw [hη]
    have hle := (isHorizStripOver_removeDiag hR).1
    have h1 := (le_iff_rowLen_le _ _).1 hle (γd.colLen 0)
    rw [(YoungAux.rowLen_eq_zero_iff γd _).2 le_rfl] at h1
    have h2 : (removeDiag γd R).colLen 0 ≤ γd.colLen 0 :=
      by rw [← YoungAux.rowLen_eq_zero_iff]; omega
    omega
  have hηcR_col : (YoungDiagram.ofPartition ηcR).colLen 0 ≤ n + 1 := by
    rw [hηcR]; exact compDiag_colLen_le _ s (n + 1)
  have hdual_ηc := branchLift_mulVec_dualTN (Nat.sub_le s R.card) η hη_col ηcR (by rw [hηcR,
    hη]) v hvη
  have hdual_μc : centralProj (d := n + 2) μc *ᵥ dualTN v = dualTN v := by
    have hsum := congrArg (· *ᵥ dualTN v) (sum_centralProj (n := s * (n + 1)) (d := n + 2))
    rw [Matrix.one_mulVec, Matrix.sum_mulVec] at hsum
    conv_rhs => rw [← hsum]
    rw [Finset.sum_eq_single μc]
    · intro μ _ hμne
      rw [← hvγ]
      exact centralProj_mulVec_dualTN γ μ (fun h => hμne (ofPartition_injective
        (h.trans hμc.symm))) v
    · simp
  have heig := eigenW_lastConst_of_branchLift (Nat.sub_le (s * (n +
    1)) (s - R.card)) ηcR hηcR_col μc
    (by rw [hηcR, hμc]; exact hhor_ηc_μc R hR) νS (dualTN v) hdual_μc hdual_ηc
  rw [heig]
  congr 1
  rw [← hC'_eq R.card R rfl hR S hS]
  have hνS_eq : νS = dualPart S hS := ofPartition_injective (by rw [hνS]; simp [dualPart, q])
  subst hνS_eq
  have hcond_iff : (IsHorizStripOver (YoungDiagram.ofPartition ηcR) (YoungDiagram.ofPartition
    (dualPart S hS)) ∧
      YoungDiagram.ofPartition μc ≤ YoungDiagram.ofPartition (dualPart S hS)) ↔ S ⊆ R := by
    rw [hηcR, hμc, show YoungDiagram.ofPartition (dualPart S hS) = dualStripDiag γd s q S from
      YoungDiagram.ofPartition_toPartition _]
    exact ⟨fun h => (hhor_ηc_ν_iff R S hR hS).1 h.1,
      fun h => ⟨(hhor_ηc_ν_iff R S hR hS).2 h, (dualStripDiag_isHorizStripOver hγcard hγcol hγrow
        hS).1⟩⟩
  by_cases hSR : S ⊆ R
  · rw [ite_eq_left (hcond_iff.2 hSR)]
    simp only [C', hR, hS, hSR, ↓reduceDIte, ↓reduceIte, hηcR, hμc, q,
      show YoungDiagram.ofPartition (dualPart S hS) = dualStripDiag γd s q S from
        YoungDiagram.ofPartition_toPartition _]
  · rw [ite_eq_right (fun h => hSR (hcond_iff.1 h))]
    simp [C', hR, hS, hSR]

/-- Pointwise evaluation of `branchLift ht A` when `A` commutes with all `permTensorMat σ`:
nonzero iff `F` and `G` have the exact same `t`-element set of `< d` coordinates, in which case it
equals `A (F ∘ e) (G ∘ e)` for any enumeration `e : Fin t ≃ {x | (F x).1 < d}`. -/
private theorem branchLift_joinTail_last_eq_zero {t s k d : ℕ} (ht : t ≤ s) (hks : k ≤ s)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (fL : Fin (s - k) → Fin (d + 1)) (G : Fin s → Fin (d + 1))
    (hG : ¬ ∀ j : Fin k, G ⟨s - k + j.val, by omega⟩ = Fin.last d) :
    branchLift ht A (joinTail hks fL (fun _ => Fin.last d)) G = 0 := by
  unfold branchLift
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun π _ => ?_
  have hent : (permTensorMat (d := d + 1) π * liftCoh ht A * permTensorMat (d := d + 1) π⁻¹)
        (joinTail hks fL (fun _ => Fin.last d)) G =
      liftCoh ht A ((joinTail hks fL (fun _ => Fin.last d)) ∘ ⇑π) (G ∘ ⇑π) := by
    simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (G ∘ ⇑π)]
    · rw [ite_eq_left (_root_.funext fun x => by simp)]
    · intro H _ hH
      rw [ite_eq_right fun h => hH (by
        rw [h]
        exact _root_.funext fun x => by simp)]
    · simp
  rw [hent]
  by_contra hne
  have h1 : (∀ i : Fin t, ((joinTail hks fL (fun _ => Fin.last d)) (π (blockEquiv ht
    (Sum.inl i)))).val < d) ∧
      (∀ j : Fin (s - t), (joinTail hks fL (fun _ => Fin.last d)) (π (blockEquiv ht
        (Sum.inr j))) = Fin.last d) := by
    by_contra hnc; exact hne (liftCoh_eq_zero_of_not_embed ht A _ _ hnc)
  have h2 : (∀ i : Fin t, (G (π (blockEquiv ht (Sum.inl i)))).val < d) ∧
      (∀ j : Fin (s - t), G (π (blockEquiv ht (Sum.inr j))) = Fin.last d) := by
    by_contra hnc
    apply hne; unfold liftCoh; rw [Matrix.of_apply]; split_ifs with _ h2'
    · exact absurd h2' hnc
    · rfl
    · rfl
  apply hG; intro j
  set x : Fin s := ⟨s - k + j.val, by omega⟩
  have hFx : joinTail hks fL (fun _ => Fin.last d) x = Fin.last d := by
    rw [joinTail_apply_ge hks fL _ x (by simp [x])]
  cases hu : (blockEquiv ht).symm (π⁻¹ x) with
  | inl i =>
    have hpx : π (blockEquiv ht (Sum.inl i)) = x := by rw [← hu, Equiv.apply_symm_apply]; simp
    have hlt := h1.1 i; rw [hpx, hFx] at hlt; simp at hlt
  | inr j' =>
    have hpx : π (blockEquiv ht (Sum.inr j')) = x := by rw [← hu, Equiv.apply_symm_apply]; simp
    simpa [hpx] using h2.2 j'

open scoped Classical in
private theorem branchLift_restricted_permutation_term :
    ∀ {t : ℕ},
    ∀ {_s : ℕ},
    ∀ {_k : ℕ},
    ∀ {d : ℕ},
    ∀ (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ),
    ∀ {N : ℕ},
    ∀ (hN : t ≤ N),
    ∀ (F : Fin N → Fin (d + 1)),
    ∀ (G : Fin N → Fin (d + 1)),
    ∀ (_hA_inv : ∀ (σ : Perm (Fin t)) (a b : Fin t → Fin d), A (a ∘ ⇑σ) (b ∘ ⇑σ) = A a b),
    let SF : Finset (Fin N) := univ.filter fun x : Fin N => (F x).val < d
    let SG : Finset (Fin N) := univ.filter fun x : Fin N => (G x).val < d
    ∀ (hFG : SF = SG),
    ∀ (hcard : SF.card = t),
    let eF : Fin t ≃ {x : Fin N // (F x).val < d} :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hcard)).symm
    let val : ℂ := A (fun i => ⟨(F (eF i).val).val, (eF i).property⟩)
            (fun i => ⟨(G (eF i).val).val,
              (Finset.mem_filter.1 ((Finset.ext_iff.1 hFG (eF i).val).1
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, (eF i).property⟩))).2⟩)
    ∀ π : Perm (Fin N),
    liftCoh hN A (F ∘ ⇑π) (G ∘ ⇑π) =
      if (∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
         (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) = Fin.last d) then val else 0 := by
  classical
  intro t s k d A N hN F G hA_inv SF SG hFG hcard eF val π
  by_cases hcond : (∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
      (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) = Fin.last d)
  · rw [ite_eq_left hcond]
    have hcondG : (∀ i : Fin t, (G (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
        (∀ j : Fin (N - t), G (π (blockEquiv hN (Sum.inr j))) = Fin.last d) := by
      constructor
      · intro i
        exact (Finset.mem_filter.1 ((Finset.ext_iff.1 hFG _).1
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcond.1 i⟩))).2
      · intro j
        have hnotSF : π (blockEquiv hN (Sum.inr j)) ∉ SF := by
          simp only [SF, Finset.mem_filter, Finset.mem_univ, true_and, hcond.2 j]; simp
        have hnotSG : π (blockEquiv hN (Sum.inr j)) ∉ SG :=
          fun hm => hnotSF ((Finset.ext_iff.1 hFG _).2 hm)
        simp only [SG, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotSG
        exact Fin.ext (by have := (G (π (blockEquiv hN (Sum.inr j)))).isLt; simp; omega)
    unfold liftCoh; rw [Matrix.of_apply]
    dsimp only [Function.comp_apply]
    rw [dite_eq_left hcond, dite_eq_left hcondG]
    let σ : Perm (Fin t) := Equiv.ofBijective
      (fun i => eF.symm ⟨π (blockEquiv hN (Sum.inl i)), hcond.1 i⟩)
      ((Finite.injective_iff_bijective).1 fun i₁ i₂ heq =>
        Sum.inl.inj ((blockEquiv hN).injective (π.injective (congrArg Subtype.val
          (eF.symm.injective heq)))))
    have hσF : (fun i => (⟨(F (π (blockEquiv hN (Sum.inl i)))).val, hcond.1 i⟩ : Fin d)) =
        (fun i => ⟨(F (eF i).val).val, (eF i).property⟩) ∘ ⇑σ := by
      funext i; ext; simp [σ]
    have hσG : (fun i => (⟨(G (π (blockEquiv hN (Sum.inl i)))).val, hcondG.1 i⟩ : Fin d)) =
        (fun i => ⟨(G (eF i).val).val,
          (Finset.mem_filter.1 ((Finset.ext_iff.1 hFG (eF i).val).1
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, (eF i).property⟩))).2⟩) ∘ ⇑σ := by
      funext i; ext; simp [σ]
    rw [hσF, hσG, hA_inv σ]
  · rw [ite_eq_right hcond]
    exact liftCoh_eq_zero_of_not_embed hN A (F ∘ ⇑π) (G ∘ ⇑π) hcond

open scoped Classical in
private theorem branchLift_selected_permutation_iff :
    ∀ {t : ℕ},
    ∀ {_s : ℕ},
    ∀ {_k : ℕ},
    ∀ {d : ℕ},
    ∀ {N : ℕ},
    ∀ (hN : t ≤ N),
    ∀ (F : Fin N → Fin (d + 1)),
    let SF : Finset (Fin N) := univ.filter fun x : Fin N => (F x).val < d
    ∀ (hcard : #{x | ↑(F x) < d} = t),
    let eF : Fin t ≃ {x : Fin N // (F x).val < d} :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hcard)).symm
    let R : Finset (Fin N) := univ.filter fun x : Fin N => F x = Fin.last d
    ∀ (hdisj : Disjoint SF R),
    ∀ (hRcard : R.card = N - t),
    let eR : Fin (N - t) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
    let eLR : Fin t ⊕ Fin (N - t) ≃ Fin N :=
            Equiv.ofBijective (Sum.elim (fun i => (eF i).val) (fun j => (eR j).val)) <|
              (Fintype.bijective_iff_injective_and_card _).2 ⟨by
                rintro (i₁ | j₁) (i₂ | j₂) heq <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
                · exact congrArg Sum.inl (eF.injective (Subtype.ext heq))
                · exact absurd (Finset.disjoint_left.1 hdisj
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                        (eF i₁).property⟩) (heq ▸ (eR j₂).property)) id
                · exact absurd (Finset.disjoint_left.1 hdisj
                    (heq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _,
                        (eF i₂).property⟩) (eR j₁).property) id
                · exact congrArg Sum.inr (eR.injective (Subtype.ext heq)), by
                simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
    let π0 : Perm (Fin N) := (blockEquiv hN).symm.trans eLR
    ∀ π : Perm (Fin N),
    ((∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
     (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) = Fin.last d)) ↔
    ∃ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))), π = π0 * blockPerm hN σ τ := by
  classical
  intro t s k d N hN F SF hcard eF R hdisj hRcard eR eLR π0 π
  constructor
  · rintro ⟨h1, h2⟩
    have hmaps : ∀ i : Fin t, ∃ i' : Fin t,
        (π0⁻¹ * π) (blockEquiv hN (Sum.inl i)) = blockEquiv hN (Sum.inl i') := fun i => by
      let i' : Fin t := eF.symm ⟨π (blockEquiv hN (Sum.inl i)), h1 i⟩
      refine ⟨i', ?_⟩
      apply π0.injective
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, π0,
        Equiv.trans_apply, Equiv.symm_apply_apply,
        eLR, Equiv.ofBijective_apply, Sum.elim_inl, i']
    have hmapsR : ∀ j : Fin (N - t), ∃ j' : Fin (N - t),
        (π0⁻¹ * π) (blockEquiv hN (Sum.inr j)) = blockEquiv hN (Sum.inr j') := fun j => by
      have hm : π (blockEquiv hN (Sum.inr j)) ∈ R :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 j⟩
      let j' : Fin (N - t) := eR.symm ⟨π (blockEquiv hN (Sum.inr j)), hm⟩
      refine ⟨j', ?_⟩
      apply π0.injective
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, π0,
        Equiv.trans_apply, Equiv.symm_apply_apply,
        eLR, Equiv.ofBijective_apply, Sum.elim_inr, j']
    choose σf hσf using hmaps; choose τf hτf using hmapsR
    have hσinj : Function.Injective σf := fun i₁ i₂ heq =>
      Sum.inl.inj ((blockEquiv hN).injective ((π0⁻¹ * π).injective (by rw [hσf, hσf, heq])))
    have hτinj : Function.Injective τf := fun j₁ j₂ heq =>
      Sum.inr.inj ((blockEquiv hN).injective ((π0⁻¹ * π).injective (by rw [hτf, hτf, heq])))
    refine ⟨Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hσinj),
      Equiv.ofBijective τf (Finite.injective_iff_bijective.1 hτinj), ?_⟩
    refine Equiv.ext fun x => ?_; obtain ⟨u, rfl⟩ := (blockEquiv hN).surjective x
    cases u with
    | inl i =>
      have h3 := congrArg π0 (hσf i); simp only [Perm.mul_apply, Perm.inv_def,
        Equiv.apply_symm_apply] at h3
      rw [h3]; simp [blockPerm, Equiv.permCongr_apply]
    | inr j =>
      have h3 := congrArg π0 (hτf j); simp only [Perm.mul_apply, Perm.inv_def,
        Equiv.apply_symm_apply] at h3
      rw [h3]; simp [blockPerm, Equiv.permCongr_apply]
  · rintro ⟨σ, τ, rfl⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp only [Perm.mul_apply, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inl, π0, Equiv.trans_apply, eLR,
          Equiv.ofBijective_apply, Sum.elim_inl]
      exact (eF (σ i)).property
    · simp only [Perm.mul_apply, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inr, π0, Equiv.trans_apply, eLR,
          Equiv.ofBijective_apply, Sum.elim_inr]
      exact (Finset.mem_filter.1 (eR (τ j)).property).2

/-- Pointwise restriction of `branchLift ht A` to the `Fin.last d`-tail slice equals
`branchLift ht' A`. -/
private theorem filter_first_permutation_block {t N d : ℕ} (hN : t ≤ N)
    (F : Fin N → Fin (d + 1)) (π : Perm (Fin N))
    (h : (∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
      (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) = Fin.last d)) :
    (univ.filter fun x : Fin N => (F x).val < d) =
      (univ : Finset (Fin t)).image (fun i => π (blockEquiv hN (Sum.inl i))) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    cases hu : (blockEquiv hN).symm (π⁻¹ x) with
    | inl i => exact ⟨i, by rw [← hu, Equiv.apply_symm_apply]; simp⟩
    | inr j =>
      have hpx : π (blockEquiv hN (Sum.inr j)) = x := by
        rw [← hu, Equiv.apply_symm_apply]
        simp
      have := h.2 j; rw [hpx] at this; rw [this] at hx; simp at hx
  · rintro ⟨i, rfl⟩; exact h.1 i

private theorem filter_joinTail_last {s k d : ℕ} (hks : k ≤ s)
    (hL : Fin (s - k) → Fin (d + 1)) :
      (univ.filter fun x : Fin s => (joinTail hks hL (fun _ => Fin.last d) x).val < d) =
      (univ.filter fun i : Fin (s - k) => (hL i).val < d).image (Fin.castLE (Nat.sub_le s k)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    have hlt : x.val < s - k := by
      by_contra hge; push Not at hge
      rw [joinTail_apply_ge hks hL _ x hge] at hx; simp at hx
    refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
    rwa [joinTail_apply_lt hks hL _ x hlt] at hx
  · rintro ⟨i, hi, rfl⟩
    rw [joinTail_apply_lt hks hL _ (Fin.castLE _ i) i.isLt]; exact hi

private theorem branchLift_joinTail_last_eq {t s k d : ℕ} (ht' : t ≤ s - k) (hks : k ≤ s)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (hAcomm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A = A * permTensorMat (d := d) σ)
    (fL gL : Fin (s - k) → Fin (d + 1)) :
    branchLift (ht'.trans (Nat.sub_le s k)) A
        (joinTail hks fL (fun _ => Fin.last d)) (joinTail hks gL (fun _ => Fin.last d)) =
      branchLift ht' A fL gL := by
  have ht : t ≤ s := ht'.trans (Nat.sub_le s k)
  -- Helper: evaluate `branchLift hM A F G` explicitly when `A` commutes with `S_t`!
  have hval : ∀ {N : ℕ} (hN : t ≤ N) (F G : Fin N → Fin (d + 1)),
      branchLift hN A F G =
        if h : (univ.filter fun x : Fin N => (F x).val < d) =
          (univ.filter fun x : Fin N => (G x).val < d) ∧
               (univ.filter fun x : Fin N => (F x).val < d).card = t then
          let eF : Fin t ≃ {x : Fin N // (F x).val < d} :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact h.2)).symm
          A (fun i => ⟨(F (eF i).val).val, (eF i).property⟩)
            (fun i => ⟨(G (eF i).val).val,
              (Finset.mem_filter.1 ((Finset.ext_iff.1 h.1 (eF i).val).1
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, (eF i).property⟩))).2⟩)
        else 0 := by
    intro N hN F G
    have hA_inv : ∀ (σ : Perm (Fin t)) (a b : Fin t → Fin d), A (a ∘ ⇑σ) (b ∘ ⇑σ) = A a b :=
      fun σ a b => by
      have h1 := congrFun (congrFun (hAcomm σ) a) (b ∘ ⇑σ)
      rw [permTensorMat_mul_apply', mul_permTensorMat_apply'] at h1
      have hcomp : (b ∘ ⇑σ) ∘ ⇑σ⁻¹ = b := funext fun i => by simp
      rwa [hcomp] at h1
    have hent : ∀ π : Perm (Fin N),
        (permTensorMat (d := d + 1) π * liftCoh hN A * permTensorMat (d := d + 1) π⁻¹) F G =
        liftCoh hN A (F ∘ ⇑π) (G ∘ ⇑π) := fun π => by
      simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (G ∘ ⇑π)]
      · rw [ite_eq_left (_root_.funext fun x => by simp)]
      · intro H _ hH
        rw [ite_eq_right fun h => hH (by
          rw [h]
          exact _root_.funext fun x => by simp)]
      · simp
    unfold branchLift
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp_rw [hent]
    set SF : Finset (Fin N) := univ.filter fun x : Fin N => (F x).val < d
    set SG : Finset (Fin N) := univ.filter fun x : Fin N => (G x).val < d
    split_ifs with h
    · obtain ⟨hFG, hcard⟩ := h
      let eF : Fin t ≃ {x : Fin N // (F x).val < d} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hcard)).symm
      set val : ℂ := A (fun i => ⟨(F (eF i).val).val, (eF i).property⟩)
        (fun i => ⟨(G (eF i).val).val,
          (Finset.mem_filter.1 ((Finset.ext_iff.1 hFG (eF i).val).1
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, (eF i).property⟩))).2⟩)
      have hterm : ∀ π : Perm (Fin N),
          liftCoh hN A (F ∘ ⇑π) (G ∘ ⇑π) =
            if (∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
               (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) =
                 Fin.last d) then val else 0 :=
        @branchLift_restricted_permutation_term t s k d A N hN F G hA_inv hFG hcard
      simp_rw [hterm]
      -- Count permutations satisfying `hcond`: exactly `t! * (N - t)!`
      set R : Finset (Fin N) := univ.filter fun x : Fin N => F x = Fin.last d
      have hdisj : Disjoint SF R := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have h1 := (Finset.mem_filter.1 hx1).2
        rw [(Finset.mem_filter.1 hx2).2] at h1; simp at h1
      have hunion : SF ∪ R = Finset.univ := by
        ext x; simp only [SF, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        by_cases hx : (F x).val < d
        · exact Or.inl hx
        · exact Or.inr (Fin.ext (by have := (F x).isLt; simp; omega))
      have hRcard : R.card = N - t := by
        have h1 := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, hcard] at h1; omega
      let eR : Fin (N - t) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
      let eLR : Fin t ⊕ Fin (N - t) ≃ Fin N :=
        Equiv.ofBijective (Sum.elim (fun i => (eF i).val) (fun j => (eR j).val)) <|
          (Fintype.bijective_iff_injective_and_card _).2 ⟨by
            rintro (i₁ | j₁) (i₂ | j₂) heq <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
            · exact congrArg Sum.inl (eF.injective (Subtype.ext heq))
            · exact absurd (Finset.disjoint_left.1 hdisj (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                (eF i₁).property⟩) (heq ▸ (eR j₂).property)) id
            · exact absurd (Finset.disjoint_left.1 hdisj
                (heq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _,
                    (eF i₂).property⟩) (eR j₁).property) id
            · exact congrArg Sum.inr (eR.injective (Subtype.ext heq)), by
            simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
      let π0 : Perm (Fin N) := (blockEquiv hN).symm.trans eLR
      have hcond_iff : ∀ π : Perm (Fin N),
          ((∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
           (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) = Fin.last d)) ↔
          ∃ (σ : Perm (Fin t)) (τ : Perm (Fin (N - t))), π = π0 * blockPerm hN σ τ :=
        @branchLift_selected_permutation_iff t s k d N hN F hcard hdisj hRcard
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (univ.filter fun π : Perm (Fin N) =>
            (∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
            (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) = Fin.last d)).card =
          t.factorial * (N - t).factorial := by
        have himg : (univ.filter fun π : Perm (Fin N) =>
              (∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
              (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) = Fin.last d)) =
            (univ : Finset (Perm (Fin t) × Perm (Fin (N - t)))).image (fun p => π0 *
              blockPerm hN p.1 p.2) := by
          ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.exists]
          rw [hcond_iff]; exact ⟨fun ⟨σ, τ, h⟩ => ⟨σ, τ, h.symm⟩, fun ⟨σ, τ, h⟩ => ⟨σ, τ, h.symm⟩⟩
        rw [himg, Finset.card_image_of_injective _ (fun p₁ p₂ heq => by
          have := mul_left_cancel heq; exact blockPerm_pair_injective hN this),
          Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
            Fintype.card_fin, Fintype.card_fin]
      rw [hcnt, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (mul_ne_zero
        (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero _))), one_mul]
    · rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun π _ => ?_
      by_contra hne
      have h1 : (∀ i : Fin t, (F (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
          (∀ j : Fin (N - t), F (π (blockEquiv hN (Sum.inr j))) = Fin.last d) := by
        by_contra hnc; exact hne (liftCoh_eq_zero_of_not_embed hN A _ _ hnc)
      have h2 : (∀ i : Fin t, (G (π (blockEquiv hN (Sum.inl i)))).val < d) ∧
          (∀ j : Fin (N - t), G (π (blockEquiv hN (Sum.inr j))) = Fin.last d) := by
        by_contra hnc; apply hne; unfold liftCoh; rw [Matrix.of_apply]; split_ifs with _ h2'
        · exact absurd h2' hnc
        · rfl
        · rfl
      apply h
      have hSF_eq := filter_first_permutation_block hN F π h1
      have hSG_eq := filter_first_permutation_block hN G π h2
      refine ⟨hSF_eq.trans hSG_eq.symm, ?_⟩
      rw [hSF_eq, Finset.card_image_of_injective _ (fun _ _ heq => Sum.inl.inj
        ((blockEquiv hN).injective (π.injective heq))),
        Finset.card_univ, Fintype.card_fin]
  -- Compare `hval` on `joinTail hks fL last` and `fL`: their `< d` sets are in canonical
  -- bijection via `Fin.castLE`!
  rw [hval ht, hval ht']
  let F := joinTail hks fL (fun _ => Fin.last d)
  let G := joinTail hks gL (fun _ => Fin.last d)
  have himg (hL : Fin (s - k) → Fin (d + 1)) := filter_joinTail_last hks hL
  have hiff : ((univ.filter fun x : Fin s => (F x).val < d) =
    (univ.filter fun x : Fin s => (G x).val < d) ∧
        (univ.filter fun x : Fin s => (F x).val < d).card = t) ↔
      ((univ.filter fun i : Fin (s - k) => (fL i).val < d) =
        (univ.filter fun i : Fin (s - k) => (gL i).val < d) ∧
        (univ.filter fun i : Fin (s - k) => (fL i).val < d).card = t) := by
    simp only [F, G, himg]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · ext i; have := Finset.ext_iff.1 h1 (Fin.castLE (Nat.sub_le s k) i)
        simpa [Finset.mem_image, Fin.castLE_injective (Nat.sub_le s k) |>.eq_iff] using this
      · rwa [Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.sub_le s k))] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1], ?_⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.sub_le s k))]; exact h2
  split_ifs with h1 h2 h2
  · -- The two enumerations differ by a permutation, and `A` is invariant under it.
    have hA_inv : ∀ (σ : Perm (Fin t)) (a b : Fin t → Fin d), A (a ∘ ⇑σ) (b ∘ ⇑σ) = A a b :=
      fun σ a b => by
      have h := congrFun (congrFun (hAcomm σ) a) (b ∘ ⇑σ)
      rw [permTensorMat_mul_apply', mul_permTensorMat_apply'] at h
      rwa [show (b ∘ ⇑σ) ∘ ⇑σ⁻¹ = b from funext fun i => by simp] at h
    dsimp only
    let eF : Fin t ≃ {x : Fin s // (F x).val < d} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact h1.2)).symm
    let efL : Fin t ≃ {i : Fin (s - k) // (fL i).val < d} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact h2.2)).symm
    let eCast : {i : Fin (s - k) // (fL i).val < d} ≃ {x : Fin s // (F x).val < d} :=
      Equiv.ofBijective (fun i => ⟨Fin.castLE (Nat.sub_le s k) i.val, by
        simp only [F]; rw [joinTail_apply_lt hks fL _ (Fin.castLE _ i.val) i.val.isLt]; exact
            i.property⟩)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h =>
          Subtype.ext (Fin.castLE_injective (Nat.sub_le s k) (congrArg Subtype.val h)), by
          rw [Fintype.card_subtype, Fintype.card_subtype, h1.2, h2.2]⟩)
    let σ : Perm (Fin t) := eF.trans (eCast.symm.trans efL.symm)
    have heF : ∀ i : Fin t, (eF i).val = Fin.castLE (Nat.sub_le s k) (efL (σ i)).val := fun i => by
      have h1' : efL (σ i) = eCast.symm (eF i) := by simp [σ]
      rw [h1']
      exact (congrArg Subtype.val (eCast.apply_symm_apply (eF i))).symm
    have h1F : (fun i => (⟨(F (eF i).val).val, (eF i).property⟩ : Fin d)) =
        (fun i => (⟨(fL (efL i).val).val, (efL i).property⟩ : Fin d)) ∘ ⇑σ := by
      funext i; ext; dsimp only [Function.comp_apply]
      rw [heF i]; dsimp only [F]
      rw [joinTail_apply_lt hks fL _ (Fin.castLE _ _) (efL (σ i)).val.isLt]; rfl
    have h1G : (fun i => (⟨(G (eF i).val).val,
            (Finset.mem_filter.1 ((Finset.ext_iff.1 h1.1 (eF i).val).1
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, (eF i).property⟩))).2⟩ : Fin d)) =
        (fun i => (⟨(gL (efL i).val).val,
            (Finset.mem_filter.1 ((Finset.ext_iff.1 h2.1 (efL i).val).1
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, (efL i).property⟩))).2⟩ : Fin d)) ∘ ⇑σ := by
      funext i; ext; dsimp only [Function.comp_apply]
      rw [heF i]; dsimp only [G]
      rw [joinTail_apply_lt hks gL _ (Fin.castLE _ _) (efL (σ i)).val.isLt]; rfl
    change A (fun i => (⟨(F (eF i).val).val, (eF i).property⟩ : Fin d)) _ =
        A (fun i => (⟨(fL (efL i).val).val,
      (efL i).property⟩ : Fin d)) _
    rw [h1F, h1G, hA_inv σ]
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

/-- Evaluating the last `k` slots at `Fin.last d` preserves the `branchLift` isotypic space. -/
private theorem branchLift_evalLast {t s k d : ℕ} (ht' : t ≤ s - k) (hks : k ≤ s)
    (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (hAcomm : ∀ σ : Perm (Fin t), permTensorMat (d := d) σ * A = A * permTensorMat (d := d) σ)
    (v : (Fin s → Fin (d + 1)) → ℂ)
    (hv : branchLift (ht'.trans (Nat.sub_le s k)) A *ᵥ v = v) :
    branchLift ht' A *ᵥ (fun fL => v (joinTail hks fL (fun _ => Fin.last d))) =
      fun fL => v (joinTail hks fL (fun _ => Fin.last d)) := by
  funext fL
  have h1 := congrFun hv (joinTail hks fL (fun _ => Fin.last d))
  conv_rhs => rw [← h1]
  simp only [Matrix.mulVec, dotProduct]
  let e : (Fin (s - k) → Fin (d + 1)) × (Fin k → Fin (d + 1)) ≃ (Fin s → Fin (d + 1)) :=
    { toFun := fun p => joinTail hks p.1 p.2
      invFun := fun G => (fun i => G ⟨i.val, by omega⟩, fun j => G ⟨s - k + j.val, by omega⟩)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => joinTail_apply_lt hks a b ⟨i.val, by omega⟩ i.isLt)
        (funext fun j => by
          have := joinTail_apply_ge hks a b ⟨s - k + j.val, by omega⟩ (by simp)
          simpa using this)
      right_inv := fun G => funext fun x => by
        dsimp only
        by_cases hx : x.val < s - k
        · rw [joinTail_apply_lt hks _ _ x hx]
        · have := joinTail_apply_ge hks (fun i : Fin (s - k) => G ⟨i.val, by omega⟩)
            (fun j : Fin k => G ⟨s - k + j.val, by omega⟩) x (not_lt.1 hx)
          rw [this]; congr 1; ext; dsimp; omega }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun gL _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin k => Fin.last d)]
  · simp only [e, Equiv.coe_fn_mk, branchLift_joinTail_last_eq ht' hks A hAcomm]
  · intro c _ hc
    have hnot : ¬ ∀ j : Fin k, joinTail hks gL c ⟨s - k + j.val, by omega⟩ = Fin.last d := by
      intro hall; apply hc; funext j
      have := hall j
      rw [joinTail_apply_ge hks gL c ⟨s - k + j.val, by omega⟩ (by simp)] at this
      simpa using this
    rw [show e (gL, c) = joinTail hks gL c from rfl,
      branchLift_joinTail_last_eq_zero (ht'.trans (Nat.sub_le s k)) hks A fL _ hnot, zero_mul]
  · simp

open scoped Classical in
/-- `oldStripFactor μ ν x` product over `R \ J` matches `(if IsHorizStripOver η ν then
sliceWeight (ν \ μ) (ν \ η) else 0)`. -/
private theorem prod_oldStripFactor_eq_sliceWeight {η μ ν : YoungDiagram}
    (hημ : IsHorizStripOver η μ) (hμν : IsHorizStripOver μ ν) :
    ∏ x ∈ μ.cells \ η.cells, oldStripFactor μ ν x =
      if IsHorizStripOver η ν then sliceWeight (ν.cells \ μ.cells) (ν.cells \ η.cells) else 0 := by
  have hη_le_ν : η ≤ ν := hημ.1.trans hμν.1
  have hsd_split : ν.cells \ η.cells = (ν.cells \ μ.cells) ∪ (μ.cells \ η.cells) := by
    ext c; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hcν, hcη⟩
      by_cases hcμ : c ∈ μ.cells
      · exact Or.inr ⟨hcμ, hcη⟩
      · exact Or.inl ⟨hcν, hcμ⟩
    · rintro (⟨hcν, hcμ⟩ | ⟨hcμ, hcη⟩)
      · exact ⟨hcν, fun h => hcμ (YoungDiagram.cells_subset_iff.2 hημ.1 h)⟩
      · exact ⟨YoungDiagram.cells_subset_iff.2 hμν.1 hcμ, hcη⟩
  have hdisj : Disjoint (ν.cells \ μ.cells) (μ.cells \ η.cells) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
  by_cases hhor : IsHorizStripOver η ν
  · rw [ite_eq_left hhor]
    have hno_col : ∀ x ∈ μ.cells \ η.cells, ¬ ∃ y ∈ ν.cells \ μ.cells, y.2 = x.2 := by
      rintro x hx ⟨y, hy, hcol⟩
      have hx_νη : x ∈ ν.cells \ η.cells := hsd_split.symm ▸ Finset.mem_union_right _ hx
      have hy_νη : y ∈ ν.cells \ η.cells := hsd_split.symm ▸ Finset.mem_union_left _ hy
      have heq := hhor.2 x hx_νη y hy_νη hcol.symm
      exact (Finset.mem_sdiff.1 hy).2 (heq ▸ (Finset.mem_sdiff.1 hx).1)
    unfold sliceWeight
    rw [hsd_split, Finset.union_sdiff_cancel_left hdisj, Finset.prod_comm]
    refine Finset.prod_congr rfl fun x hx => by rw [oldStripFactor, ite_eq_right (hno_col x hx)]
  · rw [ite_eq_right hhor]
    have hex : ∃ x ∈ μ.cells \ η.cells, ∃ y ∈ ν.cells \ μ.cells, y.2 = x.2 := by
      by_contra hnone; push Not at hnone
      apply hhor
      refine ⟨hη_le_ν, fun a ha b hb hcol => ?_⟩
      rw [hsd_split, Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hμν.2 a ha b hb hcol
      · exact absurd hcol (hnone b hb a ha)
      · exact absurd hcol.symm (hnone a ha b hb)
      · exact hημ.2 a ha b hb hcol
    obtain ⟨x, hx, y, hy, hcol⟩ := hex
    exact Finset.prod_eq_zero hx (by rw [oldStripFactor, ite_eq_left ⟨y, hy, hcol⟩])

private theorem centralProj_joinTail_eq_insLastMat_aux {a b s d : ℕ} (hs : a + b = s)
    (γ : Nat.Partition s) (γ' : Nat.Partition (a + b))
    (hγ : YoungDiagram.ofPartition γ' = YoungDiagram.ofPartition γ)
    (fL gL : Fin a → Fin (d + 1))
    (F G : Fin s → Fin (d + 1))
    (hF : ∀ i : Fin (a + b), F ⟨i.val,
        hs ▸ i.isLt⟩ = Fin.addCases fL (fun _ : Fin b => Fin.last d) i)
    (hG : ∀ i : Fin (a + b), G ⟨i.val,
        hs ▸ i.isLt⟩ = Fin.addCases gL (fun _ : Fin b => Fin.last d) i) :
    centralProj (d := d + 1) γ F G = insLastMat (N := a) (p := b) (d := d) γ' fL gL := by
  subst hs
  have hγeq : γ' = γ := ofPartition_injective hγ
  subst hγeq
  have hF' : F = Fin.addCases fL (fun _ : Fin b => Fin.last d) := funext hF
  have hG' : G = Fin.addCases gL (fun _ : Fin b => Fin.last d) := funext hG
  rw [hF', hG']; rfl

private theorem centralProj_joinTail_eq_insLastMat {s k d : ℕ} (hks : k ≤ s)
    (γ : Nat.Partition s) (γ' : Nat.Partition ((s - k) + k))
    (hγ : YoungDiagram.ofPartition γ' = YoungDiagram.ofPartition γ)
    (fL gL : Fin (s - k) → Fin (d + 1)) :
    centralProj (d := d + 1) γ
        (joinTail hks fL (fun _ => Fin.last d)) (joinTail hks gL (fun _ => Fin.last d)) =
      insLastMat (N := s - k) (p := k) (d := d) γ' fL gL := by
  refine centralProj_joinTail_eq_insLastMat_aux (Nat.sub_add_cancel hks) γ γ' hγ fL gL _ _ ?_ ?_
  · intro i
    by_cases hi : i.val < s - k
    · have hL : joinTail hks fL (fun _ => Fin.last d) ⟨i.val, by omega⟩ = fL ⟨i.val, hi⟩ :=
        joinTail_apply_lt hks fL _ ⟨i.val, by omega⟩ hi
      have hR : Fin.addCases fL (fun _ : Fin k => Fin.last d) i = fL ⟨i.val, hi⟩ := by
        have : i = Fin.castAdd k ⟨i.val, hi⟩ := Fin.ext rfl
        conv_lhs => rw [this, Fin.addCases_left]
      rw [hL, hR]
    · have hge : s - k ≤ i.val := not_lt.1 hi
      have hL : joinTail hks fL (fun _ => Fin.last d) ⟨i.val, by omega⟩ = Fin.last d :=
        joinTail_apply_ge hks fL _ ⟨i.val, by omega⟩ hge
      have hR : Fin.addCases fL (fun _ : Fin k => Fin.last d) i = Fin.last d := by
        have : i = Fin.natAdd (s - k) ⟨i.val - (s - k), by omega⟩ := Fin.ext (by simp; omega)
        rw [this, Fin.addCases_right]
      rw [hL, hR]
  · intro i
    by_cases hi : i.val < s - k
    · have hL : joinTail hks gL (fun _ => Fin.last d) ⟨i.val, by omega⟩ = gL ⟨i.val, hi⟩ :=
        joinTail_apply_lt hks gL _ ⟨i.val, by omega⟩ hi
      have hR : Fin.addCases gL (fun _ : Fin k => Fin.last d) i = gL ⟨i.val, hi⟩ := by
        have : i = Fin.castAdd k ⟨i.val, hi⟩ := Fin.ext rfl
        conv_lhs => rw [this, Fin.addCases_left]
      rw [hL, hR]
    · have hge : s - k ≤ i.val := not_lt.1 hi
      have hL : joinTail hks gL (fun _ => Fin.last d) ⟨i.val, by omega⟩ = Fin.last d :=
        joinTail_apply_ge hks gL _ ⟨i.val, by omega⟩ hge
      have hR : Fin.addCases gL (fun _ : Fin k => Fin.last d) i = Fin.last d := by
        have : i = Fin.natAdd (s - k) ⟨i.val - (s - k), by omega⟩ := Fin.ext (by simp; omega)
        rw [this, Fin.addCases_right]
      rw [hL, hR]

open scoped Classical ComplexOrder in
private theorem contractK_on_pure_tensor :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {k : ℕ},
    ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ n + 2),
    ∀ (γ : Nat.Partition s),
    ∀ (J : Finset (ℕ × ℕ)),
    ∀ (_hJk : J.card = k),
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
          1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let wy : (Fin (n + 2) → Fin (n + 2)) → ℂ := Pi.single (fun _ : Fin (n + 2) => Fin.last (n +
          1)) 1
    let wy' : (Fin (n + 2 - k) → Fin (n + 2)) → ℂ := Pi.single (fun _ => Fin.last (n + 1)) 1
    let uOf (σ : Perm (Fin s)) (F : Fin s → Fin (n + 2)) : (Fin (s - k) → Fin (n + 2)) → ℂ :=
        fun fL => (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) (joinTail hks fL
          (fun _ => Fin.last (n + 1)))
    ∀ (σ : Perm (Fin s)),
    ∀ (F : Fin s → Fin (n + 2)),
    ∀ (fL : Fin (s - k) → Fin (n + 2)),
    ∀ (gR : Fin (n + 2 - k) → Fin (n + 2)),
    contractK k hks hkq (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL gR =
      uOf σ F fL * wy' gR := by
  classical
  intro s n k hks hkq γ J hJk R η A_R wy wy' uOf σ F fL gR
  unfold contractK
  rw [Finset.sum_eq_single (fun _ : Fin k => Fin.last (n + 1))]
  · simp only [uOf, wy, wy', Pi.single_apply]
    have hiff : joinHead hkq (fun _ : Fin k => Fin.last (n + 1)) gR = (fun _ : Fin (n +
      2) => Fin.last (n + 1)) ↔
        gR = (fun _ : Fin (n + 2 - k) => Fin.last (n + 1)) := by
      constructor
      · intro h; funext j
        have := congrFun h ⟨k + j.val, by omega⟩
        have hge := joinHead_apply_ge hkq (fun _ : Fin k => Fin.last (n + 1)) gR ⟨k + j.val,
          by omega⟩ (by simp)
        rw [hge] at this; simpa using this
      · intro h; subst h; funext j
        by_cases hj : j.val < k
        · rw [joinHead_apply_lt hkq _ _ j hj]
        · rw [joinHead_apply_ge hkq _ _ j (not_lt.1 hj)]
    simp only [hiff]; split_ifs <;> simp
  · intro d _ hd
    have hne : joinHead hkq d gR ≠ fun _ : Fin (n + 2) => Fin.last (n + 1) := by
      intro h; apply hd; funext i
      have := congrFun h ⟨i.val, by omega⟩
      rwa [joinHead_apply_lt hkq d gR ⟨i.val, by omega⟩ i.isLt] at this
    simp [wy, hne]
  · simp

open scoped Classical ComplexOrder in
private theorem marked_branch_character_sum :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {k : ℕ},
    ∀ (hks : k ≤ s),
    ∀ (γ : Nat.Partition s),
    ∀ (J : Finset (ℕ × ℕ)),
    ∀ (_hJk : J.card = k),
    ∀ (μJ : Nat.Partition (s - k)),
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
          1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let γd := YoungDiagram.ofPartition γ
    let t := s - R.card
    ∀ (ht : t ≤ s),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    ∀ (_hCη_comm : ∀ σ : Perm (Fin t), permTensorMat (d := n + 1) σ * Cη = Cη *
        permTensorMat (d := n + 1) σ),
    let uOf (σ : Perm (Fin s)) (F : Fin s → Fin (n + 2)) : (Fin (s - k) → Fin (n + 2)) → ℂ :=
        fun fL => (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) (joinTail hks fL
          (fun _ => Fin.last (n + 1)))
    ∀ (_hAR_perm : ∀ σ : Perm (Fin s), permTensorMat (d := n + 2) σ * A_R = A_R *
        permTensorMat (d := n + 2) σ),
    ∀ (_hPη_H : Pηᴴ = Pη),
    ∀ (_hAR_idem : A_R * A_R = A_R),
    ∀ (_hAR_H : A_Rᴴ = A_R),
    ∀ (ht' : t ≤ s - k),
    let γ' : Nat.Partition ((s - k) + k) :=
            γd.toPartition (by rw [YoungDiagram.card_ofPartition, Nat.sub_add_cancel hks])
    ∀ (_hγ' : YoungDiagram.ofPartition γ' = γd),
    ∀ σ : Perm (Fin s),
    ∑ F : Fin s → Fin (n + 2),
      star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
        2) μJ *ᵥ uOf σ F) =
    Matrix.trace (centralProj (d := n + 2) μJ * insLastMat (N := s - k) (p := k) (d := n +
      1) γ' *
      branchLift (d := n + 1) ht' Cη) := by
  classical
  intro s n k hks γ J hJk μJ R η A_R γd t ht Cη Pη hCη_comm uOf hAR_perm hPη_H hAR_idem hAR_H ht'
    γ' hγ'
    σ
  -- Reindex `F ↦ F ∘ σ⁻¹` (using `permTensorMat σ * A_R = A_R * permTensorMat σ`)
  have hreindex : ∑ F : Fin s → Fin (n + 2),
        star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
          2) μJ *ᵥ uOf σ F) =
      ∑ F : Fin s → Fin (n + 2),
        star (centralProj (d := n + 2) μJ *ᵥ uOf 1 F) ⬝ᵥ (centralProj (d := n +
          2) μJ *ᵥ uOf 1 F) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun F => ?_
    have hu_eq : uOf σ F = uOf 1 (F ∘ ⇑σ⁻¹) := by
      funext fL
      simp only [uOf, permTensorMat_one, Matrix.mulVec_mulVec, hAR_perm σ]
      rw [← Matrix.mulVec_mulVec, Matrix.one_mul]
      have hp : permTensorMat (d := n + 2) σ *ᵥ Pi.single F (1 : ℂ) =
        Pi.single (F ∘ ⇑σ⁻¹) 1 := by
        funext H
        simp only [Matrix.mulVec, dotProduct, permTensorMat_apply, ite_mul, one_mul, zero_mul,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hiff : H ∘ ⇑σ = F ↔ H = F ∘ ⇑σ⁻¹ := by
          constructor
          · intro h; funext x; have := congrFun h (σ⁻¹ x); simpa using this
          · intro h; funext x; rw [h]; simp
        simp only [hiff]
      rw [hp]
    rw [hu_eq]; rfl
  rw [hreindex]
  -- Compute `∑ F, ‖CμJ *ᵥ uOf 1 F‖² = trace (CμJ * insLastMat γ' * branchLift ht' Cη)`
  set CμJ := centralProj (d := n + 2) μJ
  have hu1_val : ∀ F fL, uOf 1 F fL = A_R (joinTail hks fL (fun _ => Fin.last (n +
    1))) F := fun F fL => by
    simp only [uOf, permTensorMat_one, Matrix.one_mulVec]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hstep1 : ∀ F,
      star (CμJ *ᵥ uOf 1 F) ⬝ᵥ (CμJ *ᵥ uOf 1 F) =
        ∑ fL, ∑ gL, CμJ fL gL * (A_R (joinTail hks gL (fun _ => Fin.last (n + 1))) F *
          A_Rᴴ F (joinTail hks fL (fun _ => Fin.last (n + 1)))) := fun F => by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec,
      show CμJᴴ = CμJ from centralProj_conjTranspose μJ,
      show CμJ * CμJ = CμJ from centralProj_mul_self μJ]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fL _ => Finset.sum_congr rfl fun gL _ => ?_
    rw [hu1_val F fL, hu1_val F gL]
    simp only [Matrix.conjTranspose_apply]
    ring
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  have hswap : ∀ fL, ∑ F, ∑ gL, CμJ fL gL * (A_R (joinTail hks gL (fun _ => Fin.last (n +
    1))) F *
        A_Rᴴ F (joinTail hks fL (fun _ => Fin.last (n + 1)))) =
      ∑ gL, CμJ fL gL * A_R (joinTail hks gL (fun _ => Fin.last (n + 1)))
        (joinTail hks fL (fun _ => Fin.last (n + 1))) := fun fL => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun gL _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    change (A_R * A_Rᴴ) (joinTail hks gL (fun _ => Fin.last (n + 1)))
      (joinTail hks fL (fun _ => Fin.last (n + 1))) = _
    rw [hAR_H, hAR_idem]
  simp_rw [hswap]
  let e : (Fin (s - k) → Fin (n + 2)) × (Fin k → Fin (n + 2)) ≃ (Fin s → Fin (n + 2)) :=
    { toFun := fun p => joinTail hks p.1 p.2
      invFun := fun G => (fun i => G ⟨i.val, by omega⟩, fun j => G ⟨s - k + j.val, by omega⟩)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => joinTail_apply_lt hks a b ⟨i.val, by omega⟩ i.isLt)
        (funext fun j => by
          have := joinTail_apply_ge hks a b ⟨s - k + j.val, by omega⟩ (by simp)
          simpa using this)
      right_inv := fun G => funext fun x => by
        dsimp only
        by_cases hx : x.val < s - k
        · rw [joinTail_apply_lt hks _ _ x hx]
        · have := joinTail_apply_ge hks (fun i : Fin (s - k) => G ⟨i.val, by omega⟩)
            (fun j : Fin k => G ⟨s - k + j.val, by omega⟩) x (not_lt.1 hx)
          rw [this]; congr 1; ext; dsimp; omega }
  have hAR_ent : ∀ gL fL,
      A_R (joinTail hks gL (fun _ => Fin.last (n +
        1))) (joinTail hks fL (fun _ => Fin.last (n + 1))) =
        (insLastMat (N := s - k) (p := k) (d := n + 1) γ' * branchLift (d := n +
          1) ht' Cη) gL fL := by
    intro gL fL
    change (centralProj (d := n + 2) γ * Pη)
      (joinTail hks gL (fun _ => Fin.last (n + 1))) (joinTail hks fL (fun _ => Fin.last
        (n + 1))) = _
    rw [Matrix.mul_apply]
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun hL _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin k => Fin.last (n + 1))]
    · simp only [e, Equiv.coe_fn_mk]
      rw [centralProj_joinTail_eq_insLastMat hks γ γ' hγ' gL hL,
        show Pη = branchLift (d := n + 1) ht Cη from rfl,
        branchLift_joinTail_last_eq ht' hks Cη hCη_comm hL fL]
    · intro c _ hc
      have hnot : ¬ ∀ j : Fin k, joinTail hks hL c ⟨s - k + j.val, by omega⟩ = Fin.last (n +
        1) := by
        intro hall; apply hc; funext j
        have := hall j
        rw [joinTail_apply_ge hks hL c ⟨s - k + j.val, by omega⟩ (by simp)] at this
        simpa using this
      have hP0 : Pη (joinTail hks hL c) (joinTail hks fL (fun _ => Fin.last (n + 1))) =
        0 := by
        have h1 : Pη (joinTail hks hL c) (joinTail hks fL (fun _ => Fin.last (n + 1))) =
            star (Pηᴴ (joinTail hks fL (fun _ => Fin.last (n + 1))) (joinTail hks hL c)) := by
          simp [Matrix.conjTranspose_apply]
        rw [h1, hPη_H]
        have h2 := branchLift_joinTail_last_eq_zero ht hks Cη fL (joinTail hks hL c) hnot
        rw [show Pη = branchLift (d := n + 1) ht Cη from rfl, h2, star_zero]
      simp only [e, Equiv.coe_fn_mk]
      rw [hP0, mul_zero]
    · simp
  simp_rw [hAR_ent]
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

open scoped Classical ComplexOrder in
private theorem marked_branch_is_hermitian :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let t := s - R.card
    ∀ (ht : t ≤ s),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    Pηᴴ = Pη := by
  classical
  intro s n R η t ht Cη Pη
  simp only [Pη, branchLift, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul, permTensorMat_conjTranspose, inv_inv, star_inv₀, star_natCast]
  congr 1; refine Finset.sum_congr rfl fun π _ => ?_
  have hlc : (liftCoh ht Cη)ᴴ = liftCoh ht Cη := by
    ext F G; simp only [Matrix.conjTranspose_apply, liftCoh, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · exact congrFun (congrFun (centralProj_conjTranspose (d := n + 1) η) _) _
    · simp
    · simp
    · simp
  simp only [hlc, Matrix.mul_assoc]

open scoped Classical ComplexOrder in
private theorem marked_branch_norm_eq :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {k : ℕ},
    ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ n + 2),
    ∀ (γ : Nat.Partition s),
    ∀ (μJ : Nat.Partition (s - k)),
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
          1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let wy : (Fin (n + 2) → Fin (n + 2)) → ℂ := Pi.single (fun _ : Fin (n + 2) => Fin.last (n +
          1)) 1
    let wy' : (Fin (n + 2 - k) → Fin (n + 2)) → ℂ := Pi.single (fun _ => Fin.last (n + 1)) 1
    let uOf (σ : Perm (Fin s)) (F : Fin s → Fin (n + 2)) : (Fin (s - k) → Fin (n + 2)) → ℂ :=
        fun fL => (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) (joinTail hks fL
          (fun _ => Fin.last (n + 1)))
    ∀ (_hμJ_uOf : ∀ σ F fL gR,
          (centralProj (d := n + 2) μJ *ᵥ (fun fL' => contractK k hks hkq
              (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL =
            (centralProj (d := n + 2) μJ *ᵥ uOf σ F) fL * wy' gR),
    ∀ F, markedNormSq k hks hkq μJ (A_R *ᵥ Pi.single F 1) wy =
    (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
      star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
        2) μJ *ᵥ uOf σ F) := by
  classical
  intro s n k hks hkq γ μJ R η A_R wy wy' uOf hμJ_uOf F
  rw [markedNormSq_eq_markedPtQuad_one]
  unfold markedPtQuad
  congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ptQuad_one]
  simp_rw [hμJ_uOf]
  have hwy'_norm : ∑ gR : Fin (n + 2 - k) → Fin (n + 2), star (wy' gR) * wy' gR = 1 := by
    rw [Finset.sum_eq_single (fun _ => Fin.last (n + 1))]
    · simp [wy']
    · intro g _ hne; simp [wy', hne]
    · simp
  simp only [star_mul', dotProduct, Pi.star_apply]
  calc ∑ fL, ∑ gR, star ((centralProj μJ *ᵥ uOf σ F) fL) * star (wy' gR) *
          ((centralProj μJ *ᵥ uOf σ F) fL * wy' gR)
      = ∑ fL, (star ((centralProj μJ *ᵥ uOf σ F) fL) * (centralProj μJ *ᵥ uOf σ F) fL) *
          ∑ gR, star (wy' gR) * wy' gR := Finset.sum_congr rfl fun fL _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun gR _ => by ring
    _ = _ := by simp_rw [hwy'_norm, mul_one]

open scoped Classical ComplexOrder in
private theorem marked_branch_norm_term :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {k : ℕ},
    ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ n + 2),
    ∀ (γ : Nat.Partition s),
    ∀ (J : Finset (ℕ × ℕ)),
    ∀ (μJ : Nat.Partition (s - k)),
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
          1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let wy : (Fin (n + 2) → Fin (n + 2)) → ℂ := Pi.single (fun _ : Fin (n + 2) => Fin.last (n +
          1)) 1
    let _γd := YoungDiagram.ofPartition γ
    ∀ (_hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J),
    ∀ (_hμJ : YoungDiagram.ofPartition μJ =
          removeDiag (YoungDiagram.ofPartition γ) J),
    ∀ (_hR : IsLegalRemoval (YoungDiagram.ofPartition γ) R),
    ∀ (_hη : YoungDiagram.ofPartition η =
          removeDiag (YoungDiagram.ofPartition γ) R),
    let t := s - R.card
    ∀ (ht : t ≤ s),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    ∀ (_hCη_comm : ∀ σ : Perm (Fin t), permTensorMat (d := n + 1) σ * Cη = Cη *
        permTensorMat (d := n + 1) σ),
    ∀ (_hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ n + 1),
    let wy' : (Fin (n + 2 - k) → Fin (n + 2)) → ℂ := Pi.single (fun _ => Fin.last (n + 1)) 1
    let uOf (σ : Perm (Fin s)) (F : Fin s → Fin (n + 2)) : (Fin (s - k) → Fin (n + 2)) → ℂ :=
        fun fL => (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) (joinTail hks fL
          (fun _ => Fin.last (n + 1)))
    ∀ (_hμJ_uOf : ∀ σ F fL gR,
          (centralProj (d := n + 2) μJ *ᵥ (fun fL' => contractK k hks hkq
              (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL =
            (centralProj (d := n + 2) μJ *ᵥ uOf σ F) fL * wy' gR),
    ∀ (_ha_Pη : ∀ σ F, Pη *ᵥ (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) =
          permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)),
    ∀ (ν₀ : Nat.Partition (s - k + (n + 2 - k))),
    ∀ (_hhor_μν₀ : IsHorizStripOver (YoungDiagram.ofPartition μJ) (YoungDiagram.ofPartition ν₀)),
    ∀ (_ht' : t ≤ s - k),
    ∀ (_hhor_ημJ : IsHorizStripOver (YoungDiagram.ofPartition η)
          (YoungDiagram.ofPartition μJ)),
    ∀ F σ,
    ptQuad (centralProj (d := n + 2) ν₀) (fun fL gR => (centralProj (d := n + 2) μJ *ᵥ
      (fun fL' => contractK k hks hkq (permTensorMat (d := n +
        2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL) =
    ((spechtChar ν₀ 1 / ((((s - k + (n + 2 - k)).choose (n + 2 - k) : ℕ) : ℂ) *
      spechtChar μJ 1)) *
      ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
        (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)) *
    (star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
      2) μJ *ᵥ uOf σ F)) := by
  classical
  intro s n k hks hkq γ J μJ R η A_R wy γd hJ hμJ hR hη t ht Cη Pη hCη_comm hηcol wy' uOf hμJ_uOf
    ha_Pη ν₀ hhor_μν₀ ht' hhor_ημJ
    F σ
  set v := centralProj (d := n + 2) μJ *ᵥ uOf σ F
  have hfun : (fun fL gR => (centralProj (d := n + 2) μJ *ᵥ
      (fun fL' => contractK k hks hkq (permTensorMat (d := n +
        2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL) =
      fun fL gR => v fL * wy' gR := funext fun fL => funext fun gR => hμJ_uOf σ F fL gR
  rw [hfun, ptQuad_pure]
  have hv_μJ : centralProj (d := n + 2) μJ *ᵥ v = v := by
    simp only [v, Matrix.mulVec_mulVec, centralProj_mul_self μJ]
  have hv_η : branchLift (d := n + 1) ht' Cη *ᵥ v = v := by
    simp only [v]
    rw [Matrix.mulVec_mulVec]
    change (branchLift (d := n + 1) ht' Cη * tensorAction (centralIdempotent μJ)) *ᵥ uOf σ F = _
    rw [← branchLift_comm_tensorAction ht' Cη (centralIdempotent μJ),
      ← Matrix.mulVec_mulVec, branchLift_evalLast ht' hks Cη hCη_comm _ (ha_Pη σ F)]
    rfl
  have hwy'_star : star wy' = wy' := funext fun g => by
    simp only [Pi.star_apply, wy', Pi.single_apply]; split_ifs <;> simp
  have heig_v : star (prodT v wy') ⬝ᵥ (centralProj (d := n + 2) ν₀ *ᵥ prodT v wy') =
      eigenW v wy' μJ ν₀ := by
    unfold eigenW
    rw [centralIdempotent_mul_comm ν₀, map_mul, ← Matrix.mulVec_mulVec,
      tensorAction_blockLeftAlg_mulVec_prodT]
    change _ = star (prodT v wy') ⬝ᵥ (centralProj (d := n + 2) ν₀ *ᵥ prodT (centralProj (d :=
      n + 2) μJ *ᵥ v) wy')
    rw [hv_μJ]
  rw [hwy'_star, heig_v, eigenW_lastConst_of_branchLift ht' η hηcol μJ hhor_ημJ ν₀ v hv_μJ hv_η]
  congr 1
  have hRJ_eq : (YoungDiagram.ofPartition μJ).cells \ (YoungDiagram.ofPartition η).cells =
    R \ J := by
    rw [hμJ, hη, removeDiag_cells hJ, removeDiag_cells hR]
    ext c; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hcγ, hcJ⟩, hnot⟩
      refine ⟨?_, hcJ⟩
      by_contra hcR; exact hnot ⟨hcγ, hcR⟩
    · rintro ⟨hcR, hcJ⟩
      have hcγ : c ∈ γd.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hR).symm ▸ hcR)).1
      exact ⟨⟨hcγ, hcJ⟩, fun h => h.2 hcR⟩
  have hosf := prod_oldStripFactor_eq_sliceWeight hhor_ημJ hhor_μν₀
  rw [hRJ_eq] at hosf
  have hosfC := congrArg (fun r : ℚ => (r : ℂ)) hosf
  simp only [Rat.cast_prod] at hosfC
  by_cases hhor_ην : IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition ν₀)
  · rw [ite_eq_left ⟨hhor_ην, hhor_μν₀.1⟩, hosfC, ite_eq_left hhor_ην]; ring
  · rw [ite_eq_right (fun h => hhor_ην h.1), hosfC, ite_eq_right hhor_ην, Rat.cast_zero,
      mul_zero]

open scoped Classical ComplexOrder in
private theorem marked_branch_projection_vanishes :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {k : ℕ},
    ∀ (hks : k ≤ s),
    ∀ (γ : Nat.Partition s),
    ∀ (J : Finset (ℕ × ℕ)),
    ∀ (_hJk : J.card = k),
    ∀ (μJ : Nat.Partition (s - k)),
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
          1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let _γd := YoungDiagram.ofPartition γ
    ∀ (_hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J),
    ∀ (_hμJ : YoungDiagram.ofPartition μJ =
          removeDiag (YoungDiagram.ofPartition γ) J),
    ∀ (_hR : IsLegalRemoval (YoungDiagram.ofPartition γ) R),
    ∀ (_hη : YoungDiagram.ofPartition η =
          removeDiag (YoungDiagram.ofPartition γ) R),
    let t := s - R.card
    ∀ (ht : t ≤ s),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    ∀ (_hCη_comm : ∀ σ : Perm (Fin t), permTensorMat (d := n + 1) σ * Cη = Cη *
        permTensorMat (d := n + 1) σ),
    let uOf (σ : Perm (Fin s)) (F : Fin s → Fin (n + 2)) : (Fin (s - k) → Fin (n + 2)) → ℂ :=
        fun fL => (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) (joinTail hks fL
          (fun _ => Fin.last (n + 1)))
    ∀ (_ha_Pη : ∀ σ F, Pη *ᵥ (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) =
          permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)),
    ¬ J ⊆ R → ∀ σ F, centralProj (d := n + 2) μJ *ᵥ uOf σ F = 0 := by
  classical
  intro s n k hks γ J hJk μJ R η A_R γd hJ hμJ hR hη t ht Cη Pη hCη_comm uOf ha_Pη
    hnot σ F
  by_cases hkR : k ≤ R.card
  · have ht' : t ≤ s - k := by omega
    have hu_Pη : branchLift (d := n + 1) ht' Cη *ᵥ uOf σ F = uOf σ F :=
      branchLift_evalLast ht' hks Cη hCη_comm _ (ha_Pη σ F)
    have hnot_hor : ¬ IsHorizStripOver (YoungDiagram.ofPartition η)
      (YoungDiagram.ofPartition μJ) := by
      intro hhor
      apply hnot
      have hle : removeDiag γd R ≤ removeDiag γd J := hη ▸ hμJ ▸ hhor.1
      intro x hxJ
      have hx_sdiff := (sdiff_removeDiag_cells hJ).symm ▸ hxJ
      have hx_notR : x ∉ (removeDiag γd R).cells := fun h =>
        (Finset.mem_sdiff.1 hx_sdiff).2 (YoungDiagram.cells_subset_iff.2 hle h)
      exact sdiff_removeDiag_cells hR ▸ Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx_sdiff).1,
        hx_notR⟩
    set B := centralProj (d := n + 2) μJ * branchLift (d := n + 1) ht' Cη
    have hB_tr0 : Matrix.trace B = 0 := by
      rw [trace_centralProj_mul_branchLift ht' η μJ Cη hCη_comm (centralProj_mul_self η),
        ite_eq_right hnot_hor]
    have hB_comm : branchLift (d := n + 1) ht' Cη * centralProj (d := n + 2) μJ =
        centralProj (d := n + 2) μJ * branchLift (d := n + 1) ht' Cη :=
      (branchLift_comm_tensorAction ht' Cη (centralIdempotent μJ)).symm
    have hB_H : Bᴴ = B := by
      have hP'H : (branchLift (d := n + 1) ht' Cη)ᴴ = branchLift (d := n + 1) ht' Cη := by
        simp only [branchLift, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
          Matrix.conjTranspose_mul, permTensorMat_conjTranspose, inv_inv, star_inv₀, star_natCast]
        congr 1; refine Finset.sum_congr rfl fun π _ => ?_
        have hlc : (liftCoh ht' Cη)ᴴ = liftCoh ht' Cη := by
          ext a b; simp only [Matrix.conjTranspose_apply, liftCoh, Matrix.of_apply]
          split_ifs with h1 h2 h2
          · exact congrFun (congrFun (centralProj_conjTranspose (d := n + 1) η) _) _
          · simp
          · simp
          · simp
        simp only [hlc, Matrix.mul_assoc]
      simp only [B, Matrix.conjTranspose_mul, hP'H, centralProj_conjTranspose, hB_comm]
    have hB_idem : B * B = B := by
      have hP'2 : branchLift (d := n + 1) ht' Cη * branchLift (d := n + 1) ht' Cη =
          branchLift (d := n + 1) ht' Cη := by rw [branchLift_mul ht' _ _ hCη_comm,
            centralProj_mul_self η]
      calc B * B = centralProj (d := n + 2) μJ * (branchLift ht' Cη * centralProj (d := n +
        2) μJ) * branchLift ht' Cη := by
            simp only [B, Matrix.mul_assoc]
        _ = (centralProj (d := n + 2) μJ * centralProj (d := n + 2) μJ) * (branchLift ht' Cη *
          branchLift ht' Cη) := by
            rw [hB_comm]; simp only [Matrix.mul_assoc]
        _ = B := by rw [centralProj_mul_self μJ, hP'2]
    have hB0 : B = 0 := by
      open scoped ComplexOrder in
      rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, hB_H, hB_idem, hB_tr0]
    rw [← hu_Pη, Matrix.mulVec_mulVec, show centralProj (d := n + 2) μJ * branchLift ht' Cη =
      B from rfl,
      hB0, Matrix.zero_mulVec]
  · -- With fewer than `k` boxes in `R`, there are too many last entries for `uOf σ F`.
    have hu0 : uOf σ F = 0 := by
      funext fL
      simp only [uOf, Pi.zero_apply]
      rw [← ha_Pη σ F]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun G _ => ?_
      have hP0 : Pη (joinTail hks fL (fun _ => Fin.last (n + 1))) G = 0 := by
        unfold Pη branchLift
        rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_eq_zero]; right
        refine Finset.sum_eq_zero fun π _ => ?_
        have hent : (permTensorMat (d := n + 2) π * liftCoh ht Cη * permTensorMat (d := n +
          2) π⁻¹)
              (joinTail hks fL (fun _ => Fin.last (n + 1))) G =
            liftCoh ht Cη ((joinTail hks fL (fun _ => Fin.last (n + 1))) ∘ ⇑π) (G ∘ ⇑π) := by
          simp only [Matrix.mul_apply, permTensorMat_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single (G ∘ ⇑π)]
          · rw [ite_eq_left (_root_.funext fun x => by simp)]
          · intro H _ hH
            rw [ite_eq_right fun h => hH (by
              rw [h]
              exact _root_.funext fun x => by simp)]
          · simp
        rw [hent]
        refine liftCoh_eq_zero_of_not_embed ht Cη _ _ ?_
        rintro ⟨h1, _⟩
        have hcard_lt : (univ.filter fun x : Fin s => (joinTail hks fL (fun _ => Fin.last (n +
          1)) x).val < n + 1).card ≤ s - k := by
          have hsub : (univ.filter fun x : Fin s => (joinTail hks fL (fun _ => Fin.last (n +
            1)) x).val < n + 1) ⊆
              (univ : Finset (Fin (s - k))).image (Fin.castLE (Nat.sub_le s k)) := by
            intro x hx
            have hlt : x.val < s - k := by
              by_contra hge; push Not at hge
              have := (Finset.mem_filter.1 hx).2
              rw [joinTail_apply_ge hks fL _ x hge] at this; simp at this
            exact Finset.mem_image.2 ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          exact (Finset.card_le_card hsub).trans (by
            rw [Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.sub_le s k)),
              Finset.card_univ, Fintype.card_fin])
        have hcard_ge : t ≤ (univ.filter fun x : Fin s => (joinTail hks fL (fun _ => Fin.last
          (n + 1)) x).val < n + 1).card := by
          have hsub : (univ : Finset (Fin t)).image (fun i => π (blockEquiv ht (Sum.inl i))) ⊆
              univ.filter fun x : Fin s => (joinTail hks fL (fun _ => Fin.last (n +
                1)) x).val < n + 1 := by
            intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 i⟩
          exact (by
            rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj
              ((blockEquiv ht).injective (π.injective h))),
              Finset.card_univ, Fintype.card_fin] :
              t = ((univ : Finset (Fin t)).image (fun i => π (blockEquiv ht
                (Sum.inl i)))).card).trans_le
            (Finset.card_le_card hsub)
        have hR_le_s : R.card ≤ s := by have := removeDiag_card hR; omega
        omega
      rw [hP0, zero_mul]
    rw [hu0, Matrix.mulVec_zero]

open scoped Classical ComplexOrder in
private theorem marked_branch_trace_sum :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {k : ℕ},
    ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ n + 2),
    ∀ (γ : Nat.Partition s),
    ∀ (J : Finset (ℕ × ℕ)),
    ∀ (μJ : Nat.Partition (s - k)),
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
          1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let wy : (Fin (n + 2) → Fin (n + 2)) → ℂ := Pi.single (fun _ : Fin (n + 2) => Fin.last (n +
          1)) 1
    let wy' : (Fin (n + 2 - k) → Fin (n + 2)) → ℂ := Pi.single (fun _ => Fin.last (n + 1)) 1
    let uOf (σ : Perm (Fin s)) (F : Fin s → Fin (n + 2)) : (Fin (s - k) → Fin (n + 2)) → ℂ :=
        fun fL => (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) (joinTail hks fL
          (fun _ => Fin.last (n + 1)))
    ∀ (_hμJ_uOf : ∀ σ F fL gR,
          (centralProj (d := n + 2) μJ *ᵥ (fun fL' => contractK k hks hkq
              (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL =
            (centralProj (d := n + 2) μJ *ᵥ uOf σ F) fL * wy' gR),
    ∀ (ν₀ : Nat.Partition (s - k + (n + 2 - k))),
    ∀ (_hterm_eq : ∀ F σ,
            ptQuad (centralProj (d := n + 2) ν₀) (fun fL gR => (centralProj (d := n + 2) μJ *ᵥ
              (fun fL' => contractK k hks hkq (permTensorMat (d := n +
                2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL) =
            ((spechtChar ν₀ 1 / ((((s - k + (n + 2 - k)).choose (n + 2 - k) : ℕ) : ℂ) *
              spechtChar μJ 1)) *
              ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
                (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)) *
            (star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
              2) μJ *ᵥ uOf σ F))),
    ∑ F : Fin s → Fin (n + 2),
      markedPtQuad k hks hkq μJ (centralProj (d := n + 2) ν₀) (A_R *ᵥ Pi.single F 1) wy =
    ((spechtChar ν₀ 1 / ((((s - k + (n + 2 - k)).choose (n + 2 - k) : ℕ) : ℂ) *
      spechtChar μJ 1)) *
      ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
        (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)) *
    ∑ F : Fin s → Fin (n + 2), markedNormSq k hks hkq μJ (A_R *ᵥ Pi.single F 1) wy := by
  classical
  intro s n k hks hkq γ J μJ R η A_R wy wy' uOf hμJ_uOf ν₀ hterm_eq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [markedNormSq_eq_markedPtQuad_one]
  unfold markedPtQuad
  simp_rw [hterm_eq F, ← Finset.mul_sum]
  have hpt1_F : ∀ σ, ptQuad 1 (fun fL gR => (centralProj (d := n + 2) μJ *ᵥ
      (fun fL' => contractK k hks hkq (permTensorMat (d := n +
        2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL) =
      star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
        2) μJ *ᵥ uOf σ F) := fun σ => by
    rw [ptQuad_one]; simp_rw [hμJ_uOf]
    have hwy'_norm : ∑ gR : Fin (n + 2 - k) → Fin (n + 2), star (wy' gR) * wy' gR = 1 := by
      rw [Finset.sum_eq_single (fun _ => Fin.last (n + 1))]
      · simp [wy']
      · intro g _ hne; simp [wy', hne]
      · simp
    simp only [star_mul', dotProduct, Pi.star_apply]
    calc ∑ fL, ∑ gR, star ((centralProj μJ *ᵥ uOf σ F) fL) * star (wy' gR) *
            ((centralProj μJ *ᵥ uOf σ F) fL * wy' gR)
        = ∑ fL, (star ((centralProj μJ *ᵥ uOf σ F) fL) * (centralProj μJ *ᵥ uOf σ F) fL) *
            ∑ gR, star (wy' gR) * wy' gR := Finset.sum_congr rfl fun fL _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun gR _ => by ring
      _ = _ := by simp_rw [hwy'_norm, mul_one]
  simp_rw [hpt1_F]; ring

open scoped Classical ComplexOrder in
private theorem marked_operator_commutes_with_permutations :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
          1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let t := s - R.card
    ∀ (ht : t ≤ s),
    let Cη := centralProj (d := n + 1) η
    let _Pη := branchLift (d := n + 1) ht Cη
    ∀ (σ : Perm (Fin s)),
    permTensorMat (d := n + 2) σ * A_R = A_R *
    permTensorMat (d := n + 2) σ := by
  classical
  intro s n γ R η A_R t ht Cη Pη σ
  have hCγ : permTensorMat (d := n + 2) σ * centralProj (d := n + 2) γ =
      centralProj (d := n + 2) γ * permTensorMat (d := n + 2) σ := by
    have := congrArg (tensorAction (d := n + 2)) (centralIdempotent_mul_comm γ
      (MonoidAlgebra.single σ (1 : ℂ)))
    simpa [centralProj, map_mul, tensorAction_single] using this
  calc permTensorMat (d := n + 2) σ * A_R
      = (permTensorMat (d := n + 2) σ * centralProj (d := n + 2) γ) * Pη := by simp only [A_R,
        Pη, Cη, Matrix.mul_assoc]
    _ = centralProj (d := n + 2) γ * (permTensorMat (d := n + 2) σ * Pη) := by rw [hCγ,
      Matrix.mul_assoc]
    _ = A_R * permTensorMat (d := n + 2) σ := by rw [branchLift_comm_permTensorMat,
      ← Matrix.mul_assoc]

open scoped Classical ComplexOrder in
private theorem marked_operator_fixed_by_branch :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (R : Finset (ℕ × ℕ)),
    ∀ (η : Nat.Partition (s - R.card)),
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
          1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let t := s - R.card
    ∀ (ht : t ≤ s),
    let Cη := centralProj (d := n + 1) η
    let Pη := branchLift (d := n + 1) ht Cη
    ∀ (_hPη_comm_Cγ : Pη * centralProj (d := n + 2) γ = centralProj (d := n + 2) γ * Pη),
    ∀ (_hPη_idem : Pη * Pη = Pη),
    ∀ (σ : Perm (Fin s)),
    ∀ (F : Fin s → Fin (n + 2)),
    Pη *ᵥ (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) =
    permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1) := by
  classical
  intro s n γ R η A_R t ht Cη Pη hPη_comm_Cγ hPη_idem σ F
  have hPA : Pη * A_R = A_R := by
    change Pη * (centralProj (d := n + 2) γ * Pη) = centralProj (d := n + 2) γ * Pη
    rw [← Matrix.mul_assoc, hPη_comm_Cγ, Matrix.mul_assoc, hPη_idem]
  calc Pη *ᵥ (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1))
      = (Pη * permTensorMat (d := n + 2) σ) *ᵥ (A_R *ᵥ Pi.single F 1) :=
        Matrix.mulVec_mulVec _ _ _
    _ = (permTensorMat (d := n + 2) σ * Pη) *ᵥ (A_R *ᵥ Pi.single F 1) := by
          rw [← branchLift_comm_permTensorMat]
    _ = permTensorMat (d := n + 2) σ *ᵥ ((Pη * A_R) *ᵥ Pi.single F 1) := by
          rw [← Matrix.mulVec_mulVec _ (permTensorMat (d := n + 2) σ) Pη,
            Matrix.mulVec_mulVec _ Pη A_R]
    _ = permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1) := by rw [hPA]

/-- **Coherent trace evaluation for `markedNormSq` and `markedPtQuad (centralProj ν₀)`**. -/
private theorem trace_markedPtQuad_coh {s n k : ℕ} (hks : k ≤ s) (hkq : k ≤ n + 2)
    (γ : Nat.Partition s) (hγcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (J : Finset (ℕ × ℕ)) (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hJk : J.card = k)
    (μJ : Nat.Partition (s - k)) (hμJ : YoungDiagram.ofPartition μJ =
      removeDiag (YoungDiagram.ofPartition γ) J)
    (R : Finset (ℕ × ℕ)) (hR : IsLegalRemoval (YoungDiagram.ofPartition γ) R)
    (η : Nat.Partition (s - R.card)) (hη : YoungDiagram.ofPartition η =
      removeDiag (YoungDiagram.ofPartition γ) R) :
    let A_R := centralProj (d := n + 2) γ * branchLift (d := n +
      1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
    let wy : (Fin (n + 2) → Fin (n + 2)) → ℂ := Pi.single (fun _ : Fin (n + 2) => Fin.last (n +
      1)) 1
    (∑ F : Fin s → Fin (n + 2), markedNormSq k hks hkq μJ (A_R *ᵥ Pi.single F 1) wy =
      (if J ⊆ R then ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) else 0) *
        Matrix.trace A_R) ∧
    (∀ (ν₀ : Nat.Partition (s - k + (n + 2 - k))),
      IsHorizStripOver (YoungDiagram.ofPartition μJ) (YoungDiagram.ofPartition ν₀) →
      ∑ F : Fin s → Fin (n + 2),
        markedPtQuad k hks hkq μJ (centralProj (d := n + 2) ν₀) (A_R *ᵥ Pi.single F 1) wy =
      (if J ⊆ R then
        ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) *
          (spechtChar ν₀ 1 / ((((s - k + (n + 2 - k)).choose (n + 2 - k) : ℕ) : ℂ) *
            spechtChar μJ 1)) *
          ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
            (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)
      else 0) * Matrix.trace A_R) := by
  classical
  intro A_R wy
  set γd := YoungDiagram.ofPartition γ
  let t := s - R.card
  have ht : t ≤ s := Nat.sub_le s R.card
  set Cη := centralProj (d := n + 1) η
  set Pη := branchLift (d := n + 1) ht Cη
  have hCη_comm : ∀ σ : Perm (Fin t), permTensorMat (d := n + 1) σ * Cη = Cη *
    permTensorMat (d := n + 1) σ := fun σ => by
    have := congrArg (tensorAction (d := n + 1)) (centralIdempotent_mul_comm η
      (MonoidAlgebra.single σ (1 : ℂ)))
    simpa [Cη, centralProj, map_mul, tensorAction_single] using this
  have hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ n + 1 := by
    rw [hη]
    have hle := (isHorizStripOver_removeDiag hR).1
    have h1 := (le_iff_rowLen_le _ _).1 hle (γd.colLen 0)
    rw [(YoungAux.rowLen_eq_zero_iff γd _).2 le_rfl] at h1
    have h2 : (removeDiag γd R).colLen 0 ≤ γd.colLen 0 :=
      by rw [← YoungAux.rowLen_eq_zero_iff]; omega
    omega
  -- Pure-tensor reduction of `contractK k` against `wy`: `u_{σ, F} ⊗ wy'`
  let wy' : (Fin (n + 2 - k) → Fin (n + 2)) → ℂ := Pi.single (fun _ => Fin.last (n + 1)) 1
  let uOf (σ : Perm (Fin s)) (F : Fin s → Fin (n + 2)) : (Fin (s - k) → Fin (n + 2)) → ℂ :=
    fun fL => (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) (joinTail hks fL
      (fun _ => Fin.last (n + 1)))
  have hck_pure : ∀ σ F fL gR,
      contractK k hks hkq (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL gR =
        uOf σ F fL * wy' gR :=
    fun σ F fL gR => @contractK_on_pure_tensor s n k hks hkq γ J hJk R η σ F fL gR
  have hμJ_uOf : ∀ σ F fL gR,
      (centralProj (d := n + 2) μJ *ᵥ (fun fL' => contractK k hks hkq
          (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL =
        (centralProj (d := n + 2) μJ *ᵥ uOf σ F) fL * wy' gR := fun σ F fL gR => by
    simp only [hck_pure, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  -- `A_R` commutes with `permTensorMat σ`, is Hermitian, and idempotent
  have hAR_perm : ∀ σ : Perm (Fin s), permTensorMat (d := n + 2) σ * A_R = A_R *
    permTensorMat (d := n + 2) σ :=
    fun σ => @marked_operator_commutes_with_permutations s n γ R η ht σ
  have hPη_comm_Cγ : Pη * centralProj (d := n + 2) γ = centralProj (d := n + 2) γ * Pη :=
    (branchLift_comm_tensorAction ht Cη (centralIdempotent γ)).symm
  have hPη_idem : Pη * Pη = Pη := by rw [branchLift_mul ht _ _ hCη_comm, centralProj_mul_self η]
  have hPη_H : Pηᴴ = Pη :=
    @marked_branch_is_hermitian s n R η ht
  have hAR_idem : A_R * A_R = A_R := by
    calc A_R * A_R = centralProj (d := n + 2) γ * (Pη * centralProj (d := n + 2) γ) * Pη := by
          simp only [A_R, Pη, Cη, Matrix.mul_assoc]
      _ = (centralProj (d := n + 2) γ * centralProj (d := n + 2) γ) * (Pη * Pη) := by
          rw [hPη_comm_Cγ]; simp only [Matrix.mul_assoc]
      _ = A_R := by rw [centralProj_mul_self γ, hPη_idem]
  have hAR_H : A_Rᴴ = A_R := by
    change (centralProj (d := n + 2) γ * Pη)ᴴ = centralProj (d := n + 2) γ * Pη
    rw [Matrix.conjTranspose_mul, hPη_H, centralProj_conjTranspose, hPη_comm_Cγ]
  -- Each `a_{σ, F} := permTensorMat σ *ᵥ (A_R *ᵥ Pi.single F 1)` satisfies `Pη *ᵥ a_{σ, F} =
  -- a_{σ, F}`!
  have ha_Pη : ∀ σ F, Pη *ᵥ (permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) =
      permTensorMat (d := n + 2) σ *ᵥ (A_R *ᵥ Pi.single F 1) :=
    fun σ F => @marked_operator_fixed_by_branch s n γ R η ht hPη_comm_Cγ hPη_idem σ F
  -- Step 1: Prove `centralProj μJ *ᵥ uOf σ F = 0` whenever `¬ J ⊆ R`!
  have hvanish_not_sub : ¬ J ⊆ R → ∀ σ F, centralProj (d := n + 2) μJ *ᵥ uOf σ F = 0 :=
    @marked_branch_projection_vanishes s n k hks γ J hJk μJ R η hJ hμJ hR hη ht hCη_comm ha_Pη
  -- Step 2: Prove Part 1 (`P = 1`, `markedNormSq`)
  have hpart1 : ∑ F : Fin s → Fin (n + 2), markedNormSq k hks hkq μJ (A_R *ᵥ Pi.single F 1) wy =
      (if J ⊆ R then ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) else 0) *
        Matrix.trace A_R := by
    have hpt1 : ∀ F, markedNormSq k hks hkq μJ (A_R *ᵥ Pi.single F 1) wy =
        (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
          star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
            2) μJ *ᵥ uOf σ F) :=
      @marked_branch_norm_eq s n k hks hkq γ μJ R η hμJ_uOf
    simp_rw [hpt1]
    by_cases hJR : J ⊆ R
    · rw [ite_eq_left hJR]
      have hkR : k ≤ R.card := hJk ▸ Finset.card_le_card hJR
      have ht' : t ≤ s - k := by omega
      have hhor_ημJ : IsHorizStripOver (YoungDiagram.ofPartition η)
        (YoungDiagram.ofPartition μJ) := by
        rw [hη, hμJ]
        have hle : removeDiag γd R ≤ removeDiag γd J := by
          rw [← YoungDiagram.cells_subset_iff, removeDiag_cells hR, removeDiag_cells hJ]
          exact Finset.sdiff_subset_sdiff Subset.rfl hJR
        refine ⟨hle, fun x hx y hy hcol => ?_⟩
        have hsub : (removeDiag γd J).cells \ (removeDiag γd R).cells ⊆ γd.cells \
          (removeDiag γd R).cells :=
          Finset.sdiff_subset_sdiff (YoungDiagram.cells_subset_iff.2
            (isHorizStripOver_removeDiag hJ).1) Subset.rfl
        exact (isHorizStripOver_removeDiag hR).2 x (hsub hx) y (hsub hy) hcol
      -- Sum over `F` is independent of `σ`, and equals `Matrix.trace (centralProj μJ *
      -- insLastMat γ' * branchLift ht' Cη)`!
      let γ' : Nat.Partition ((s - k) + k) :=
        γd.toPartition (by rw [YoungDiagram.card_ofPartition, Nat.sub_add_cancel hks])
      have hγ' : YoungDiagram.ofPartition γ' = γd := YoungDiagram.ofPartition_toPartition _
      have hsum_F_eq : ∀ σ : Perm (Fin s),
          ∑ F : Fin s → Fin (n + 2),
            star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
              2) μJ *ᵥ uOf σ F) =
          Matrix.trace (centralProj (d := n + 2) μJ * insLastMat (N := s - k) (p := k) (d := n +
            1) γ' *
            branchLift (d := n + 1) ht' Cη) :=
        @marked_branch_character_sum s n k hks γ J hJk μJ R η ht hCη_comm hAR_perm hPη_H hAR_idem
          hAR_H ht' hγ'
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hsum_F_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)), one_mul]
      rw [centralProj_mul_insLastMat_mul_branchLift ht' η hηcol μJ hhor_ημJ γ']
      have hcond : IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition γ') ∧
          YoungDiagram.ofPartition μJ ≤ YoungDiagram.ofPartition γ' := by
        rw [hγ', hη, hμJ]; exact ⟨isHorizStripOver_removeDiag hR,
          (isHorizStripOver_removeDiag hJ).1⟩
      rw [ite_eq_left hcond, Matrix.trace_smul, smul_eq_mul,
        trace_centralProj_mul_branchLift ht' η μJ Cη hCη_comm (centralProj_mul_self η),
          ite_eq_left hhor_ημJ,
        trace_centralProj_mul_branchLift ht η γ Cη hCη_comm (centralProj_mul_self η),
        ite_eq_left (hη ▸ isHorizStripOver_removeDiag hR)]
      have hsd1 : (YoungDiagram.ofPartition γ').cells \ (YoungDiagram.ofPartition μJ).cells =
        J := by
        rw [hγ', hμJ]; exact sdiff_removeDiag_cells hJ
      have hsd2 : (YoungDiagram.ofPartition γ').cells \ (YoungDiagram.ofPartition η).cells = R := by
        rw [hγ', hη]; exact sdiff_removeDiag_cells hR
      have hch : s - k + k = s := Nat.sub_add_cancel hks
      have hfγ' : spechtChar γ' 1 = spechtChar γ 1 := by
        rw [spechtChar_one_eq_natCast, spechtChar_one_eq_natCast, ← Rat.cast_natCast (α := ℂ),
          ← Rat.cast_natCast (α := ℂ), ← hookDimQ_eq_finrank, ← hookDimQ_eq_finrank, hγ']
      rw [hsd1, hsd2, hfγ', show (s - k + k).choose k = s.choose k by rw [hch]]
      have hfμJ_ne : spechtChar μJ 1 ≠ 0 := spechtChar_one_ne_zero' μJ
      have hfη_ne : spechtChar η 1 ≠ 0 := spechtChar_one_ne_zero' η
      have hch_ne : ((s.choose k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hks).ne'
      field_simp [hfμJ_ne, hfη_ne, hch_ne]
    · rw [ite_eq_right hJR, zero_mul]
      refine Finset.sum_eq_zero fun F _ => ?_
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun σ _ => by rw [hvanish_not_sub hJR σ F]; simp
  -- Step 3: Prove Part 2 (`P = centralProj ν₀`) directly from `hpart1` +
  -- `eigenW_lastConst_of_branchLift`!
  refine ⟨hpart1, fun ν₀ hhor_μν₀ => ?_⟩
  by_cases hJR : J ⊆ R
  · rw [ite_eq_left hJR]
    have hkR : k ≤ R.card := hJk ▸ Finset.card_le_card hJR
    have ht' : t ≤ s - k := by omega
    have hhor_ημJ : IsHorizStripOver (YoungDiagram.ofPartition η)
      (YoungDiagram.ofPartition μJ) := by
      rw [hη, hμJ]
      have hle : removeDiag γd R ≤ removeDiag γd J := by
        rw [← YoungDiagram.cells_subset_iff, removeDiag_cells hR, removeDiag_cells hJ]
        exact Finset.sdiff_subset_sdiff Subset.rfl hJR
      refine ⟨hle, fun x hx y hy hcol => ?_⟩
      have hsub : (removeDiag γd J).cells \ (removeDiag γd R).cells ⊆ γd.cells \
        (removeDiag γd R).cells :=
        Finset.sdiff_subset_sdiff (YoungDiagram.cells_subset_iff.2
          (isHorizStripOver_removeDiag hJ).1) Subset.rfl
      exact (isHorizStripOver_removeDiag hR).2 x (hsub hx) y (hsub hy) hcol
    have hterm_eq : ∀ F σ,
        ptQuad (centralProj (d := n + 2) ν₀) (fun fL gR => (centralProj (d := n + 2) μJ *ᵥ
          (fun fL' => contractK k hks hkq (permTensorMat (d := n +
            2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL) =
        ((spechtChar ν₀ 1 / ((((s - k + (n + 2 - k)).choose (n + 2 - k) : ℕ) : ℂ) *
          spechtChar μJ 1)) *
          ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
            (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)) *
        (star (centralProj (d := n + 2) μJ *ᵥ uOf σ F) ⬝ᵥ (centralProj (d := n +
          2) μJ *ᵥ uOf σ F)) :=
      @marked_branch_norm_term s n k hks hkq γ J μJ R η hJ hμJ hR hη ht hCη_comm hηcol hμJ_uOf
        ha_Pη ν₀ hhor_μν₀ ht' hhor_ημJ
    have hsum_eq : ∑ F : Fin s → Fin (n + 2),
          markedPtQuad k hks hkq μJ (centralProj (d := n + 2) ν₀) (A_R *ᵥ Pi.single F 1) wy =
        ((spechtChar ν₀ 1 / ((((s - k + (n + 2 - k)).choose (n + 2 - k) : ℕ) : ℂ) *
          spechtChar μJ 1)) *
          ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
            (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)) *
        ∑ F : Fin s → Fin (n + 2), markedNormSq k hks hkq μJ (A_R *ᵥ Pi.single F 1) wy :=
      @marked_branch_trace_sum s n k hks hkq γ J μJ R η hμJ_uOf ν₀ hterm_eq
    rw [hsum_eq, hpart1, ite_eq_left hJR]; ring
  · rw [ite_eq_right hJR, zero_mul]
    refine Finset.sum_eq_zero fun F _ => ?_
    unfold markedPtQuad
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun σ _ => ?_
    have h0 : (fun fL gR => (centralProj (d := n + 2) μJ *ᵥ
        (fun fL' => contractK k hks hkq (permTensorMat (d := n +
          2) σ *ᵥ (A_R *ᵥ Pi.single F 1)) wy fL' gR)) fL) =
        fun _ _ => 0 := by
      funext fL gR; rw [hμJ_uOf, hvanish_not_sub hJR σ F]; simp
    rw [h0]; simp [ptQuad]

open scoped Classical in
private theorem invert_coherent_branch_coefficients :
    ∀ {s : ℕ},
    ∀ {n : ℕ},
    ∀ {_k : ℕ},
    ∀ (γ : s.Partition),
    ∀ (rhsVal : Finset (ℕ × ℕ) → ℂ),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : γd.colLen 0 < n + 2),
    ∀ (_hγrow : γd.rowLen 0 ≤ n + 2),
    let q := n + 2
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    ∀ (hdual_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          (dualStripDiag γd s q X).card = s * (n + 1) + q),
    let dualPart (X : Finset (ℕ × ℕ)) (hX : IsLegalRemoval γd X) : Nat.Partition (s * (n + 1) +
      q) :=
        (dualStripDiag γd s q X).toPartition (hdual_card X hX)
    ∀ (cQ : (s * (n + 1) + (n + 2)).Partition → ℂ),
    let cQ' (X : Finset (ℕ × ℕ)) : ℂ :=
        if hX : IsLegalRemoval γd X then cQ (dualPart X hX) else 0
    ∀ (_hC_eq : ∀ (R : Finset (ℕ × ℕ)) (_hR : IsLegalRemoval γd R),
          c * ∑ S ∈ R.powerset, ((cohMatC q q R S : ℚ) : ℂ) * cQ' S = rhsVal R),
    ∀ (T : Finset (ℕ × ℕ)) (hT : IsLegalRemoval γd T),
    c * cQ (dualPart T hT) =
      ∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) * rhsVal R := by
  classical
  intro s n k γ rhsVal γd hγcol hγrow q c hdual_card dualPart cQ cQ' hC_eq T hT
  have hT_full := subset_fullStrip_of_isLegalRemoval hT
  have hInj : Set.InjOn boxContent (T : Set (ℕ × ℕ)) :=
    (boxContent_injOn_fullStrip γd).mono (Finset.coe_subset.2 hT_full)
  have hTq : T.card ≤ q := (card_le_rowLen_of_isLegalRemoval hT).trans hγrow
  have hpos : ∀ x ∈ T, (0 : ℤ) < (q : ℤ) - 1 + boxContent x := fun x hx => by
    have hxF := hT_full hx
    simp only [fullStrip, Finset.mem_image, Finset.mem_range] at hxF
    obtain ⟨j, _, rfl⟩ := hxF
    have hle := γd.colLen_anti 0 j (Nat.zero_le _)
    simp only [boxContent]; omega
  have hB_zero_not_leg : ∀ R ∈ T.powerset, ¬ IsLegalRemoval γd R → cohMatB q q T R = 0 :=
    fun R hR hnot => by
    have hRT := Finset.mem_powerset.1 hR
    simp only [cohMatB, hRT, ↓reduceIte,
      sliceWeight_eq_zero_of_not_isLegalRemoval_subset hRT hT hnot, mul_zero, zero_div, zero_mul]
  symm
  calc ∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) * rhsVal R
      = ∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) *
          (c * ∑ S ∈ R.powerset, ((cohMatC q q R S : ℚ) : ℂ) * cQ' S) := by
        refine Finset.sum_congr rfl fun R hR => ?_
        by_cases hRleg : IsLegalRemoval γd R
        · rw [hC_eq R hRleg]
        · rw [hB_zero_not_leg R hR hRleg, Rat.cast_zero, zero_mul, zero_mul]
    _ = c * ∑ R ∈ T.powerset, ∑ S ∈ T.powerset,
          ((cohMatB q q T R : ℚ) : ℂ) * ((cohMatC q q R S : ℚ) : ℂ) * cQ' S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR => ?_
        have hRT := Finset.mem_powerset.1 hR
        have hsub_sum : ∑ S ∈ R.powerset, ((cohMatC q q R S : ℚ) : ℂ) * cQ' S =
            ∑ S ∈ T.powerset, ((cohMatC q q R S : ℚ) : ℂ) * cQ' S := by
          refine Finset.sum_subset (Finset.powerset_mono.2 hRT) fun S _ hSR => ?_
          have hnot : ¬ S ⊆ R := fun h => hSR (Finset.mem_powerset.2 h)
          simp [cohMatC, hnot]
        rw [hsub_sum, Finset.mul_sum, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ = c * ∑ S ∈ T.powerset,
          (∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) * ((cohMatC q q R S : ℚ) : ℂ)) *
            cQ' S := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ => by rw [Finset.sum_mul]
    _ = c * ∑ S ∈ T.powerset, (if T = S then (1 : ℂ) else 0) * cQ' S := by
        congr 1; refine Finset.sum_congr rfl fun S hS => ?_
        have hbc := congrArg (fun r : ℚ => (r : ℂ))
          (cohMatB_mul_cohMatC q q (Finset.mem_powerset.1 hS) hInj hTq hpos)
        simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one,
          Rat.cast_zero] at hbc
        rw [hbc]
    _ = c * cQ (dualPart T hT) := by
        congr 1
        rw [Finset.sum_eq_single T]
        · simp [cQ', hT]
        · intro S _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_powerset.2 (Subset.refl T)) h

open scoped Classical ComplexOrder in
private theorem coherent_eigenWeight_eq : ∀ {s : ℕ}, ∀ {n : ℕ}, ∀ {k : ℕ}, ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ n + 2),
    ∀ (γ : Nat.Partition s),
    ∀ (μc : Nat.Partition (s * (n + 1))),
    ∀ (μJ : Nat.Partition (s - k)),
    ∀ (P : Matrix (Fin (s - k + (n + 2 - k)) → Fin (n + 2))
                    (Fin (s - k + (n + 2 - k)) → Fin (n + 2)) ℂ),
    ∀ (rhsVal : Finset (ℕ × ℕ) → ℂ),
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hγcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2),
    ∀ (_hγrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2),
    ∀ (_hμc : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2)),
    ∀ (_hrhs : ∀ (R : Finset (ℕ × ℕ)), IsLegalRemoval (YoungDiagram.ofPartition γ) R →
          ∀ (η : Nat.Partition (s - R.card)),
            YoungDiagram.ofPartition η = removeDiag (YoungDiagram.ofPartition γ) R →
          let A_R := centralProj (d := n + 2) γ *
            branchLift (d := n + 1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
          ∑ F : Fin s → Fin (n + 2), markedPtQuad k hks hkq μJ P (A_R *ᵥ Pi.single F 1)
              (Pi.single (fun _ : Fin (n + 2) => Fin.last (n + 1)) 1) =
            rhsVal R * Matrix.trace A_R),
    let q := n + 2
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    ∀ (_hγcard : γd.card = s),
    ∀ (hdual_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
          (dualStripDiag γd s q X).card = s * (n + 1) + q),
    let dualPart (X : Finset (ℕ × ℕ)) (hX : IsLegalRemoval γd X) : Nat.Partition (s * (n + 1) +
      q) := (dualStripDiag γd s q X).toPartition (hdual_card X hX)
    ∀ (cQ : (s * (n + 1) + (n + 2)).Partition → ℂ),
    ∀ (_hcQ_single : ∀ (u : (Fin s → Fin q) → ℂ), centralProj (d := q) γ *ᵥ u = u →
          ∀ (w' : (Fin q → Fin q) → ℂ), IsSymT w' → markedPtQuad k hks hkq μJ P u w' =
              ∑ ν : Nat.Partition (s * (n + 1) + q), cQ ν * eigenW (dualTN u) w' μc ν),
    let wy : (Fin q → Fin q) → ℂ := Pi.single (fun _ : Fin q => Fin.last (n + 1)) 1
    ∀ (_hwy_sym : IsSymT wy),
    let cQ' (X : Finset (ℕ × ℕ)) : ℂ :=
        if hX : IsLegalRemoval γd X then cQ (dualPart X hX) else 0
    ∀ (R : Finset (ℕ × ℕ)) (_hR : IsLegalRemoval γd R),
    c * ∑ S ∈ R.powerset, ((cohMatC q q R S : ℚ) : ℂ) * cQ' S = rhsVal R := by
  classical
  intro s n k hks hkq γ μc μJ P rhsVal γd hγcol hγrow hμc hrhs q c hγcard hdual_card dualPart cQ
    hcQ_single wy hwy_sym cQ'
    R hR
  have hrm_card : (removeDiag γd R).card = s - R.card := by have := removeDiag_card hR; omega
  let η : Nat.Partition (s - R.card) := (removeDiag γd R).toPartition hrm_card
  have hη : YoungDiagram.ofPartition η = removeDiag γd R :=
    YoungDiagram.ofPartition_toPartition hrm_card
  set ht := Nat.sub_le s R.card
  set Cη := centralProj (d := n + 1) η
  set Pη := branchLift (d := n + 1) ht Cη
  set A_R := centralProj (d := q) γ * Pη
  have hCη_comm : ∀ σ : Perm (Fin (s - R.card)), permTensorMat (d := n + 1) σ * Cη = Cη *
    permTensorMat (d := n + 1) σ := fun σ => by
    have := congrArg (tensorAction (d := n + 1)) (centralIdempotent_mul_comm η
      (MonoidAlgebra.single σ (1 : ℂ)))
    simpa [Cη, centralProj, map_mul, tensorAction_single] using this
  have hPη_comm_Cγ : Pη * centralProj (d := q) γ = centralProj (d := q) γ * Pη :=
    (branchLift_comm_tensorAction ht Cη (centralIdempotent γ)).symm
  have hPη_idem : Pη * Pη = Pη := by rw [branchLift_mul ht _ _ hCη_comm, centralProj_mul_self η]
  have hPη_H : Pηᴴ = Pη := by
    simp only [Pη, branchLift, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_mul, permTensorMat_conjTranspose, inv_inv, star_inv₀, star_natCast]
    congr 1; refine Finset.sum_congr rfl fun π _ => ?_
    have hlc : (liftCoh ht Cη)ᴴ = liftCoh ht Cη := by
      ext F G; simp only [Matrix.conjTranspose_apply, liftCoh, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · exact congrFun (congrFun (centralProj_conjTranspose (d := n + 1) η) _) _
      · simp
      · simp
      · simp
    simp only [hlc, Matrix.mul_assoc]
  have hAR_idem : A_R * A_R = A_R := by
    calc
      A_R * A_R = centralProj (d := q) γ * (Pη * centralProj (d := q) γ) * Pη := by
        simp only [A_R, Matrix.mul_assoc]
      _ = (centralProj (d := q) γ * centralProj (d := q) γ) * (Pη * Pη) :=
        by rw [hPη_comm_Cγ]; simp only [Matrix.mul_assoc]
      _ = A_R := by rw [centralProj_mul_self γ, hPη_idem]
  have hAR_H : A_Rᴴ = A_R := by
    simp only [A_R, Matrix.conjTranspose_mul, hPη_H, centralProj_conjTranspose, hPη_comm_Cγ]
  have htr_ne : Matrix.trace A_R ≠ 0 := by
    rw [trace_centralProj_mul_branchLift ht η γ Cη hCη_comm (centralProj_mul_self η),
      ite_eq_left (hη ▸ isHorizStripOver_removeDiag hR)]
    have hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ n + 1 := by
      rw [hη]
      have h1 := (le_iff_rowLen_le _ _).1 (isHorizStripOver_removeDiag hR).1 (γd.colLen 0)
      rw [(YoungAux.rowLen_eq_zero_iff γd _).2 le_rfl] at h1
      have h2 : (removeDiag γd R).colLen 0 ≤ γd.colLen 0 :=
        by rw [← YoungAux.rowLen_eq_zero_iff]; omega
      change γd.colLen 0 < n + 2 at hγcol
      omega
    exact mul_ne_zero (div_ne_zero (spechtChar_one_ne_zero' γ) (spechtChar_one_ne_zero' η))
      (trace_centralProj_ne_zero η hηcol)
  have hsum_F : ∀ F : Fin s → Fin q, markedPtQuad k hks hkq μJ P (A_R *ᵥ Pi.single F 1) wy =
        (∑ S ∈ R.powerset, ((cohMatC q q R S : ℚ) : ℂ) * cQ' S) *
          (star (dualTN (A_R *ᵥ Pi.single F 1)) ⬝ᵥ dualTN (A_R *ᵥ Pi.single F 1)) := by
    intro F
    set vF := A_R *ᵥ Pi.single F 1
    have hvγ : centralProj (d := q) γ *ᵥ vF = vF := by
      simp only [vF, A_R]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, centralProj_mul_self γ]
    have hvη : Pη *ᵥ vF = vF := by
      simp only [vF, A_R]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPη_comm_Cγ,
        Matrix.mul_assoc, hPη_idem]
    rw [hcQ_single vF hvγ wy hwy_sym, Finset.sum_mul]
    -- Match nonzero `ν` with legal `S ∈ R.powerset`
    symm
    rw [← Finset.sum_filter_add_sum_filter_not R.powerset (IsLegalRemoval γd)]
    have hnot_leg : ∑ S ∈ R.powerset.filter (fun S => ¬ IsLegalRemoval γd S),
          ((cohMatC q q R S : ℚ) : ℂ) * cQ' S * (star (dualTN vF) ⬝ᵥ dualTN vF) = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [cQ', (Finset.mem_filter.1 hS).2]
    rw [hnot_leg, add_zero]
    refine Finset.sum_bij_ne_zero (fun S hS _ => dualPart S
      (Finset.mem_filter.1 hS).2) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro S₁ hS₁ _ S₂ hS₂ _ heq
      have h1 := (Finset.mem_filter.1 hS₁).2
      have h2 := (Finset.mem_filter.1 hS₂).2
      have hyd : dualStripDiag γd s q S₁ = dualStripDiag γd s q S₂ := by
        have := congrArg YoungDiagram.ofPartition heq; simpa [dualPart] using this
      have := congrArg (stripOfDualDiag γd s q) hyd
      rwa [stripOfDualDiag_dualStripDiag hγcard hγcol hγrow h1,
        stripOfDualDiag_dualStripDiag hγcard hγcol hγrow h2] at this
    · intro ν _ hν_ne
      have heig_ne : eigenW (dualTN vF) wy μc ν ≠ 0 := fun h0 => hν_ne (by rw [h0, mul_zero])
      have hhor_μν : IsHorizStripOver (YoungDiagram.ofPartition μc)
        (YoungDiagram.ofPartition ν) := by
        by_contra hc; exact heig_ne (eigenW_eq_zero_of_not_horiz _ wy hwy_sym hc)
      have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ q := by
        by_contra hc; exact heig_ne (eigenW_eq_zero_of_lt_colLen _ wy (not_le.1 hc))
      have hcard_sd : ((YoungDiagram.ofPartition ν).cells \ (compDiag γd s q).cells).card =
        q := by
        rw [← hμc, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor_μν.1)]
        have h1 := YoungDiagram.card_ofPartition ν
        have h2 := YoungDiagram.card_ofPartition μc
        simp only [YoungDiagram.card] at h1 h2; omega
      set S := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
      have hS_leg : IsLegalRemoval γd S :=
        stripOfDualDiag_isLegalRemoval hγcard hγcol hγrow (hμc ▸ hhor_μν) hνcol
      have hν_eq : YoungDiagram.ofPartition ν = dualStripDiag γd s q S :=
        (dualStripDiag_stripOfDualDiag hγcard hγcol hγrow (hμc ▸ hhor_μν) hcard_sd hνcol).symm
      have heig_coh := dual_coh_coeff_eq_cohMatC γ hγcol hγrow μc hμc R hR η hη S hS_leg ν
        hν_eq vF hvγ hvη
      have hSR : S ⊆ R := by
        by_contra hc; rw [cohMatC, ite_eq_right hc, Rat.cast_zero, zero_mul] at heig_coh
        exact heig_ne heig_coh
      refine ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSR, hS_leg⟩, ?_, ?_⟩
      · have hνp : ν = dualPart S hS_leg := ofPartition_injective (by rw [hν_eq]; simp [dualPart])
        rw [heig_coh, hνp] at hν_ne
        intro h0; apply hν_ne
        have h1 : cQ (dualPart S hS_leg) * (((cohMatC q q R S : ℚ) : ℂ) *
          (star (dualTN vF) ⬝ᵥ dualTN vF)) =
            ((cohMatC q q R S : ℚ) : ℂ) * cQ' S * (star (dualTN vF) ⬝ᵥ dualTN vF) := by
          simp only [cQ', hS_leg, ↓reduceDIte]; ring
        rw [h1]; exact h0
      · exact ofPartition_injective (by simp [dualPart, hν_eq])
    · intro S hS _
      have hS_leg := (Finset.mem_filter.1 hS).2
      have hν_eq : YoungDiagram.ofPartition (dualPart S hS_leg) = dualStripDiag γd s q S :=
        YoungDiagram.ofPartition_toPartition _
      rw [dual_coh_coeff_eq_cohMatC γ hγcol hγrow μc hμc R hR η hη S hS_leg
        (dualPart S hS_leg) hν_eq vF hvγ hvη]
      simp only [cQ', hS_leg, ↓reduceDIte]; ring
  have hsum_norm : ∑ F : Fin s → Fin q,
        star (dualTN (A_R *ᵥ Pi.single F 1)) ⬝ᵥ dualTN (A_R *ᵥ Pi.single F 1) =
      c * Matrix.trace A_R := by
    have hdual_norm : ∀ F : Fin s → Fin q,
        star (dualTN (A_R *ᵥ Pi.single F 1)) ⬝ᵥ dualTN (A_R *ᵥ Pi.single F 1) =
          c * (star (A_R *ᵥ Pi.single F 1) ⬝ᵥ (A_R *ᵥ Pi.single F 1)) := fun F => by
      rw [dualTN_eq_mulVec, show (fun b => star ((A_R *ᵥ Pi.single F 1) b)) =
        star (A_R *ᵥ Pi.single F 1) from rfl,
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, PsiM_conjTranspose_mul_self,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Pi.star_apply, star_star]; exact Finset.sum_congr rfl fun _ _ =>
        mul_comm _ _
    simp_rw [hdual_norm, ← Finset.mul_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec,
      hAR_H, hAR_idem]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply]
    rw [Finset.sum_eq_single F]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single F]
      · simp
      · intro G _ hG; simp [hG]
      · simp
    · intro G _ hG; simp [hG]
    · simp
  have hlhs := hrhs R hR η hη
  change ∑ F : Fin s → Fin q, markedPtQuad k hks hkq μJ P (A_R *ᵥ Pi.single F 1) wy =
    rhsVal R * Matrix.trace A_R at hlhs
  simp_rw [hsum_F] at hlhs
  rw [← Finset.mul_sum, hsum_norm] at hlhs
  exact mul_right_cancel₀ htr_ne (by linear_combination hlhs)

/-- **Triangular coherent inversion for `markedPtQuad`**: recovers the exact mixed-sector
coefficients of `markedPtQuad k μJ P` from its coherent trace values on `A_R`. -/
private theorem markedPtQuad_coeff_inversion {s n k : ℕ} (hks : k ≤ s) (hkq : k ≤ n + 2)
    (γ : Nat.Partition s) (hγcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hγrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (μc : Nat.Partition (s * (n + 1)))
    (hμc : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (μJ : Nat.Partition (s - k))
    (P : Matrix (Fin (s - k + (n + 2 - k)) → Fin (n + 2))
                (Fin (s - k + (n + 2 - k)) → Fin (n + 2)) ℂ)
    (hPreal : ∀ F G, star (P F G) = P F G) (hPherm : Pᴴ = P)
    (hPcomm : ∀ M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ,
      tensorMat (fun _ : Fin (s - k + (n + 2 - k)) => M) * P =
        P * tensorMat (fun _ : Fin (s - k + (n + 2 - k)) => M))
    (rhsVal : Finset (ℕ × ℕ) → ℂ)
    (hrhs : ∀ (R : Finset (ℕ × ℕ)), IsLegalRemoval (YoungDiagram.ofPartition γ) R →
      ∀ (η : Nat.Partition (s - R.card)),
        YoungDiagram.ofPartition η = removeDiag (YoungDiagram.ofPartition γ) R →
      let A_R := centralProj (d := n + 2) γ *
        branchLift (d := n + 1) (Nat.sub_le s R.card) (centralProj (d := n + 1) η)
      ∑ F : Fin s → Fin (n + 2),
        markedPtQuad k hks hkq μJ P (A_R *ᵥ Pi.single F 1)
          (Pi.single (fun _ : Fin (n + 2) => Fin.last (n + 1)) 1) =
        rhsVal R * Matrix.trace A_R)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    markedPtQuad k hks hkq μJ P a w =
      (((n + 1).factorial : ℂ) ^ s)⁻¹ *
        ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN a) w μc ν *
            ∑ R ∈ (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
              2) (YoungDiagram.ofPartition ν)).powerset,
              ((cohMatB (n + 2) (n + 2)
                (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
                  2) (YoungDiagram.ofPartition ν)) R : ℚ) : ℂ) *
              rhsVal R := by
  classical
  set γd := YoungDiagram.ofPartition γ
  let q := n + 2
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hc_ne : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hdual_card : ∀ (X : Finset (ℕ × ℕ)), IsLegalRemoval γd X →
      (dualStripDiag γd s q X).card = s * (n + 1) + q := fun X hX => by
    have hhor := dualStripDiag_isHorizStripOver hγcard hγcol hγrow hX
    have hsd := dualStripDiag_card_sdiff hγcard hγcol hγrow hX
    have hsub := YoungDiagram.cells_subset_iff.2 hhor.1
    have hcd := Finset.card_sdiff_of_subset hsub
    have hμcard : (compDiag γd s q).card = s * (n + 1) := by
      rw [compDiag_card_eq γd hγcol.le hγcard.le, hγcard,
        show s * q = s * (n + 1) + s by dsimp [q]; ring, Nat.add_sub_cancel]
    simp only [YoungDiagram.card] at hμcard ⊢; dsimp only [q] at hcd hsd hμcard ⊢; omega
  let dualPart (X : Finset (ℕ × ℕ)) (hX : IsLegalRemoval γd X) : Nat.Partition (s * (n + 1) + q) :=
    (dualStripDiag γd s q X).toPartition (hdual_card X hX)
  obtain ⟨cQ, hcQ⟩ := markedPtQuad_exists_coeff k hks hkq γ hγcol.le μJ P hPreal hPherm hPcomm
  -- Reduce the double sum in `hcQ` to `μ' = μc`
  have hcQ_single : ∀ (u : (Fin s → Fin q) → ℂ), centralProj (d := q) γ *ᵥ u = u →
      ∀ (w' : (Fin q → Fin q) → ℂ), IsSymT w' →
        markedPtQuad k hks hkq μJ P u w' =
          ∑ ν : Nat.Partition (s * (n + 1) + q), cQ ν * eigenW (dualTN u) w' μc ν := by
    intro u hu w' hw'
    rw [hcQ u hu w' hw', Finset.sum_eq_single μc]
    · intro μ' _ hne
      refine Finset.sum_eq_zero fun ν _ => ?_
      have h0 : eigenW (dualTN u) w' μ' ν = 0 := by
        unfold eigenW
        rw [centralIdempotent_mul_comm ν, map_mul, ← Matrix.mulVec_mulVec,
          tensorAction_blockLeftAlg_mulVec_prodT]
        have hμ0 : centralProj (d := q) μ' *ᵥ dualTN u = 0 := by
          rw [← hu]
          exact centralProj_mulVec_dualTN γ μ' (fun h => hne (ofPartition_injective
            (h.trans hμc.symm))) u
        change star (prodT (dualTN u) w') ⬝ᵥ (centralProj (d := q) ν *ᵥ prodT (centralProj (d :=
          q) μ' *ᵥ dualTN u) w') = 0
        rw [hμ0]
        have hp0 : prodT (0 : (Fin (s * (n + 1)) → Fin q) → ℂ) w' = 0 := by
          funext x; simp [prodT]
        rw [hp0, Matrix.mulVec_zero, dotProduct_zero]
      rw [h0, mul_zero]
    · simp
  -- Step 1: For every legal removal `R`, `c * ∑_{S ⊆ R, legal} C_{R, S} * cQ(dualPart S) =
  -- rhsVal R`
  let wy : (Fin q → Fin q) → ℂ := Pi.single (fun _ : Fin q => Fin.last (n + 1)) 1
  have hwy_sym : IsSymT wy := fun τ g => by
    simp only [wy, Pi.single_apply]
    have hiff : g ∘ ⇑τ = (fun _ : Fin q => Fin.last (n + 1)) ↔ g =
      (fun _ : Fin q => Fin.last (n + 1)) := by
      constructor
      · intro h; funext j; have := congrFun h (τ⁻¹ j); simpa using this
      · intro h; rw [h]; rfl
    simp only [hiff]
  let cQ' (X : Finset (ℕ × ℕ)) : ℂ :=
    if hX : IsLegalRemoval γd X then cQ (dualPart X hX) else 0
  have hC_eq : ∀ (R : Finset (ℕ × ℕ)) (hR : IsLegalRemoval γd R),
      c * ∑ S ∈ R.powerset, ((cohMatC q q R S : ℚ) : ℂ) * cQ' S = rhsVal R :=
    @coherent_eigenWeight_eq s n k hks hkq γ μc μJ P rhsVal hγcol hγrow hμc hrhs hγcard
      hdual_card cQ hcQ_single hwy_sym
  -- Step 2: Invert via `cohMatB` on every legal removal `T`
  have hB_inv : ∀ (T : Finset (ℕ × ℕ)) (hT : IsLegalRemoval γd T),
      c * cQ (dualPart T hT) =
        ∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) * rhsVal R :=
    @invert_coherent_branch_coefficients s n k γ rhsVal hγcol hγrow hdual_card cQ hC_eq
  -- Step 3: Substitute `cQ ν` back into `hcQ_single a ha w hw`!
  rw [hcQ_single a ha w hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases heig0 : eigenW (dualTN a) w μc ν = 0
  · simp [heig0]
  · have hhor_μν : IsHorizStripOver (YoungDiagram.ofPartition μc) (YoungDiagram.ofPartition ν) := by
      by_contra hc; exact heig0 (eigenW_eq_zero_of_not_horiz _ w hw hc)
    have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ q := by
      by_contra hc; exact heig0 (eigenW_eq_zero_of_lt_colLen _ w (not_le.1 hc))
    have hcard_sd : ((YoungDiagram.ofPartition ν).cells \ (compDiag γd s q).cells).card = q := by
      rw [← hμc, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor_μν.1)]
      have h1 := YoungDiagram.card_ofPartition ν
      have h2 := YoungDiagram.card_ofPartition μc
      simp only [YoungDiagram.card] at h1 h2; omega
    set T := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
    have hT_leg : IsLegalRemoval γd T :=
      stripOfDualDiag_isLegalRemoval hγcard hγcol hγrow (hμc ▸ hhor_μν) hνcol
    have hν_eq : YoungDiagram.ofPartition ν = dualStripDiag γd s q T :=
      (dualStripDiag_stripOfDualDiag hγcard hγcol hγrow (hμc ▸ hhor_μν) hcard_sd hνcol).symm
    have hνp : ν = dualPart T hT_leg := ofPartition_injective (by rw [hν_eq]; simp [dualPart])
    have hcQ_val : cQ ν = c⁻¹ * ∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) * rhsVal R := by
      rw [hνp, ← hB_inv T hT_leg, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    rw [hcQ_val]; ring

/-- **Export 3C-1 (exact mixed-sector expansion of `markedNormSq`)**. -/
theorem markedNormSq_eq_sum_eigenW {s n k : ℕ} (hks : k ≤ s) (hkq : k ≤ n + 2)
    (γ : Nat.Partition s) (hγcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hγrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (μc : Nat.Partition (s * (n + 1)))
    (hμc : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (J : Finset (ℕ × ℕ)) (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hJk : J.card = k)
    (μJ : Nat.Partition (s - k)) (hμJ : YoungDiagram.ofPartition μJ =
      removeDiag (YoungDiagram.ofPartition γ) J)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    ((s.descFactorial k : ℕ) : ℂ) * (((n + 2).choose k : ℕ) : ℂ) *
        markedNormSq k hks hkq μJ a w =
      (((n + 1).factorial : ℂ) ^ s)⁻¹ * (∏ x ∈ J, ((((n + 2 : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
        ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN a) w μc ν *
            ((markedContractionFactor (n + 2) J
              (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
                2) (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) := by
  classical
  set γd := YoungDiagram.ofPartition γ
  let q := n + 2
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  rw [markedNormSq_eq_markedPtQuad_one]
  have hinv := markedPtQuad_coeff_inversion hks hkq γ hγcol hγrow μc hμc μJ 1
    (fun F G => by simp [Matrix.one_apply]) Matrix.conjTranspose_one
    (fun M => by simp)
    (fun R => if J ⊆ R then ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) else 0)
    (fun R hR η hη => by
      have htr := (trace_markedPtQuad_coh hks hkq γ hγcol J hJ hJk μJ hμJ R hR η hη).1
      simpa only [markedNormSq_eq_markedPtQuad_one] using htr)
    a ha w hw
  rw [hinv]
  have hfact_eq : ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) =
      ((s.choose k : ℕ) : ℂ) * ((q.descFactorial k : ℕ) : ℂ) := by
    exact_mod_cast (show s.descFactorial k * q.choose k = s.choose k * q.descFactorial k by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose];
        ring)
  have hsch_ne : ((s.choose k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hks).ne'
  have hqdesc_ne : ((q.descFactorial k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (Nat.descFactorial_pos.2 hkq).ne'
  have hprod_ne : ∀ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ) ≠ 0 := fun x hx => by
    have hxγ : x ∈ γd.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hJ).symm ▸ hx)).1
    have hrow : x.1 < γd.colLen 0 := by
      have h1 : x.1 < γd.colLen x.2 := YoungDiagram.mem_iff_lt_colLen.1
        ((YoungDiagram.mem_cells _).1 hxγ)
      exact lt_of_lt_of_le h1 (γd.colLen_anti 0 x.2 (Nat.zero_le _))
    exact Int.cast_ne_zero.2 (by simp only [boxContent]; omega)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases heig0 : eigenW (dualTN a) w μc ν = 0
  · simp [heig0]
  · have hhor_μν : IsHorizStripOver (YoungDiagram.ofPartition μc) (YoungDiagram.ofPartition ν) := by
      by_contra hc; exact heig0 (eigenW_eq_zero_of_not_horiz _ w hw hc)
    have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ q := by
      by_contra hc; exact heig0 (eigenW_eq_zero_of_lt_colLen _ w (not_le.1 hc))
    set T := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
    have hT_leg : IsLegalRemoval γd T :=
      stripOfDualDiag_isLegalRemoval hγcard hγcol hγrow (hμc ▸ hhor_μν) hνcol
    have hInj : Set.InjOn boxContent (T : Set (ℕ × ℕ)) :=
      (boxContent_injOn_fullStrip γd).mono (Finset.coe_subset.2
        (subset_fullStrip_of_isLegalRemoval hT_leg))
    have hTq : T.card ≤ q := (card_le_rowLen_of_isLegalRemoval hT_leg).trans hγrow
    have hsum_B : ∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) *
          (if J ⊆ R then ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) else 0) =
        ((s.choose k : ℕ) : ℂ)⁻¹ *
          if J ⊆ T then
            ((sliceWeight J T : ℚ) : ℂ) *
              (∏ x ∈ J, ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ)) /
              ((q.descFactorial k : ℕ) : ℂ)
          else 0 := by
      have hfactor : ∀ R ∈ T.powerset,
          ((cohMatB q q T R : ℚ) : ℂ) *
            (if J ⊆ R then ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) else 0) =
          ((s.choose k : ℕ) : ℂ)⁻¹ *
            (((cohMatB q q T R * (if J ⊆ R then sliceWeight J R else 0) : ℚ) : ℂ)) := fun R _ => by
        split_ifs <;> simp [div_eq_inv_mul]; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ← Rat.cast_sum,
        sum_cohMatB_mul_sliceWeight q q hInj hTq, hJk]
      split_ifs
      · simp [Rat.cast_div, Rat.cast_mul, Rat.cast_prod]
      · simp
    rw [hsum_B]
    by_cases hJT : J ⊆ T
    · rw [ite_eq_left hJT]
      simp only [markedContractionFactor, hJT, ↓reduceIte, Rat.cast_mul, Rat.cast_prod,
        Rat.cast_div]
      have hprod_cancel : (∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
            (∏ x ∈ J, ((((2 * q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) /
              ((q : ℂ) + ((boxContent x : ℚ) : ℂ))) =
          ∏ x ∈ J, ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x hx => ?_
        have h1 : ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ) = (q : ℂ) +
          ((boxContent x : ℚ) : ℂ) := by
          push_cast; ring
        have h2 : ((((2 * q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) =
            ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) := by
          push_cast; ring
        rw [h2, ← h1, mul_div_cancel₀ _ (hprod_ne x hx)]
      calc ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
              ((((n + 1).factorial : ℂ) ^ s)⁻¹ *
                (eigenW (dualTN a) w μc ν *
                  (((s.choose k : ℕ) : ℂ)⁻¹ *
                    (((sliceWeight J T : ℚ) : ℂ) *
                      (∏ x ∈ J, ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ)) /
                      ((q.descFactorial k : ℕ) : ℂ)))))
          = (((n + 1).factorial : ℂ) ^ s)⁻¹ * eigenW (dualTN a) w μc ν *
              (((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) /
                (((s.choose k : ℕ) : ℂ) * ((q.descFactorial k : ℕ) : ℂ))) *
              (((sliceWeight J T : ℚ) : ℂ) *
                ∏ x ∈ J, ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ)) := by ring
        _ = (((n + 1).factorial : ℂ) ^ s)⁻¹ * eigenW (dualTN a) w μc ν * 1 *
              (((sliceWeight J T : ℚ) : ℂ) *
                ((∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
                  ∏ x ∈ J, ((((2 * q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) /
                    ((q : ℂ) + ((boxContent x : ℚ) : ℂ)))) := by
            rw [hfact_eq, div_self (mul_ne_zero hsch_ne hqdesc_ne), hprod_cancel]
        _ = _ := by
            simp only [Rat.cast_add, Rat.cast_natCast, Rat.cast_intCast]; ring
    · simp [markedContractionFactor, hJT]

/-- Rational triangular-inversion identity for `transposedProjEig`: evaluates
`∑_{R ⊆ T} B_{T, R} * 1_{J ⊆ R} * w(J, R) * ∏_{x ∈ R \ J} oldStripFactor μ ν x` in `ℚ`. -/
private theorem sum_cohMatB_mul_sliceWeight_oldStripFactor (q s k : ℕ) (_hks : k ≤ s) (hkq : k ≤ q)
    (μ ν : YoungDiagram) (hμcard : μ.card = s - k)
    {J T : Finset (ℕ × ℕ)} (hJT : J ⊆ T) (hJk : J.card = k) (_hTq : T.card ≤ q) :
    ∑ R ∈ T.powerset, cohMatB q q T R *
        (if J ⊆ R then
          sliceWeight J R / ((s.choose k : ℕ) : ℚ) *
            (hookDimQ ν / ((((s - k + (q - k)).choose (q - k) : ℕ) : ℚ) * hookDimQ μ)) *
            ∏ x ∈ R \ J, oldStripFactor μ ν x
        else 0) =
      ((s.choose k : ℕ) : ℚ)⁻¹ * ((q.descFactorial k : ℕ) : ℚ)⁻¹ *
        sliceWeight J T *
        (∏ x ∈ J, (((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ)) *
        transposedProjEig q (q - k) μ ν (T \ J) := by
  set T' := T \ J
  let p' := q - k
  have hJleT : k ≤ T.card := hJk ▸ Finset.card_le_card hJT
  have hT'card : T'.card = T.card - k := by rw [Finset.card_sdiff_of_subset hJT, hJk]
  have hdesc_split : q.descFactorial T.card = q.descFactorial k * p'.descFactorial T'.card := by
    have hadd : ∀ a b, q.descFactorial (a + b) = q.descFactorial a * (q - a).descFactorial b := by
      intro a b; induction b with
      | zero => simp
      | succ b ih =>
        rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
          show q - (a + b) = q - a - b by omega]; ring
    have h1 := hadd k T'.card
    rwa [show k + T'.card = T.card by omega] at h1
  rw [← Finset.sum_filter_add_sum_filter_not T.powerset (fun R => J ⊆ R)]
  have h0 : ∑ R ∈ T.powerset.filter (fun R => ¬ J ⊆ R), cohMatB q q T R *
        (if J ⊆ R then
          sliceWeight J R / ((s.choose k : ℕ) : ℚ) *
            (hookDimQ ν / ((((s - k + p').choose p' : ℕ) : ℚ) * hookDimQ μ)) *
            ∏ x ∈ R \ J, oldStripFactor μ ν x
        else 0) = 0 :=
    Finset.sum_eq_zero fun R hR => by simp [(Finset.mem_filter.1 hR).2]
  rw [h0, add_zero]
  have hbij : ∑ R ∈ T.powerset.filter (fun R => J ⊆ R), cohMatB q q T R *
        (if J ⊆ R then
          sliceWeight J R / ((s.choose k : ℕ) : ℚ) *
            (hookDimQ ν / ((((s - k + p').choose p' : ℕ) : ℚ) * hookDimQ μ)) *
            ∏ x ∈ R \ J, oldStripFactor μ ν x
        else 0) =
      ∑ K ∈ T'.powerset,
        (((s.choose k : ℕ) : ℚ)⁻¹ * ((q.descFactorial k : ℕ) : ℚ)⁻¹ * sliceWeight J T *
          (∏ x ∈ J, (((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ)) *
          (hookDimQ ν / ((((s - k + p').choose p' : ℕ) : ℚ) * hookDimQ μ)) *
          (1 / ((p'.descFactorial T'.card : ℕ) : ℚ))) *
        ((-1 : ℚ) ^ (T'.card - K.card) * sliceWeight K T' *
          (∏ x ∈ K, ((((q + p' : ℤ) - (T'.card : ℤ) + boxContent x : ℤ) : ℚ) *
            oldStripFactor μ ν x)) *
          (∏ x ∈ T' \ K, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) := by
    refine Finset.sum_bij (fun R _ => R \ J) ?_ ?_ ?_ ?_
    · intro R hR
      exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff
        (Finset.mem_powerset.1 (Finset.mem_filter.1 hR).1) Subset.rfl)
    · intro R₁ hR₁ R₂ hR₂ heq
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.1 hR₁).2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.1 hR₂).2, heq]
    · intro K hK
      have hKT' := Finset.mem_powerset.1 hK
      have hdisj : Disjoint J K := Finset.disjoint_left.2 fun x hxJ hxK =>
        (Finset.mem_sdiff.1 (hKT' hxK)).2 hxJ
      refine ⟨J ∪ K, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.union_subset hJT (hKT'.trans Finset.sdiff_subset)), Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hdisj⟩
    · intro R hR
      obtain ⟨hRT', hJR⟩ := Finset.mem_filter.1 hR
      have hRT := Finset.mem_powerset.1 hRT'
      set K := R \ J
      have hR_split : R = J ∪ K := (Finset.union_sdiff_of_subset hJR).symm
      have hdisjJK : Disjoint J K := Finset.disjoint_sdiff
      have hTR_eq : T \ R = T' \ K := by ext x; simp only [T', K, Finset.mem_sdiff]; tauto
      have hcard_diff : T.card - R.card = T'.card - K.card := by
        have h1 : R.card = k + K.card := by rw [hR_split, Finset.card_union_of_disjoint hdisjJK,
          hJk]
        omega
      have hsw : sliceWeight R T * sliceWeight J R = sliceWeight J T * sliceWeight K T' := by
        have h := sliceWeight_mul_sliceWeight hJR hRT; linarith
      have hprodR : ∏ x ∈ R, (((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) =
          (∏ x ∈ J, (((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ)) *
          (∏ x ∈ K, (((q + p' : ℤ) - (T'.card : ℤ) + boxContent x : ℤ) : ℚ)) := by
        conv_lhs => rw [hR_split, Finset.prod_union hdisjJK]
        congr 1; refine Finset.prod_congr rfl fun x _ => ?_
        have : (q + q : ℤ) - (T.card : ℤ) + boxContent x = (q + p' : ℤ) - (T'.card : ℤ) +
          boxContent x := by omega
        rw [this]
      rw [ite_eq_left hJR, cohMatB, ite_eq_left hRT, hdesc_split, Nat.cast_mul, hTR_eq, hcard_diff,
        hprodR, Finset.prod_mul_distrib]
      have hre : ∀ (a b c d e f g h i j k m n : ℚ),
          b * h = m * n →
          a * b / (c * d) * (e * f) * g * (h / i * j * k) =
            (i⁻¹ * c⁻¹ * m * e * j * (1 / d)) * (a * n * (f * k) * g) := by
        intro a b c d e f g h i j k m n hbh
        calc a * b / (c * d) * (e * f) * g * (h / i * j * k)
            = (b * h) * (i⁻¹ * c⁻¹ * e * j * (1 / d) * (a * (f * k) * g)) := by
                simp only [div_eq_mul_inv, mul_inv]; ring
          _ = (m * n) * (i⁻¹ * c⁻¹ * e * j * (1 / d) * (a * (f * k) * g)) := by rw [hbh]
          _ = (i⁻¹ * c⁻¹ * m * e * j * (1 / d)) * (a * n * (f * k) * g) := by ring
      exact hre _ _ _ _ _ _ _ _ _ _ _ _ _ hsw
  rw [hbij, ← Finset.mul_sum, transposedProjEig, hμcard]
  have hfin : ∀ (a b c d e f g : ℚ), (a * b * c * d * e * f) * g = a * b * c * d * (e * f * g) :=
    fun _ _ _ _ _ _ _ => by ring
  exact hfin _ _ _ _ _ _ _

/-- **Export 3C-2 (exact mixed-sector expansion of `markedPtQuad (centralProj ν₀)`)**. -/
theorem markedTransposedProj_eq_sum_eigenW {s n k : ℕ} (hks : k ≤ s) (hkq : k ≤ n + 2)
    (γ : Nat.Partition s) (hγcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hγrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (μc : Nat.Partition (s * (n + 1)))
    (hμc : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (J : Finset (ℕ × ℕ)) (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hJk : J.card = k)
    (μJ : Nat.Partition (s - k)) (hμJ : YoungDiagram.ofPartition μJ =
      removeDiag (YoungDiagram.ofPartition γ) J)
    (ν₀ : Nat.Partition (s - k + (n + 2 - k)))
    (hhor_μν₀ : IsHorizStripOver (YoungDiagram.ofPartition μJ) (YoungDiagram.ofPartition ν₀))
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    ((s.descFactorial k : ℕ) : ℂ) * (((n + 2).choose k : ℕ) : ℂ) *
        markedPtQuad k hks hkq μJ (centralProj (d := n + 2) ν₀) a w =
      (((n + 1).factorial : ℂ) ^ s)⁻¹ * (∏ x ∈ J, ((((n + 2 : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
        ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN a) w μc ν *
            ((markedContractionFactor (n + 2) J
              (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
                2) (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) *
            ((transposedProjEig (n + 2) (n + 2 - k) (YoungDiagram.ofPartition μJ)
              (YoungDiagram.ofPartition ν₀)
              (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
                2) (YoungDiagram.ofPartition ν) \ J) : ℚ) : ℂ) := by
  classical
  set γd := YoungDiagram.ofPartition γ
  let q := n + 2
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hPreal : ∀ F G, star (centralProj (d := q) ν₀ F G) = centralProj (d := q) ν₀ F G :=
    fun F G =>
    star_centralProj_apply (D := q) ν₀ F G
  have hPherm : (centralProj (d := q) ν₀)ᴴ = centralProj (d := q) ν₀ := centralProj_conjTranspose ν₀
  have hPcomm : ∀ M : Matrix (Fin q) (Fin q) ℂ,
      tensorMat (fun _ : Fin (s - k + (q - k)) => M) * centralProj (d := q) ν₀ =
        centralProj (d := q) ν₀ * tensorMat (fun _ : Fin (s - k + (q - k)) => M) := fun M =>
    (tensorAction_mul_tensorMat (centralIdempotent ν₀) M).symm
  have hinv := markedPtQuad_coeff_inversion hks hkq γ hγcol hγrow μc hμc μJ (centralProj (d :=
    q) ν₀)
    hPreal hPherm hPcomm
    (fun R => if J ⊆ R then
      ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) *
        (spechtChar ν₀ 1 / ((((s - k + (q - k)).choose (q - k) : ℕ) : ℂ) * spechtChar μJ 1)) *
        ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
          (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)
      else 0)
    (fun R hR η hη => (trace_markedPtQuad_coh hks hkq γ hγcol J hJ hJk μJ hμJ R hR η hη).2 ν₀
      hhor_μν₀)
    a ha w hw
  rw [hinv]
  have hfact_eq : ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) =
      ((s.choose k : ℕ) : ℂ) * ((q.descFactorial k : ℕ) : ℂ) := by
    exact_mod_cast (show s.descFactorial k * q.choose k = s.choose k * q.descFactorial k by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose];
        ring)
  have hsch_ne : ((s.choose k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hks).ne'
  have hqdesc_ne : ((q.descFactorial k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (Nat.descFactorial_pos.2 hkq).ne'
  have hprod_ne : ∀ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ) ≠ 0 := fun x hx => by
    have hxγ : x ∈ γd.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hJ).symm ▸ hx)).1
    have hrow : x.1 < γd.colLen 0 := by
      have h1 : x.1 < γd.colLen x.2 := YoungDiagram.mem_iff_lt_colLen.1
        ((YoungDiagram.mem_cells _).1 hxγ)
      exact lt_of_lt_of_le h1 (γd.colLen_anti 0 x.2 (Nat.zero_le _))
    exact Int.cast_ne_zero.2 (by simp only [boxContent]; omega)
  have hfν₀ : spechtChar ν₀ 1 = ((hookDimQ (YoungDiagram.ofPartition ν₀) : ℚ) : ℂ) := by
    rw [spechtChar_one_eq_natCast, ← Rat.cast_natCast (α := ℂ), ← hookDimQ_eq_finrank]
  have hfμJ : spechtChar μJ 1 = ((hookDimQ (YoungDiagram.ofPartition μJ) : ℚ) : ℂ) := by
    rw [spechtChar_one_eq_natCast, ← Rat.cast_natCast (α := ℂ), ← hookDimQ_eq_finrank]
  have hμJ_card : (YoungDiagram.ofPartition μJ).card = s - k := YoungDiagram.card_ofPartition μJ
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases heig0 : eigenW (dualTN a) w μc ν = 0
  · simp [heig0]
  · have hhor_μν : IsHorizStripOver (YoungDiagram.ofPartition μc) (YoungDiagram.ofPartition ν) := by
      by_contra hc; exact heig0 (eigenW_eq_zero_of_not_horiz _ w hw hc)
    have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ q := by
      by_contra hc; exact heig0 (eigenW_eq_zero_of_lt_colLen _ w (not_le.1 hc))
    set T := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
    have hT_leg : IsLegalRemoval γd T :=
      stripOfDualDiag_isLegalRemoval hγcard hγcol hγrow (hμc ▸ hhor_μν) hνcol
    have hTq : T.card ≤ q := (card_le_rowLen_of_isLegalRemoval hT_leg).trans hγrow
    by_cases hJT : J ⊆ T
    · have hsum_Q := congrArg (fun r : ℚ => (r : ℂ))
        (sum_cohMatB_mul_sliceWeight_oldStripFactor q s k hks hkq (YoungDiagram.ofPartition μJ)
          (YoungDiagram.ofPartition ν₀) hμJ_card hJT hJk hTq)
      have hsum_R : ∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) *
            (if J ⊆ R then
              ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) *
                (spechtChar ν₀ 1 / ((((s - k + (q - k)).choose (q - k) : ℕ) : ℂ) *
                  spechtChar μJ 1)) *
                ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
                  (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)
            else 0) =
          ((s.choose k : ℕ) : ℂ)⁻¹ * ((q.descFactorial k : ℕ) : ℂ)⁻¹ *
            ((sliceWeight J T : ℚ) : ℂ) *
            (∏ x ∈ J, ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ)) *
            ((transposedProjEig q (q - k) (YoungDiagram.ofPartition μJ)
              (YoungDiagram.ofPartition ν₀) (T \ J) : ℚ) : ℂ) := by
        simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_prod] at hsum_Q
        rw [← hsum_Q, Rat.cast_sum]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [Rat.cast_mul]; congr 1
        by_cases hJR : J ⊆ R
        · rw [ite_eq_left hJR, ite_eq_left hJR, hfν₀, hfμJ]
          simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_prod]
        · rw [ite_eq_right hJR, ite_eq_right hJR, Rat.cast_zero]
      rw [hsum_R]
      simp only [markedContractionFactor, hJT, ↓reduceIte, Rat.cast_mul, Rat.cast_prod,
        Rat.cast_div]
      have hprod_cancel : (∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
            (∏ x ∈ J, ((((2 * q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) /
              ((q : ℂ) + ((boxContent x : ℚ) : ℂ))) =
          ∏ x ∈ J, ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x hx => ?_
        have h1 : ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ) = (q : ℂ) +
          ((boxContent x : ℚ) : ℂ) := by
          push_cast; ring
        have h2 : ((((2 * q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) =
            ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) := by
          push_cast; ring
        rw [h2, ← h1, mul_div_cancel₀ _ (hprod_ne x hx)]
      calc ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
              ((((n + 1).factorial : ℂ) ^ s)⁻¹ *
                (eigenW (dualTN a) w μc ν *
                  (((s.choose k : ℕ) : ℂ)⁻¹ * ((q.descFactorial k : ℕ) : ℂ)⁻¹ *
                    ((sliceWeight J T : ℚ) : ℂ) *
                    (∏ x ∈ J, ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ)) *
                    ((transposedProjEig q (q - k) (YoungDiagram.ofPartition μJ)
                      (YoungDiagram.ofPartition ν₀) (T \ J) : ℚ) : ℂ))))
          = (((n + 1).factorial : ℂ) ^ s)⁻¹ * eigenW (dualTN a) w μc ν *
              (((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) /
                (((s.choose k : ℕ) : ℂ) * ((q.descFactorial k : ℕ) : ℂ))) *
              (((sliceWeight J T : ℚ) : ℂ) *
                (∏ x ∈ J, ((((q + q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ)) *
                ((transposedProjEig q (q - k) (YoungDiagram.ofPartition μJ)
                  (YoungDiagram.ofPartition ν₀) (T \ J) : ℚ) : ℂ)) := by ring
        _ = (((n + 1).factorial : ℂ) ^ s)⁻¹ * eigenW (dualTN a) w μc ν * 1 *
              (((sliceWeight J T : ℚ) : ℂ) *
                ((∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
                  ∏ x ∈ J, ((((2 * q : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) /
                    ((q : ℂ) + ((boxContent x : ℚ) : ℂ))) *
                ((transposedProjEig q (q - k) (YoungDiagram.ofPartition μJ)
                  (YoungDiagram.ofPartition ν₀) (T \ J) : ℚ) : ℂ)) := by
            rw [hfact_eq, div_self (mul_ne_zero hsch_ne hqdesc_ne), hprod_cancel]
        _ = _ := by
            simp only [Rat.cast_add, Rat.cast_natCast, Rat.cast_intCast]; ring
    · have hsum0 : ∑ R ∈ T.powerset, ((cohMatB q q T R : ℚ) : ℂ) *
            (if J ⊆ R then
              ((sliceWeight J R : ℚ) : ℂ) / ((s.choose k : ℕ) : ℂ) *
                (spechtChar ν₀ 1 / ((((s - k + (q - k)).choose (q - k) : ℕ) : ℂ) *
                  spechtChar μJ 1)) *
                ∏ x ∈ R \ J, ((oldStripFactor (YoungDiagram.ofPartition μJ)
                  (YoungDiagram.ofPartition ν₀) x : ℚ) : ℂ)
            else 0) = 0 :=
        Finset.sum_eq_zero fun R hR => by
          have hnot : ¬ J ⊆ R := fun h => hJT (h.trans (Finset.mem_powerset.1 hR))
          simp [hnot]
      rw [hsum0]; simp [markedContractionFactor, hJT]

end CoherentEvalAndInversion

/-! ### Section 4: Soundness of Families 1 (`markedRank`) and 3 (`signedResidual`), and term
dispatcher -/

end Lieb.Durfee
