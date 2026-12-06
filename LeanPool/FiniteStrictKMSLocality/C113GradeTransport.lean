/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Ordered Clifford products and exterior grade transport
-/

@[expose] public section

open Function Module Set

noncomputable section

namespace C113

variable {A M : Type*} [Ring A]

/-- Product in increasing tuple-index order, in a possibly noncommutative algebra. -/
def orderedProduct {p : ℕ} (v : Fin p → A) : A := (List.ofFn v).prod

/-- Distinct entries of the tuple anticommute. -/
def AnticommutingTuple {I : Type*} (v : I → A) : Prop :=
  Pairwise (fun i j => v i * v j = - (v j * v i))

private theorem orderedProduct_adjacentSwap :
    ∀ {n : ℕ} (v : Fin (n + 1) → A), AnticommutingTuple v →
      ∀ i : Fin n, orderedProduct (v ∘ Equiv.swap i.castSucc i.succ) = -orderedProduct v := by
  intro n
  induction n with
  | zero =>
      intro v hv i
      exact Fin.elim0 i
  | succ n ih =>
      intro v hv i
      refine Fin.cases ?_ (fun k => ?_) i
      · have htail : ∀ j : Fin n,
            Equiv.swap (0 : Fin (n + 2)) (Fin.succ (0 : Fin (n + 1))) j.succ.succ =
              j.succ.succ := by
          intro j
          apply Equiv.swap_apply_of_ne_of_ne
          · exact Fin.succ_ne_zero _
          · exact (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
        have hne : (0 : Fin (n + 2)) ≠ Fin.succ (0 : Fin (n + 1)) := (Fin.succ_ne_zero _).symm
        unfold orderedProduct
        simp only [Fin.castSucc_zero, List.ofFn_succ, List.prod_cons, Function.comp_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right, htail]
        rw [← mul_assoc, ← mul_assoc, hv hne.symm, neg_mul]
      · have hcast : k.succ.castSucc = k.castSucc.succ := Fin.succ_castSucc _
        have hhead :
            Equiv.swap k.castSucc.succ k.succ.succ (0 : Fin (n + 2)) = 0 :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
        have htail (j : Fin (n + 1)) :
            Equiv.swap k.castSucc.succ k.succ.succ j.succ =
              (Equiv.swap k.castSucc k.succ j).succ := by
          by_cases hk : j = k.castSucc
          · subst j
            simp
          by_cases hks : j = k.succ
          · subst j
            simp
          rw [Equiv.swap_apply_of_ne_of_ne hk hks,
            Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hk)
              ((Fin.succ_injective _).ne hks)]
        have hanti : AnticommutingTuple (fun j : Fin (n + 1) => v j.succ) :=
          fun _ _ h => hv ((Fin.succ_injective _).ne h)
        have hrec := ih (fun j : Fin (n + 1) => v j.succ) hanti k
        rw [hcast]
        unfold orderedProduct at hrec ⊢
        rw [List.ofFn_succ (f := v ∘ Equiv.swap k.castSucc.succ k.succ.succ),
          List.ofFn_succ (f := v)]
        simp only [List.prod_cons, Function.comp_apply, hhead, htail]
        exact (congrArg (fun w => v 0 * w) hrec).trans (mul_neg _ _)

/-- Reordering an anticommuting tuple gives exactly the parity of the permutation. -/
theorem orderedProduct_perm {p : ℕ} (v : Fin p → A) (hv : AnticommutingTuple v)
    (σ : Equiv.Perm (Fin p)) :
    orderedProduct (v ∘ σ) = Equiv.Perm.sign σ • orderedProduct v := by
  cases p with
  | zero =>
      have hσ : σ = 1 := Subsingleton.elim _ _
      simp [hσ]
  | succ n =>
      have hmem : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        trivial
      let P (τ : Equiv.Perm (Fin (n + 1))) : Prop :=
        ∀ (w : Fin (n + 1) → A), AnticommutingTuple w →
          orderedProduct (w ∘ τ) = Equiv.Perm.sign τ • orderedProduct w
      refine (Submonoid.closure_induction (motive := fun τ _ => P τ) ?_ ?_ ?_ hmem) v hv
      · rintro _ ⟨i, rfl⟩ w hw
        have hi : i.castSucc ≠ i.succ := by
          intro h
          have hval := congrArg Fin.val h
          simp at hval
        rw [Equiv.Perm.sign_swap hi]
        simpa using orderedProduct_adjacentSwap w hw i
      · intro w hw
        simp
      · intro τ υ _ _ hτ hυ w hw
        have hwτ : AnticommutingTuple (w ∘ τ) :=
          fun _ _ hij => hw (τ.injective.ne hij)
        calc
          orderedProduct (w ∘ (τ * υ)) = orderedProduct ((w ∘ τ) ∘ υ) := rfl
          _ = Equiv.Perm.sign υ • orderedProduct (w ∘ τ) := hυ _ hwτ
          _ = Equiv.Perm.sign (τ * υ) • orderedProduct w := by
            rw [hτ _ hw, smul_smul, map_mul, mul_comm (Equiv.Perm.sign υ)]

variable [Algebra ℂ A]

/-- The normalized antisymmetrization of ordered multiplication. -/
def cliffordAlternating (p : ℕ) : A [⋀^Fin p]→ₗ[ℂ] A :=
  ((p.factorial : ℂ)⁻¹) • (MultilinearMap.mkPiAlgebraFin ℂ p A).alternatization

/-- Antisymmetrization is the original product on pairwise anticommuting entries. -/
theorem cliffordAlternating_apply {p : ℕ} (v : Fin p → A) (hv : AnticommutingTuple v) :
    cliffordAlternating p v = orderedProduct v := by
  rw [cliffordAlternating, smul_apply, MultilinearMap.alternatization_apply]
  have hterm (σ : Equiv.Perm (Fin p)) :
      Equiv.Perm.sign σ • (MultilinearMap.mkPiAlgebraFin ℂ p A).domDomCongr σ v =
        orderedProduct v := by
    change Equiv.Perm.sign σ • orderedProduct (v ∘ σ) = _
    rw [orderedProduct_perm v hv σ, smul_smul, Int.units_mul_self, one_smul]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hn : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  rw [inv_mul_cancel₀ hn, one_smul]

variable [AddCommGroup M] [Module ℂ M]

/-- Send an exterior blade to the normalized antisymmetrized product of the
images under the specified Clifford-linear evaluation. -/
def cliffordBlade (p : ℕ) (f : M →ₗ[ℂ] A) : ⋀[ℂ]^p M →ₗ[ℂ] A :=
  exteriorPower.alternatingMapLinearEquiv ((cliffordAlternating p).compLinearMap f)

/-- Evaluation on an actual anticommuting blade needs no antisymmetrization. -/
theorem cliffordBlade_apply {p : ℕ} (f : M →ₗ[ℂ] A) (v : Fin p → M)
    (hv : AnticommutingTuple (f ∘ v)) :
    cliffordBlade p f (exteriorPower.ιMulti ℂ p v) = orderedProduct (f ∘ v) := by
  rw [cliffordBlade, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  exact cliffordAlternating_apply _ hv

/-- The ordered product has a homogeneous degree-`p` expansion whose
coefficients are exactly determinants of the corresponding coordinate minors.
The determinant is written with output indices as rows. -/
theorem orderedProduct_eq_det_sum {I : Type*} [Fintype I] [LinearOrder I] {p : ℕ}
    (b : Basis I ℂ M) (f : M →ₗ[ℂ] A) (v : Fin p → M)
    (hb : AnticommutingTuple (f ∘ b)) (hv : AnticommutingTuple (f ∘ v)) :
    orderedProduct (f ∘ v) =
      ∑ s : powersetCard I p,
        (Matrix.of fun j i => b.coord (powersetCard.ofFinEmbEquiv.symm s j) (v i)).det •
          orderedProduct (fun j => f (b (powersetCard.ofFinEmbEquiv.symm s j))) := by
  rw [← cliffordBlade_apply f v hv]
  let w := exteriorPower.ιMulti ℂ p v
  let B := b.exteriorPower p
  change cliffordBlade p f w = _
  calc
    cliffordBlade p f w = cliffordBlade p f (∑ s, B.repr w s • B s) :=
      congrArg (cliffordBlade p f) (B.sum_repr w).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hs : AnticommutingTuple (f ∘ (b ∘ ⇑(powersetCard.ofFinEmbEquiv.symm s))) :=
        fun _ _ hij => hb ((powersetCard.ofFinEmbEquiv.symm s).injective.ne hij)
      have hdet :
          (Matrix.of fun i j => b.coord (powersetCard.ofFinEmbEquiv.symm s j) (v i)).det =
          (Matrix.of fun j i => b.coord (powersetCard.ofFinEmbEquiv.symm s j) (v i)).det := by
        exact (Matrix.det_transpose _).symm
      simp only [B, w, map_smul, exteriorPower.basis_repr_apply,
        exteriorPower.ιMultiDual_apply_ιMulti, hdet, exteriorPower.basis_apply,
        exteriorPower.ιMulti_family, cliffordBlade_apply f _ hs]
      rfl

/-- A complex algebra map that acts by a coefficient matrix on the degree-one
generators acts by the ordered minors on every homogeneous Clifford grade. -/
theorem orderedProduct_map_eq_det_sum {I : Type*} [Fintype I] [LinearOrder I] {p : ℕ}
    (c : I → A) (hc : AnticommutingTuple c) (g : A →ₐ[ℂ] A) (T : Matrix I I ℂ)
    (hT : ∀ i, g (c i) = ∑ j, T j i • c j) (t : powersetCard I p) :
    g (orderedProduct (fun i => c (powersetCard.ofFinEmbEquiv.symm t i))) =
      ∑ s : powersetCard I p,
        (Matrix.of fun j i => T (powersetCard.ofFinEmbEquiv.symm s j)
          (powersetCard.ofFinEmbEquiv.symm t i)).det •
          orderedProduct (fun j => c (powersetCard.ofFinEmbEquiv.symm s j)) := by
  let b := Pi.basisFun ℂ I
  let f := b.constr ℂ c
  let v : Fin p → I → ℂ := fun i j => T j (powersetCard.ofFinEmbEquiv.symm t i)
  have hFb (j : I) : f (b j) = c j := b.constr_basis ℂ c j
  have hFv (i : Fin p) : f (v i) = g (c (powersetCard.ofFinEmbEquiv.symm t i)) := by
    change b.constr ℂ c (v i) = _
    rw [Basis.constr_apply_fintype]
    simpa only [b, Pi.basisFun_equivFun, LinearEquiv.refl_apply, v] using
      (hT (powersetCard.ofFinEmbEquiv.symm t i)).symm
  have hb : AnticommutingTuple (f ∘ b) := by
    simpa only [AnticommutingTuple, Function.comp_apply, hFb] using hc
  have hv : AnticommutingTuple (f ∘ v) := by
    intro i j hij
    simp only [Function.comp_apply, hFv]
    have h := hc ((powersetCard.ofFinEmbEquiv.symm t).injective.ne hij)
    simpa only [map_mul, map_neg] using congrArg g h
  calc
    g (orderedProduct (fun i => c (powersetCard.ofFinEmbEquiv.symm t i))) =
        orderedProduct (fun i => g (c (powersetCard.ofFinEmbEquiv.symm t i))) := by
      simp only [orderedProduct, map_list_prod, List.map_ofFn]
      rfl
    _ = orderedProduct (f ∘ v) := by
      congr 1
      funext i
      exact (hFv i).symm
    _ = _ := by
      simpa only [hFb, b, Basis.coord_apply, Pi.basisFun_repr, v] using
        orderedProduct_eq_det_sum b f v hb hv

/-- Conjugation by explicit two-sided inverses, as an algebra homomorphism. -/
def conjugationAlgHom (U V : A) (hUV : U * V = 1) (hVU : V * U = 1) : A →ₐ[ℂ] A where
  toFun X := U * X * V
  map_one' := by simp [hUV]
  map_mul' X Y := by
    change U * (X * Y) * V = (U * X * V) * (U * Y * V)
    calc
      U * (X * Y) * V = U * X * (V * U) * Y * V := by simp only [hVU, mul_one, mul_assoc]
      _ = (U * X * V) * (U * Y * V) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp only [mul_add, add_mul]
  commutes' r := by
    change U * algebraMap ℂ A r * V = algebraMap ℂ A r
    rw [← Algebra.commutes r U, mul_assoc, hUV, mul_one]

/-- Exact grade transport by modular conjugation from its degree-one formula. -/
theorem orderedProduct_conjugate_eq_det_sum {I : Type*} [Fintype I] [LinearOrder I] {p : ℕ}
    (c : I → A) (hc : AnticommutingTuple c) (U V : A) (hUV : U * V = 1) (hVU : V * U = 1)
    (T : Matrix I I ℂ) (hT : ∀ i, U * c i * V = ∑ j, T j i • c j)
    (t : powersetCard I p) :
    U * orderedProduct (fun i => c (powersetCard.ofFinEmbEquiv.symm t i)) * V =
      ∑ s : powersetCard I p,
        (Matrix.of fun j i => T (powersetCard.ofFinEmbEquiv.symm s j)
          (powersetCard.ofFinEmbEquiv.symm t i)).det •
          orderedProduct (fun j => c (powersetCard.ofFinEmbEquiv.symm s j)) :=
  orderedProduct_map_eq_det_sum c hc (conjugationAlgHom U V hUV hVU) T hT t

end C113
