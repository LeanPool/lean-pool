/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Prop14.Fourier

/-!
# Singleton tallies and local kernels (Lemmas 3.1 and 4.1)

For a vertex set `S` and a (pairing) adjacency `A`, a row `i` is a *singleton row* of `S` if
exactly one of its stubs lands in `S`; it is *attached* at the column `j ∈ S` receiving that
stub. `h_j` counts the singleton rows attached at `j`, and `S = Z ⊔ J ⊔ H` according as
`h_j = 0, 1, ≥ 2`; `m` is the number of singleton rows and `m_H = ∑_{j ∈ H} h_j`.
`kerOn A Z ℓ` counts the kernel vectors modulo `ℓ` supported in `Z` (`|ker_ℓ B_Z|`).
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix

variable {n : ℕ}

/-- The number of stubs of row `i` landing in `S`. -/
def rowCnt (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  ∑ j ∈ S, A i j

/-- Row `i` is a singleton row of `S`, attached at the column `j`. -/
def SingAt (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) (i j : Fin n) : Prop :=
  j ∈ S ∧ rowCnt A S i = 1 ∧ A i j = 1

instance (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) (i j : Fin n) :
    Decidable (SingAt A S i j) := by
  unfold SingAt; infer_instance

/-- `h_j`: singleton rows attached at `j`. -/
def hCnt (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) (j : Fin n) : ℕ :=
  (univ.filter fun i => SingAt A S i j).card

/-- `Z = {j ∈ S : h_j = 0}`. -/
def zSet (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun j => hCnt A S j = 0

/-- `J = {j ∈ S : h_j = 1}`. -/
def jSet (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun j => hCnt A S j = 1

/-- `H = {j ∈ S : h_j ≥ 2}`. -/
def hSet (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun j => 2 ≤ hCnt A S j

/-- `m`: the number of singleton rows. -/
def mCnt (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : ℕ :=
  (univ.filter fun i => rowCnt A S i = 1).card

/-- `m_H = ∑_{j ∈ H} h_j`. -/
def mHCnt (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : ℕ :=
  ∑ j ∈ hSet A S, hCnt A S j

/-- `|ker_ℓ B_Z|`: kernel vectors modulo `ℓ` supported in `Z`. -/
noncomputable def kerOn (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) (ℓ : ℕ) [NeZero ℓ] :
    ℕ :=
  (univ.filter fun x : Fin n → ZMod ℓ =>
    (∀ i, i ∉ Z → x i = 0) ∧ A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ x = 0).card

/-- A degree-three pairing adjacency: nonnegative, symmetric, row sums `3`. -/
def IsDeg3 (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i j, A i j = A j i) ∧ ∀ i, ∑ j, A i j = 3

/-- The normalized Fourier coefficient `f̂(w) = E_x f(x) e_ℓ(w · x)` on `(ℤ/ℓ)^n`. -/
noncomputable def fhat (ℓ : ℕ) [NeZero ℓ] (f : (Fin n → ZMod ℓ) → ℝ) (w : Fin n → ZMod ℓ) : ℂ :=
  ((ℓ : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod ℓ, (f x : ℂ) * eM ℓ (w ⬝ᵥ x)

/-! ### Pairing adjacencies -/

variable {d : ℕ}

theorem pairAdj_symm {σ : Equiv.Perm (Fin n × Fin d)} (hσ : IsPairing σ) (u v : Fin n) :
    pairAdj σ u v = pairAdj σ v u := by
  classical
  unfold pairAdj
  refine card_bij (fun ij _ => (ij.2, ij.1)) (fun ij hij => ?_) (fun a _ b _ h => ?_)
    (fun ij hij => ⟨(ij.2, ij.1), ?_, rfl⟩)
  · simp only [mem_filter, mem_univ, true_and] at hij ⊢
    rw [← hij, (hσ _).1]
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · simp only [mem_filter, mem_univ, true_and] at hij ⊢
    rw [← hij, (hσ _).1]

theorem sum_pairAdj (σ : Equiv.Perm (Fin n × Fin d)) (u : Fin n) :
    ∑ v, pairAdj σ u v = d := by
  classical
  unfold pairAdj
  rw [← card_biUnion (fun v _ w _ hvw => by
    simp only [Function.onFun, disjoint_left, mem_filter, mem_univ, true_and]
    intro ij h1 h2
    rw [h1] at h2
    exact hvw (Prod.mk.inj h2).1)]
  have : (univ : Finset (Fin n)).biUnion (fun v => univ.filter fun ij : Fin d × Fin d =>
      σ (u, ij.1) = (v, ij.2)) = univ.filter fun ij : Fin d × Fin d => σ (u, ij.1) = ((σ (u,
        ij.1)).1, ij.2) := by
    ext ij
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨v, hv⟩; rw [hv]
    · intro h; exact ⟨_, h⟩
  rw [this]
  have : (univ.filter fun ij : Fin d × Fin d => σ (u, ij.1) = ((σ (u, ij.1)).1, ij.2)) =
      (univ : Finset (Fin d)).image fun i => (i, (σ (u, i)).2) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨i, rfl, ?_⟩
      have := congrArg Prod.snd h
      simpa using this
    · rintro ⟨i', rfl, rfl⟩
      rfl
  rw [this, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ,
    Fintype.card_fin]

theorem isDeg3_pairMat {σ : Equiv.Perm (Fin n × Fin 3)} (hσ : IsPairing σ) :
    IsDeg3 (pairMat σ) := by
  refine ⟨fun i j => by unfold pairMat; positivity, fun i j => ?_, fun i => ?_⟩
  · unfold pairMat; rw [pairAdj_symm hσ]
  · unfold pairMat
    have := sum_pairAdj σ i
    exact_mod_cast this

end SharpSingularity
