/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Hilbert
public import LeanPool.Gichev.Extension.ConeSection

/-!
# Bounding the number of common zeros by interpolation
-/

@[expose] public section

open Finset MvPolynomial Module ForgetDB.Harmonics.Signed
noncomputable section
namespace Conic
variable {m n d : ℕ} {f g : Form}

/-- Evaluate a homogeneous form of degree `d` on a finite list of vectors. -/
def evaluateAt (d : ℕ) (z : Fin m → Fin 3 → ℝ) : slice d →ₗ[ℝ] (Fin m → ℝ) where
  toFun := fun p i => eval (z i) p.val
  map_add' := by intro x y; ext i; simp
  map_smul' := by intro c x; ext i; simp [smul_eval]

theorem points_bound (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hg' : g ≠ 0) (hfg : IsRelPrime f g) (hd : 2 * n ≤ d)
    {z : Fin m → Fin 3 → ℝ} (hz : ∀ i, eval (z i) f = 0 ∧ eval (z i) g = 0)
    (sur : Function.Surjective (evaluateAt d z)) : m ≤ n * n := by
  let L := evaluateAt d z
  have inc : LinearMap.range (Slice.mult d hf hg) ≤ LinearMap.ker L := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change eval (z i) (a.val * f + b.val * g) = 0
    simp [map_add, map_mul, (hz i).1, (hz i).2]
  have hi := hilbert_bound hf hg hg' hfg hd
  have hh := Submodule.finrank_mono inc
  have he := L.finrank_range_add_finrank_ker
  have hl : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr sur
  rw [hl, finrank_top, finrank_pi, Fintype.card_fin] at he
  omega

/-- Quadratic form testing whether the squared `k`-th coordinate on the sphere equals `a`. -/
def sepQuad (k : Fin 3) (a : ℝ) : Form := X k ^ 2 - C a * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)

theorem sepQuad_hom (k : Fin 3) (a : ℝ) : (sepQuad k a).IsHomogeneous 2 := by
  have he (j : Fin 3) : (X j ^ 2 : Form).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℝ j).pow 2
  refine (he k).sub ?_
  simpa using (isHomogeneous_C (Fin 3) a).mul (((he 0).add (he 1)).add (he 2))

theorem sepQuad_eval {z : Fin 3 → ℝ} (h : unit z) (k : Fin 3) (a : ℝ) :
    eval z (sepQuad k a) = z k ^ 2 - a := by
  unfold unit at h
  simp [sepQuad, h]

theorem interpolate {z : Fin (m + 1) → Fin 3 → ℝ} (hu : ∀ i, unit (z i))
    {k : Fin 3} (hinj : Function.Injective fun i => z i k ^ 2) :
    Function.Surjective (evaluateAt (m * 2) z) := by
  let q := fun i => sepQuad k (z i k ^ 2)
  let P := fun i => ∏ j ∈ univ.erase i, q j
  have deg (i) : (P i).IsHomogeneous (m * 2) := by
    simpa [card_erase_of_mem, q] using (IsHomogeneous.prod (univ.erase i) q (fun _ => 2)
      (fun j _ => sepQuad_hom _ _))
  have hv (i) : eval (z i) (P i) ≠ 0 := by
    unfold P
    rw [map_prod]
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    unfold q
    rw [sepQuad_eval (hu i)]
    exact sub_ne_zero.mpr (hinj.ne (mem_erase.mp hj).1.symm)
  have hz (i j) (h : i ≠ j) : eval (z i) (P j) = 0 := by
    unfold P
    rw [map_prod]
    apply prod_eq_zero (mem_erase.mpr ⟨h, mem_univ i⟩)
    simp [q, sepQuad_eval (hu i)]
  intro y
  let Q := fun i => C (y i / eval (z i) (P i)) * P i
  have hom : (∑ i, Q i).IsHomogeneous (m * 2) := by
    refine IsHomogeneous.sum _ _ _ (fun i _ => ?_)
    simpa [Q] using (isHomogeneous_C (Fin 3) (y i / eval (z i) (P i))).mul (deg i)
  refine ⟨⟨_, hom⟩, ?_⟩
  funext i
  change eval (z i) (∑ j, Q j) = y i
  rw [map_sum, sum_eq_single i]
  · simp [Q, div_mul_cancel₀ _ (hv i)]
  · intro j _ h; simp [Q, hz i j h.symm]
  · simp

end Conic
end
