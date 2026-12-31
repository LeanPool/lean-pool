/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.SingularForms.SingularForms

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Strong approximation for isotropic unitary groups. It is stated here for functions
on the full unitary group, where invariance under rational points, a split place, the compact group
and the torus of a hyperbolic plane forces constancy. The proof uses unipotent radicals and rational
quasi-reflections. Source: M. Kneser, Starke Approximation in algebraischen Gruppen I, J. reine
angew. Math. 218 (1965); G. Shimura, Arithmetic of unitary groups, Ann. of Math. 79 (1964); survey
A. Rapinchuk, MSRI Publ. 61 (2013).

This file: Automorphic function invariant at a split place, compact group and torus is constant. -/

@[expose] public section

namespace GRH

open Matrix WeilData Space Splitting G Gf MulAction MatMul Set
attribute [local simp] smul_smul Prod.map
attribute [-simp] Algebra.smul_mul_assoc

private lemma IsAutFunction.radical_left_invariant {E n m : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [Fintype m] {s s₀} {W : Space E n s} {W₀ : Space E m s₀}
    (H : W.Splitting W₀ Unit) {S D} (hD : IsAutFunction W D) (hS : S.Nonempty)
    (on : HasLevel D (supportedOn n S)) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
    (g : G E s) : D (H.radicalElt c z * g) = D g := by
  have agree (a b : G E s) (hab : a.mat =
      idemAdele S.conjClosure • a.mat + (1 - idemAdele S.conjClosure) • b.mat) : D a = D b := by
    have h : a = b * closurePart S (b⁻¹ * a) := ext_mat (by
      simpa [-map_mul, ← mul_assoc, ← mat_mul b] using hab)
    exact (congrArg D h).trans (on _ componentOn_mem_supportedOn b)
  refine ((denseRange_rat_matrix_add (S := S.conjClosure) hS.inl W₀.x).prodMap
    (denseRange_rat_matrix_add (S := S.conjClosure) hS.inl 1)).eq
    (f := fun q ↦ D (H.radicalElt q.1 q.2 * g)) (fun ⟨⟨Y, _⟩, A, _⟩ ↦ ?_)
    (hD.rec (by fun_prop)) continuous_const (c, z)
  refine (agree _ _ ?_).trans (hD.2 _ (H.radicalElt_mem_Gamma Y ⟨A, rfl⟩) g)
  simp [radicalElt, smul_sub, mul_left_comm (idemAdele S.conjClosure)]
  module

private lemma exists_quasiReflection_fixes {E n m : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [Fintype m] {s s₀} {W : Space E n s} {W₀ : Space E m s₀}
    (H : W.Splitting W₀ Unit) {D : G E s → ℂ}
    (N : ∀ (H' : W.Splitting W₀ Unit) c z g, D (H'.radicalElt c z * g) = D g)
    (R : Set (FinPlace E)) (v : m → E) (σ : Eˣ)
    (e : σ + star (σ : E) = star v ⬝ᵥ W₀.J *ᵥ v) :
    ∃ a : GL Unit (𝔸 E), ∀ g,
      D (closurePart R (H.levi (a, W₀.ratEmbed
        (quasiReflection W₀.conjTranspose_J (by simp) v σ e))) * g) = D g := by
  let c := W₀.x⁻¹.val * (replicateCol Unit v).map toAdele
  let M x := H.symm.radicalElt (toAdele x • c) (toAdele (-j * x * (j * σ + 1) : E) • 1)
  have hc : cᴴ * (stdForm E s₀ * c) = toAdele (σ + star ↑σ : E) • 1 := by
    ext1
    simp [e, ← stdForm_vecAtPoint]
    rfl
  have onFrame : H.ActsOnFrame (M σ⁻¹ * H.radicalElt 0 1 * M j) (toAdele (-j * σ : E) • 1) := by
    simp only [M, ActsOnFrame, radicalElt, symm_adelic, Matrix.mul_smul, smul_mul,
      Matrix.mul_assoc, conjTranspose_smul, star_toAdele, neg_mul, map_neg, map_mul, map_add,
      map_one, neg_smul, conjTranspose_neg, star_mul', star_j, star_add, star_one,
      conjTranspose_one, neg_neg, smul_add, smul_neg, smul_smul, hc, Matrix.mul_add,
      Matrix.mul_neg, Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul, star_inv₀, Matrix.mul_zero,
      Matrix.zero_mul, sub_zero, conjTranspose_zero, add_zero, mul_neg, mat_mul, mat_ofMat,
      Matrix.mul_sub, mul_one, Algebra.mul_smul_comm, Matrix.sub_mul, one_mul,
      ↓coord_mul_frame_mul, smul_zero, neg_zero, sub_self, Matrix.one_mul, ↓coord_mul_frame]
    clear * -
    match_scalars <;> simp only [← map_mul, ← map_add, ← map_neg, ← map_sub, ← map_one toAdele] <;>
      grind [σ.ne_zero, star_eq_zero]
  obtain ⟨_, _, t, m, p, _, q⟩ := H.exists_eq_radicalElt_mul_levi onFrame
  have reflection : m = W₀.ratEmbed (quasiReflection W₀.conjTranspose_J (by simp) v σ e) := by
    apply ext_mat
    rw [q]
    simp only [M, c, vecMulVec_eq Unit, radicalElt, symm_adelic, coe_units_inv, Matrix.mul_smul,
      smul_mul, Matrix.mul_assoc, conjTranspose_smul, star_toAdele, conjTranspose_mul,
      conjTranspose_map_toAdele, conjTranspose_replicateCol, neg_mul, map_neg, map_mul, map_add,
      map_one, neg_smul, conjTranspose_neg, star_mul', star_j, star_add, star_one,
      conjTranspose_one, neg_neg, smul_add, smul_neg, smul_smul, Matrix.mul_add, Matrix.mul_neg,
      Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul, star_inv₀, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, conjTranspose_zero, add_zero, mul_neg, mat_mul, mat_ofMat, Matrix.mul_sub,
      mul_one, Algebra.mul_smul_comm, Matrix.sub_mul, one_mul, ↓coord_mul_frame_mul, smul_zero,
      neg_zero, sub_self, Matrix.one_mul, ↓coord_mul_frame, mul_zero, zero_sub, neg_add_rev,
      quasiReflection, Units.val_inv_eq_inv_val, replicateRow_vecMul, mat_ratEmbed, U.val_of_coe,
      map_sub, eq_self, implies_true, Matrix.map_sub, map_zero, Matrix.map_one, map_smul',
      Matrix.map_mul, W₀.map_J, isUnits_det_units, nonsing_inv_mul]
    match_scalars <;> grind
  subst m
  refine ⟨t, fun g ↦ ?_⟩
  simpa [closurePart_radicalElt, N, M, mul_assoc] using congr((D <| closurePart R ($p) * g)).symm

/-- The elements g with D(xg) = D(x) for all x. -/
private abbrev rightStabilizer {G : Type*} [Group G] (D : G → ℂ) : Subgroup G :=
  (stabilizer Gᵈᵐᵃ D).unop

seal Finset.sum in
/-- Let D be continuous on [U(W)], W split along a line, right invariant under points supported
on S ∪ SBar (S nonempty) and integral points off S. If invariance under the radical makes D on
the Levi independent of the torus, then D is constant.

Known result: Strong approximation for isotropic unitary groups. -/
lemma IsAutFunction.apply_eq_apply_one {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [Fintype m] {s s₀} {W : Space E n s} {W₀ : Space E m s₀} (H : W.Splitting W₀ Unit) {S D} (hD :
  IsAutFunction W D) (hS : S.Nonempty) (on : HasLevel D (supportedOn n S)) (hK :
  HasLevel D (Kf E n ⊓ Gf.trivialOn n S)) (h : (∀ c z g,
  D (H.radicalElt c z * g) = D g) → ∃ F : _ → ℂ, ∀ t g, D (H.levi (t, g)) = F g) : ∀ g, D g = D 1 :=
  have N (H : W.Splitting W₀ Unit) := hD.radical_left_invariant H hS on
  (W.weak_approximation finite_empty).eq (fun ⟨γ, k, _⟩ ↦ by
  obtain ⟨⟨κ, hκ, t, -, -, c, z, x, e⟩, ⟨F, h⟩, T, τ, θ⟩ := H.iwasawa k, h (N H),
    k.eventually_atPlace_mem_Kw.exists_mem
  choose a p b q i K using (k⁻¹ * componentOn n Tᶜ (k * κ.2)).exists_supportedOn_mul_trivialOn S
  rw [hD.2 _ γ.property, ← on a p,
  ← hK b ⟨(K (by simp +contextual [mem_Kf_iff, ite_mem, mem_Kf_iff.1 hκ.2,
    θ])).2, q⟩, (by simp [closurePart, mul_assoc, ← i] : _ * _ = closurePart Tᶜ (↑k * κ)), e,
    map_mul, closurePart_radicalElt, N]
  refine (W₀.weak_approximation τ).induction_on x (isClosed_singleton.preimage
    (hD.1.comp (by
      simp only [↓continuous_iff, Splitting.levi, Matrix.mul_assoc, coe_units_inv, inv_subsingleton,
        diagonal_conjTranspose, MonoidHom.mk'_apply, mat_closurePart, mat_ofMat, smul_add]
      fun_prop))) fun ⟨⟨_, γ, rfl⟩, k, f⟩ ↦
    (witt_of_quasiReflection_mem exists_isUnit_sub_star W₀.conjTranspose_J (by simp) ⟨_, one_mul _⟩
    ⟨_, γ.val.inv_val⟩ (by
    simp [mem_U.1]) (((((rightStabilizer D).comap (closurePart Tᶜ)).comap
    H.levi).map (.snd ..)).comap W₀.ratEmbed) fun v σ e ↦ ?_).rec fun g ⟨⟨a, e, i⟩, l⟩ ↦ ?_
  · obtain ⟨t, ht⟩ := exists_quasiReflection_fixes H N Tᶜ v σ e
    exact ⟨(t, _), funext ht, rfl⟩
  · simpa +contextual [h, eq_of_supportedOn componentOn_mem_supportedOn (one_mem _), mem_trivialOn.1
      f, closurePart, ← i, ↓fun t g ↦ (ext_mat (by simp [Splitting.levi, cutGL,
      ← H.sum_frame_mul_coord_eq_one, -coe_units_inv]; module) : closurePart Tᶜ (H.levi (t, g)) =
      H.levi (cutGL idemAdele_cj_mul_self t, closurePart Tᶜ g)), (by ext; simp [← l] : γ = g)]
      using (congr($e 1) : D (closurePart _ _ * 1) = _)) hD.1

end GRH
