/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Fock.EntireTheta

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite part of the Weil representation: stable, smooth, vacuum characterised by lattice
invariance. -/

@[expose] public section

namespace GRH

open IsLocallyConstant Matrix Submodule

variable {E} [Field E] [CMType E] [WeilData E] {n}
  [Fintype n] {s} {V : Space E n s} {f} (x)

namespace Space

/-- The finite part 𝒲_f: the subspace of 𝒮(V) spanned by the translates of the vacuum under the
finite Heisenberg operators `Space.finHeisOp`. -/
noncomputable def finitePart (V : Space E n s) := span ℂ (.range (V.finHeisOp · V.vacElem))

@[simp] lemma vacElem_mem_finitePart : V.vacElem ∈ V.finitePart := subset_span ⟨0, by simp⟩

lemma finHeisOp_mem_finitePart : f ∈ V.finitePart → V.finHeisOp x f ∈ V.finitePart := by
  apply span_induction <;> aesop (add simp [finHeisOp_finHeisOp, finitePart])

attribute [local simp] add_mem stdLattice.semichar projOn_finHeisOp integrated_finHeisOp
  finHeisOp_mem_finitePart smul_mem

lemma rho_finVec_mem_finitePart : f ∈ V.finitePart → V.ϱ (finVec x) f ∈ V.finitePart :=
  (smul_mem_iff _ (semichar_ne_zero _)).1 ∘ finHeisOp_mem_finitePart x

@[simp] lemma projReal_of_mem_finitePart : f ∈ V.finitePart → V.projReal f =
  f := by
  apply span_induction <;> aesop (add simp [projReal_vacElem])

/-- For f in the finite part 𝒲_f, the map x ↦ ϱ(αx)f on finite adelic vectors x is locally
constant. -/
lemma isLocallyConstant_rho_finVec : f ∈ V.finitePart → IsLocallyConstant fun x ↦
  V.ϱ (finVec x) f := by
  apply span_induction
  swap
  · simp_all only [map_zero, implies_true, of_constant]
  swap
  · simp_all only [map_add, comp₂, implies_true]
  swap
  · simp_all only [map_smul, implies_true, of_constant, comp₂]
  simp_all only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine fun z ↦ (iff_exists_open _).2 fun x ↦
    ⟨_, (stdLattice.isOpen_stdLattice.preimage_of_continuous (f := (x - ·))).and
    ((isLocallyConstant_psi₀ {_}).preimage ?_), ⟨by simp, rfl⟩, fun d h ↦ by
    nth_rw 1 [← finHeisOp_vacElem h.1]
    simp only [finHeisOp, stdLattice.semichar, star_sub, dotProduct_sub, sub_dotProduct,
      _root_.smul_apply, map_smul, ↓rho_finVec, smul_smul, ← AddChar.map_add_eq_mul,
      star_add, add_dotProduct]
    rw [h.2]; ring_nf⟩
  fun_prop

lemma projOn_mem_finitePart {S} : f ∈ V.finitePart →
  V.projOn S f ∈ V.finitePart := by apply span_induction <;> aesop

/-- The finite adelic unitary group preserves the finite part: if f lies in 𝒲_f, then so does
ω(1,g)f for every finite point g. -/
lemma omega_mem_finitePart g : f ∈ V.finitePart → V.ω (1, g) f ∈ V.finitePart := by
  apply span_induction <;> simp_all (maxDischargeDepth := 5) [omega_vacElem_sum, finsum_induction]

/-- Let g be in G_f and f in the finite part 𝒲_f. If all operators `Space.finHeisOp` at gy, y in
Ô^n, fix f, then f is a complex multiple of ω(g)vac. -/
lemma exists_eq_smul_omega_vacElem {g} (hf : f ∈ V.finitePart) (h : ∀ y ∈ stdLattice E n,
  V.finHeisOp (g.val.val *ᵥ y) f = f) : ∃ c : ℂ, f =
  c • V.ω (1, g) V.vacElem := by
  let translated := V.ω (1, g⁻¹) f
  have fin : translated ∈ V.finitePart := omega_mem_finitePart _ hf
  have fixes (y : n → 𝔸f E) (hy : y ∈ stdLattice E n) :
      V.finHeisOp y translated = translated := by
    simpa [translated, mulVec_mulVec] using
      congrArg (V.ω (1, g⁻¹)) (h y hy)
  have projected : V.projOn Set.univ translated = translated := by
    simpa using V.map_projOn_eq_const (S := Set.univ) (f := translated)
      (ContinuousLinearMap.id ℂ _) fun y hy ↦ by
        have closure : (Set.univ : Set (FinPlace E)).conjClosure = Set.univ := by
          simp [Set.conjClosure]
        simpa [closure] using fixes y hy
  refine ⟨V.dataInner V.vacElem translated, ?_⟩
  rw [← map_smul, dataInner_vacElem_smul_vacElem, projected, projReal_of_mem_finitePart fin]
  simp [translated, rep_apply_apply]

/-- Vectors of the finite part are smooth: for f in 𝒲_f, ω(1,k)f = f for all k in a
neighbourhood of 1 in the finite adelic unitary group. -/
lemma eventually_omega_eq_self : f ∈ V.finitePart → ∀ᶠ k in nhds 1, V.ω (1, k) f = f := by
  apply span_induction
  swap
  · simp only [map_zero, Filter.eventually_true]
  swap
  · simp only [map_add]
    intro a b _ _ ha hb
    filter_upwards [ha, hb] with k left right
    rw [left, right]
  swap
  · simp only [map_smul]
    intro c a _ ha
    filter_upwards [ha] with k fixed
    rw [fixed]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, omega_finHeisOp]
  intro y
  filter_upwards [((isLocallyConstant_rho_finVec V.vacElem_mem_finitePart).comp_continuous (f :=
    (·.val.val *ᵥ ‹_›)) (by fun_prop)).eventually_eq 1, isOpen_Kf.mem_nhds (by simp)]
  simp_all [finHeisOp, @ω_of_mem_Kf (S := ⊤)]

attribute [irreducible] finitePart

end Space

end GRH
