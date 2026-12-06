/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173FiberInvariants
public import LeanPool.C173.C173JointCertificate
import Mathlib.Algebra.MvPolynomial.Funext

/-! The dependent strength fibers and the literal finite orbit of Eq. (17). -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MvPolynomial C173FiberInvariants

namespace C173.OrbitFiberTransport

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The occurring strengths, with repeated site strengths occupying the same label. -/
abbrev Labels (g : ι → ℝ) := ↥(Finset.univ.image g)

open Classical in
/-- The strength label of a site. -/
def label (g : ι → ℝ) (i : ι) : Labels g :=
  ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩

/-- The site fiber associated with one occurring strength. -/
abbrev Fiber (g : ι → ℝ) (b : Labels g) := {i : ι // label g i = b}

/-- Assemble the full state coordinate type from its disjoint strength fibers. -/
def assembly (g : ι → ℝ) : (Σ b : Labels g, Fiber g b) ≃ ι :=
  Equiv.sigmaFiberEquiv (label g)

open Classical in
/-- Under the assembly map the polynomial fiber power is the literal site power sum. -/
theorem rename_fiberPower_eq_filtered_sum (g : ι → ℝ) (b : Labels g) (k : ℕ) :
    rename (assembly g) (fiberPower (ι := Fiber g) b k) =
      ∑ i ∈ Finset.univ.filter (fun i => g i = b.val), (X i : MvPolynomial ι ℝ) ^ k := by
  have hpred : (fun i : ι => label g i = b) =
      (fun i : ι => i ∈ Finset.univ.filter (fun i => g i = b.val)) := by
    funext i
    apply propext
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => congrArg Subtype.val hi, fun hi => Subtype.ext hi⟩
  let e := Equiv.subtypeEquivProp hpred
  simp only [fiberPower, psum, map_sum, map_pow, rename_X]
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i => g i = b.val))
    (fun i => (X i : MvPolynomial ι ℝ) ^ k)]
  apply Fintype.sum_equiv e
  intro i
  rfl

private def statePerm (g : ι → ℝ) (τ : ∀ b : Labels g, Equiv.Perm (Fiber g b)) : Equiv.Perm ι :=
  (assembly g).symm.trans ((fiberPerm τ).trans (assembly g))

private theorem statePerm_label (g : ι → ℝ) (τ : ∀ b : Labels g, Equiv.Perm (Fiber g b)) (i : ι) :
    label g (statePerm g τ i) = label g i :=
  (τ (label g i) ⟨i, rfl⟩).property

private theorem statePerm_preserves_strength (g : ι → ℝ)
    (τ : ∀ b : Labels g, Equiv.Perm (Fiber g b)) (i : ι) :
    g (statePerm g τ i) = g i :=
  congrArg Subtype.val (statePerm_label g τ i)

/-- The probe substitution in one site model, in the order quartic then field. -/
def probes (g h : ι → ℝ) (K : ι → ι → ℝ) (j : Fin 2) : MvPolynomial ι ℝ :=
  if j = 0 then C173.quarticSignature g K else C173.fieldSignature g h

/-- One two-probe orbit factor indexed by a site permutation. -/
def siteFactor (p₄ p₃ : MvPolynomial ι ℝ) (σ : Equiv.Perm ι) :
    MvPolynomial (Fin 2) (MvPolynomial ι ℝ) :=
  (X 0 - C (rename σ.symm p₄)) ^ 2 + (X 1 - C (rename σ.symm p₃)) ^ 2

/-- The joint orbit polynomial with coefficients in the original site coordinates. -/
def siteOrbitPolynomial (g h : ι → ℝ) (K : ι → ι → ℝ) :
    MvPolynomial (Fin 2) (MvPolynomial ι ℝ) :=
  ∏ σ ∈ C173.strengthPermutations g,
    siteFactor (C173.quarticSignature g K) (C173.fieldSignature g h) σ

/-- The universal two-probe certificate reindexed into strength fibers in its coefficients. -/
def orbitPolynomial (g h : ι → ℝ) (K : ι → ι → ℝ) :
    MvPolynomial (Fin 2) (MvPolynomial (Σ b : Labels g, Fiber g b) ℝ) :=
  MvPolynomial.map (rename (assembly g).symm).toRingHom (siteOrbitPolynomial g h K)

private theorem siteMembership (g : ι → ℝ) (σ : Equiv.Perm ι) :
    σ ∈ C173.strengthPermutations g ↔ ∀ i, g (σ i) = g i := by
  classical
  simp only [C173.strengthPermutations, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype ι] in
private theorem rename_sitePerm_twice (π σ : Equiv.Perm ι) (p : MvPolynomial ι ℝ) :
    rename π (rename σ.symm p) = rename (σ * π.symm).symm p := by
  rw [rename_rename]
  rfl

private theorem siteOrbit_map (g h : ι → ℝ) (K : ι → ι → ℝ)
    (π : Equiv.Perm ι) (hπ : ∀ i, g (π i) = g i) :
    MvPolynomial.map (rename π).toRingHom (siteOrbitPolynomial g h K) =
      siteOrbitPolynomial g h K := by
  classical
  have hπ' (i : ι) : g (π.symm i) = g i := by
    simpa using (hπ (π.symm i)).symm
  simp only [siteOrbitPolynomial, map_prod]
  refine Finset.prod_equiv (Equiv.mulRight π.symm) ?_ ?_
  · intro σ
    simp only [siteMembership, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
    constructor
    · intro hs i
      exact (hs (π.symm i)).trans (hπ' i)
    · intro hs i
      have hp := hs (π i)
      rw [π.symm_apply_apply] at hp
      exact hp.trans (hπ i)
  · intro σ _
    simp only [siteFactor, map_add, map_sub, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Equiv.coe_mulRight, rename_sitePerm_twice]

private theorem siteOrbit_coeff_invariant (g h : ι → ℝ) (K : ι → ι → ℝ)
    (π : Equiv.Perm ι) (hπ : ∀ i, g (π i) = g i) (d : Fin 2 →₀ ℕ) :
    rename π ((siteOrbitPolynomial g h K).coeff d) = (siteOrbitPolynomial g h K).coeff d := by
  have hc := congrArg (fun p : MvPolynomial (Fin 2) (MvPolynomial ι ℝ) => p.coeff d)
    (siteOrbit_map g h K π hπ)
  simpa only [MvPolynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hc

private theorem fiber_action_transport (g : ι → ℝ)
    (τ : ∀ b : Labels g, Equiv.Perm (Fiber g b)) (p : MvPolynomial ι ℝ) :
    rename (fiberPerm τ) (rename (assembly g).symm p) =
      rename (assembly g).symm (rename (statePerm g τ) p) := by
  have he : (⇑(fiberPerm τ) ∘ ⇑(assembly g).symm) =
      (⇑(assembly g).symm ∘ ⇑(statePerm g τ)) := by
    funext i
    simp [Function.comp_def, statePerm]
  simp only [rename_rename, he]

open Classical in
/-- The literal orbit coefficients belong to the checked fiber-power algebra. -/
theorem orbitPolynomial_coeff_mem (g h : ι → ℝ) (K : ι → ι → ℝ) (d : Fin 2 →₀ ℕ) :
    (orbitPolynomial g h K).coeff d ∈ fiberPowerAlgebra (Fiber g) := by
  apply mem_fiberPowerAlgebra_of_invariant
  intro τ
  simp only [orbitPolynomial, MvPolynomial.coeff_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, fiber_action_transport]
  rw [siteOrbit_coeff_invariant g h K (statePerm g τ) (statePerm_preserves_strength g τ) d]

private theorem siteOrbit_substitute (g h h' : ι → ℝ) (K K' : ι → ι → ℝ) :
    eval₂Hom (RingHom.id _) (probes g h' K') (siteOrbitPolynomial g h K) =
      C173.jointCertificate g h h' K K' := by
  classical
  apply MvPolynomial.funext
  intro x
  rw [C173.eval_jointCertificate]
  simp only [siteOrbitPolynomial, map_prod]
  apply Finset.prod_congr rfl
  intro σ _
  have h0 : probes g h' K' 0 = C173.quarticSignature g K' := by simp [probes]
  have h1 : probes g h' K' 1 = C173.fieldSignature g h' := by simp [probes]
  simp only [siteFactor, map_add, map_sub, map_pow, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply,
    h0, h1, eval_rename, Function.comp_def]

private theorem assemble_inverse_coefficientMap (g : ι → ℝ) :
    (rename (R := ℝ) (assembly g)).toRingHom.comp (rename (assembly g).symm).toRingHom =
      RingHom.id (MvPolynomial ι ℝ) := by
  apply RingHom.ext
  intro p
  change rename (assembly g) (rename (assembly g).symm p) = p
  rw [rename_rename, (assembly g).self_comp_symm, rename_id_apply]

/-- Assembly and probe substitution recover the exact finite certificate (17). -/
theorem orbitPolynomial_substitute (g h h' : ι → ℝ) (K K' : ι → ι → ℝ) :
    eval₂Hom (rename (R := ℝ) (assembly g)).toRingHom (probes g h' K') (orbitPolynomial g h K) =
      C173.jointCertificate g h h' K K' := by
  rw [orbitPolynomial, eval₂Hom_map_hom, assemble_inverse_coefficientMap]
  exact siteOrbit_substitute g h h' K K'

end C173.OrbitFiberTransport
