/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Lift.Staircase

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: the Galois action on CM theta functions and on the finite Weil representation. It
is stated here for Taylor series on a power of one CM curve, and Galois conjugation is a semilinear
map on the finite Weil representation with an explicit factor. Size bounds are added. Source: G.
Shimura, Theta functions with complex multiplication, Duke Math. J. 43 (1976) 673-696.

This file: Semilinear map intertwining Heisenberg translations intertwines the finite Weil
representation. -/

@[expose] public section

namespace GRH

open Matrix ComplexConjugate WeilData stdLattice Submodule Unitary Complex Space
unseal finitePart
variable {E} [Field.{0} E] [CMType E] [WeilData E] {n} [Fintype.{0} n] {s} {V : Space E n s}
  (σ : ℂ →+* ℂ) (g : Gf E n)

/-- The ratio σ(Δ(g))/Δ(g) for a finite unitary point g, with Δ = `finMultiplier`. -/
noncomputable def multiplierRatio := σ (finMultiplier g) / finMultiplier g

lemma map_finMultiplier_mul_conj : σ (finMultiplier g) * σ (conj (finMultiplier g)) = finMultiplier
  g * conj (finMultiplier g) := by simp [← map_mul, mul_conj', ← ofReal_pow, norm_finMultiplier_sq]

attribute [local simp] smul_mem_stdLattice omega_mem_finitePart smul_smul rep_apply_apply
  realMultiplier weilMultiplier integralBox projOn_finHeisOp

/-- For an embedding σ of ℂ into itself and a finite point g of the unitary group, the square of
the factor σΔ(g)/Δ(g) (`multiplierRatio`) equals υ(det g)/σ(υ(det g)). -/
lemma multiplierRatio_sq : multiplierRatio σ g ^ 2 = upsilonU1.val (detFin 1 g) / σ (upsilonU1.val
  (detFin 1 g)) := by grind [multiplierRatio, finMultiplier_ne_zero, map_finMultiplier_mul_conj,
  map_eq_zero, by simpa using weilMultiplier_neg (g := (1, g)) rfl (G.mat_neg (s := 1) (1, g))]

/-- Let L be σ-semilinear with values in 𝒲_f, Lϱ(x) = ϱ(bx)L on 𝒲_f, σψ₀(z) = ψ₀(bbBarz), R ∩ RBar =
∅. Then b is a unit, Lω(g) = (σΔ(g)/Δ(g))ω(g)L on 𝒲_f, and some c and unitary adele z have L
vac = cω(z)vac, L(Ψ⊗vac) = cω(z)(σΨ⊗vac), Ψ Schwartz–Bruhat above R.

Known result: Galois action on CM theta functions and on the finite Weil representation. -/
lemma Space.semilinear_intertwines_weil {σ} {L : _ →ₛₗ[σ] V.finitePart} b {R} (hR :
  R.IsConjDisjoint) (hψ : ∀ z, σ (psi₀ E z) = psi₀ E (b * star b * z))
  (hL : ∀ f ∈ V.finitePart, ∀ x, L (V.ϱ (finVec x) f) = V.ϱ (finVec (b • x)) (L f)) :
  IsUnit b ∧ ∃ c z, L V.vacElem =
  (c : ℂ) • V.ω (1, scalarFin n z) V.vacElem ∧ (∀ f ∈ V.finitePart, ∀ (g : Gf E n), L (V.ω g f) =
  multiplierRatio σ g • V.ω g (L f)) ∧ ∀ Ψ, IsSchwartzBruhat R Ψ → L (V.name R Ψ V.vacElem) =
  c • V.ω (1, scalarFin n z) (V.name R (σ ∘ Ψ) V.vacElem) := by
  have (f) (h : f ∈ V.finitePart) x : L (V.finHeisOp x f) =
    V.finHeisOp (b • x) (L f) := by simp [finHeisOp, semichar, *]; ac_rfl
  obtain ⟨a, a', u, i, rfl, h⟩ : ∃ (a a' : Ô E) (u : unitary _),
      a.val * a' = 1 ∧ b = u.val * a ∧ idem R * a = idem R := by
    obtain ⟨⟨a, a', i⟩, e⟩ := exists_norm_eq_Ô (star_mul_star b b) fun w ↦ by
      have k x := forall_psi₀_mul_eq_one_iff (singleAdele w x)
      simp_rw [← σ.injective.eq_iff (b := 1), hψ, map_one, ← mul_assoc,
        stdLattice.forall_psi₀_mul_eq_one_iff] at k
      simp_all [mem_Ô, ← and_forall_ne w, mul_comm, -map_mul]
      grind [v_uniformizer_inv_mul_le_one_iff, k (uniformizer w).val⁻¹,
        v_uniformizer_inv_mul_le_one_iff (y := 1)]
    simp only [Subtype.ext_iff, Subring.coe_mul, OneMemClass.coe_one] at e i
    let g x (y : Ô E := ⟨_, idem_mem_Ô R⟩ * (1 - x)) := x + y - star y * x
    use! g a, g a', b * g a' <;> simp [g, mem_iff] <;>
      grind [idem_mul_self, idem_mul_star, star_mul, star_one]
  choose c j using fun g ↦ exists_eq_smul_omega_vacElem (g :=
    scalarFin n u * g) (L _).property fun y _ ↦ by simpa [scalarFin, mul_assoc, *,
    ← smul_one_eq_diagonal] using congr((L $(V.omega_finHeisOp g (a'.val • y) V.vacElem)).val).symm
  have := by simpa using j 1
  have k : ∀ f ∈ V.finitePart, V.dataInner (V.ω (scalarFin n u) V.vacElem) (L f) =
    c 1 * σ (V.dataInner V.vacElem f) := by
    apply span_induction
    · simp +contextual only [Set.mem_range, fieldEq, forall_exists_index, forall_apply_eq_imp_iff,
        vacElem_mem_finitePart, map_smul, smul_eq_mul, mul_eq_mul_left_iff, *]
      intro x
      erw [mul_smul, ← diagonal_const_mulVec, ← omega_finHeisOp _ (1, scalarFin n u),
        dataInner_omega, ← projOn_vacElem (S := ⊤)]
      have preserves : a.val • x ∈ stdLattice E n ↔ x ∈ stdLattice E n := by
        refine ⟨fun mem ↦ ?_, smul_mem_stdLattice a.property⟩
        simpa only [smul_smul, mul_comm a'.val a.val, i,
            one_smul] using smul_mem_stdLattice a'.property mem
      by_cases hx : x ∈ stdLattice E n <;>
        simp [hx, preserves, conjClosure_univ, ↓dataInner_projOn]
    · simp +contextual only [map_zero, ZeroMemClass.coe_zero, mul_zero]
    · simp +contextual only [fieldEq, map_add, coe_add, implies_true]
    · simp +contextual only [fieldEq, LinearMap.map_smulₛₗ, SetLike.val_smul, map_smul,
        smul_eq_mul, map_mul, implies_true]
  refine ⟨isUnit_coe.mul (.of_mul_eq_one _ i), _, _, this, ?_,
    fun _ ↦ ?_ ∘ (exists_schrodingerComb_eq hR ·)⟩
  · have law g : c g = multiplierRatio σ g * c 1 := by
      have multiplier : c g * (conj (finMultiplier g))⁻¹ =
          c 1 * (σ (conj (finMultiplier g)))⁻¹ := by
        simpa [j, dataInner_omega_left] using
          k _ (omega_mem_finitePart (g := g) vacElem_mem_finitePart)
      have nonzero : finMultiplier g ≠ 0 := finMultiplier_ne_zero _
      have conjNonzero : conj (finMultiplier g) ≠ 0 := (map_ne_zero _).2 nonzero
      have imageNonzero : σ (conj (finMultiplier g)) ≠ 0 := (map_ne_zero _).2 conjNonzero
      have product := map_finMultiplier_mul_conj (σ := σ) (g := g)
      rw [multiplierRatio]
      field_simp at multiplier ⊢
      apply mul_right_cancel₀ imageNonzero
      linear_combination finMultiplier g * multiplier - c 1 * product
    apply span_induction <;>
      simp +contextual [*, -law, (commute_scalarFin _).eq, mul_comm]
    grind
  rintro ⟨d, rfl : ∑ _ ∈ _, _ = _⟩
  rw [show σ ∘ _ = ∑ y ∈ _, σ (d y) • schrodingerAct R (a.val • y) (boxIndicator n R) by
    ext
    simp only [AddEquiv.symm_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      LinearEquiv.coe_toLinearMap, LinearEquiv.invFun_eq_symm, Equiv.symm_mk,
          AddEquiv.toEquiv_eq_coe,
      schrodingerAct, smul_add, dotProduct_add, dotProduct_smul, smul_eq_mul, EquivLike.coe_coe,
    Equiv.toFun_as_coe,
      AddEquiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, LinearMap.ringLmapEquivSelf_symm_apply, LinearMap.coe_smulRight,
      one_apply_eq_self, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
      LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.coe_proj, Function.eval,
      boxIndicator_apply, integralBox, AddSubgroup.mem_comap, AddMonoidHom.smul_apply,
      AddMonoidHom.id_apply, mul_ite, mul_one, mul_zero, map_sum, apply_ite σ, map_mul,
      star_mul', map_zero, star_smul, smul_smul, smul_dotProduct, hψ, h]
    congr! 4
    grind [u.property.2]]
  simp only [AddEquiv.symm_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      LinearEquiv.coe_toLinearMap,
    LinearEquiv.invFun_eq_symm, Equiv.symm_mk, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    Equiv.toFun_as_coe,
    AddEquiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, AddEquiv.coe_mk,
    Equiv.coe_fn_mk, LinearMap.ringLmapEquivSelf_symm_apply, LinearMap.coe_smulRight,
    one_apply_eq_self, map_sum, map_smul, sum_apply, _root_.smul_apply,
    name_schrodingerAct_boxIndicator, projOn_vacElem, LinearMap.map_smulₛₗ,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, vacElem_mem_finitePart, smul_smul, ω_ϱ,
    mulVec_finVec, mulVec_smul, Finset.smul_sum, hR, hL, this]
  congr! 1
  erw [diagonal_const_mulVec u.val]; simp; ring_nf

end GRH
