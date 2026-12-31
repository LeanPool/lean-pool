/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.ModAffineness
public import LeanPool.DirectionGraphCI.ModZsigmondy
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import Mathlib.GroupTheory.Sylow

/-! # Sylow rigidity for direction-preserving maps -/

@[expose] public section

namespace MPY2612Sec1

section FrobeniusTwistsAndPrimeLinearity

/-- Frobenius-power automorphism `x ↦ x ^ (ringChar F ^ j)` of a finite field `F`. -/
noncomputable def frobPowEquiv (F : Type*) [Field F] [Finite F] (j : ℕ) : F ≃+* F :=
  let hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let φ : F →+* F :=
    { toFun := fun x => x ^ (ringChar F ^ j)
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow (pow_ne_zero j hp.out.ne_zero)
      map_add' := fun x y => by
        have _ : CharP F (ringChar F) := ringChar.charP F
        exact add_pow_char_pow x y (ringChar F) j }
  RingEquiv.ofBijective φ
    ⟨RingHom.injective φ, Finite.surjective_of_injective (RingHom.injective φ)⟩

@[simp]
theorem frobPowEquiv_apply {F : Type*} [Field F] [Finite F] (j : ℕ) (x : F) :
    frobPowEquiv F j x = x ^ (ringChar F ^ j) :=
  rfl

/-- Asymmetric Frobenius twist `M_j (x, y) = (x, y ^ (ringChar F ^ j))` on `F × F`. -/
noncomputable def twistY (F : Type*) [Field F] [Finite F] (j : ℕ) : (F × F) ≃+ (F × F) where
  toFun p := (p.1, frobPowEquiv F j p.2)
  invFun p := (p.1, (frobPowEquiv F j).symm p.2)
  left_inv p := Prod.ext rfl ((frobPowEquiv F j).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((frobPowEquiv F j).apply_symm_apply p.2)
  map_add' p q := Prod.ext rfl ((frobPowEquiv F j).map_add p.2 q.2)

@[simp]
theorem twistY_apply {F : Type*} [Field F] [Finite F] (j : ℕ) (p : F × F) :
    twistY F j p = (p.1, p.2 ^ (ringChar F ^ j)) :=
  rfl

@[simp]
theorem twistY_symm_fst {F : Type*} [Field F] [Finite F] (j : ℕ) (p : F × F) :
    (twistY F j |>.symm p).1 = p.1 :=
  rfl

@[simp]
theorem twistY_symm_snd {F : Type*} [Field F] [Finite F] (j : ℕ) (p : F × F) :
    (twistY F j |>.symm p).2 = (frobPowEquiv F j).symm p.2 :=
  rfl

/-- Whenever `K ≤ subfieldOfPow F j`, `twistY F j` upgrades to a `K`-linear equivalence. -/
noncomputable def twistYLinearEquiv {F : Type*} [Field F] [Finite F] {K : Subfield F}
    {j : ℕ} (hK : K ≤ subfieldOfPow F j) : (F × F) ≃ₗ[K] (F × F) where
  toAddEquiv := twistY F j
  map_smul' c p := by
    have hc : (c : F) ^ (ringChar F ^ j) = (c : F) := hK c.property
    change ((c : F) * p.1, ((c : F) * p.2) ^ (ringChar F ^ j)) =
      ((c : F) * p.1, (c : F) * p.2 ^ (ringChar F ^ j))
    rw [mul_pow, hc]

@[simp]
theorem twistYLinearEquiv_apply {F : Type*} [Field F] [Finite F] {K : Subfield F}
    {j : ℕ} (hK : K ≤ subfieldOfPow F j) (p : F × F) :
    twistYLinearEquiv hK p = (p.1, p.2 ^ (ringChar F ^ j)) :=
  rfl

/-- Additive equivalences on `F × F` commute with scalars from `ZMod (ringChar F)`. -/
theorem addEquiv_map_zmod_smul {F : Type*} [Field F]
    [Algebra (ZMod (ringChar F)) F]
    (M : (F × F) ≃+ (F × F)) (a : ZMod (ringChar F)) (v : F × F) :
    M ((algebraMap (ZMod (ringChar F)) F a) • v) =
      (algebraMap (ZMod (ringChar F)) F a) • M v := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast, Int.cast_smul_eq_zsmul, map_zsmul M z v, ← Int.cast_smul_eq_zsmul F]

/-- Every additive equivalence `M : (F × F) ≃+ (F × F)` upgrades to a `K`-linear equivalence over
the prime subfield `K = subfieldOfPow F 1`. -/
def addEquivToPrimeSubfieldLinearEquiv {F : Type*} [Field F] [Finite F]
    (M : (F × F) ≃+ (F × F)) : (F × F) ≃ₗ[subfieldOfPow F 1] (F × F) where
  toAddEquiv := M
  map_smul' c v := by
    let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
    have hc : (c : F) ^ ringChar F = (c : F) := by
      have h := c.property
      rwa [mem_subfieldOfPow, pow_one] at h
    obtain ⟨a, ha⟩ := (pow_ringChar_eq_self_iff_mem_range_zmod (c : F)).mp hc
    change M ((c : F) • v) = (c : F) • M v
    rw [← ha]
    exact addEquiv_map_zmod_smul M a v

end FrobeniusTwistsAndPrimeLinearity

section DiagonalizeFrobeniusConj

/-- Helper: if a list product of linear endomorphisms `(L_list.map (fun β => L - β • 1)).prod`
kills a nonzero vector `w ≠ 0`, then `L` admits a nonzero eigenvector
with eigenvalue in `L_list`. -/
private theorem exists_eigenvector_of_listProd_apply_eq_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (L : Module.End F V) :
    ∀ (L_list : List F) (w : V), w ≠ 0 →
      ((L_list.map (fun β => L - β • (1 : Module.End F V))).prod) w = 0 →
      ∃ β ∈ L_list, ∃ e : V, e ≠ 0 ∧ L e = β • e := by
  intro L_list
  induction L_list with
  | nil =>
    intro w hw h0
    exact (hw (by simpa only [List.map_nil, List.prod_nil, one_apply_eq_self] using h0)).elim
  | cons α tl ih =>
    intro w hw h0
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at h0
    set u : V := ((tl.map (fun β => L - β • (1 : Module.End F V))).prod) w
    by_cases hu0 : u = 0
    · obtain ⟨β, hβ, e, he0, he⟩ := ih w hw hu0
      exact ⟨β, List.mem_cons_of_mem α hβ, e, he0, he⟩
    · refine ⟨α, List.mem_cons_self, u, hu0, ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        sub_eq_zero] at h0
      exact h0

/-- **2D Diagonalization of Frobenius-Conjugate Scalar Maps**: if `T : (F × F) ≃ₗ[F] (F × F)`
is additively conjugate via `M_add : (F × F) ≃+ (F × F)` to scalar multiplication `p ↦ c • p`,
then `T` is `GL(2, F)`-conjugate to `diag(c ^ (p ^ u), c ^ (p ^ v))` for some `u, v < d`. -/
theorem exists_diag_frobenius_of_addConj {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 1 ≤ d) (hq : Nat.card F = ringChar F ^ d) (M_add : (F × F) ≃+ (F × F)) (c : F)
    (T : (F × F) ≃ₗ[F] (F × F)) (hT : ∀ p : F × F, T p = M_add (c • M_add.symm p)) :
    ∃ (h : (F × F) ≃ₗ[F] (F × F)) (u v : ℕ), u < d ∧ v < d ∧ ∀ p : F × F, h.symm (T (h p)) =
        (c ^ (ringChar F ^ u) * p.1, c ^ (ringChar F ^ v) * p.2) := by
  classical
  let _ := Fintype.ofFinite F
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨S, Q₀, hS, hmap, haeval⟩ := exists_zmod_poly_frobenius_orbit hd hq c
  let L_roots : List F := S.toList
  have hnodup : L_roots.Nodup := S.nodup_toList
  have hmem_roots : ∀ β : F, β ∈ L_roots ↔ β ∈ S := fun β => Finset.mem_toList
  have hpow : ∀ (n : ℕ) (p : F × F), (T.toLinearMap ^ n) p = M_add ((c ^ n) • M_add.symm p) := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [pow_succ', mul_apply_eq_comp, ih p]
      change T (M_add ((c ^ n) • M_add.symm p)) = _
      rw [hT, M_add.symm_apply_apply, smul_smul, pow_succ']
  have haeval_T : ∀ (P₀ : Polynomial (ZMod (ringChar F))) (p : F × F),
      (Polynomial.aeval T.toLinearMap (P₀.map (algebraMap (ZMod (ringChar F)) F))) p =
        M_add ((Polynomial.aeval c P₀) • M_add.symm p) := by
    intro P₀
    induction P₀ using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      intro p
      rw [Polynomial.map_add, map_add, LinearMap.add_apply, ih₁ p, ih₂ p,
        map_add, add_smul, M_add.map_add]
    | monomial n a =>
      intro p
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one]
      simp only [smul_mul_assoc, one_mul, LinearMap.smul_apply]
      rw [hpow n p, ← addEquiv_map_zmod_smul M_add a, smul_smul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
  have hprod_zero : ∀ p : F × F,
        ((L_roots.map (fun β => T.toLinearMap - β • (1 : Module.End F (F × F)))).prod) p = 0 := by
    have hpoly_list : S.prod (fun β => Polynomial.X - Polynomial.C β) =
        (L_roots.map (fun β => Polynomial.X - Polynomial.C β)).prod :=
      (Finset.prod_map_toList S (fun β => Polynomial.X - Polynomial.C β)).symm
    have hmap_eval : Polynomial.aeval T.toLinearMap (Q₀.map (algebraMap (ZMod (ringChar F)) F)) =
          (L_roots.map (fun β => T.toLinearMap - β • (1 : Module.End F (F × F)))).prod := by
      rw [hmap, hpoly_list, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun β _ => ?_
      simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
    intro p
    rw [← hmap_eval, haeval_T Q₀ p, haeval, zero_smul, M_add.map_zero]
  -- Step 1: Find a nonzero eigenvector `e₁` of `T` with eigenvalue `β₁ ∈ L_roots`
  have hw10_ne : ((1 : F), (0 : F)) ≠ 0 := by simp
  obtain ⟨β₁, hβ₁L, e₁, he₁_ne, he₁_eig⟩ := exists_eigenvector_of_listProd_apply_eq_zero
    T.toLinearMap L_roots (1, 0) hw10_ne (hprod_zero (1, 0))
  have hβ₁S : β₁ ∈ S := (hmem_roots β₁).mp hβ₁L
  -- Step 2: Complete `e₁` to a basis `{e₁, f₂}` of `F × F`
  have hex_f2 : ∃ f₂ : F × F, det2 e₁ f₂ ≠ 0 := by
    by_cases h1 : e₁.1 ≠ 0
    · refine ⟨(0, 1), ?_⟩
      simp [det2, h1]
    · have h10 : e₁.1 = 0 := Classical.not_not.mp h1
      have h2 : e₁.2 ≠ 0 := fun h20 => he₁_ne (Prod.ext h10 h20)
      refine ⟨(1, 0), ?_⟩
      simp [det2, h10, h2]
  obtain ⟨f₂, hdet₀⟩ := hex_f2
  let B₀ : (F × F) ≃ₗ[F] (F × F) := linearEquivOfBasis2 e₁ f₂ hdet₀
  let L' : Module.End F (F × F) := B₀.symm.toLinearMap.comp (T.toLinearMap.comp B₀.toLinearMap)
  have hL'_conj : ∀ (A : List F) (p : F × F),
      ((A.map (fun β => L' - β • (1 : Module.End F (F × F)))).prod) p =
        B₀.symm (((A.map (fun β => T.toLinearMap - β • (1 : Module.End F (F × F)))).prod)
          (B₀ p)) := by
    intro A
    induction A with
    | nil => intro p; simp
    | cons α A ih =>
      intro p
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        mul_apply_eq_comp, mul_apply_eq_comp, ih p]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        L', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, B₀.apply_symm_apply, map_sub,
            map_smul]
  have hL'_prod_zero : ∀ p : F × F,
      ((L_roots.map (fun β => L' - β • (1 : Module.End F (F × F)))).prod) p = 0 := fun p => by
    rw [hL'_conj L_roots p, hprod_zero (B₀ p), B₀.symm.map_zero]
  have hB0_10 : B₀ (1, 0) = e₁ := by
    change (1 * e₁.1 + 0 * f₂.1, 1 * e₁.2 + 0 * f₂.2) = e₁
    ext <;> simp
  have hL'_10 : L' (1, 0) = (β₁, 0) := by
    change B₀.symm (T (B₀ (1, 0))) = (β₁, 0)
    rw [hB0_10]
    have hTe₁ : T e₁ = β₁ • e₁ := he₁_eig
    rw [hTe₁, ← hB0_10, ← B₀.map_smul, B₀.symm_apply_apply]
    ext <;> simp
  let b : F := (L' (0, 1)).1
  let β₂ : F := (L' (0, 1)).2
  have hL'_apply : ∀ p : F × F, L' p = (β₁ * p.1 + b * p.2, β₂ * p.2) := by
    intro p
    have hp_eq : p = p.1 • ((1 : F), (0 : F)) + p.2 • ((0 : F), (1 : F)) := by
      ext <;> simp
    conv_lhs => rw [hp_eq]
    rw [map_add, map_smul, map_smul, hL'_10]
    ext
    · dsimp [b]; ring
    · dsimp [β₂]; ring
  have hprod_snd : ∀ (A : List F) (p : F × F),
      (((A.map (fun β => L' - β • (1 : Module.End F (F × F)))).prod) p).2 =
        (A.map (fun β => β₂ - β)).prod * p.2 := by
    intro A
    induction A with
    | nil => intro p; simp
    | cons α A ih =>
      intro p
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hL'_apply]
      dsimp
      rw [ih]
      ring
  have hβ₂S : β₂ ∈ S := by
    have h0 := congrArg Prod.snd (hL'_prod_zero (0, 1))
    dsimp at h0
    rw [hprod_snd L_roots (0, 1), mul_one, List.prod_eq_zero_iff, List.mem_map] at h0
    obtain ⟨β, hβL, hsub⟩ := h0
    have hβ_eq : β₂ = β := sub_eq_zero.mp hsub
    exact hβ_eq ▸ (hmem_roots β).mp hβL
  obtain ⟨u, hu, hβ₁_eq⟩ := hS β₁ hβ₁S
  obtain ⟨v, hv, hβ₂_eq⟩ := hS β₂ hβ₂S
  by_cases h12 : β₂ = β₁
  · -- Repeated eigenvalue `β₂ = β₁`: prove `b = 0` by induction on `Nodup` list containing `β₁`!
    have hkill_upper : ∀ (A : List F), A.Nodup → β₁ ∈ A →
        ((A.map (fun β => L' - β • (1 : Module.End F (F × F)))).prod) (0, 1) = 0 → b = 0 := by
      intro A
      induction A with
      | nil => intro _ hmem; cases hmem
      | cons α tl ih =>
        intro hnd hmem h0
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at h0
        by_cases hα : α = β₁
        · subst hα
          set q := ((tl.map (fun β => L' - β • (1 : Module.End F (F × F)))).prod) (0, 1)
          have hq2 : q.2 = (tl.map (fun β => β₂ - β)).prod := by
            have := hprod_snd tl (0, 1)
            simpa [q] using this
          have hfst0 : b * q.2 = 0 := by
            have hf := congrArg Prod.fst h0
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
              hL'_apply] at hf
            dsimp at hf
            linear_combination hf
          have hq2_ne : q.2 ≠ 0 := by
            rw [hq2, h12]
            intro hz
            rw [List.prod_eq_zero_iff, List.mem_map] at hz
            obtain ⟨β, hβtl, hs0⟩ := hz
            have : α = β := sub_eq_zero.mp hs0
            exact hnd.1 (this ▸ hβtl)
          exact (mul_eq_zero.mp hfst0).resolve_right hq2_ne
        · have hβ₁_tl : β₁ ∈ tl := (List.mem_cons.mp hmem).resolve_left (Ne.symm hα)
          -- Since `α ≠ β₁` and `β₂ = β₁`, `L' - α • 1` is injective!
          have hinj :
              ((tl.map (fun β => L' - β • (1 : Module.End F (F × F)))).prod) (0, 1) = 0 := by
            set q := ((tl.map (fun β => L' - β • (1 : Module.End F (F × F)))).prod) (0, 1)
            have h1 := congrArg Prod.fst h0
            have h2 := congrArg Prod.snd h0
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
              hL'_apply, h12] at h1 h2
            dsimp at h1 h2
            have hdiff_ne : β₁ - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
            have hq2_0 : q.2 = 0 :=
              (mul_eq_zero.mp (by linear_combination h2 : (β₁ - α) * q.2 = 0)).resolve_left hdiff_ne
            rw [hq2_0, mul_zero, add_zero] at h1
            have hq1_0 : q.1 = 0 :=
              (mul_eq_zero.mp (by linear_combination h1 : (β₁ - α) * q.1 = 0)).resolve_left hdiff_ne
            exact Prod.ext hq1_0 hq2_0
          exact ih hnd.2 hβ₁_tl hinj
    have hb0 : b = 0 := hkill_upper L_roots hnodup hβ₁L (hL'_prod_zero (0, 1))
    refine ⟨B₀, u, u, hu, hu, fun p => ?_⟩
    change L' p = _
    rw [hL'_apply p, hb0, h12, hβ₁_eq]
    ext
    · dsimp; ring
    · rfl
  · -- Distinct eigenvalues `β₂ ≠ β₁`: `h = B₁.trans B₀` (`h p = B₀ (B₁ p)`)!
    have hdiff_ne : β₂ - β₁ ≠ 0 := sub_ne_zero.mpr h12
    let e₂' : F × F := (b * (β₂ - β₁)⁻¹, 1)
    have hdet' : det2 (1, 0) e₂' ≠ 0 := by
      simp [det2, e₂']
    let B₁ : (F × F) ≃ₗ[F] (F × F) := linearEquivOfBasis2 (1, 0) e₂' hdet'
    let h : (F × F) ≃ₗ[F] (F × F) := B₁.trans B₀
    refine ⟨h, u, v, hu, hv, fun p => ?_⟩
    change B₁.symm (L' (B₁ p)) = _
    have hLB1 : L' (B₁ p) = B₁ (β₁ * p.1, β₂ * p.2) := by
      rw [hL'_apply]
      ext
      · dsimp [B₁, linearEquivOfBasis2, e₂']
        have hinv : (β₂ - β₁) * (β₂ - β₁)⁻¹ = 1 := mul_inv_cancel₀ hdiff_ne
        linear_combination -b * p.2 * hinv
      · dsimp [B₁, linearEquivOfBasis2, e₂']
        ring
    rw [hLB1, B₁.symm_apply_apply, hβ₁_eq, hβ₂_eq]

end DiagonalizeFrobeniusConj

section CommutingScalarGroupsConjugate

/-- **Norm-fiber untwisting (Le, Lemma 3.1)**: if `h : (F × F) ≃ₗ[F] (F × F)` and
`Z₁' = h Z^(j) h⁻¹` stabilizes `connSet F D`, then `w ↦ h (twistY F j (h.symm w))`
stabilizes `connSet F D`. -/
theorem twist_conj_stabilizes_connSet {F : Type*} [Field F] [Finite F]
    {D : Set (PG1 F)} (h : (F × F) ≃ₗ[F] (F × F)) (j : ℕ)
    (hZ1' : ∀ c : Fˣ, ∀ w : F × F,
      w ∈ connSet F D →
        h ((c : F) * (h.symm w).1, (c : F) ^ (ringChar F ^ j) * (h.symm w).2) ∈ connSet F D) :
    ∀ w : F × F,
      w ∈ connSet F D ↔ h (twistY F j (h.symm w)) ∈ connSet F D := by
  classical
  let _ := Fintype.ofFinite F
  let D₀ : Set (PG1 F) := (pg1Map h).symm '' D
  have hh_im : pg1Map h '' D₀ = D := Equiv.image_symm_image (pg1Map h) D
  have hconn_iff : ∀ u : F × F, u ∈ connSet F D₀ ↔ h u ∈ connSet F D := fun u => by
    have := (mem_connSet_pg1Map_iff h D₀ u).symm
    rwa [hh_im] at this
  have hZ_D0 : ∀ c : Fˣ, ∀ u : F × F,
      u ∈ connSet F D₀ →
        ((c : F) * u.1, (c : F) ^ (ringChar F ^ j) * u.2) ∈ connSet F D₀ := by
    intro c u hu
    rw [hconn_iff] at hu ⊢
    have := hZ1' c (h u) hu
    rwa [h.symm_apply_apply] at this
  have htwist_sub : ∀ u : F × F, u ∈ connSet F D₀ → twistY F j u ∈ connSet F D₀ := by
    intro ⟨x, y⟩ hu
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := fun hy0 => (ne_zero_of_mem_connSet hu) (Prod.ext rfl hy0)
      have hypow : y ^ (ringChar F ^ j) ≠ 0 := pow_ne_zero _ hy
      let c : Fˣ := Units.mk0 (y ^ (ringChar F ^ j) * y⁻¹)
        (mul_ne_zero hypow (inv_ne_zero hy))
      have hsc : (c : F) • ((0 : F), y) = twistY F j (0, y) := by
        ext
        · dsimp [c]; ring
        · dsimp [c]; exact inv_mul_cancel_right₀ hy _
      rw [← hsc]
      exact (smul_mem_connSet_iff c (0, y)).mpr hu
    · by_cases hy : y = 0
      · subst hy
        have h0pow : (0 : F) ^ (ringChar F ^ j) = 0 := zero_pow (pow_ne_zero j hp.ne_zero)
        change (x, (0 : F) ^ (ringChar F ^ j)) ∈ connSet F D₀
        rwa [h0pow]
      · let ux : Fˣ := Units.mk0 x hx
        let uy : Fˣ := Units.mk0 y hy
        have hu1 : ((1 : F), x⁻¹ * y) ∈ connSet F D₀ := by
          have : (↑ux⁻¹ : F) • (x, y) = ((1 : F), x⁻¹ * y) := by
            ext
            · dsimp [ux]; exact inv_mul_cancel₀ hx
            · rfl
          rw [← this]
          exact (smul_mem_connSet_iff ux⁻¹ (x, y)).mpr hu
        have hu2 : (y * 1, y ^ (ringChar F ^ j) * (x⁻¹ * y)) ∈ connSet F D₀ :=
          hZ_D0 uy (1, x⁻¹ * y) hu1
        have hu3 : (↑(ux * uy⁻¹) : F) • (y * 1, y ^ (ringChar F ^ j) * (x⁻¹ * y)) =
            twistY F j (x, y) := by
          ext
          · change (x * y⁻¹) * (y * 1) = x
            rw [mul_one, inv_mul_cancel_right₀ hy]
          · change (x * y⁻¹) * (y ^ (ringChar F ^ j) * (x⁻¹ * y)) = y ^ (ringChar F ^ j)
            calc (x * y⁻¹) * (y ^ (ringChar F ^ j) * (x⁻¹ * y))
                = y ^ (ringChar F ^ j) * (x * x⁻¹) * (y⁻¹ * y) := by ring
              _ = y ^ (ringChar F ^ j) := by
                    rw [mul_inv_cancel₀ hx, inv_mul_cancel₀ hy, mul_one, mul_one]
        rw [← hu3]
        exact (smul_mem_connSet_iff (ux * uy⁻¹) _).mpr hu2
  have himg_sub : (twistY F j) '' (connSet F D₀) ⊆ connSet F D₀ := by
    rintro _ ⟨u, hu, rfl⟩; exact htwist_sub u hu
  have himg_card : ((twistY F j) '' (connSet F D₀)).ncard = (connSet F D₀).ncard :=
    Set.ncard_image_of_injective _ (twistY F j).injective
  have himg_eq : (twistY F j) '' (connSet F D₀) = connSet F D₀ :=
    Set.eq_of_subset_of_ncard_le himg_sub (himg_card ▸ le_rfl)
  have htwist_iff : ∀ u : F × F, u ∈ connSet F D₀ ↔ twistY F j u ∈ connSet F D₀ := fun u => by
    conv_rhs => rw [← himg_eq]
    exact ⟨fun hu => ⟨u, hu, rfl⟩, fun ⟨v, hv, heq⟩ => (twistY F j).injective heq ▸ hv⟩
  intro w
  have h1 : w ∈ connSet F D ↔ h.symm w ∈ connSet F D₀ := by
    rw [hconn_iff (h.symm w), h.apply_symm_apply]
  exact h1.trans ((htwist_iff (h.symm w)).trans (hconn_iff _))

end CommutingScalarGroupsConjugate

section SylowRigidity

/-- Equivalence between `V ≃ₗ[K] V` and linearly independent `n`-tuples in `V` when
`Module.finrank K V = n`. -/
private noncomputable def linearEquivEquivLinearIndependent {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Finite V]
    {n : ℕ} (hn : Module.finrank K V = n) :
    (V ≃ₗ[K] V) ≃ { s : Fin n → V // LinearIndependent K s } :=
  let b₀ : Module.Basis (Fin n) K V := Module.finBasisOfFinrankEq K V hn
  { toFun := fun e => ⟨fun i => e (b₀ i), b₀.linearIndependent.map' e.toLinearMap e.ker⟩
    invFun := fun s =>
      b₀.equiv (basisOfLinearIndependentOfCardEqFinrank' s.val s.property (by simp [hn]))
          (Equiv.refl _)
    left_inv := fun e => LinearEquiv.toLinearMap_injective (b₀.ext fun i => by
      simp only [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply,
        coe_basisOfLinearIndependentOfCardEqFinrank'])
    right_inv := fun s => Subtype.ext (funext fun i => by
      simp only [Module.Basis.equiv_apply, Equiv.refl_apply,
        coe_basisOfLinearIndependentOfCardEqFinrank']) }

/-- Sylow rigidity (Le, Lemma 3.3): `(Nat.card ((F × F) ≃ₗ[K] (F × F))).factorization r = 2 * a`. -/
private theorem factorization_card_gl2_subfield {F : Type*} [Field F] [Finite F]
    (K : Subfield F) {s k r : ℕ}
    (hs : Nat.card K = s) (hk_dim : Module.finrank K F = k)
    (hs2 : 2 ≤ s) (hk2 : 2 ≤ k)
    (hz : Zsigmondy.IsZsigmondyPrime s k r) :
    (Nat.card ((F × F) ≃ₗ[K] (F × F))).factorization r =
      2 * (s ^ k - 1).factorization r := by
  classical
  let _ := Fintype.ofFinite F
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = s := Nat.card_eq_fintype_card.symm.trans hs
  have hfin2 : Module.finrank K (F × F) = 2 * k := by
    rw [Module.finrank_prod, hk_dim, two_mul]
  have hcardG : Nat.card ((F × F) ≃ₗ[K] (F × F)) =
      ∏ i : Fin (2 * k), (s ^ (2 * k) - s ^ i.val) := by
    rw [Nat.card_congr (linearEquivEquivLinearIndependent hfin2),
      card_linearIndependent (by omega), hcardK, hfin2]
  have hterm_ne0 : ∀ i : Fin (2 * k), s ^ (2 * k) - s ^ i.val ≠ 0 := fun i => by
    have hlt : s ^ i.val < s ^ (2 * k) := Nat.pow_lt_pow_right (by omega) i.isLt
    omega
  rw [hcardG, Nat.factorization_prod (fun i _ => hterm_ne0 i), sum_apply]
  have hr_not_s : ¬ r ∣ s := hz.not_dvd_base
  have hr_ne2 : r ≠ 2 := hz.ne_two_of_two_le hk2
  have hfac_term : ∀ i : Fin (2 * k),
      (s ^ (2 * k) - s ^ i.val).factorization r =
        if i.val = 0 ∨ i.val = k then (s ^ k - 1).factorization r else 0 := by
    intro i
    set m := 2 * k - i.val
    have hm_pos : 1 ≤ m := by have := i.isLt; omega
    have hsplit : s ^ (2 * k) - s ^ i.val = s ^ i.val * (s ^ m - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, show i.val + m = 2 * k by omega]
    have hs_pow_ne0 : s ^ i.val ≠ 0 := pow_ne_zero _ (by omega)
    have hsm1_ne0 : s ^ m - 1 ≠ 0 := by
      have : 2 ≤ s ^ m :=
        calc 2 ≤ s ^ 1 := by rw [pow_one]; exact hs2
          _ ≤ s ^ m := Nat.pow_le_pow_right (by omega) hm_pos
      omega
    have hfac_si : (s ^ i.val).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (mt hz.prime.dvd_of_dvd_pow hr_not_s)
    rw [hsplit, Nat.factorization_mul hs_pow_ne0 hsm1_ne0, add_apply, hfac_si, zero_add]
    split_ifs with hik
    · rcases hik with hi0 | hik'
      · have hm2k : m = 2 * k := by omega
        rw [hm2k]
        have hsq : s ^ (2 * k) - 1 = (s ^ k + 1) * (s ^ k - 1) := by
          have h1 := Nat.sq_sub_sq (s ^ k) 1
          rwa [← pow_mul, mul_comm k 2, one_pow] at h1
        have hskp1_ne0 : s ^ k + 1 ≠ 0 := by positivity
        have hskm1_ne0 : s ^ k - 1 ≠ 0 := by
          have : 2 ≤ s ^ k :=
            calc 2 ≤ s ^ 1 := by rw [pow_one]; exact hs2
              _ ≤ s ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hr_not_plus : ¬ r ∣ s ^ k + 1 := by
          intro hplus
          have h1le : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
          have h2eq : (s ^ k + 1) - (s ^ k - 1) = 2 := by omega
          have hdvd2 : r ∣ 2 := h2eq ▸ Nat.dvd_sub hplus hz.dvd
          exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq hz.prime Nat.prime_two).mp hdvd2)
        rw [hsq, Nat.factorization_mul hskp1_ne0 hskm1_ne0, add_apply,
          Nat.factorization_eq_zero_of_not_dvd hr_not_plus, zero_add]
      · have hmk : m = k := by omega
        rw [hmk]
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      rw [Zsigmondy.dvd_pow_sub_one_iff_orderOf_zmod_dvd (by omega) m, hz.orderOf_eq] at hdvd
      obtain ⟨t, ht⟩ := hdvd
      have hm_le : m ≤ 2 * k := by omega
      rcases t with _ | _ | _ | t'
      · rw [mul_zero] at ht; omega
      · dsimp [m] at ht; exact hik (Or.inr (by omega))
      · dsimp [m] at ht; exact hik (Or.inl (by omega))
      · have h3k : 3 * k ≤ m := by
          rw [ht, mul_comm 3]
          exact Nat.mul_le_mul_left k (by omega)
        dsimp [m] at h3k
        omega
  have hsum_eq : ∑ i : Fin (2 * k), (s ^ (2 * k) - s ^ i.val).factorization r =
      ∑ i : Fin (2 * k),
        (if i.val = 0 ∨ i.val = k then (s ^ k - 1).factorization r else 0) :=
    Finset.sum_congr rfl (fun i _ => hfac_term i)
  rw [hsum_eq]
  let i₀ : Fin (2 * k) := ⟨0, by omega⟩
  let i₁ : Fin (2 * k) := ⟨k, by omega⟩
  have hpair : (Finset.univ.filter (fun i : Fin (2 * k) => i.val = 0 ∨ i.val = k)) = {i₀, i₁} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, i₀, i₁]
  rw [← Finset.sum_filter, hpair, Finset.sum_pair (by simp [Fin.ext_iff, i₀, i₁]; omega), two_mul]

/-- Sylow rigidity (Le, Lemma 3.3): every `r`-subgroup of `(F × F) ≃ₗ[K] (F × F)` is commutative. -/
private theorem isCommutative_of_isPGroup_gl2 {F : Type*} [Field F] [Fintype F]
    (K : Subfield F) {s k r : ℕ}
    (hs : Nat.card K = s) (hk_dim : Module.finrank K F = k)
    (hs2 : 2 ≤ s) (hk2 : 2 ≤ k) (hq_pow : Fintype.card F = s ^ k)
    (hz : Zsigmondy.IsZsigmondyPrime s k r)
    {R : Subgroup ((F × F) ≃ₗ[K] (F × F))} (hR : IsPGroup r R) :
    ∀ x ∈ R, ∀ y ∈ R, x * y = y * x := by
  classical
  have hr_fact : Fact r.Prime := ⟨hz.prime⟩
  let G := (F × F) ≃ₗ[K] (F × F)
  have _ : Finite G := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite (Sylow r G) := Finite.of_injective Sylow.toSubgroup (fun _ _ => Sylow.ext)
  set a := (s ^ k - 1).factorization r
  have hfacG : (Nat.card G).factorization r = 2 * a :=
    factorization_card_gl2_subfield K hs hk_dim hs2 hk2 hz
  obtain ⟨c, hc_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_c : orderOf c = s ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc_gen, Nat.card_eq_fintype_card,
      Fintype.card_units, hq_pow]
  have hra_dvd : r ^ a ∣ s ^ k - 1 := Nat.ordProj_dvd (s ^ k - 1) r
  set m := (s ^ k - 1) / r ^ a
  have hm_mul : m * r ^ a = s ^ k - 1 := Nat.div_mul_cancel hra_dvd
  have hsk1_pos : 0 < s ^ k - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, zero_mul] at hm_mul; omega)
  let c₀ : Fˣ := c ^ m
  have hord_c₀ : orderOf c₀ = r ^ a := by
    rw [orderOf_pow' c hm_pos.ne', hord_c,
      Nat.gcd_eq_right (⟨r ^ a, hm_mul.symm⟩ : m ∣ s ^ k - 1), ← hm_mul]
    exact Nat.mul_div_cancel_left (r ^ a) hm_pos
  let diagHom : Fˣ × Fˣ →* G :=
    { toFun := fun u =>
        { toFun := fun p => ((u.1 : F) * p.1, (u.2 : F) * p.2)
          invFun := fun p => ((↑u.1⁻¹ : F) * p.1, (↑u.2⁻¹ : F) * p.2)
          map_add' := fun p q => by ext <;> dsimp <;> ring
          map_smul' := fun t p => by
            change ((u.1 : F) * ((t : F) * p.1), (u.2 : F) * ((t : F) * p.2)) =
              ((t : F) * ((u.1 : F) * p.1), (t : F) * ((u.2 : F) * p.2))
            ext <;> dsimp <;> ring
          left_inv := fun p => by
            ext
            · dsimp
              rw [Units.val_inv_eq_inv_val]
              exact inv_mul_cancel_left₀ (Units.ne_zero u.1) p.1
            · dsimp
              rw [Units.val_inv_eq_inv_val]
              exact inv_mul_cancel_left₀ (Units.ne_zero u.2) p.2
          right_inv := fun p => by
            ext
            · dsimp
              rw [Units.val_inv_eq_inv_val]
              exact mul_inv_cancel_left₀ (Units.ne_zero u.1) p.1
            · dsimp
              rw [Units.val_inv_eq_inv_val]
              exact mul_inv_cancel_left₀ (Units.ne_zero u.2) p.2 }
      map_one' := LinearEquiv.ext fun p => by ext <;> simp
      map_mul' := fun u v => LinearEquiv.ext fun p => by
        rw [mul_apply_eq_comp]
        ext <;> dsimp <;> ring }
  have hdiag_inj : Function.Injective diagHom := by
    rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ heq
    have h11 := congrArg (fun g : G => g (1, 1)) heq
    change ((u₁ : F) * 1, (u₂ : F) * 1) = ((v₁ : F) * 1, (v₂ : F) * 1) at h11
    rw [mul_one, mul_one, mul_one, mul_one] at h11
    exact Prod.ext (Units.ext (congrArg Prod.fst h11)) (Units.ext (congrArg Prod.snd h11))
  let C_sub : Subgroup Fˣ := Subgroup.zpowers c₀
  let P_prod : Subgroup (Fˣ × Fˣ) := C_sub.prod C_sub
  let T_r : Subgroup G := P_prod.map diagHom
  have hcard_C : Nat.card C_sub = r ^ a := by
    rw [Nat.card_zpowers, hord_c₀]
  have hcard_P : Nat.card P_prod = r ^ (2 * a) := by
    have heqv : P_prod ≃ C_sub × C_sub :=
      { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
        invFun := fun y => ⟨(y.1.val, y.2.val), ⟨y.1.property, y.2.property⟩⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    rw [Nat.card_congr heqv, Nat.card_prod, hcard_C, ← pow_add, two_mul]
  have hcard_Tr : Nat.card T_r = r ^ (Nat.card G).factorization r := by
    rw [hfacG, ← hcard_P]
    exact Nat.card_congr (P_prod.equivMapOfInjective diagHom hdiag_inj).symm.toEquiv
  have hTr_comm : ∀ x ∈ T_r, ∀ y ∈ T_r, x * y = y * x := by
    rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩
    rw [← map_mul, mul_comm p q, map_mul]
  let S₀ : Sylow r G := Sylow.ofCard T_r hcard_Tr
  obtain ⟨Q, hRQ⟩ := hR.exists_le_sylow
  let eqv : Q ≃* S₀ := Sylow.equiv Q S₀
  intro x hxR y hyR
  have hxQ : x ∈ Q := hRQ hxR
  have hyQ : y ∈ Q := hRQ hyR
  have hxy : (⟨x, hxQ⟩ : Q) * ⟨y, hyQ⟩ = ⟨y, hyQ⟩ * ⟨x, hxQ⟩ := by
    apply eqv.injective
    rw [map_mul, map_mul]
    apply Subtype.ext
    change (eqv ⟨x, hxQ⟩ : G) * (eqv ⟨y, hyQ⟩ : G) = (eqv ⟨y, hyQ⟩ : G) * (eqv ⟨x, hxQ⟩ : G)
    have hxT : (eqv ⟨x, hxQ⟩ : G) ∈ T_r := (eqv ⟨x, hxQ⟩).property
    have hyT : (eqv ⟨y, hyQ⟩ : G) ∈ T_r := (eqv ⟨y, hyQ⟩).property
    exact hTr_comm _ hxT _ hyT
  exact congrArg Subtype.val hxy

/-- Diagonalization step in Le’s Lemma 3.3.
If `c₀ : Fˣ` has `orderOf c₀ = r ^ a` (`a ≥ 1`) for a Zsigmondy prime `r`
of `(s, k)` (`s = Nat.card K`, `k = Module.finrank K F`), then every `T : (F × F) ≃ₗ[K] (F × F)`
commuting with `(c₀ : F) • id` is `F`-linear! -/
private def upgradeToFLinearOfCentralizesZsigmondy {F : Type*} [Field F] [Fintype F]
    {K : Subfield F} {s k r a : ℕ}
    (hs : Nat.card K = s) (hs2 : 2 ≤ s) (hq_pow : Fintype.card F = s ^ k)
    (hz : Zsigmondy.IsZsigmondyPrime s k r) (ha : 1 ≤ a)
    {c₀ : Fˣ} (hord : orderOf c₀ = r ^ a)
    (T : (F × F) ≃ₗ[K] (F × F))
    (hcomm : ∀ v : F × F, T ((c₀ : F) • v) = (c₀ : F) • T v) :
    (F × F) ≃ₗ[F] (F × F) := by
  let R_T : Subring F :=
    { carrier := { x : F | ∀ v : F × F, T (x • v) = x • T v }
      mul_mem' := @fun x y hx hy v => by rw [mul_smul, hx (y • v), hy v, mul_smul]
      one_mem' := fun v => by simp
      add_mem' := @fun x y hx hy v => by rw [add_smul, map_add, hx v, hy v, add_smul]
      zero_mem' := fun v => by simp
      neg_mem' := @fun x hx v => by rw [neg_smul, map_neg, hx v, neg_smul] }
  let L : Subfield F := subfieldOfSubring R_T
  have hKL : K ≤ L := fun x hx v => T.map_smul ⟨x, hx⟩ v
  have hc₀L : (c₀ : F) ∈ L := hcomm
  have hL_top : L = ⊤ := by
    let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Fintype L := Fintype.ofFinite L
    set i := Module.finrank K L
    have hcardL : Nat.card L = s ^ i := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hs]
    have hi_pos : 0 < i := by
      by_contra hi0
      have hi0' : i = 0 := by omega
      rw [hi0', pow_zero] at hcardL
      have := two_le_natCard_subfield L
      omega
    have hle_card : Nat.card L ≤ s ^ k := by
      rw [← hq_pow, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective L.subtype Subtype.coe_injective
    have hi_le_k : i ≤ k :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < s)).mp (hcardL ▸ hle_card)
    have hi_eq_k : i = k := by
      by_contra hne
      have hik : i < k := by omega
      have hpow1 : ((c₀ : F)) ^ (Nat.card L - 1) = 1 :=
        pow_natCard_subfield_sub_one_eq_one L hc₀L (Units.ne_zero c₀)
      have hu1 : c₀ ^ (s ^ i - 1) = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, ← hcardL]
        exact hpow1
      have hdvd_ord : r ^ a ∣ s ^ i - 1 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hu1
      have hr_dvd : r ∣ s ^ i - 1 := (dvd_pow_self r (by omega : a ≠ 0)).trans hdvd_ord
      exact hz.not_dvd_of_lt hi_pos hik hr_dvd
    apply subfield_eq_of_natCard_eq
    rw [hcardL, hi_eq_k, ← hq_pow, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.Set.univ F)).symm
  exact
    { toAddEquiv := T.toAddEquiv
      map_smul' := fun x v => by
        have hxL : x ∈ L := by rw [hL_top]; trivial
        exact hxL v }

/-- The two Frobenius exponents on the primitive-order scalars differ by a twist fixing K. -/
private theorem exists_twist_exponent {F : Type*} [Field F] [Finite F]
    {d s k r a u_exp v_exp : ℕ}
    (hq_p : Nat.card F = ringChar F ^ d) (K : Subfield F)
    (hu_lt : u_exp < d) (hv_lt : v_exp < d) (ha_pos : 1 ≤ a)
    (hra_dvd : r ^ a ∣ s ^ k - 1) (c₀ c₀' : Fˣ) (hord_c₀ : orderOf c₀ = r ^ a)
    (hc₀'_val : (c₀' : F) = (c₀ : F) ^ (ringChar F ^ u_exp))
    (hcase : (K = subfieldOfPow F 1 ∧ s = ringChar F ∧ k = d) ∨
      (ringChar F = 2 ∧ d = 6 ∧ K = subfieldOfPow F 2 ∧ s = 4 ∧ k = 3 ∧ r = 7)) :
    ∃ j < d, K ≤ subfieldOfPow F j ∧
      (c₀' : F) ^ (ringChar F ^ j) = (c₀ : F) ^ (ringChar F ^ v_exp) := by
  let _ := Fintype.ofFinite F
  have hpow_d : ∀ (x : F) (q_div : ℕ), x ^ (ringChar F ^ (q_div * d)) = x := by
    intro x q_div
    induction q_div with
    | zero => simp
    | succ q_div ih =>
      rw [Nat.succ_mul, pow_add, pow_mul, ih]
      have hcard : Fintype.card F = ringChar F ^ d := Nat.card_eq_fintype_card.symm.trans hq_p
      rw [← hcard]
      exact FiniteField.pow_card x
  rcases hcase with ⟨rfl, _, _⟩ | ⟨hp2, hd6, rfl, hs4, hk3, hr7⟩
  · let j := (v_exp + d - u_exp) % d
    refine ⟨j, Nat.mod_lt _ (by omega), ?_, ?_⟩
    · intro x hx
      have hx1 : x ^ ringChar F = x := by
        rw [mem_subfieldOfPow, pow_one] at hx
        exact hx
      rw [mem_subfieldOfPow]
      induction j with
      | zero => simp
      | succ j' ih => rw [pow_succ, pow_mul, ih, hx1]
    · rw [hc₀'_val, ← pow_mul, ← pow_add]
      have hmod : (u_exp + j) % d = v_exp := by
        dsimp [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show u_exp + (v_exp + d - u_exp) = v_exp + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
      have hdiv : u_exp + j = ((u_exp + j) / d) * d + v_exp := by
        have := Nat.div_add_mod (u_exp + j) d
        rw [mul_comm, hmod] at this
        exact this.symm
      rw [hdiv, pow_add, pow_mul, hpow_d (c₀ : F)]
  · -- Case (ii): `ringChar F = 2, d = 6, s = 4, k = 3, r = 7`
    have ha1 : a = 1 := by
      by_contra hne1
      have ha2 : 2 ≤ a := by omega
      have hdvd49 : 7 ^ 2 ∣ 4 ^ 3 - 1 := by
        have hd := hra_dvd
        rw [hr7, hs4, hk3] at hd
        exact (Nat.pow_dvd_pow 7 ha2).trans hd
      omega
    have hc₀_7 : c₀ ^ 7 = 1 := by
      have : orderOf c₀ = 7 := by rw [hord_c₀, hr7, ha1, pow_one]
      exact this ▸ pow_orderOf_eq_one c₀
    have hc₀_8 : (c₀ : F) ^ 8 = (c₀ : F) := by
      have hv7 : (c₀ : F) ^ 7 = 1 := by rw [← Units.val_pow_eq_pow_val, hc₀_7, Units.val_one]
      calc (c₀ : F) ^ 8 = (c₀ : F) ^ 7 * (c₀ : F) := by ring
        _ = (c₀ : F) := by rw [hv7, one_mul]
    have hpow_3 : ∀ q_div r_rem : ℕ,
        (c₀ : F) ^ (2 ^ (3 * q_div + r_rem)) = (c₀ : F) ^ (2 ^ r_rem) := by
      intro q_div r_rem
      induction q_div with
      | zero => simp
      | succ q_div ih =>
        have hexp : 3 * (q_div + 1) + r_rem = 3 + (3 * q_div + r_rem) := by omega
        rw [hexp, pow_add, pow_mul, show 2 ^ 3 = 8 by decide, hc₀_8, ih]
    let rem3 := (v_exp + 6 - u_exp) % 3
    let j := if rem3 = 0 then 0 else if rem3 = 1 then 4 else 2
    have hj_lt : j < d := by rw [hd6]; dsimp [j, rem3]; split_ifs <;> omega
    have hj_even : ∃ t : ℕ, j = 2 * t := by
      dsimp [j]; split_ifs
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    refine ⟨j, hj_lt, ?_, ?_⟩
    · obtain ⟨t, hjt⟩ := hj_even
      intro x hx
      rw [mem_subfieldOfPow] at hx ⊢
      have hpow_even : ∀ n : ℕ, x ^ (ringChar F ^ (2 * n)) = x := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
      rw [hjt]
      exact hpow_even t
    · rw [hc₀'_val, hp2, ← pow_mul, ← pow_add]
      have hj_mod : (u_exp + j) % 3 = v_exp % 3 := by
        have hr_lt : rem3 < 3 := Nat.mod_lt _ (by decide)
        have hj_m : j % 3 = rem3 := by dsimp [j]; split_ifs <;> omega
        have h1 : (u_exp + rem3) % 3 = v_exp % 3 := by
          dsimp [rem3]
          calc (u_exp + (v_exp + 6 - u_exp) % 3) % 3
              = (u_exp % 3 + ((v_exp + 6 - u_exp) % 3) % 3) % 3 := Nat.add_mod _ _ 3
            _ = (u_exp % 3 + (v_exp + 6 - u_exp) % 3) % 3 := by rw [Nat.mod_mod]
            _ = (u_exp + (v_exp + 6 - u_exp)) % 3 := (Nat.add_mod _ _ 3).symm
            _ = (v_exp + 3 * 2) % 3 := by
                  congr 1; omega
            _ = v_exp % 3 := Nat.add_mul_mod_self_left _ _ _
        calc (u_exp + j) % 3 = (u_exp % 3 + j % 3) % 3 := Nat.add_mod _ _ 3
          _ = (u_exp % 3 + rem3 % 3) % 3 := by rw [hj_m, Nat.mod_eq_of_lt hr_lt]
          _ = (u_exp + rem3) % 3 := (Nat.add_mod _ _ 3).symm
          _ = v_exp % 3 := h1
      have h1 := Nat.div_add_mod (u_exp + j) 3
      have h2 := Nat.div_add_mod v_exp 3
      rw [← h1, ← h2, hj_mod, hpow_3, hpow_3]

private theorem exists_conj_commute_in_sylow {G : Type*} [Group G] [Finite G]
    {r a : ℕ} [Fact r.Prime] (A : Subgroup G) (x y : A)
    (hx : x ^ (r ^ a) = 1) (hy : y ^ (r ^ a) = 1)
    (hcomm : ∀ H : Subgroup G, IsPGroup r H →
      ∀ u ∈ H, ∀ v ∈ H, u * v = v * u) :
    ∃ g : A, ((g : G) * (y : G) * (g : G)⁻¹) * (x : G) =
      (x : G) * ((g : G) * (y : G) * (g : G)⁻¹) := by
  classical
  have _ : Finite (Sylow r A) := Finite.of_injective Sylow.toSubgroup (fun _ _ ↦ Sylow.ext)
  have hpowers (z : A) (hz : z ^ (r ^ a) = 1) : IsPGroup r (Subgroup.zpowers z) := by
    rw [isPGroup_iff_pow_pow_eq_one]
    rintro ⟨_, hw⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    refine ⟨a, Subtype.ext ?_⟩
    change (z ^ n) ^ (r ^ a) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow]
  obtain ⟨P, hxP⟩ := (hpowers x hx).exists_le_sylow
  obtain ⟨Q, hyQ⟩ := (hpowers y hy).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A Q P
  refine ⟨g, hcomm (P.toSubgroup.map A.subtype) (P.isPGroup.map A.subtype) _ ?_ _ ?_⟩
  · refine ⟨g * y * g⁻¹, ?_, rfl⟩
    rw [← hg]
    exact Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) Q.toSubgroup
      (hyQ (Subgroup.mem_zpowers y))
  · exact ⟨x, hxP (Subgroup.mem_zpowers x), rfl⟩

private theorem frobenius_exponents_eq {F : Type*} [Field F] [Finite F]
    {d s k r a x y : ℕ} (K : Subfield F) (c c₀ : Fˣ) (ha_pos : 1 ≤ a)
    (hord_c : orderOf c = s ^ k - 1) (hord_c₀ : orderOf c₀ = r ^ a)
    (hz : Zsigmondy.IsZsigmondyPrime s k r)
    (hcase : (K = subfieldOfPow F 1 ∧ s = ringChar F ∧ k = d) ∨
      (ringChar F = 2 ∧ d = 6 ∧ K = subfieldOfPow F 2 ∧ s = 4 ∧ k = 3 ∧ r = 7))
    (hx : x < d) (hy : y < d) (hyx : y ≤ x)
    (heq : (c₀ : F) ^ (ringChar F ^ x) = (c₀ : F) ^ (ringChar F ^ y))
    (hK_fix : ∀ t : ℕ, (c : F) ^ t ∈ K → ((c : F) ^ t) ^ (ringChar F ^ x) = (c : F) ^ t ∧
      ((c : F) ^ t) ^ (ringChar F ^ y) = (c : F) ^ t) : x = y := by
  set δ := x - y
  have hx_eq : x = y + δ := by omega
  have hδ_lt : δ < d := by omega
  have hc₀_δ : (c₀ : F) ^ (ringChar F ^ δ) = (c₀ : F) := by
    apply (frobPowEquiv F y).injective
    change ((c₀ : F) ^ (ringChar F ^ δ)) ^ (ringChar F ^ y) = (c₀ : F) ^ (ringChar F ^ y)
    rw [← pow_mul, ← pow_add, add_comm δ y, ← hx_eq, heq]
  by_contra hne
  have hδ_pos : 0 < δ := by omega
  have hu_δ : c₀ ^ (ringChar F ^ δ - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have h1le : 1 ≤ ringChar F ^ δ := Nat.one_le_pow δ _ hp.pos
    apply mul_right_cancel₀ (Units.ne_zero c₀)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel h1le, hc₀_δ]
  have hdvd_δ : r ^ a ∣ ringChar F ^ δ - 1 := hord_c₀ ▸ orderOf_dvd_iff_pow_eq_one.mpr hu_δ
  have hr_dvd_δ : r ∣ ringChar F ^ δ - 1 :=
    (dvd_pow_self r (by omega : a ≠ 0)).trans hdvd_δ
  rcases hcase with ⟨_, rfl, rfl⟩ | ⟨hp2, hd6, hK_eq, hs4, hk3, hr7⟩
  · exact hz.not_dvd_of_lt hδ_pos hδ_lt hr_dvd_δ
  · rw [hp2, hr7] at hr_dvd_δ
    rw [hd6] at hδ_lt
    have hδ3 : δ = 3 := by interval_cases δ <;> omega
    have hord_c63 : orderOf c = 63 := by rw [hord_c, hs4, hk3]; decide
    have hc63 : (c : F) ^ 63 = 1 := by
      have : c ^ 63 = 1 := hord_c63 ▸ pow_orderOf_eq_one c
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    have hc21_K : (c : F) ^ 21 ∈ K := by
      rw [hK_eq, mem_subfieldOfPow, hp2]
      calc ((c : F) ^ 21) ^ (2 ^ 2) = (c : F) ^ 21 * (c : F) ^ 63 := by ring
        _ = (c : F) ^ 21 := by rw [hc63, mul_one]
    obtain ⟨hfix_x, hfix_y⟩ := hK_fix 21 hc21_K
    rw [hp2] at hfix_x hfix_y
    rw [hx_eq, hδ3, pow_add, pow_mul, hfix_y] at hfix_x
    have hsq : ((c : F) ^ 21) ^ (2 ^ 3) = ((c : F) ^ 21) ^ 2 := by
      calc ((c : F) ^ 21) ^ 8 = ((c : F) ^ 21) ^ 2 * ((c : F) ^ 63) ^ 2 := by ring
        _ = ((c : F) ^ 21) ^ 2 := by rw [hc63, one_pow, mul_one]
    rw [hsq] at hfix_x
    have hc21_ne0 : (c : F) ^ 21 ≠ 0 := pow_ne_zero 21 (Units.ne_zero c)
    have hc21_1 : (c : F) ^ 21 = 1 :=
      mul_right_cancel₀ hc21_ne0 (by rw [← sq, hfix_x, one_mul])
    have hu21_1 : c ^ 21 = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one, hc21_1])
    have hdvd21 : 63 ∣ 21 := hord_c63 ▸ orderOf_dvd_iff_pow_eq_one.mpr hu21_1
    omega

/-- Multiplication by nonzero scalars, as linear equivalences over the subfield K. -/
private def scalarUnits {F : Type*} [Field F] (K : Subfield F) :
    Fˣ →* ((F × F) ≃ₗ[K] (F × F)) :=
  { toFun := fun u =>
      { toFun := fun p => (u : F) • p
        invFun := fun p => (↑u⁻¹ : F) • p
        map_add' := fun p q => smul_add (u : F) p q
        map_smul' := fun t p => by
          change (u : F) • ((t : F) • p) = (t : F) • ((u : F) • p)
          rw [smul_smul, mul_comm, ← smul_smul]
        left_inv := fun p => by dsimp; rw [smul_smul, Units.inv_mul, one_smul]
        right_inv := fun p => by dsimp; rw [smul_smul, Units.mul_inv, one_smul] }
    map_one' := LinearEquiv.ext fun p => by simp
    map_mul' := fun u v => LinearEquiv.ext fun p => by
      change ((u * v : Fˣ) : F) • p = (u : F) • ((v : F) • p)
      rw [smul_smul, Units.val_mul] }

/-- A diagonalized untwisting with scalar primitive part and fixed subfield is itself scalar. -/
private theorem untwisted_is_scalar {F : Type*} [Field F] [Finite F]
    {d s k r a m α β : ℕ} (K : Subfield F) (c c₀ c₀' : Fˣ)
    (hc0 : c₀ = c ^ m) (ha_pos : 1 ≤ a)
    (hord_c : orderOf c = s ^ k - 1) (hord_c₀ : orderOf c₀ = r ^ a)
    (hz : Zsigmondy.IsZsigmondyPrime s k r)
    (hcase : (K = subfieldOfPow F 1 ∧ s = ringChar F ∧ k = d) ∨
      (ringChar F = 2 ∧ d = 6 ∧ K = subfieldOfPow F 2 ∧ s = 4 ∧ k = 3 ∧ r = 7))
    (z : (F × F) ≃ₗ[K] (F × F)) (w : (F × F) ≃ₗ[F] (F × F))
    (hα_lt : α < d) (hβ_lt : β < d)
    (hw_diag : ∀ p : F × F, w.symm (z (w p)) =
      ((c : F) ^ (ringChar F ^ α) * p.1, (c : F) ^ (ringChar F ^ β) * p.2))
    (hz_pow_m : z ^ m = scalarUnits K c₀')
    (hfixed : ∀ t : ℕ, (c : F) ^ t ∈ K → z ^ t = scalarUnits K (c ^ t)) :
    ∃ u : Fˣ, z = scalarUnits K u ∧
      u = Units.map (frobPowEquiv F α).toMonoidHom c := by
  let scaleK := scalarUnits K
  have hw_pow : ∀ (n : ℕ) (p : F × F),
      w.symm ((z ^ n) (w p)) =
        (((c : F) ^ (ringChar F ^ α)) ^ n * p.1, ((c : F) ^ (ringChar F ^ β)) ^ n * p.2) := by
    intro n
    induction n with
    | zero =>
      intro p
      rw [pow_zero]
      change w.symm (w p) = _
      rw [w.symm_apply_apply]
      ext <;> simp
    | succ n ih =>
      intro p
      rw [pow_succ', mul_apply_eq_comp]
      have heq := ih p
      have hzw : (z ^ n) (w p) =
          w ((((c : F) ^ (ringChar F ^ α)) ^ n * p.1, ((c : F) ^ (ringChar F ^ β)) ^ n * p.2)) := by
        rw [← heq, w.apply_symm_apply]
      rw [hzw, hw_diag]
      ext <;> dsimp <;> ring
  have hc₀_αβ : (c₀ : F) ^ (ringChar F ^ α) = (c₀ : F) ^ (ringChar F ^ β) := by
    have hm1 := hw_pow m (1, 1)
    rw [hz_pow_m] at hm1
    have hw_smul : w.symm (scaleK c₀' (w (1, 1))) = ((c₀' : F), (c₀' : F)) := by
      change w.symm ((c₀' : F) • w (1, 1)) = _
      rw [w.symm.map_smul, w.symm_apply_apply]
      ext <;> simp
    rw [hw_smul, mul_one, mul_one] at hm1
    have h1 := congrArg Prod.fst hm1
    have h2 := congrArg Prod.snd hm1
    dsimp at h1 h2
    have h1' : (c₀ : F) ^ (ringChar F ^ α) = (c₀' : F) := by
      simp only [hc0, Units.val_pow_eq_pow_val]
      rw [← pow_mul, mul_comm m, pow_mul]
      exact h1.symm
    have h2' : (c₀ : F) ^ (ringChar F ^ β) = (c₀' : F) := by
      simp only [hc0, Units.val_pow_eq_pow_val]
      rw [← pow_mul, mul_comm m, pow_mul]
      exact h2.symm
    exact h1'.trans h2'.symm
  -- Deduce `α = β` in both cases (i) and (ii)
  have hα_eq_β : α = β := by
    have hK_fix_all : ∀ t : ℕ, (c : F) ^ t ∈ K →
        ((c : F) ^ t) ^ (ringChar F ^ α) = (c : F) ^ t ∧
          ((c : F) ^ t) ^ (ringChar F ^ β) = (c : F) ^ t := by
      intro t hctK
      have hzt_eq := hfixed t hctK
      have hw11 := hw_pow t (1, 1)
      rw [hzt_eq] at hw11
      have hw_smul : w.symm (scaleK (c ^ t) (w (1, 1))) = ((c : F) ^ t, (c : F) ^ t) := by
        change w.symm (((c ^ t : Fˣ) : F) • w (1, 1)) = _
        rw [w.symm.map_smul, w.symm_apply_apply, Units.val_pow_eq_pow_val]
        ext <;> simp
      rw [hw_smul, mul_one, mul_one] at hw11
      have h1 := congrArg Prod.fst hw11
      have h2 := congrArg Prod.snd hw11
      dsimp at h1 h2
      rw [← pow_mul, mul_comm _ t, pow_mul] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    rcases le_total β α with hle | hle
    · exact frobenius_exponents_eq K c c₀ ha_pos hord_c hord_c₀ hz hcase
        hα_lt hβ_lt hle hc₀_αβ hK_fix_all
    · exact (frobenius_exponents_eq K c c₀ ha_pos hord_c hord_c₀ hz hcase
        hβ_lt hα_lt hle hc₀_αβ.symm
        (fun t ht => (hK_fix_all t ht).symm)).symm
  -- With `α = β`, `z = scaleK c_α`, where `c_α = c ^ (p ^ α)` generates `Fˣ`!
  let c_α : Fˣ := Units.map (frobPowEquiv F α).toMonoidHom c
  have hz_eq_scale : z = scaleK c_α := by
    refine LinearEquiv.ext fun p => ?_
    have hw_p := hw_diag (w.symm p)
    rw [hα_eq_β, w.apply_symm_apply] at hw_p
    have happ := congrArg w hw_p
    rw [w.apply_symm_apply] at happ
    rw [happ]
    have hp_eq : ((c : F) ^ (ringChar F ^ β) * (w.symm p).1,
        (c : F) ^ (ringChar F ^ β) * (w.symm p).2) =
        ((c : F) ^ (ringChar F ^ β)) • w.symm p := rfl
    rw [hp_eq, w.map_smul, w.apply_symm_apply, ← hα_eq_β]
    rfl
  exact ⟨c_α, hz_eq_scale, rfl⟩

/-- **Sylow-`r` rigidity for primitive prime divisors (Le, Lemma 3.3)**:
under either *(i)* `K = subfieldOfPow F 1` (`s = p, k = d ≥ 2`) or *(ii)* `p = 2, d = 6,
K = subfieldOfPow F 2` (`s = 4, k = 3, r = 7`), if `r` is a Zsigmondy prime for `(s, k)` and
`M_K : (F × F) ≃ₗ[K] (F × F)` maps `connSet F D` to `connSet F D'`, then there exists a
semilinear permutation `g` mapping `connSet F D` to `connSet F D'`. -/
theorem sylow_rigidity_semilinear {F : Type*} [Field F] [Fintype F] {D D' : Set (PG1 F)} {d s k r
    : ℕ} (hd1 : 1 ≤ d) (hq_p : Nat.card F = ringChar F ^ d) (K : Subfield F) (hs : Nat.card K = s)
    (hk_dim : Module.finrank K F = k) (hs2 : 2 ≤ s) (hk2 : 2 ≤ k) (hq_pow : Fintype.card F = s ^
    k) (hz : Zsigmondy.IsZsigmondyPrime s k r) (M_K : (F × F) ≃ₗ[K] (F × F)) (hM_K : ∀ w : F × F,
    w ∈ connSet F D ↔ M_K w ∈ connSet F D') (hcase : (K = subfieldOfPow F 1 ∧ s = ringChar F ∧ k =
    d) ∨ (ringChar F = 2 ∧ d = 6 ∧ K = subfieldOfPow F 2 ∧ s = 4 ∧ k = 3 ∧ r = 7)) : ∃ g : (F × F)
    ≃+ (F × F), IsSemilinearPerm g ∧ ∀ w, w ∈ connSet F D ↔ g w ∈ connSet F D' := by
  classical
  have hr_fact : Fact r.Prime := ⟨hz.prime⟩
  let G := (F × F) ≃ₗ[K] (F × F)
  have _ : Finite G := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  set a := (s ^ k - 1).factorization r
  have hsk1_pos : 0 < s ^ k - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))
  have ha_pos : 1 ≤ a := (Nat.Prime.dvd_iff_one_le_factorization hz.prime hsk1_pos.ne').mp hz.dvd
  obtain ⟨c, hc_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_c : orderOf c = s ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc_gen, Nat.card_eq_fintype_card,
      Fintype.card_units, hq_pow]
  have hra_dvd : r ^ a ∣ s ^ k - 1 := Nat.ordProj_dvd (s ^ k - 1) r
  set m := (s ^ k - 1) / r ^ a
  have hm_mul : m * r ^ a = s ^ k - 1 := Nat.div_mul_cancel hra_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, zero_mul] at hm_mul; omega)
  let c₀ : Fˣ := c ^ m
  have hord_c₀ : orderOf c₀ = r ^ a := by
    rw [orderOf_pow' c hm_pos.ne', hord_c,
      Nat.gcd_eq_right (⟨r ^ a, hm_mul.symm⟩ : m ∣ s ^ k - 1), ← hm_mul]
    exact Nat.mul_div_cancel_left (r ^ a) hm_pos
  -- Scalar action `scaleK : Fˣ →* G` and `M_K`-conjugate `conjMK : Fˣ →* G`
  let scaleK := scalarUnits K
  let conjMK : Fˣ →* G := (MulAut.conj M_K⁻¹).toMonoidHom.comp scaleK
  -- Stabilizer subgroup `A₀' ≤ G` of `connSet F D`
  let A₀' : Subgroup G :=
    { carrier := { g : G | ∀ w : F × F, w ∈ connSet F D ↔ g w ∈ connSet F D }
      one_mem' := fun _ => Iff.rfl
      mul_mem' := @fun g₁ g₂ hg₁ hg₂ w => (hg₂ w).trans (hg₁ (g₂ w))
      inv_mem' := @fun g hg w => by
        have h := (hg (g.symm w)).symm
        rw [g.apply_symm_apply] at h
        exact h }
  have hscale_mem : ∀ u : Fˣ, scaleK u ∈ A₀' := fun u w => (smul_mem_connSet_iff u w).symm
  have hconj_mem : ∀ u : Fˣ, conjMK u ∈ A₀' := fun u w => by
    rw [hM_K w, hM_K (conjMK u w)]
    change M_K w ∈ connSet F D' ↔ M_K (M_K.symm ((u : F) • M_K w)) ∈ connSet F D'
    rw [M_K.apply_symm_apply]
    exact (smul_mem_connSet_iff u (M_K w)).symm
  let s₀ : A₀' := ⟨scaleK c₀, hscale_mem c₀⟩
  let s₁ : A₀' := ⟨conjMK c₀, hconj_mem c₀⟩
  have hc₀_pow1 : c₀ ^ (r ^ a) = 1 := hord_c₀ ▸ pow_orderOf_eq_one c₀
  have hs0_pow : s₀ ^ (r ^ a) = 1 :=
    Subtype.ext (by change scaleK c₀ ^ (r ^ a) = 1; rw [← map_pow, hc₀_pow1, map_one])
  have hs1_pow : s₁ ^ (r ^ a) = 1 :=
    Subtype.ext (by change conjMK c₀ ^ (r ^ a) = 1; rw [← map_pow, hc₀_pow1, map_one])
  obtain ⟨a₁, ha₁⟩ := exists_conj_commute_in_sylow A₀' s₀ s₁ hs0_pow hs1_pow
    (fun _ hP ↦ isCommutative_of_isPGroup_gl2 K hs hk_dim hs2 hk2 hq_pow hz hP)
  let z₁'_hom : Fˣ →* G := (MulAut.conj (a₁ : G)).toMonoidHom.comp conjMK
  let z₁' : G := z₁'_hom c
  let g₁ : G := z₁'_hom c₀
  have hg1_comm_c0 : g₁ * scaleK c₀ = scaleK c₀ * g₁ := ha₁
  -- Step 3 & Step 4: Upgrade `g₁` to `GL(2, F)` and diagonalize
  let g₁_F : (F × F) ≃ₗ[F] (F × F) :=
    upgradeToFLinearOfCentralizesZsigmondy hs hs2 hq_pow hz ha_pos hord_c₀ g₁ (fun v => by
      exact congrArg (fun f : G => f v) hg1_comm_c0)
  let M_add₁ : (F × F) ≃+ (F × F) := M_K.symm.toAddEquiv.trans (a₁ : G).toAddEquiv
  have hz1'_add : ∀ (u : Fˣ) (p : F × F),
      z₁'_hom u p = M_add₁ ((u : F) • M_add₁.symm p) := fun _ _ => rfl
  obtain ⟨h, u_exp, v_exp, hu_lt, hv_lt, hh_diag⟩ :=
    exists_diag_frobenius_of_addConj hd1 hq_p M_add₁ (c₀ : F) g₁_F (hz1'_add c₀)
  let c₀' : Fˣ := Units.map (frobPowEquiv F u_exp).toMonoidHom c₀
  have hc₀'_val : (c₀' : F) = (c₀ : F) ^ (ringChar F ^ u_exp) := rfl
  have hord_c₀' : orderOf c₀' = r ^ a := by
    let eqvU : Fˣ ≃* Fˣ := Units.mapEquiv (frobPowEquiv F u_exp).toMulEquiv
    have heq : c₀' = eqvU.toMonoidHom c₀ := rfl
    rw [heq, orderOf_injective eqvU.toMonoidHom eqvU.injective c₀, hord_c₀]
  obtain ⟨j, _, hK_le_j, hc₀'_j⟩ :=
    exists_twist_exponent hq_p K hu_lt hv_lt ha_pos hra_dvd c₀ c₀' hord_c₀ hc₀'_val hcase
  let M_j_K : G := twistYLinearEquiv hK_le_j
  let h_K : G := h.restrictScalars K
  -- Step 5: Untwist `z₁'` by `h_K * M_j_K`, upgrade `z` to `GL(2, F)`, diagonalize, force `α = β`
  let z_hom : Fˣ →* G := (MulAut.conj (h_K * M_j_K)⁻¹).toMonoidHom.comp z₁'_hom
  let z : G := z_hom c
  have hzm_eq : z_hom c₀ = scaleK c₀' := by
    have hg1_p : ∀ q : F × F, (h_K⁻¹ * g₁ * h_K) q =
        ((c₀' : F) * q.1, (c₀' : F) ^ (ringChar F ^ j) * q.2) := fun q => by
      change h.symm (g₁_F (h q)) = _
      rw [hh_diag q, hc₀'_j, hc₀'_val]
    have hconj_eq : h_K⁻¹ * g₁ * h_K = M_j_K * scaleK c₀' * M_j_K⁻¹ := by
      refine LinearEquiv.ext fun q => ?_
      rw [hg1_p q]
      change _ = ((c₀' : F) * ((twistY F j).symm q).1,
        ((c₀' : F) * ((twistY F j).symm q).2) ^ (ringChar F ^ j))
      rw [twistY_symm_fst, twistY_symm_snd, mul_pow,
        ← frobPowEquiv_apply j ((frobPowEquiv F j).symm q.2), RingEquiv.apply_symm_apply]
    have hz_c0 : z_hom c₀ = M_j_K⁻¹ * (h_K⁻¹ * g₁ * h_K) * M_j_K := by
      dsimp [z_hom, g₁]
      group
    rw [hz_c0, hconj_eq]
    group
  have hz_pow_m : z ^ m = scaleK c₀' := by
    dsimp [z, c₀]
    rw [← map_pow, hzm_eq]
  have hz_comm_c0' : z * scaleK c₀' = scaleK c₀' * z := by
    rw [← hz_pow_m, ← pow_succ', ← pow_succ]
  let z_F : (F × F) ≃ₗ[F] (F × F) :=
    upgradeToFLinearOfCentralizesZsigmondy hs hs2 hq_pow hz ha_pos hord_c₀' z (fun v => by
      exact congrArg (fun f : G => f v) hz_comm_c0')
  let M_add₂ : (F × F) ≃+ (F × F) := M_add₁.trans (h.symm.toAddEquiv.trans (twistY F j).symm)
  have hz_add : ∀ p : F × F, z_F p = M_add₂ ((c : F) • M_add₂.symm p) := fun p => by
    change M_j_K.symm (h.symm (z₁'_hom c (h (M_j_K p)))) =
      (twistY F j).symm (h.symm (M_add₁ ((c : F) • M_add₁.symm (h (twistY F j p)))))
    rw [hz1'_add c]
    rfl
  obtain ⟨w, α, β, hα_lt, hβ_lt, hw_diag⟩ :=
    exists_diag_frobenius_of_addConj hd1 hq_p M_add₂ (c : F) z_F hz_add
  have hfixed : ∀ t : ℕ, (c : F) ^ t ∈ K → z ^ t = scaleK (c ^ t) := by
    intro t hctK
    have hscale_K (f : G) : f * scaleK (c ^ t) * f⁻¹ = scaleK (c ^ t) := by
      refine LinearEquiv.ext fun p => ?_
      change f (((c ^ t : Fˣ) : F) • f.symm p) = ((c ^ t : Fˣ) : F) • p
      rw [Units.val_pow_eq_pow_val]
      exact (f.map_smul (⟨(c : F) ^ t, hctK⟩ : K) _).trans
        (congrArg ((c : F) ^ t • ·) (f.apply_symm_apply p))
    rw [show z ^ t = z_hom (c ^ t) from (map_pow z_hom c t).symm]
    change (h_K * M_j_K)⁻¹ * ((a₁ : G) * (M_K⁻¹ * scaleK (c ^ t) * M_K⁻¹⁻¹) * (a₁ : G)⁻¹) *
        (h_K * M_j_K)⁻¹⁻¹ = scaleK (c ^ t)
    rw [hscale_K M_K⁻¹, hscale_K (a₁ : G), hscale_K (h_K * M_j_K)⁻¹]
  obtain ⟨c_α, hz_eq_scale, hc_α⟩ := untwisted_is_scalar K c c₀ c₀' rfl ha_pos hord_c hord_c₀ hz
    hcase z w hα_lt hβ_lt hw_diag hz_pow_m hfixed
  have hsurj_pow (u : Fˣ) : ∃ t : ℕ, c_α ^ t = u := by
    let eqvα : Fˣ ≃* Fˣ := Units.mapEquiv (frobPowEquiv F α).toMulEquiv
    obtain ⟨t, ht⟩ := (isOfFinOrder_of_finite c).mem_powers_iff_mem_zpowers.mpr
      (hc_gen (eqvα.symm u))
    refine ⟨t, ?_⟩
    change c ^ t = eqvα.symm u at ht
    have heq := congrArg eqvα ht
    rw [map_pow, eqvα.apply_symm_apply] at heq
    rwa [hc_α]
  -- Apply norm-fiber untwisting and Babai’s criterion.
  have hZ1'_stab : ∀ u : Fˣ, ∀ x : F × F, x ∈ connSet F D →
        h ((u : F) * (h.symm x).1, (u : F) ^ (ringChar F ^ j) * (h.symm x).2) ∈ connSet F D := by
    intro u x hx
    obtain ⟨t, rfl⟩ := hsurj_pow u
    have hzt : z₁' ^ t = h_K * M_j_K * scaleK (c_α ^ t) * M_j_K⁻¹ * h_K⁻¹ := by
      have h1 : z ^ t = scaleK (c_α ^ t) := by rw [hz_eq_scale, map_pow]
      have h2 : z ^ t = (h_K * M_j_K)⁻¹ * (z₁' ^ t) * (h_K * M_j_K) := by
        have hz1 : z ^ t = z_hom (c ^ t) := (map_pow z_hom c t).symm
        have hz2 : z₁' ^ t = z₁'_hom (c ^ t) := (map_pow z₁'_hom c t).symm
        rw [hz1, hz2]
        rfl
      rw [h1] at h2
      calc z₁' ^ t
          = (h_K * M_j_K) * ((h_K * M_j_K)⁻¹ * (z₁' ^ t) * (h_K * M_j_K)) * (h_K * M_j_K)⁻¹ := by
              group
        _ = h_K * M_j_K * scaleK (c_α ^ t) * M_j_K⁻¹ * h_K⁻¹ := by
              rw [← h2]; group
    have hz1'_mem : z₁' ^ t ∈ A₀' :=
      A₀'.pow_mem (A₀'.mul_mem (A₀'.mul_mem a₁.property (hconj_mem c)) (A₀'.inv_mem a₁.property)) t
    have hmem := (hz1'_mem x).mp hx
    rw [hzt] at hmem
    have happ : (h_K * M_j_K * scaleK (c_α ^ t) * M_j_K⁻¹ * h_K⁻¹) x = h (((c_α ^ t : Fˣ) : F) *
        (h.symm x).1, ((c_α ^ t : Fˣ) : F) ^ (ringChar F ^ j) * (h.symm x).2) := by
      change h (((c_α ^ t : Fˣ) : F) * ((twistY F j).symm (h.symm x)).1,
        (((c_α ^ t : Fˣ) : F) * ((twistY F j).symm (h.symm x)).2) ^ (ringChar F ^ j)) = _
      congr 1
      rw [twistY_symm_fst, twistY_symm_snd, mul_pow,
        ← frobPowEquiv_apply j ((frobPowEquiv F j).symm (h.symm x).2), RingEquiv.apply_symm_apply]
    rwa [happ] at hmem
  let b_K : G := h_K * M_j_K * h_K⁻¹
  have hb_mem : b_K ∈ A₀' := twist_conj_stabilizes_connSet h j hZ1'_stab
  let u_G : G := b_K⁻¹ * (a₁ : G)
  have hu_mem : u_G ∈ A₀' := A₀'.mul_mem (A₀'.inv_mem hb_mem) a₁.property
  refine babai_criterion M_K.toAddEquiv u_G.toAddEquiv hM_K hu_mem (fun u => ?_)
  obtain ⟨t, rfl⟩ := hsurj_pow u
  refine ⟨c ^ t, fun y => ?_⟩
  have hscale_h : ∀ q : Fˣ, h_K⁻¹ * scaleK q * h_K = scaleK q := by
    intro q
    refine LinearEquiv.ext fun p => ?_
    change h.symm ((q : F) • h p) = (q : F) • p
    rw [h.symm.map_smul, h.symm_apply_apply]
  have hb_conj : b_K * scaleK (c_α ^ t) * b_K⁻¹ = z₁' ^ t := by
    have h1 : scaleK (c_α ^ t) = z ^ t := by rw [hz_eq_scale, map_pow]
    have h2 : z ^ t = M_j_K⁻¹ * h_K⁻¹ * (z₁' ^ t) * h_K * M_j_K := by
      have hz1 : z ^ t = z_hom (c ^ t) := (map_pow z_hom c t).symm
      have hz2 : z₁' ^ t = z₁'_hom (c ^ t) := (map_pow z₁'_hom c t).symm
      rw [hz1, hz2]
      change (h_K * M_j_K)⁻¹ * z₁'_hom (c ^ t) * (h_K * M_j_K)⁻¹⁻¹ = _
      group
    calc b_K * scaleK (c_α ^ t) * b_K⁻¹
        = h_K * M_j_K * (h_K⁻¹ * scaleK (c_α ^ t) * h_K) * M_j_K⁻¹ * h_K⁻¹ := by
            dsimp [b_K]; group
      _ = h_K * M_j_K * (M_j_K⁻¹ * h_K⁻¹ * (z₁' ^ t) * h_K * M_j_K) * M_j_K⁻¹ * h_K⁻¹ := by
            rw [hscale_h, h1, h2]
      _ = z₁' ^ t := by group
  have hu_conj : u_G⁻¹ * scaleK (c_α ^ t) * u_G = conjMK (c ^ t) := by
    have hz2 : z₁' ^ t = z₁'_hom (c ^ t) := (map_pow z₁'_hom c t).symm
    calc u_G⁻¹ * scaleK (c_α ^ t) * u_G
        = (a₁ : G)⁻¹ * (b_K * scaleK (c_α ^ t) * b_K⁻¹) * (a₁ : G) := by
            dsimp [u_G]; group
      _ = (a₁ : G)⁻¹ * (z₁' ^ t) * (a₁ : G) := by rw [hb_conj]
      _ = conjMK (c ^ t) := by
            rw [hz2]
            change (a₁ : G)⁻¹ * ((a₁ : G) * conjMK (c ^ t) * (a₁ : G)⁻¹) * (a₁ : G) = _
            group
  exact congrArg (fun f : G => f y) hu_conj

end SylowRigidity

end MPY2612Sec1
