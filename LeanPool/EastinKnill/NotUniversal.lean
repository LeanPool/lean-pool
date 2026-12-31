/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.Finite
public import Mathlib.RingTheory.RootsOfUnity.Complex

-- Modified by Lean Pool contributors for this port.

/-!
# The Eastin–Knill theorem: transversal gates are not universal

On a code of dimension at least two, the logical unitaries include the rotations
`R_t = 1 + (t - 1) |a⟩⟨a| / ⟨a|a⟩` for a code vector `a` and `|t| = 1`. Two of them never act on
the code as multiples of each other, while the logical transversal gates act on the code, up to
a scalar, as one of finitely many gates (`finitely_many_logical_gates`). So some rotation `R_t`
lies off all of the finitely many lines `{c • T P}`, and stays a positive distance from every
transversal gate times every scalar.
-/

@[expose] public section

open Matrix Metric
open scoped Matrix.Norms.Elementwise ComplexOrder

namespace EastinKnill

section Rotation

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma star_dotProduct_self_ne_zero {a : n → ℂ} (ha : a ≠ 0) : star a ⬝ᵥ a ≠ 0 :=
  fun h => ha (dotProduct_star_self_eq_zero.mp h)

omit [DecidableEq n] in
lemma star_star_dotProduct_self (a : n → ℂ) : star (star a ⬝ᵥ a) = star a ⬝ᵥ a :=
  (star_dotProduct a a).symm

/-- `R_t = 1 + (t - 1) |a⟩⟨a| / ⟨a|a⟩`: multiplies `a` by `t` and fixes the vectors orthogonal
to `a`. -/
noncomputable def rotation (a : n → ℂ) (t : ℂ) : Matrix n n ℂ :=
  1 + ((t - 1) * (star a ⬝ᵥ a)⁻¹) • vecMulVec a (star a)

lemma rotation_mulVec_self {a : n → ℂ} (ha : a ≠ 0) (t : ℂ) : rotation a t *ᵥ a = t • a := by
  rw [rotation, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul, mul_assoc, inv_mul_cancel₀ (star_dotProduct_self_ne_zero ha), mul_one, sub_smul,
    one_smul, add_sub_cancel]

lemma rotation_mulVec_of_orth (a : n → ℂ) (t : ℂ) {w : n → ℂ} (hw : star a ⬝ᵥ w = 0) :
    rotation a t *ᵥ w = w := by
  rw [rotation, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hw,
    MulOpposite.op_zero, zero_smul, smul_zero, add_zero]

lemma rotation_mem_unitaryGroup {a : n → ℂ} (ha : a ≠ 0) {t : ℂ} (ht : star t * t = 1) :
    rotation a t ∈ Matrix.unitaryGroup n ℂ := by
  have hs0 : star a ⬝ᵥ a ≠ 0 := star_dotProduct_self_ne_zero ha
  have hQQ : vecMulVec a (star a) * vecMulVec a (star a) =
      (star a ⬝ᵥ a) • vecMulVec a (star a) := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hstar : star (rotation a t) = rotation a (star t) := by
    rw [rotation, rotation, star_add, star_one, star_smul, star_eq_conjTranspose (vecMulVec _ _),
      conjTranspose_vecMulVec, star_star, star_mul', star_inv₀, star_star_dotProduct_self,
      star_sub, star_one]
  rw [Matrix.mem_unitaryGroup_iff, hstar, rotation, rotation, add_mul, mul_add, mul_add, one_mul,
    mul_one, one_mul, smul_mul_smul_comm, hQQ, smul_smul, add_assoc, ← add_smul, ← add_smul]
  convert add_zero (1 : Matrix n n ℂ) using 2
  convert zero_smul ℂ (vecMulVec a (star a)) using 2
  field_simp
  linear_combination ht

lemma rotation_commute {P : Matrix n n ℂ} (hP : Pᴴ = P) {a : n → ℂ} (haP : P *ᵥ a = a) (t : ℂ) :
    rotation a t * P = P * rotation a t := by
  have h1 : P * vecMulVec a (star a) = vecMulVec a (star a) := by rw [mul_vecMulVec, haP]
  have h2 : vecMulVec a (star a) * P = vecMulVec a (star a) := by
    rw [vecMulVec_mul]
    congr 1
    conv_lhs => rw [← hP]
    rw [← star_mulVec, haP]
  rw [rotation, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h1, h2]

end Rotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- A code of dimension at least two contains two nonzero orthogonal vectors. -/
lemma exists_code_vectors {n : Type*} [Fintype n] {P : Matrix n n ℂ}
    (hP : IsIdempotentElem P) (hdim : 2 ≤ P.rank) :
    ∃ a w : n → ℂ, P *ᵥ a = a ∧ P *ᵥ w = w ∧ a ≠ 0 ∧ w ≠ 0 ∧ star a ⬝ᵥ w = 0 := by
  classical
  set R := LinearMap.range P.mulVecLin
  have hR : ∀ r ∈ R, P *ᵥ r = r := by
    rintro _ ⟨u, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, hP.eq]
  have hfin : 1 < Module.finrank ℂ R := by
    change 1 < Module.finrank ℂ P.mulVecLin.range
    rw [Matrix.finrank_range_mulVecLin]
    exact hdim
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ R)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hfin hx
  set a : n → ℂ := x.val
  set b : n → ℂ := y.val
  have ha : a ≠ 0 := fun h => hx (Subtype.ext h)
  set s := star a ⬝ᵥ a
  have hs0 : s ≠ 0 := star_dotProduct_self_ne_zero ha
  refine ⟨a, s • b - (star a ⬝ᵥ b) • a, hR a x.property,
    hR _ (R.sub_mem (R.smul_mem s y.property) (R.smul_mem _ x.property)), ha, ?_, ?_⟩
  · intro h0
    have h' : (-(star a ⬝ᵥ b)) • x + s • y = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero]
      change (-(star a ⬝ᵥ b)) • a + s • b = 0
      rw [← h0, neg_smul, sub_eq_add_neg, add_comm]
    exact hs0 ((LinearIndependent.pair_iff.mp hxy _ _ h').2)
  · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]

/-- For finitely many positive numbers there is a positive lower bound. -/
lemma exists_pos_forall_le {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℝ)
    (hf : ∀ k ∈ S, 0 < f k) : ∃ ε > 0, ∀ k ∈ S, ε ≤ f k := by
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := Set.exists_min_image S f hS hs
    exact ⟨f x, hf x hx, hmin⟩
  · exact ⟨1, one_pos, fun x hx => (hs ⟨x, hx⟩).elim⟩

/-- Eastin and Knill's Theorem 1 proves non-universality for a code of dimension at least two
that detects every single-site error. Blore's Lean formulation finds a logical unitary `V` and
a uniform `ε > 0` such that the difference between the code action of `V` and that of any
complex rescaling of any logical transversal gate has a matrix entry of norm at least `ε`. -/
theorem eastin_knill (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) (hP : IsCodeProjector P)
    (hdet : DetectsSingleSiteErrors P) (hdim : 2 ≤ P.rank) :
    ∃ V ∈ Matrix.unitaryGroup ((i : ι) → X i) ℂ, V * P = P * V ∧
      ∃ ε > 0, ∀ g, IsLogical P g → ∀ z : ℂ, ∃ x y,
        ε ≤ ‖(z • (transversal g * P) - V * P) x y‖ := by
  classical
  obtain ⟨S, hSfin, -, hS⟩ := finitely_many_logical_gates P hP hdet
  obtain ⟨a, w, haP, hwP, ha, hw, horth⟩ := exists_code_vectors hP.isIdempotentElem hdim
  -- `N` rotations by distinct roots of unity
  set N := S.ncard + 1 with hN
  have hN0 : N ≠ 0 := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0
  set t : Fin N → ℂ := fun j => ζ ^ (j : ℕ)
  have ht : ∀ j, star (t j) * t j = 1 := by
    intro j
    have h1 : ‖t j‖ = 1 := by simp [t, hζ.norm'_eq_one hN0]
    rw [show star (t j) = (starRingEnd ℂ) (t j) from rfl, Complex.conj_mul', h1]
    simp
  have htinj : Function.Injective t := fun j₁ j₂ h =>
    Fin.ext (hζ.pow_inj j₁.isLt j₂.isLt h)
  set M : Gates X → Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ := fun k => transversal k * P
  -- two rotations on the same line `{c • M k}` are equal
  have hline : ∀ k j₁ j₂ (c₁ c₂ : ℂ), rotation a (t j₁) * P = c₁ • M k →
      rotation a (t j₂) * P = c₂ • M k → j₁ = j₂ := by
    intro k j₁ j₂ c₁ c₂ h₁ h₂
    have hRw : ∀ j, (rotation a (t j) * P) *ᵥ w = w := fun j => by
      rw [← mulVec_mulVec, hwP, rotation_mulVec_of_orth a _ horth]
    have e₁ := hRw j₁
    have e₂ := hRw j₂
    rw [h₁, smul_mulVec] at e₁
    rw [h₂, smul_mulVec] at e₂
    have hm : M k *ᵥ w ≠ 0 := fun h0 => hw (by rw [← e₁, h0, smul_zero])
    have hc : c₁ = c₂ := by
      have : (c₁ - c₂) • (M k *ᵥ w) = 0 := by rw [sub_smul, e₁, e₂, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hm)
    have hRa : ∀ j, (rotation a (t j) * P) *ᵥ a = t j • a := fun j => by
      rw [← mulVec_mulVec, haP, rotation_mulVec_self ha]
    have e : t j₁ • a = t j₂ • a := by rw [← hRa, ← hRa, h₁, h₂, hc]
    have : (t j₁ - t j₂) • a = 0 := by rw [sub_smul, e, sub_self]
    exact htinj (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right ha))
  -- so at most `|S|` of the `N` rotations lie on one of the lines; pick one that does not
  set bad := Finset.univ.filter fun j : Fin N =>
    ∃ k ∈ S, ∃ c : ℂ, rotation a (t j) * P = c • M k
  have hbad : bad.card ≤ S.ncard := by
    rw [Set.ncard_eq_toFinset_card S hSfin]
    have hk : ∀ j ∈ bad, ∃ k ∈ S, ∃ c : ℂ, rotation a (t j) * P = c • M k := fun j hj =>
      (Finset.mem_filter.mp hj).2
    choose! f hfS hfc using hk
    refine Finset.card_le_card_of_injOn f (fun j hj => by simpa using hfS j hj) ?_
    intro j₁ hj₁ j₂ hj₂ hf
    obtain ⟨c₁, h₁⟩ := hfc j₁ hj₁
    obtain ⟨c₂, h₂⟩ := hfc j₂ hj₂
    rw [hf] at h₁
    exact hline _ _ _ c₁ c₂ h₁ h₂
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := bad) (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hgood : ∀ k ∈ S, ∀ c : ℂ, rotation a (t j) * P ≠ c • M k := fun k hk c h =>
    hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, c, h⟩)
  set V := rotation a (t j)
  refine ⟨V, rotation_mem_unitaryGroup ha (ht j), rotation_commute hP.isSelfAdjoint haP _, ?_⟩
  -- the distance from `V P` to each line is positive
  set L : Gates X → Submodule ℂ (Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) :=
    fun k => Submodule.span ℂ {M k}
  have hpos : ∀ k ∈ S, 0 < infDist (V * P) (L k : Set _) := by
    intro k hk
    refine ((L k).isClosed_of_finiteDimensional.notMem_iff_infDist_pos ⟨0, (L k).zero_mem⟩).mp ?_
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact hgood k hk c hc.symm
  obtain ⟨ε, hε, hεle⟩ := exists_pos_forall_le hSfin _ hpos
  refine ⟨ε, hε, fun g hg z => ?_⟩
  obtain ⟨k, hk, c, hc⟩ := hS g hg
  have hdist : ε ≤ ‖z • (transversal g * P) - V * P‖ := by
    refine (hεle k hk).trans ?_
    rw [hc, smul_smul, ← dist_eq_norm, dist_comm]
    exact infDist_le_dist_of_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  by_contra! hcon
  exact absurd hdist (not_le.mpr ((Matrix.norm_lt_iff hε).mpr fun x y => hcon x y))

end EastinKnill
