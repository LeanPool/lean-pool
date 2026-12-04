/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmA5b
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The rank lemma: nA α = dim_ℂ span { E_k(z) = e_k(exp(α_1 z), …, exp(α_d z)) : 0 ≤ k ≤ d }.
-/

@[expose] public section

open Polynomial Module NumberField

namespace ExpAlpha

/-- the entire function `E_k(z) = e_k(exp(α_1 z), …, exp(α_d z))`, `α_j` the complex roots of `p` -/
noncomputable def Ekfun (p : ℚ[X]) (k : ℕ) : ℂ → ℂ :=
  fun z => ((p.aroots ℂ).map (fun a => Complex.exp (a * z))).esymm k

theorem esymm_exp_mul (s : Multiset ℂ) (z : ℂ) (k : ℕ) :
    (s.map (fun a => Complex.exp (a * z))).esymm k
      = ((s.powersetCard k).map (fun t => Complex.exp (t.sum * z))).sum := by
  classical
  rw [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro t _
  change (t.map (fun a => Complex.exp (a * z))).prod = Complex.exp (t.sum * z)
  refine Multiset.induction_on t ?_ ?_
  · simp
  · intro a u ih
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, add_mul, Complex.exp_add]

open Classical in
/-- `E_k(z) = ∑_β c_k(β) exp(τ(β) z)` for every embedding `τ` of the splitting field -/
theorem Ekfun_eq (p : ℚ[X]) (hp : Irreducible p) (τ : p.SplittingField →+* ℂ) (k : ℕ) (z : ℂ) :
    Ekfun p k z = ∑ β : BK p,
      ((Multiset.count (β : p.SplittingField) (Mk p k) : ℕ) : ℂ) * Complex.exp (τ β * z) := by
  classical
  have e : Ekfun p k z = ((Mk p k).map (fun β => Complex.exp (τ β * z))).sum := by
    unfold Ekfun Mk rootsK
    rw [← aroots_map_embedding τ p hp (SplittingField.splits p), esymm_exp_mul,
      Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro t _
    change Complex.exp ((Multiset.map τ t).sum * z) = Complex.exp (τ t.sum * z)
    rw [map_multiset_sum]
  rw [e, sum_map_eq_sum_count (Mk p k) (BK p) (Mk_sub p k)]

theorem Ekfun_one (p : ℚ[X]) (k : ℕ) : Ekfun p k 1 = Ek p k := by
  classical
  change ((p.aroots ℂ).map (fun a => Complex.exp (a * 1))).esymm k
    = ((p.aroots ℂ).map Complex.exp).esymm k
  simp only [mul_one]

/-- relations among the coefficient vectors give the same relations among the functions -/
theorem Ekfun_eq_sum (p : ℚ[X]) (hp : Irreducible p) {n : ℕ} (idx : Fin n → ℕ) (lamk : Fin n → ℚ)
    (k : ℕ) (h : cvec p k = ∑ i, lamk i • cvec p (idx i)) (z : ℂ) :
    Ekfun p k z = ∑ i, (lamk i : ℂ) * Ekfun p (idx i) z := by
  classical
  have τ0 : p.SplittingField →+* ℂ := Classical.arbitrary _
  rw [Ekfun_eq p hp τ0 k z]
  have hc : ∀ β : BK p, ((Multiset.count (β : p.SplittingField) (Mk p k) : ℕ) : ℂ)
      = ∑ i, (lamk i : ℂ) * ((Multiset.count (β : p.SplittingField) (Mk p (idx i)) : ℕ) : ℂ) := by
    intro β
    have h1 := congrFun h β
    rw [Finset.sum_apply] at h1
    have h2 := congrArg (fun r : ℚ => (r : ℂ)) h1
    simp only [cvec, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_natCast] at h2
    exact h2
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Ekfun_eq p hp τ0 (idx i) z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

/-- distinct exponentials `z ↦ exp(b z)` are linearly independent over `ℂ` -/
theorem exp_indep {ι : Type*} [Fintype ι] (b : ι → ℂ) (hb : Function.Injective b) (c : ι → ℂ)
    (h : ∀ z : ℂ, ∑ i, c i * Complex.exp (b i * z) = 0) : c = 0 := by
  classical
  let χ : ι → (Multiplicative ℂ →* ℂ) := fun i =>
    { toFun := fun w => Complex.exp (b i * Multiplicative.toAdd w)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp [mul_add, Complex.exp_add] }
  have hχ : Function.Injective χ := by
    intro i j hij
    apply hb
    by_contra hne
    have hd : b i - b j ≠ 0 := sub_ne_zero.mpr hne
    have h1 := congrArg
      (fun f : Multiplicative ℂ →* ℂ => f (Multiplicative.ofAdd ((b i - b j)⁻¹))) hij
    have h2 : Complex.exp (b i * (b i - b j)⁻¹) = Complex.exp (b j * (b i - b j)⁻¹) := h1
    have h4 : (b i - b j) * (b i - b j)⁻¹ = 1 := mul_inv_cancel₀ hd
    have h3 : b i * (b i - b j)⁻¹ = b j * (b i - b j)⁻¹ + 1 := by linear_combination h4
    rw [h3, Complex.exp_add] at h2
    have h5 : Complex.exp 1 = 1 :=
      mul_left_cancel₀ (Complex.exp_ne_zero (b j * (b i - b j)⁻¹)) (h2.trans (mul_one _).symm)
    have h6 := congrArg norm h5
    rw [Complex.norm_exp, Complex.one_re, norm_one] at h6
    exact one_ne_zero ((Real.exp_eq_one_iff 1).mp h6)
  have hli : LinearIndependent ℂ (fun i => (χ i : Multiplicative ℂ → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp χ hχ
  rw [Fintype.linearIndependent_iff] at hli
  have hc := hli c (by
    funext w
    rw [Finset.sum_apply]
    refine Eq.trans ?_ (h (Multiplicative.toAdd w))
    apply Finset.sum_congr rfl
    intro i _
    rfl)
  funext i
  exact hc i

/-- rational vectors independent over `ℚ` are independent over `ℂ` -/
theorem indep_over_C {𝔅 : Type*} {n : ℕ}
    (w : Fin n → 𝔅 → ℚ) (hw : LinearIndependent ℚ w) (t : Fin n → ℂ)
    (ht : ∀ β, ∑ i, t i * ((w i β : ℚ) : ℂ) = 0) : t = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hw
  have key : ∀ (ψ : ℂ →ₗ[ℚ] ℚ), ∀ i, ψ (t i) = 0 := by
    intro ψ
    apply hw (fun i => ψ (t i))
    funext β
    have h1 := congrArg ψ (ht β)
    rw [map_sum, map_zero] at h1
    rw [Finset.sum_apply]
    refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl
    intro i _
    have e : t i * ((w i β : ℚ) : ℂ) = (w i β) • t i := by rw [Rat.smul_def, mul_comm]
    rw [e, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  funext i
  exact (Module.forall_dual_apply_eq_zero_iff ℚ (t i)).mp (fun ψ => key ψ i)

/-- the span of the functions `E_k` over `ℂ` has the same dimension as the span of the
coefficient vectors over `ℚ` -/
theorem finrank_Ekfun (p : ℚ[X]) (hp : Irreducible p) :
    finrank ℂ (Submodule.span ℂ (Set.range (fun k : Fin (p.natDegree + 1) => Ekfun p k)))
      = finrank ℚ (Submodule.span ℚ (Set.range (fun k : Fin (p.natDegree + 1) => cvec p k))) := by
  classical
  have τ : p.SplittingField →+* ℂ := Classical.arbitrary _
  obtain ⟨n, idx, hli, hn, hlam⟩ :=
    exists_indep_subfamily (fun k : Fin (p.natDegree + 1) => cvec p k)
  choose lam hlam using hlam
  have hlam' : ∀ k : Fin (p.natDegree + 1), cvec p k = ∑ i, lam k i • cvec p (idx i) := hlam
  have hE : ∀ k : Fin (p.natDegree + 1),
      Ekfun p k = ∑ i, (lam k i : ℂ) • Ekfun p (idx i) := by
    intro k
    funext z
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Ekfun_eq_sum p hp (fun i => (idx i : ℕ)) (lam k) k (hlam' k) z
  have hind : LinearIndependent ℂ (fun i : Fin n => Ekfun p (idx i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz : ∀ z : ℂ, ∑ β : BK p,
        (∑ i, g i * ((Multiset.count (β : p.SplittingField) (Mk p (idx i)) : ℕ) : ℂ))
          * Complex.exp (τ β * z) = 0 := by
      intro z
      have h1 := congrFun hg z
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      refine Eq.trans ?_ h1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Ekfun_eq p hp τ (idx i) z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      ring
    have hcoef := exp_indep (fun β : BK p => τ (β : p.SplittingField))
      (fun β₁ β₂ h => Subtype.ext (τ.injective h))
      (fun β : BK p =>
        ∑ i, g i * ((Multiset.count (β : p.SplittingField) (Mk p (idx i)) : ℕ) : ℂ))
      (fun z => hz z)
    have hg0 := indep_over_C (fun i => cvec p (idx i)) hli g (fun β => by
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (congrFun hcoef β)
      change g i * (((Multiset.count (β : p.SplittingField) (Mk p (idx i)) : ℕ) : ℚ) : ℂ)
        = g i * ((Multiset.count (β : p.SplittingField) (Mk p (idx i)) : ℕ) : ℂ)
      rw [Rat.cast_natCast])
    exact fun i => congrFun hg0 i
  have hspan : Submodule.span ℂ (Set.range (fun k : Fin (p.natDegree + 1) => Ekfun p k))
      = Submodule.span ℂ (Set.range (fun i : Fin n => Ekfun p (idx i))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change Ekfun p (k : ℕ) ∈ Submodule.span ℂ (Set.range (fun i : Fin n => Ekfun p (idx i)))
      rw [hE k]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨idx i, rfl⟩
  rw [hspan, finrank_span_eq_card hind, Fintype.card_fin]
  exact hn

/-- **The rank lemma.**  `n(α)` is the dimension over `ℂ` of the span of the functions
`E_0, …, E_d`. -/
theorem nA_eq_finrank_Ekfun (α : ℝ) (hα : IsIntegral ℚ α) :
    nA α = finrank ℂ (Submodule.span ℂ
      (Set.range (fun k : Fin ((minpoly ℚ α).natDegree + 1) => Ekfun (minpoly ℚ α) k))) :=
  (finrank_Ekfun (minpoly ℚ α) (minpoly.irreducible hα)).symm

end ExpAlpha
