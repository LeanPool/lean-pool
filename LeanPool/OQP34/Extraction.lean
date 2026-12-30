/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

/-
The restriction to the closed span of Bob-words (the definition of `bobWordOp`, the invariance
argument and the restricted operators) follows
`exists_four_projections_of_synchronous_cqc_witnessF_zero`
in Google DeepMind's formalization of Gao, Ji and Liu, arXiv:2609.18865
(google-deepmind/formal-papers-2026, commit 74af66e, `ExactSlice.lean`, Apache License
2.0),
adapted from two outcomes and four projections to three outcomes and three operators.

The file adapted carries this notice:

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
-/
module

public import LeanPool.OQP34.Witness
public import LeanPool.OQP34.Triple

/-!
# From a synchronous commuting-operator correlation to a γ-triple

`OQP34.exists_gammaTriple_of_mem_gammaSet_cqc`: if `γ ∈ Γ(C_qc)`, there is a γ-triple on a
nonzero complex Hilbert space.

This replaces Lemmas 1 and 2 and step 1 of Lemma 6 of the written proof (the synchronous trace
theorem of Paulsen, Severini, Stahlke, Todorov and Winter, "Estimating quantum chromatic
numbers", J. Funct. Anal. 270 (2016) 2188-2222, arXiv:1407.6918, Theorem 5.5 and Corollary 5.6,
and the GNS construction) by a direct argument on the commuting-operator model:

1. synchrony gives `E_{x,a} ψ = F_{x,a} ψ`;
2. with `A_x = Σ_a a E_{x,a}` and `T = Σ_x A_x`, `‖(T - γ) ψ‖² = F(p, γ)`, so `T ψ = γ ψ`;
3. on the closed span `K` of the vectors `W ψ`, `W` a product of Bob's projections, each `A_x`
   acts, and `T - γ` vanishes;
4. the restrictions of the `A_x` to `K` form a γ-triple, and `K ∋ ψ` is nonzero.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inner_proj_left' {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (u v : H) :
    ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := by
  calc ⟪Q u, v⟫_ℂ
      = ⟪Q.adjoint u, v⟫_ℂ := by rw [hQ.isSelfAdjoint.adjoint_eq]
    _ = ⟪u, Q v⟫_ℂ := Q.adjoint_inner_left v u

theorem inner_selfAdjoint_left {Q : H →L[ℂ] H} (hQ : IsSelfAdjoint Q) (u v : H) :
    ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := by
  calc ⟪Q u, v⟫_ℂ
      = ⟪Q.adjoint u, v⟫_ℂ := by rw [hQ.adjoint_eq]
    _ = ⟪u, Q v⟫_ℂ := Q.adjoint_inner_left v u

omit [CompleteSpace H] in
theorem re_inner_self_eq_norm_sq' (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; simp [sq]

/-- For commuting projections `P` and `Q`, `‖P Q ψ‖² = Re ⟪ψ, P Q ψ⟫`. -/
theorem norm_sq_mul_apply {P Q : H →L[ℂ] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = Q * P) (ψ : H) : ‖(P * Q) ψ‖ ^ 2 = (⟪ψ, (P * Q) ψ⟫_ℂ).re := by
  rw [← re_inner_self_eq_norm_sq']
  congr 1
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  calc ⟪(P * Q) ψ, (P * Q) ψ⟫_ℂ
      = ⟪Q ψ, P (P (Q ψ))⟫_ℂ := inner_proj_left' hP (Q ψ) _
    _ = ⟪Q ψ, (P * Q) ψ⟫_ℂ := by
        rw [show P (P (Q ψ)) = (P * P) (Q ψ) from rfl, hPP]; rfl
    _ = ⟪Q ψ, Q (P ψ)⟫_ℂ := by rw [hPQ]; rfl
    _ = ⟪ψ, Q (Q (P ψ))⟫_ℂ := inner_proj_left' hQ ψ _
    _ = ⟪ψ, (P * Q) ψ⟫_ℂ := by
        rw [show Q (Q (P ψ)) = (Q * Q) (P ψ) from rfl, hQQ, hPQ]; rfl

end Operators

/-! ### Bob-words -/

section BobWords

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The product `F_{w₁} ⋯ F_{wₙ}` of Bob's projections along a word `w`. -/
def bobWordOp (F : Setting → Outcome → H →L[ℂ] H) :
    List (Setting × Outcome) → H →L[ℂ] H
  | [] => 1
  | j :: w => F j.1 j.2 * bobWordOp F w

theorem bobWordOp_append_singleton (F : Setting → Outcome → H →L[ℂ] H)
    (w : List (Setting × Outcome)) (i : Setting × Outcome) :
    bobWordOp F (w ++ [i]) = bobWordOp F w * F i.1 i.2 := by
  induction w with
  | nil => simp [bobWordOp]
  | cons j w ih => simp [bobWordOp, ih, mul_assoc]

theorem commute_bobWordOp {F : Setting → Outcome → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hT : ∀ y b, T * F y b = F y b * T) :
    ∀ w : List (Setting × Outcome), T * bobWordOp F w = bobWordOp F w * T
  | [] => by simp [bobWordOp]
  | j :: w => by
    simp only [bobWordOp]
    calc T * (F j.1 j.2 * bobWordOp F w)
        = (T * F j.1 j.2) * bobWordOp F w := (mul_assoc _ _ _).symm
      _ = F j.1 j.2 * (T * bobWordOp F w) := by rw [hT, mul_assoc]
      _ = (F j.1 j.2 * bobWordOp F w) * T := by rw [commute_bobWordOp hT w, mul_assoc]

end BobWords

/-! ### The operators `A_x` -/

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `A_x = Σ_a a E_{x,a}`. -/
def weightedOp (E : Setting → Outcome → H →L[ℂ] H) (x : Setting) : H →L[ℂ] H :=
  ∑ a, (wt a : ℂ) • E x a

theorem isSelfAdjoint_weightedOp {E : Setting → Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (x : Setting) : IsSelfAdjoint (weightedOp E x) := by
  unfold weightedOp
  refine isSelfAdjoint_sum _ fun a _ => ?_
  refine IsSelfAdjoint.smul ?_ (hE.1 x a).isSelfAdjoint
  rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]

theorem weightedOp_mul_proj {E : Setting → Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (x : Setting) (a' : Outcome) :
    weightedOp E x * E x a' = (wt a' : ℂ) • E x a' := by
  unfold weightedOp
  rw [Finset.sum_mul, Finset.sum_eq_single a']
  · rw [smul_mul_assoc, (hE.1 x a').isIdempotentElem.eq]
  · intro b _ hb
    rw [smul_mul_assoc, hE.2.1 x b a' hb, smul_zero]
  · simp

theorem weightedOp_cubic {E : Setting → Outcome → H →L[ℂ] H}
    (hE : IsCompletePVMSystem H E) (x : Setting) :
    weightedOp E x * (weightedOp E x - 1) * (weightedOp E x - 2) = 0 := by
  set A := weightedOp E x
  have hsum : ∑ a, E x a = 1 := hE.2.2 x
  have hterm : ∀ a, A * (A - 1) * (A - 2) * E x a = 0 := by
    intro a
    have h1 : A * E x a = (wt a : ℂ) • E x a := weightedOp_mul_proj hE x a
    have h2 : (A - 2) * E x a = ((wt a : ℂ) - 2) • E x a := by
      rw [sub_mul, h1, sub_smul, two_mul, two_smul]
    have h3 : (A - 1) * E x a = ((wt a : ℂ) - 1) • E x a := by
      rw [sub_mul, h1, sub_smul, one_mul, one_smul]
    calc A * (A - 1) * (A - 2) * E x a
        = A * (A - 1) * ((A - 2) * E x a) := by rw [mul_assoc]
      _ = ((wt a : ℂ) - 2) • (A * ((A - 1) * E x a)) := by
          rw [h2, mul_smul_comm, mul_assoc]
      _ = ((wt a : ℂ) - 2) • (((wt a : ℂ) - 1) • (A * E x a)) := by
          rw [h3, mul_smul_comm]
      _ = (((wt a : ℂ) - 2) * ((wt a : ℂ) - 1) * (wt a : ℂ)) • E x a := by
          rw [h1, smul_smul, smul_smul]
      _ = 0 := by
          have : ((wt a : ℂ) - 2) * ((wt a : ℂ) - 1) * (wt a : ℂ) = 0 := by
            fin_cases a <;> simp [wt]
          rw [this, zero_smul]
  calc A * (A - 1) * (A - 2)
      = A * (A - 1) * (A - 2) * ∑ a, E x a := by rw [hsum, mul_one]
    _ = ∑ a, A * (A - 1) * (A - 2) * E x a := Finset.mul_sum _ _ _
    _ = 0 := Finset.sum_eq_zero fun a _ => hterm a

end Spectrum

/-! ### The witness as a squared norm -/

/-- If Alice's and Bob's weighted operators agree on the unit vector `ψ`, the witness of the
correlation is `‖(Σ_x A_x - γ) ψ‖²`. -/
theorem norm_sq_eq_witnessF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E F : Setting → Outcome → H →L[ℂ] H} (hE : IsCompletePVMSystem H E)
    (hF : IsCompletePVMSystem H F) {ψ : H} (hψ : ‖ψ‖ = 1)
    (hAB : ∀ x, weightedOp E x ψ = weightedOp F x ψ) (γ : ℝ) :
    ‖((∑ x, weightedOp E x) - (γ : ℂ) • (1 : H →L[ℂ] H)) ψ‖ ^ 2 =
      witnessF (pvmCorrelationTable E F ψ) γ := by
  set A : Setting → H →L[ℂ] H := weightedOp E with hAdef
  set B : Setting → H →L[ℂ] H := weightedOp F with hBdef
  have hAsa : ∀ x, IsSelfAdjoint (A x) := isSelfAdjoint_weightedOp hE
  set T : H →L[ℂ] H := ∑ x, A x with hTdef
  have hTsa : IsSelfAdjoint T := isSelfAdjoint_sum _ fun x _ => hAsa x
  set L : H →L[ℂ] H := T - (γ : ℂ) • (1 : H →L[ℂ] H) with hLdef
  have hmarg : ∀ x a, (⟪ψ, E x a ψ⟫_ℂ).re = ∑ b, pvmCorrelationTable E F ψ x 0 a b := by
    intro x a
    have : E x a ψ = ∑ b, (E x a * F 0 b) ψ := by
      calc E x a ψ = E x a ((∑ b, F 0 b) ψ) := by rw [hF.2.2 0]; rfl
        _ = ∑ b, (E x a * F 0 b) ψ := by rw [sum_apply, map_sum]; rfl
    rw [this, inner_sum, Complex.re_sum]; rfl
  have hAB_apply : ∀ x y, (⟪ψ, A x (B y ψ)⟫_ℂ).re =
      ∑ a, ∑ b, wt a * wt b * pvmCorrelationTable E F ψ x y a b := by
    intro x y
    simp only [hAdef, hBdef, weightedOp, sum_apply, smul_apply, map_sum, map_smul,
      Finset.smul_sum, inner_sum, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul,
      pvmCorrelationTable_apply, mul_apply_eq_comp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hTψ : T ψ = ∑ y, B y ψ := by
    rw [hTdef, sum_apply]; exact Finset.sum_congr rfl fun y _ => hAB y
  have hTT : (⟪T ψ, T ψ⟫_ℂ).re =
      ∑ x, ∑ y, ∑ a, ∑ b, wt a * wt b * pvmCorrelationTable E F ψ x y a b := by
    rw [inner_selfAdjoint_left hTsa]
    calc (⟪ψ, T (T ψ)⟫_ℂ).re
        = ∑ y, ∑ x, (⟪ψ, A x (B y ψ)⟫_ℂ).re := by
          rw [hTψ, map_sum, inner_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hTdef, sum_apply, inner_sum, Complex.re_sum]
      _ = ∑ x, ∑ y, (⟪ψ, A x (B y ψ)⟫_ℂ).re := Finset.sum_comm
      _ = _ := by simp_rw [hAB_apply]
  have hT1 : (⟪ψ, T ψ⟫_ℂ).re = ∑ x, ∑ a, ∑ b, wt a * pvmCorrelationTable E F ψ x 0 a b := by
    simp only [hTdef, hAdef, weightedOp, sum_apply, smul_apply, inner_sum, inner_smul_right,
      Complex.re_sum, Complex.re_ofReal_mul, hmarg, Finset.mul_sum]
  have hLψ : L ψ = T ψ - (γ : ℂ) • ψ := by simp [hLdef]
  change ‖L ψ‖ ^ 2 = witnessF (pvmCorrelationTable E F ψ) γ
  have e1 : ⟪T ψ, (γ : ℂ) • ψ⟫_ℂ = (γ : ℂ) * ⟪ψ, T ψ⟫_ℂ := by
    rw [inner_smul_right, inner_selfAdjoint_left hTsa]
  have e2 : ⟪(γ : ℂ) • ψ, T ψ⟫_ℂ = (γ : ℂ) * ⟪ψ, T ψ⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_ofReal]
  have e3 : ⟪(γ : ℂ) • ψ, (γ : ℂ) • ψ⟫_ℂ = ((γ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
    push_cast; ring
  rw [← re_inner_self_eq_norm_sq', hLψ, inner_sub_left, inner_sub_right, inner_sub_right, e1,
    e2, e3]
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hTT, hT1]
  unfold witnessF
  ring

/-! ### Extraction -/

/-- If `γ ∈ Γ(C_qc)`, there is a γ-triple on a nonzero complex Hilbert space. -/
theorem exists_gammaTriple_of_mem_gammaSet_cqc {γ : ℝ}
    (hγ : γ ∈ gammaSet (CommutingOperatorCorrelations Setting Setting Outcome Outcome)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (A : Setting → K →L[ℂ] K), IsGammaTriple A γ := by
  obtain ⟨p, hp, hsync, hwit⟩ := hγ
  obtain ⟨H, _, _, _, E, F, ψ, hE, hF, hcomm, hψ, rfl⟩ := hp
  have hpE : ∀ x y a b, pvmCorrelationTable E F ψ x y a b = (⟪ψ, (E x a * F y b) ψ⟫_ℂ).re :=
    fun _ _ _ _ => rfl
  -- Step 1: synchrony gives `E_{x,a} ψ = F_{x,a} ψ`.
  have hzero : ∀ x a b, a ≠ b → (E x a * F x b) ψ = 0 := by
    intro x a b hab
    have h := norm_sq_mul_apply (hE.1 x a) (hF.1 x b) (hcomm x x a b) ψ
    rw [← hpE, hsync x a b hab] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)
  have hEF : ∀ x a, E x a ψ = F x a ψ := by
    intro x a
    have hl : E x a ψ = ∑ b, (E x a * F x b) ψ := by
      calc E x a ψ = E x a ((∑ b, F x b) ψ) := by rw [hF.2.2 x]; rfl
        _ = ∑ b, (E x a * F x b) ψ := by rw [sum_apply, map_sum]; rfl
    have hr : F x a ψ = ∑ a', (E x a' * F x a) ψ := by
      calc F x a ψ = (∑ a', E x a') (F x a ψ) := by rw [hE.2.2 x]; rfl
        _ = ∑ a', (E x a' * F x a) ψ := by rw [sum_apply]; rfl
    rw [hl, hr, Finset.sum_eq_single a (fun b _ hb => hzero x a b (Ne.symm hb)) (by simp),
      Finset.sum_eq_single a (fun b _ hb => hzero x b a hb) (by simp)]
  -- Step 2: `‖(T - γ) ψ‖² = F(p, γ)`.
  set A : Setting → H →L[ℂ] H := weightedOp E with hAdef
  set B : Setting → H →L[ℂ] H := weightedOp F with hBdef
  have hAB : ∀ x, A x ψ = B x ψ := by
    intro x
    simp only [hAdef, hBdef, weightedOp, sum_apply, smul_apply, hEF]
  have hAsa : ∀ x, IsSelfAdjoint (A x) := isSelfAdjoint_weightedOp hE
  set T : H →L[ℂ] H := ∑ x, A x with hTdef
  set L : H →L[ℂ] H := T - (γ : ℂ) • (1 : H →L[ℂ] H) with hLdef
  have hAcomm : ∀ x y b, A x * F y b = F y b * A x := by
    intro x y b
    simp only [hAdef, weightedOp, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      hcomm]
  have hnorm : ‖L ψ‖ ^ 2 = witnessF (pvmCorrelationTable E F ψ) γ :=
    norm_sq_eq_witnessF hE hF hψ hAB γ
  have hLψ0 : L ψ = 0 := by
    rw [hwit] at hnorm
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hnorm)
  -- Step 3: the closed span of Bob-words.
  let D : Submodule ℂ H := Submodule.span ℂ (Set.range fun w : List (Setting × Outcome) ↦
    bobWordOp F w ψ)
  let K_sub : Submodule ℂ H := D.topologicalClosure
  let _ : CompleteSpace K_sub := D.isClosed_topologicalClosure.completeSpace_coe
  have hψ_mem : ψ ∈ K_sub :=
    D.le_topologicalClosure (Submodule.subset_span ⟨[], by simp [bobWordOp]⟩)
  have hnt : Nontrivial K_sub := ⟨⟨⟨ψ, hψ_mem⟩, 0, fun h ↦ by
    have h0 : ψ = 0 := congrArg Subtype.val h
    rw [h0, norm_zero] at hψ; norm_num at hψ⟩⟩
  have hA_inv : ∀ (x : Setting), ∀ v ∈ K_sub, A x v ∈ K_sub := fun x ↦ by
    have hgen : Set.range (fun w : List (Setting × Outcome) ↦ bobWordOp F w ψ) ⊆
        (K_sub.comap (A x).toLinearMap : Set H) := by
      rintro _ ⟨w, rfl⟩
      change A x (bobWordOp F w ψ) ∈ K_sub
      have hw : A x (bobWordOp F w ψ) = ∑ b, (wt b : ℂ) • bobWordOp F (w ++ [(x, b)]) ψ := by
        calc A x (bobWordOp F w ψ)
            = (bobWordOp F w * A x) ψ := by
                change (A x * bobWordOp F w) ψ = _
                rw [commute_bobWordOp (hAcomm x) w]
          _ = bobWordOp F w (B x ψ) := by rw [mul_apply_eq_comp, hAB x]
          _ = ∑ b, (wt b : ℂ) • bobWordOp F (w ++ [(x, b)]) ψ := by
                simp only [hBdef, weightedOp, sum_apply, smul_apply, map_sum, map_smul,
                  bobWordOp_append_singleton, mul_apply_eq_comp]
      rw [hw]
      exact K_sub.sum_mem fun b _ => K_sub.smul_mem _
        (D.le_topologicalClosure (Submodule.subset_span ⟨w ++ [(x, b)], rfl⟩))
    exact D.topologicalClosure_minimal (Submodule.span_le.mpr hgen)
      (D.isClosed_topologicalClosure.preimage (A x).continuous)
  have hL_ker : ∀ v ∈ K_sub, L v = 0 := by
    have hL_comm : ∀ y b, L * F y b = F y b * L := fun y b ↦ by
      have hT_comm : T * F y b = F y b * T := by
        rw [hTdef, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ hAcomm x y b
      rw [hLdef, sub_mul, mul_sub, hT_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have hgen : Set.range (fun w : List (Setting × Outcome) ↦ bobWordOp F w ψ) ⊆
        (LinearMap.ker L.toLinearMap : Set H) := by
      rintro _ ⟨w, rfl⟩
      change (L * bobWordOp F w) ψ = 0
      rw [commute_bobWordOp hL_comm w]
      change bobWordOp F w (L ψ) = 0
      rw [hLψ0, map_zero]
    exact D.topologicalClosure_minimal (Submodule.span_le.mpr hgen)
      (isClosed_singleton.preimage L.continuous)
  -- Step 4: the restrictions form a γ-triple.
  let P : Setting → K_sub →L[ℂ] K_sub := fun x ↦
    { toFun := fun v ↦ ⟨A x v.val, hA_inv x v.val v.property⟩
      map_add' := fun u v ↦ Subtype.ext ((A x).map_add u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext ((A x).map_smul c v.val)
      cont := ((A x).continuous.comp continuous_subtypeVal).subtype_mk _ }
  have hP_apply : ∀ x (v : K_sub), (P x v : H) = A x v := fun _ _ => rfl
  refine ⟨K_sub, inferInstance, inferInstance, inferInstance, hnt, P, ?_, ?_, ?_⟩
  · intro x
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext1 v; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_selfAdjoint_left (hAsa x) u.val v.val
  · intro x
    ext1 v
    apply Subtype.ext
    have h := congrArg (fun S : H →L[ℂ] H => S v.val) (weightedOp_cubic hE x)
    simp only [mul_apply_eq_comp, sub_apply,
      zero_apply] at h ⊢
    simpa [hP_apply, hAdef] using h
  · ext1 v; apply Subtype.ext
    have hSv : (∑ x, A x v.val) = (γ : ℂ) • v.val := by
      rw [← sum_apply]
      exact sub_eq_zero.mp (hL_ker v.val v.property)
    have hlhs : ((∑ x, P x) v).val = ∑ x, A x v.val := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl
    exact hlhs.trans hSv

end OQP34
