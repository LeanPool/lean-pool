/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.CayleyNondiagonalizability.Defs
public import LeanPool.CayleyNondiagonalizability.CubicTraceZero

/-!
# Non-diagonalizability of Razafimahatratra’s Cayley digraphs

Pulls back the square-zero witness and proves Conjecture 4.1 of arXiv:2612.10138.
-/

@[expose] public section

namespace Razafimahatratra2612

section MainProof

private lemma mulVec_eq_zero_of_sq_mulVec_eq_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : Matrix Ω Ω ℂ} (hdiag : IsDiagonalizable A) (v : Ω → ℂ)
    (hv : A.mulVec (A.mulVec v) = 0) : A.mulVec v = 0 := by
  rcases hdiag with ⟨P, d, ⟨u, rfl⟩, hAP⟩
  set w : Ω → ℂ := u.inv.mulVec v
  have hPw : u.val.mulVec w = v := by
    simp [w, Matrix.mulVec_mulVec]
  have hAv : A.mulVec v = u.val.mulVec ((Matrix.diagonal d).mulVec w) := by
    rw [← hPw, Matrix.mulVec_mulVec, hAP, ← Matrix.mulVec_mulVec]
  have hA2v : A.mulVec (A.mulVec v) =
      u.val.mulVec ((Matrix.diagonal d).mulVec ((Matrix.diagonal d).mulVec w)) := by
    rw [hAv, Matrix.mulVec_mulVec, hAP, ← Matrix.mulVec_mulVec]
  have hD2w : (Matrix.diagonal d).mulVec ((Matrix.diagonal d).mulVec w) = 0 := by
    have h0 := congrArg u.inv.mulVec (hA2v.symm.trans hv)
    simpa [Matrix.mulVec_mulVec, u.inv_val] using h0
  have hDw : (Matrix.diagonal d).mulVec w = 0 := by
    ext i
    have hi := congrFun hD2w i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with hd | hdw
    · simp [hd]
    · exact hdw
  rw [hAv, hDw, Matrix.mulVec_zero]

private lemma mulVec_eq_zero_of_sq_mulVec_eq_zero_gamma {F : Type*} [CommRing F] [Fintype F]
    [inst : Fintype (PSL2 F × PSL2 F)] (hdiag : IsGammaDiagonalizable F)
    (v : PSL2 F × PSL2 F → ℂ)
    (hv : (gammaAdjMatrix F).mulVec ((gammaAdjMatrix F).mulVec v) = 0) :
    (gammaAdjMatrix F).mulVec v = 0 := by
  open scoped Classical in
  unfold IsGammaDiagonalizable at hdiag
  have hsub : Fintype.ofFinite (PSL2 F × PSL2 F) = inst := Subsingleton.elim _ _
  rw [hsub] at hdiag
  exact mulVec_eq_zero_of_sq_mulVec_eq_zero hdiag v hv

private noncomputable def pullback {F : Type*} [Field F] [DecidableEq F]
    (φ : WSpace F) : PSL2 F × PSL2 F → ℂ :=
  fun g => (φ (pslPerm F g.1 none, pslPerm F g.2 none) : ℂ)

private lemma gammaAdjMatrix_mulVec_pullback {F : Type*} [Field F] [DecidableEq F]
    [Fintype (PSL2 F)] (φ : WSpace F) :
    (gammaAdjMatrix F).mulVec (pullback φ) = pullback (TOp φ) := by
  open scoped Classical in
  funext ⟨g₁, g₂⟩
  simp only [gammaAdjMatrix, cayleyAdjMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    pullback, TOp]
  have hreindex :
      ∑ h : PSL2 F × PSL2 F,
          (if h * (g₁, g₂)⁻¹ ∈ connSet F then (1 : ℂ) else 0) *
            (φ (pslPerm F h.1 none, pslPerm F h.2 none) : ℂ) =
      ∑ uv : PSL2 F × PSL2 F,
          (if uv ∈ connSet F then (1 : ℂ) else 0) *
            (φ (pslPerm F (uv.1 * g₁) none, pslPerm F (uv.2 * g₂) none) : ℂ) := by
    refine (Equiv.sum_comp (Equiv.mulRight (g₁, g₂)) _).symm.trans ?_
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
    simp [mul_assoc]
  rw [hreindex]
  have hfilt :
      ∑ uv : PSL2 F × PSL2 F,
          (if uv ∈ connSet F then (1 : ℂ) else 0) *
            (φ (pslPerm F (uv.1 * g₁) none, pslPerm F (uv.2 * g₂) none) : ℂ) =
      ∑ uv ∈ connFinset F,
          (φ (pslPerm F uv.1 (pslPerm F g₁ none), pslPerm F uv.2 (pslPerm F g₂ none)) : ℂ) := by
    unfold connFinset
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
    by_cases hmem : (u, v) ∈ connSet F
    · simp [hmem, map_mul, Equiv.Perm.mul_apply]
    · simp [hmem]
  rw [hfilt, Rat.cast_sum]

private lemma TOp_linear {F : Type*} [Field F] [DecidableEq F]
    [Fintype (PSL2 F)]
    (c₁ c₂ : ℚ) (φ₁ φ₂ : WSpace F) (p : PG1 F × PG1 F) :
    TOp (fun r => c₁ * φ₁ r + c₂ * φ₂ r) p = c₁ * TOp φ₁ p + c₂ * TOp φ₂ p := by
  unfold TOp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma TOp_trace_U2_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (PSL2 F)] (hq : Fintype.card F % 4 = 3) :
    ip (TOp (ePlus F)) (ePlus F) / ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1)) +
      ip (TOp (eMinus F)) (eMinus F) / ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1)) = 0 := by
  set q : ℚ := (Fintype.card F : ℚ)
  have hbranch : ∀ (ab : ℤ × ℤ), ab ∈ branches F →
      (ip (branchOperator ab.1 ab.2 (ePlus F)) (ePlus F) +
        ip (branchOperator ab.1 ab.2 (eMinus F)) (eMinus F)) /
        (q * (q - 1)) = 0 := by
    intro ⟨α, β⟩ hab
    rw [trace_T_ab_U2 hq α β, lemma5_triple_sum_zero hq hab, mul_zero]
  have hip_sum : ∀ φ ψ : WSpace F,
      ip (TOp φ) ψ = ((branches F).map (fun ab => ip (branchOperator ab.1 ab.2 φ) ψ)).sum := by
    intro φ ψ
    unfold ip
    simp_rw [TOp_eq_sum_branches hq]
    induction (branches F) with
    | nil => simp
    | cons ab rest ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
  rw [← add_div, hip_sum, hip_sum]
  have hsum_zero :
      ((branches F).map (fun ab => ip (branchOperator ab.1 ab.2 (ePlus F)) (ePlus F))).sum +
      ((branches F).map (fun ab => ip (branchOperator ab.1 ab.2 (eMinus F)) (eMinus F))).sum =
        0 := by
    have hq0 : q * (q - 1) ≠ 0 := mul_ne_zero (card_pos_rat hq).ne' (card_sub_one_ne_zero_rat hq)
    have hlist : ∀ l : List (ℤ × ℤ),
        (∀ ab ∈ l, ip (branchOperator ab.1 ab.2 (ePlus F)) (ePlus F) +
          ip (branchOperator ab.1 ab.2 (eMinus F)) (eMinus F) = 0) →
        (l.map (fun ab => ip (branchOperator ab.1 ab.2 (ePlus F)) (ePlus F))).sum +
        (l.map (fun ab => ip (branchOperator ab.1 ab.2 (eMinus F)) (eMinus F))).sum = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons ab rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hhead := hl ab (List.mem_cons_self ..)
        have htail := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        linarith
    refine hlist (branches F) fun ab hab => ?_
    have hb := hbranch ab hab
    exact (div_eq_zero_iff.mp hb).resolve_right hq0
  rw [hsum_zero, zero_div]

/-- Conjecture 4.1 for the Cayley adjacency matrix over a finite field. -/
theorem not_isGammaDiagonalizable_of_mod4 (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) : ¬ IsGammaDiagonalizable F := by
  classical
  let : Fintype (PSL2 F) := Fintype.ofFinite _
  intro hdiag
  set q : ℚ := (Fintype.card F : ℚ)
  set m : ℚ := (branchCount F : ℚ)
  set lam : ℚ := m * (q + 1) / 2
  rcases TOp_on_ePlus_eMinus (F := F) hq with ⟨hTp, hTm⟩
  rcases lemma4_entries (F := F) hq with ⟨ha, hb, hc'⟩
  have htr0 := TOp_trace_U2_zero (F := F) hq
  have hd : ip (TOp (eMinus F)) (eMinus F) / (q * (q - 1)) = -lam := by
    dsimp only [lam, m, q] at *
    linarith
  have hTp' : TOp (ePlus F) = fun p => lam * ePlus F p + (-(eps F * lam)) * eMinus F p := by
    funext p
    have h := hTp p
    rw [ha, hc'] at h
    rw [h]; dsimp only [lam, m, q]; ring
  have hTm' : TOp (eMinus F) = fun p => (eps F * lam) * ePlus F p + (-lam) * eMinus F p := by
    funext p
    have h := hTm p
    rw [hb, hd] at h
    rw [h]; dsimp only [lam, m, q]; ring
  have hT2 : TOp (TOp (ePlus F)) = 0 := by
    funext p
    rw [hTp', TOp_linear, hTp', hTm']
    have heps := eps_sq (F := F) hq
    simp only [Pi.zero_apply]
    linear_combination -lam ^ 2 * ePlus F p * heps
  have hA2 : (gammaAdjMatrix F).mulVec ((gammaAdjMatrix F).mulVec (pullback (ePlus F))) = 0 := by
    rw [gammaAdjMatrix_mulVec_pullback, gammaAdjMatrix_mulVec_pullback, hT2]
    funext g; simp [pullback]
  have hA1 : (gammaAdjMatrix F).mulVec (pullback (ePlus F)) = 0 :=
    mulVec_eq_zero_of_sq_mulVec_eq_zero_gamma hdiag (pullback (ePlus F)) hA2
  have h11 : ((gammaAdjMatrix F).mulVec (pullback (ePlus F))) (1, 1) = 0 := congrFun hA1 (1, 1)
  rw [gammaAdjMatrix_mulVec_pullback] at h11
  simp only [pullback, map_one, Equiv.Perm.one_apply, Rat.cast_eq_zero] at h11
  rw [hTp'] at h11
  dsimp only at h11
  have heM0 : eMinus F (none, none) = 0 := rfl
  have heP_ne : ePlus F (none, none) ≠ 0 := by
    change q * (q - 1) / (q + 1) ≠ 0
    exact div_ne_zero (mul_ne_zero (card_pos_rat hq).ne' (card_sub_one_ne_zero_rat hq))
      (card_add_one_ne_zero_rat hq)
  have hlam_ne : lam ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (mul_ne_zero (branchCount_ne_zero_rat (F := F)) (card_add_one_ne_zero_rat hq))
      two_ne_zero
  rw [heM0, mul_zero, add_zero] at h11
  exact (mul_ne_zero hlam_ne heP_ne) h11

end MainProof

/-- Open truth value of Conjecture 4.1 (`arXiv:2612.10138`, Section 4): `true` since `Γ_q` is
non-diagonalizable for every odd prime power `q ≡ 3 (mod 4)`. -/
def answer : Bool := true

/-- Main target: settle Conjecture 4.1 of Razafimahatratra (`arXiv:2612.10138`, Section 4)
affirmatively. -/
theorem main_target :
    if answer then RazafimahatratraConjecture else ¬ RazafimahatratraConjecture := by
  intro F hF hFin hq
  exact not_isGammaDiagonalizable_of_mod4 F hq

end Razafimahatratra2612

end
