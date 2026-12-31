/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.TwoEdgesOnePair

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Finite part of the zero term; its frequency lies in the dual period lattice. Two lifts as
one arrow: weight-zero splitting, finite evaluation map and its equivariance. -/

@[expose] public section

namespace GRH

noncomputable section

section

open stdLattice MatMul Matrix Prod Space

attribute [local simp ←] Matrix.map_mul RingHom.coe_snd Splitting.mixedTerm_zero

attribute [local simp] semichar Splitting.frameAt Splitting.finFrameVector omega_integrated
  mulVec_finVec finVec.eq_1 rep_apply_apply

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [Fintype n₀] [Fintype p] {s s₀}
  {V : Space E n s} {V₀ : Space E n₀ s₀} [WeilData E] (D : V.Splitting V₀ p)

/-- The map f ↦ zero term along D of v ⊗ f, where v is the Fock vacuum moved by a chosen real
element adapted to D: the finite part of the constant term. -/
@[local simp] def zeroTermFin := D.zeroTerm ∘L V.integrated (realWeil
  (blockU (D.exists_isAdapted_and_frame_eq 1).choose.1) vacVector)

unseal finitePart in
lemma zeroTermFin_spec : (∀ f ∈ V.finitePart, zeroTermFin D f ∈ V₀.finitePart) ∧ ∀ y v, ∃ v₀, ∀ f,
  D.zeroTerm (V.ϱ y (V.integrated v f)) = V₀.integrated
  v₀ (zeroTermFin D (V.finHeisOp (finCoord y) f)) := by
  have h := (D.exists_isAdapted_and_frame_eq 1).choose_spec.1; set g := Exists.choose _
  cases h.mixedTerm_omega_vacElem
  use fun f hf ↦ ((D.zeroTerm ∘L V.ω g).toLinearMap.map_span_le ..).2
    (by aesop (add simp [rho_finVec_mem_finitePart, finHeisOp,
    ω_ϱ])) ⟨_, omega_mem_finitePart g.2⁻¹ (projReal_of_mem_finitePart hf ▸ hf), by simp [g]⟩,
    (V.exists_rho_integrated_eq · · |>.imp' _ fun w e f ↦ by simpa [e, g] using
    (V.omega_integrated g⁻¹ w _ ▸ (h.exists_real_zeroTerm D.isMixedLaw_mixedTerm).choose_spec .. :))

lemma zeroTermFin_finHeisOp_finFrameVector b {z w} (h : z = D.finFrameVector 1 1 0 w b) f :
    zeroTermFin D (V.finHeisOp z f) = V₀.finHeisOp w (zeroTermFin D f) :=
  h ▸ by simp [finHeisOp, ↓Splitting.star_dot_finFrameVector, ← rho_integrated]

/-- Let MM'ᴴ = 1 and let f be fixed by ϱ_f(Mx) for all x ∈ Ô^n. If the constant term
`zeroTermFin` of ϱ_f(y)f is nonzero, then y ∈ M'Ô^n + k^⊥, k the finite part of the
isotropic frame of the splitting. -/
lemma zeroTermFin_support M M' {f y} (h : zeroTermFin D (V.finHeisOp y f) ≠ 0) (m : M * M'ᴴ = 1)
  (hf : ∀ x ∈ stdLattice E n, V.finHeisOp (M *ᵥ x) f = f) : ∃ l ∈ stdLattice E n, (D.kAdelic.map
  snd)ᴴ *ᵥ (y - M' *ᵥ l) = 0 := (isValuationPair_Ohat.exists_isPrimitiveMatrix_mul (X := M'ᴴ *
  D.kAdelic.map snd) ⟨D.kCoord.map snd * M, by simp [← M.mul_assoc, m]⟩).elim fun t ⟨_, hK, L, hL,
  eL⟩ ↦ ⟨_, hL.isInt_conjTranspose.mulVec (mem_stdLattice_iff_psi₀.2 fun x hx ↦ smul_left_injective
  ℂ h (by simpa [by simpa using zeroTermFin_finHeisOp_finFrameVector D (t *ᵥ x) (w := 0) rfl,
  star_mulVec_dotProduct, m, finHeisOp.eq_1 V₀, ← M.mul_assoc] using congrArg (zeroTermFin D) (hf _
  (hK.mulVec hx) ▸ V.finHeisOp_comm y .. :).symm)), mulVec_injective_of_isUnit t.isUnit.star (by
    simpa [mulVec_sub, ← mulVec_mulVec] using! congr($eLᴴ *ᵥ _).symm)⟩

/-- If B = ig + kc is integral (i, k the frames of the splitting), some C makes, for all y, the zero
term of the vacuum translated by y equal to ζC·ω(g)ϱ_f(Bᴴy)vac, with ζ zero or a root of unity. -/
lemma zeroTermFin_finHeisOp_vacElem g (c : Matrix p _ (𝔸f E)) {B} (e : B =
  D.iAdelic.map snd * g.val.val + D.kAdelic.map snd * c) (hB : IsIntMatrix (Ô E) B) : ∃ C, ∀ y, ∃ ζ,
  (ζ = 0 ∨ IsOfFinOrder ζ) ∧ zeroTermFin D (V.finHeisOp y V.vacElem) = (ζ * C : ℂ) • V₀.ω (1,
  g) (V₀.finHeisOp (Bᴴ *ᵥ y) V₀.vacElem) := .imp (fun C hC y ↦ by_contra fun H ↦ by
  choose l hx o using by simpa using zeroTermFin_support D 1 1 (H ⟨0, by simpa using ·⟩) (by simp)
                           (by simp_all)
  choose a w b e' using D.exists_eq_finFrameVector 1 1 (y - l)
  obtain ⟨⟨-, rfl⟩, a₂⟩ := by simpa [Sum.elim_eq_iff, o] using
    (e' ▸ Splitting.adjoint_mulVec_finFrameVector .. :)
  exact H ⟨_, .inr ((isOfFinOrder_ψf _).mul (isOfFinOrder_ψf _)), by
    nth_rw 1 [← finHeisOp_vacElem (neg_mem hx), finHeisOp_finHeisOp, map_smul, ← sub_eq_add_neg,
      zeroTermFin_finHeisOp_finFrameVector D _ e', hC, map_smul, ← show g *ᵥ Bᴴ *ᵥ (y - l) =
      w by simp [e, ← mulVec_mulVec, o, a₂]; simp [← U.inv_val_eq_conjTranspose], ← omega_finHeisOp
      _ (1, g), ← finHeisOp_vacElem (hB.isInt_conjTranspose.mulVec hx), finHeisOp_finHeisOp]
    simp [mulVec_sub, smul_comm C, mul_smul]; rfl⟩)
  (exists_eq_smul_omega_vacElem ((zeroTermFin_spec D).1 _ vacElem_mem_finitePart) fun x
  hx ↦ by rw [← zeroTermFin_finHeisOp_finFrameVector D (c *ᵥ x),
  finHeisOp_vacElem (hB.mulVec hx)]; simp [e, add_comm])

end

open Finset Fintype Grading Kronecker Matrix Space Splitting

attribute [-simp] Unitary.mul_star_self_of_mem

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype
  ι'] [Fintype ι''] [Fintype X] [Fintype X'] [Fintype X''] [Fintype X₀] [Fintype q] {ε ε' ε'' s s'
  s''} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') {Y'' : Grading V'' N X₀ s''} {w : ι → ℤ} (Y'' : Grading V'' N X₀ s'')

/-- For integer weights on the basis of V, with J pairing only opposite weights: a rational isometry
from V'' onto the span of the basis vectors of weight zero. -/
structure GradeZeroPart (V : Space E ι ε) (V'' : Space E _ ε'') (wt : ι → ℤ) where
  /-- The basis indices of the zero-weight subspace. -/
  index : ι'' ↪ _
  mem_range_index incl : incl ∈ Set.range index ↔ wt incl = 0
  /-- The rational isometric inclusion of the zero-weight subspace. -/
  incl : Matrix ι _ E
  incl_eq_zero a b : wt a ≠ 0 → incl a b = 0
  gram_incl : inclᴴ * V.J * incl = V''.J
  grade_add a b : V.J a b ≠ 0 → wt a + wt b = 0

omit [WeilData E] in
lemma ratCoordMatrix_sum g : (V.sum V').ratCoordMatrix (.sum g) = fromBlocks
  (V.ratCoordMatrix g.1) 0 0 (V'.ratCoordMatrix g.2) := by simp [ratCoordMatrix_eq, sum, blockGL]

attribute [local simp] Fintype.card_subtype ratCoordMatrix_inclX diagonal_apply det_inclX
  dotProduct Matrix.mulVec Matrix.mul_apply inclMatrix ratCoordMatrix_sum

section

omit [WeilData E]

/-- The Gram matrix of `V` vanishes at two indices whose weights are not opposite. -/
lemma GradeZeroPart.J_eq_zero_of_add_ne_zero (Z : GradeZeroPart V V'' w) {a b : ι}
    (hab : w a + w b ≠ 0) : V.J a b = 0 :=
  by_contra fun h_ne ↦ hab (Z.grade_add a b h_ne)

/-- The Gram matrix pairs weight `a` only with weight `-a`, so it intertwines the projections to the
positive and to the negative weights. -/
lemma GradeZeroPart.proj_pos_mul_J (Z : GradeZeroPart V V'' w) :
    (diagonal fun i : ι ↦ if 0 < w i then 1 else 0) * V.J =
      V.J * diagonal fun i : ι ↦ if w i < 0 then 1 else 0 := by
  ext a b
  by_cases hab : w a + w b = 0
  · simp [show 0 < w a ↔ w b < 0 by omega]
  · simp [Z.J_eq_zero_of_add_ne_zero hab]

/-- The inverse of the Gram matrix of `V` vanishes at two indices of positive weight. -/
lemma GradeZeroPart.inv_J_apply_eq_zero_of_pos (Z : GradeZeroPart V V'' w) {a b : ι} (ha : 0 < w a)
    (hb : 0 < w b) : V.J⁻¹ a b = 0 := by
  set P : Matrix ι ι E := diagonal fun i : ι ↦ if 0 < w i then 1 else 0 with hP
  set Q : Matrix ι ι E := diagonal fun i : ι ↦ if w i < 0 then 1 else 0 with hQ
  have h_conj : V.J⁻¹ * P = Q * V.J⁻¹ := calc
    V.J⁻¹ * P = V.J⁻¹ * (P * V.J * V.J⁻¹) := by simp [Matrix.mul_assoc]
    _ = Q * V.J⁻¹ := by simp [show P * V.J = V.J * Q from Z.proj_pos_mul_J, Matrix.mul_assoc]
  simpa [hP, hQ, hb, ha.not_gt] using congrFun₂ h_conj a b

/-- There are as many basis indices of positive weight as of negative weight. -/
lemma GradeZeroPart.card_pos_eq_card_neg (Z : GradeZeroPart V V'' w) :
    Fintype.card {i : ι // 0 < w i} = Fintype.card {i : ι // w i < 0} := by
  -- The two projections are conjugate by `V.J`, so they have the same trace.
  set P : Matrix ι ι E := diagonal fun i : ι ↦ if 0 < w i then 1 else 0 with hP
  set Q : Matrix ι ι E := diagonal fun i : ι ↦ if w i < 0 then 1 else 0 with hQ
  have h_trace : trace P = trace Q := calc
    trace P = trace (P * V.J * V.J⁻¹) := by simp [Matrix.mul_assoc]
    _ = trace Q := by simp [show P * V.J = V.J * Q from Z.proj_pos_mul_J, trace_mul_comm _ V.J⁻¹]
  simpa [hP, hQ, card_subtype] using h_trace

end

/-- The splitting of `V` over its weight-zero part `V''` whose isotropic frame `k` consists of the
basis vectors of positive weight; `inclMatrix E u` has the basis vectors `e_{u j}` as columns. -/
def GradeZeroPart.splitting (Z : GradeZeroPart V V'' w) :
    V.Splitting V'' {i : ι // 0 < w i} where
  k := inclMatrix E (Subtype.val : {i : ι // 0 < w i} → ι)
  l := V.J⁻¹ * inclMatrix E (Subtype.val : {i // 0 < w i} → ι)
  i := Z.incl
  gram_kk := by
    simp [inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind [→ Z.grade_add]
  gram_ll := by
    simpa [Matrix.mul_assoc, V.isHermitian_J.inv.eq, ← ext_iff, inclMatrix, Matrix.mul_apply,
      Matrix.one_apply] using fun a ha b hb ↦ Z.inv_J_apply_eq_zero_of_pos ha hb
  gram_lk := by
    simp [Matrix.mul_assoc, V.isHermitian_J.inv.eq, inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply,
      Matrix.one_apply]
  gram_ii := Z.gram_incl
  gram_ik := by
    simp [inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind +splitImp [→ Z.grade_add, Z.incl_eq_zero, star_zero, Finset.sum_eq_zero]
  gram_il := by
    simp [Matrix.mul_assoc, inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind [Z.incl_eq_zero]
  card_eq := by
    -- Count the indices by the sign of their weight.
    have h_total : Fintype.card ι = Fintype.card {i : ι // w i = 0} +
        (Fintype.card {i : ι // w i < 0} + Fintype.card {i : ι // 0 < w i}) := by
      simp [SignType.univ_eq, sign_eq_one_iff, sign_eq_neg_one_iff,
        ← card_congr (.sigmaFiberEquiv (SignType.sign ∘ w))]
    have h_zero : Fintype.card {i : ι // w i = 0} = Fintype.card ι'' := by
      simp [← Z.mem_range_index, ← card_range Z.index]
    have h_pos_neg : Fintype.card {i : ι // 0 < w i} = Fintype.card {i : ι // w i < 0} :=
      Z.card_pos_eq_card_neg
    omega

/-- If V'' is the weight-zero part of V, all weights even, and Y' has a string of even length,
then Hom(X', V'') is the weight-zero part of Hom(V', V). -/
def GradeZeroPart.hom (Z : GradeZeroPart V V'' w) (hs' : Even s') (hw : ∀ i, Even (w i)) :
    GradeZeroPart (V'.hom V) ((stdSpace E X').hom V'') fun r ↦ w r.1 - Y'.gradeOf r.2 := by
  refine { index := Z.index.prodMap (.trans .inl Y'.indexEquiv.toEmbedding)
           mem_range_index := ?_
           incl := Z.incl ⊗ₖ inclMatrix E (Y'.indexEquiv ∘ .inl)
           incl_eq_zero := ?_
           gram_incl := ?_
           grade_add := ?_ }
  · rintro ⟨a, b⟩
    obtain ⟨b, rfl⟩ := Y'.indexEquiv.surjective b
    cases b with
    | inl index =>
      simp only [Grading.gradeOf, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply, sub_zero]
      rw [← Z.mem_range_index a]
      constructor
      · rintro ⟨⟨c, j⟩, h⟩
        exact ⟨c, congrArg Prod.fst h⟩
      · rintro ⟨c, rfl⟩
        exact ⟨(c, index), rfl⟩
    | inr index =>
      obtain ⟨m, hm⟩ := hs'
      obtain ⟨n, hn⟩ := hw a
      have castEven : (s' : ℤ) = m + m := by exact_mod_cast hm
      have different : w a ≠ (s' : ℤ) - 1 - 2 * index.val := by omega
      simp only [Grading.gradeOf, Equiv.symm_apply_apply, Sum.elim_inr, sub_eq_zero,
        different, iff_false]
      rintro ⟨⟨c, j⟩, h⟩
      have images : Y'.indexEquiv (.inl j) = Y'.indexEquiv (.inr index) :=
        congrArg Prod.snd h
      exact Sum.inl_ne_inr (Y'.indexEquiv.injective images)
  · rintro ⟨a, b⟩ ⟨i, j⟩ difference
    by_cases equal : b = Y'.indexEquiv (.inl j)
    · subst b
      have not_zero : w a ≠ 0 := by simpa [Grading.gradeOf] using difference
      simp [inclMatrix, Matrix.one_apply, Z.incl_eq_zero a i not_zero]
    · simp [inclMatrix, equal]
  · simp [hom_J, Z.gram_incl, Y'.J_inv_eq_gradedGram, inclMatrix, conjTranspose_kronecker, eq_comm,
      ← mul_kronecker_mul, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, gradedGram]
  · simp [hom_J, Y'.J_inv_eq_gradedGram, gradedGram, reindex_equiv Y'.indexEquiv]
    grind [GradeZeroPart]

/-- The adelic map (T*, T') from V' to V⁻ ⊕ V'', for the frequency maps T : Y → Y' and T' : Y' →
Y'' with constant c. -/
def stackedT := fromRows (V.formAdjoint V' (Y.stringMap Y')) (Y'.stringMap Y'')

/-- The finite part of `stackedT`, in the frame coordinates of Hom(V', V⁻ ⊕ V''),
multiplied by α⁻¹. -/
def stackedTFin := finCoord (V'.homAtPoint (flipSum V V'') (stackedT Y Y' Y''))

omit [WeilData E] in
lemma inclX_mul_stringMap_mul_inclX_inv g g' : V'.ratCoordMatrix (Y'.inclX g') * Y.stringMap Y' *
  V.ratCoordMatrix (Y.inclX g)⁻¹ = Y.stringMap Y' := by
  simp [← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, ← map_inv, stringMap,
    reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv]

variable (X'' q) in
/-- Data for two consecutive lifts Y → Y' → Y'': an identification of the grade-zero part of V⁻
⊕ V'' with X⁻ ⊕ X'' plus q hyperbolic planes, compatible with U(X) × U(X₀) and with (T*,
T'). -/
structure ArrowPair where
  /-- The definite pair and the hyperbolic planes in the zero-weight subspace. -/
  zeroPart : GradeZeroPart (flipSum V V'') (hypSum q (flipSum (stdSpace E X) (stdSpace E X'')))
    (Y.gradeOf ⊕ᵥ Y''.gradeOf)
  string_spec : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 ∧ Y'.c = Y.c
  even_card_add : Even (Fintype.card ι + Fintype.card ι'')
  /-- The map on definite unitary groups at the last edge. -/
  embX : G (n := X₀) E 1 →* G (n := X'') E 1
  det_embX k : (embX k).det = k.det
  intertwines g k : fromBlocks (V.ratCoordMatrix (Y.inclX g)) 0 0
    (V''.ratCoordMatrix (Y''.inclX k)) * zeroPart.incl.map toAdele =
    zeroPart.incl.map toAdele * (G.sum (s := hypSigns q) (1, .sum (g.neg, embX k))).mat
  /-- The weight-one coordinates paired with the removed hyperbolic planes. -/
  gradeOne : q ↪ {l // Y'.gradeOf l = 1}
  stackedT_apply a l : stackedT Y Y' Y'' (zeroPart.index a) l = ∑ k,
    ite (l = gradeOne k) ↑(zeroPart.incl (zeroPart.index a) (.inl (.inr k)) * Y'.c) 0

variable {Y Y' Y''} (D : ArrowPair X'' q Y Y' Y'')

/-- For a pair D of consecutive lifts, Hom(X', grade-zero part of V⁻ ⊕ V'') as the degree-zero
part of Hom(V', V⁻ ⊕ V''). -/
def ArrowPair.homZeroPart := D.zeroPart.hom Y' (by grind [ArrowPair])
  (by simp [reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv]; grind [ArrowPair])

/-- The splitting of Hom(V', V⁻ ⊕ V'') that removes first the maps of nonzero degree, then the
maps into the hyperbolic planes, leaving Hom(X', X⁻ ⊕ X''). -/
def ArrowPair.splitting := D.homZeroPart.splitting.comp ((removePlanes q _).homTarget _)

/-- The finite evaluation on data for Hom(V', V⁻ ⊕ V''): translate by α⁻¹(T*, T'), take the
finite zero term along `ArrowPair.splitting`, and apply a left inverse of `arrowTensor`. -/
def ArrowPair.finEval :=
  arrowTensor.leftInverse ∘ₗ (zeroTermFin D.splitting ∘L finHeisOp _
      (stackedTFin Y Y' Y'')).toLinearMap

lemma ArrowPair.arrowTensor_finEval (Φ Ψ : finitePart _) : arrowTensor (D.finEval (arrowProduct Φ
  Ψ.val)) = zeroTermFin D.splitting (finHeisOp _ (stackedTFin Y Y' Y'') (arrowProduct Φ.val Ψ)) :=
  Function.LeftInverse.rightInvOn_range leftInverse_arrowTensor (range_arrowTensor.ge
  ((zeroTermFin_spec _).1 _ (finHeisOp_mem_finitePart _ (range_arrowTensor.le ⟨Φ ⊗ₜ Ψ, rfl⟩))))

private lemma det_blockDiagonal_product_swap {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R] (L : β → Matrix α α R) (M : α → Matrix β β R) :
    (blockDiagonal L * (blockDiagonal M).submatrix Prod.swap Prod.swap).det =
      (∏ i, (L i).det) * ∏ j, (M j).det := by
  have same : ((blockDiagonal M).submatrix Prod.swap Prod.swap).det = (blockDiagonal M).det := by
    exact Matrix.det_submatrix_equiv_self (Equiv.prodComm α β) (blockDiagonal M)
  rw [det_mul, same]
  exact congrArg₂ (· * ·) ((det_classical _).symm.trans (det_blockDiagonal L))
    ((det_classical _).symm.trans (det_blockDiagonal M))

private lemma GradeZeroPart.zeroTerm_hom_omega (Z : GradeZeroPart V V'' w) (hs' : Even s')
    (hw : ∀ i : ι, Even (w i)) {g : G E ε} {g₀ : G E ε''}
    (h_id : ∀ i l : ι, w i ≠ 0 ∨ w l ≠ 0 → V.ratCoordMatrix g i l = if i = l then 1 else 0)
    (h_comm : V.ratCoordMatrix g * Z.incl.map toAdele = Z.incl.map toAdele * V''.ratCoordMatrix g₀)
    (h : G E (1 : X' → ℤˣ)) (f : 𝒮 (V'.hom V)) :
    (Z.hom Y' hs' hw).splitting.zeroTerm (ω (V'.hom V) (G.onHom (Y'.inclX h, g)) f) =
      (WeilData.upsilonU1.val (g.det ^ (s' / 2) * h.det⁻¹ ^ #{i : ι | 0 < w i}) : ℂ)⁻¹ •
        ω ((stdSpace E X').hom V'') (G.onHom (h, g₀)) ((Z.hom Y' hs' hw).splitting.zeroTerm f) := by
  -- On the columns of positive weight, `G.onHom (Y'.inclX h, g)` agrees with a product `C` of two
  -- block diagonal matrices: `g` acts where the weight of `Y'` is negative, `h⁻¹` where `0 < w`.
  -- The scalar of `zeroTerm_omega_of_inclMatrix` is then the inverse of `upsilonU1` at `det C`.
  let C : Matrix (ι × ι') (ι × ι') (𝔸 E) :=
    blockDiagonal (fun l ↦ if Y'.gradeOf l < 0 then V.ratCoordMatrix g else 1) *
      (blockDiagonal fun i ↦ if 0 < w i then (V'.ratCoordMatrix (Y'.inclX h⁻¹))ᵀ
        else 1).submatrix .swap .swap
  refine zeroTerm_omega_of_inclMatrix (Z.hom Y' hs' hw).splitting rfl (C := C) ?_ ?_ ?_ ?_ f
  -- Split the indices of `V'` along `Y'.indexEquiv` and compare the entries by `h_id`. The second
  -- goal says that `C - 1` vanishes where the row weight is at most `0` and at most the column's.
  iterate 2
    · simp [C, ↓reindex_equiv Y'.indexEquiv, ↓@Sum.forall X', ← map_inv, sum_prod_type, HasDegreeGe,
        blockDiagonal_apply, Matrix.ite_apply, ratCoordMatrix_inclX, Matrix.mul_apply,
        Matrix.one_apply, sub_eq_zero]
      grind
  · -- The weight of `Y'` is negative at `j = s' / 2` indices.
    obtain ⟨j, rfl⟩ := hs'
    let leftBlocks (l : ι') : Matrix ι ι (𝔸 E) :=
      if Y'.gradeOf l < 0 then V.ratCoordMatrix g else 1
    let rightBlocks (i : ι) : Matrix ι' ι' (𝔸 E) :=
      if 0 < w i then (V'.ratCoordMatrix (Y'.inclX h⁻¹))ᵀ else 1
    have blocks : C.det = (∏ l, (leftBlocks l).det) * ∏ i, (rightBlocks i).det :=
      det_blockDiagonal_product_swap leftBlocks rightBlocks
    rw [blocks]
    simp (disch := omega) [leftBlocks, rightBlocks, ↓reindex_equiv Y'.indexEquiv, ↓prod_sum_type,
      ↓Fin.prod_univ_add, prod_ite, ite_eq_right, ← two_mul, apply_ite Matrix.det,
      det_ratCoordMatrix, -inv_pow, det_inclX]
  · -- On the rows of weight `≤ 0` the embedding of the zero part intertwines, by `h_comm`.
    rintro ⟨a,b⟩ ⟨i,j⟩ degree
    have entry := congrArg (fun M : Matrix ι ι'' (𝔸 E) ↦ M a i) h_comm
    simp only [Matrix.mul_apply, Matrix.map_apply] at entry
    simp [GradeZeroPart.splitting, GradeZeroPart.hom, ↓reindex_equiv Y'.indexEquiv,
      ← map_inv, ← sum_mul, sum_prod_type, ← mul_right_comm _ (toAdele _), apply_ite toAdele,
      ← mul_assoc, ratCoordMatrix_inclX, inclMatrix, Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨b, rfl⟩ := Y'.indexEquiv.surjective b
    cases b <;> simp [← Finset.sum_mul, entry]

/-- The constant term along `ArrowPair.splitting` intertwines the action of U(X) × U(X') × U(X₀)
through V, V', V'' with the action of (g, g', D.embX k) for X, X', X'', both normalised by the
splitting characters of a and b. -/
lemma ArrowPair.zeroTerm_splitting_tripleWeil a b g g' k f :
    D.splitting.zeroTerm (tripleWeil a b (Y.inclX g, Y'.inclX g', Y''.inclX k) f) =
  tripleWeil a b (g, g', D.embX k) (D.splitting.zeroTerm f) := by
  let r := G.sum (g.neg, D.embX k)
  let P := removePlanes q (flipSum (stdSpace E X) (stdSpace E X''))
  let r' := G.sum (s := hypSigns q) (1, r)
  obtain ⟨h_k, h_i⟩ : r'.mat * P.kAdelic = P.kAdelic ∧
      r'.mat * P.iAdelic = P.iAdelic * r.mat := by
    constructor <;> simp [P, r', kAdelic, iAdelic, Space.ratMap, removePlanes, hypSum, sum,
      blockGL, -coe_units_inv, fromRows_map, fromBlocks_mul_fromRows, fromBlocks_multiply]
  have h_planes : ∀ f, (P.homTarget (stdSpace E X')).zeroTerm (ω _ (.onHom (g', r')) f) =
      ((WeilData.upsilonU1.val g'.det).val : ℂ) ^ card q •
        ω _ (.onHom (g', r)) ((P.homTarget (stdSpace E X')).zeroTerm f) := by
    simpa [pairWeil, inv_smul_eq_iff₀, r'] using P.homTarget_zeroTerm_pairWeil (stdSpace E X')
      1 1 r' r 1 (by simp [ActsOnFrame, h_k]) (by simp [h_i]) g'
  have h_det : (G.sum ((Y.inclX g).neg, Y''.inclX k)).det =
      (Y.inclX g).det * (Y''.inclX k).det := by
    refine Subtype.ext ?_
    rw [← det_ratCoordMatrix (U := flipSum V V''), ratCoordMatrix_sum]
    change (fromBlocks ((flipSpace V).ratCoordMatrix (Y.inclX g).neg) 0 0
      (V''.ratCoordMatrix (Y''.inclX k))).det = _
    rw [ratCoordMatrix_flipSpace]
    exact ((det_classical _).symm.trans (det_fromBlocks_zero₂₁ _ _ _)).trans
      (congrArg₂ (· * ·) (det_ratCoordMatrix _) (det_ratCoordMatrix _))
  simp only [splitting, homZeroPart, tripleWeil, _root_.smul_apply, map_smul, zeroTerm_comp]
  rw [GradeZeroPart.zeroTerm_hom_omega, h_det, map_smul, h_planes]
  · -- Only the scalars remain: the exponents of `upsilonU1` at the three determinants match by the
    -- rank formulas, as `s'` and `card ι + card ι''` are even.
    have h_rank : card (ι ⊕ ι'') = card ((q ⊕ q) ⊕ X ⊕ X'') +
        2 * card {i // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) i} := D.zeroPart.splitting.card_eq
    have h_rank' : card (X' ⊕ Fin s') = card ι' := card_congr Y'.indexEquiv
    obtain ⟨h_odd, h_middle, h_last, -⟩ := D.string_spec
    have h_par : Even (card ι + card ι'') := D.even_card_add
    simp only [card_sum, Fintype.card_subtype, Fintype.card_fin, Odd, Even, rankTwist,
      pairChar_apply, Subgroup.coe_mul, SubmonoidClass.coe_pow, det_inclX,
      _root_.mul_apply, _root_.pow_apply, Circle.coe_mul,
      Circle.coe_pow, _root_.mul_inv_rev, inv_pow, map_mul, map_pow, map_inv,
      Circle.coe_inv, inv_inv, smul_smul, D.det_embX] at h_rank h_rank' h_odd h_par ⊢
    congr 1
    norm_cast
    refine congrArg _ (Additive.ofMul.injective ?_)
    simp only [ofMul_mul, ofMul_pow, ofMul_inv, smul_add, neg_add_rev]
    match_scalars <;> omega
  · -- The group element is the identity away from weight zero.
    simp [reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv, ratCoordMatrix_sum,
      ratCoordMatrix_inclX, Matrix.one_apply]
  · -- It is intertwined with `r'` by the embedding, which is `D.intertwines`.
    have right : (hypSum q (flipSum (stdSpace E X) (stdSpace E X''))).ratCoordMatrix r' =
        r'.mat := by
      have defBlock : r'.mat = fromBlocks 1 0 0 r.mat := by
        simp [r']
      have defInner : r.mat = fromBlocks g.mat 0 0 (D.embX k).mat := by
        simp [r]
      rw [defBlock, defInner]
      simp only [hypSum, r', ratCoordMatrix_sum, ratCoordMatrix_flipSpace,
        ratCoordMatrix_stdSpace, map_one, r]
    rw [right, ratCoordMatrix_sum]
    simpa only [ratCoordMatrix_flipSpace] using D.intertwines g k

omit [Fintype X] [Fintype X'] [Fintype X₀] in
private lemma stackedTFin_finVec : finVec (stackedTFin Y Y' Y'') = V'.homAtPoint (flipSum V V'')
      (fromRows (V.formAdjoint V' (((0, 1) : 𝔸 E) • Y.stringMap Y'))
        (((0, 1) : 𝔸 E) • Y'.stringMap Y'')) := by
  let finite : 𝔸 E := (0, 1)
  have star_finite : star finite = finite := by
    change (star (0 : NumberField.InfinitePlace E → ℂ), star (1 : 𝔸f E)) = (0, 1)
    rw [star_zero, star_one]
  have adjoint : V.formAdjoint V' (finite • Y.stringMap Y') =
      finite • V.formAdjoint V' (Y.stringMap Y') := by
    simp only [formAdjoint, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, star_finite]
  have rows : fromRows (finite • V.formAdjoint V' (Y.stringMap Y'))
      (finite • Y'.stringMap Y'') = finite • stackedT Y Y' Y'' := by
    apply Matrix.ext
    intro i j
    cases i <;> rfl
  have scale : V'.homAtPoint (flipSum V V'') (finite • stackedT Y Y' Y'') =
      finite • V'.homAtPoint (flipSum V V'') (stackedT Y Y' Y'') := by
    funext i
    let data := stackedT Y Y' Y''
    change ((flipSum V V'').x⁻¹.val * (finite • data) * V'.x.val) i.1 i.2 =
      finite * (((flipSum V V'').x⁻¹.val * data * V'.x.val) i.1 i.2)
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  change _ = V'.homAtPoint (flipSum V V'')
    (fromRows (V.formAdjoint V' (finite • Y.stringMap Y')) (finite • Y'.stringMap Y''))
  rw [adjoint, rows, scale]
  funext i
  let value := (V'.homAtPoint (flipSum V V'') (stackedT Y Y' Y'')) i
  calc
    finVec (stackedTFin Y Y' Y'') i = ((0, value.2) : 𝔸 E) := by
      simp [stackedTFin, finVec, value, ← mul_assoc]
    _ = _ := by
      change (0, value.2) = (0 * value.1, 1 * value.2)
      rw [zero_mul, one_mul]

/-- The finite evaluation `ArrowPair.finEval` commutes with the finite points of U(X) × U(X') ×
U(X₀). -/
lemma ArrowPair.finEval_inclXFin a b {g g' k k' x} (hx : Y''.inclXFin k = x) (e : D.embX (1, k) =
  (1, k')) Φ Φ' : D.finEval (arrowProduct (liftWeilFin a (Y.inclXFin g, Y'.inclXFin g') Φ).val
  (liftWeilFin b (Y'.inclXFin g', x) Φ').val) = .map (liftWeilFin a (g, g'))
  (liftWeilFin b (g', k')) (D.finEval (arrowProduct Φ Φ')) := by
  subst x
  let W := tripleWeil (V := V) (V' := V') (V'' := V'') a b
    (Y.inclX (1, g), Y'.inclX (1, g'), Y''.inclX (1, k))
  have commutes (v f) : W ((V'.hom (flipSum V V'')).integrated v f) =
      (V'.hom (flipSum V V'')).integrated v (W f) := by
    simp [W, tripleWeil, omega_integrated, inclX_inr, G.onHom_eq, G.sum, G.neg, ← Pi.one_def,
      MulEquiv.prodCongr, Prod.mk_one_one]
  have equivariant (f : 𝒮 (V'.hom (flipSum V V''))) :
      tripleWeil a b ((1, g), (1, g'), 1, k') (zeroTermFin D.splitting f) =
        zeroTermFin D.splitting (W f) := by
    simp [zeroTermFin, ← commutes, W, D.zeroTerm_splitting_tripleWeil, e]
  rw [← leftInverse_arrowTensor (TensorProduct.map _ _ _), arrowTensor_map_liftWeilFin,
    arrowTensor_finEval, equivariant]
  simp [W, finEval, finHeisOp, stackedTFin_finVec, homHeisOp_arrowProduct, ← inclX_inr,
    ← arrowProduct_twistedPairWeil, pairWeil_homHeisOp, -ratCoordMatrix_inclX,
    inclX_mul_stringMap_mul_inclX_inv]


attribute [local simp] Function.Injective G.blockEmb stringMap stringReversal
  stackedT flipSpace gradedGram hypSum

variable (Y Y' Y'') (H : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 ∧ Y'.c = Y.c)
  (H' : Even (Fintype.card ι + Fintype.card ι''))

/-- The pair data for strings of lengths s, s − 1 (even), s − 2: one hyperbolic plane, spanned
by the middle vectors z of Y and z'' of Y'', is removed. -/
def middlePair (h : s ≠ 1) : ArrowPair X₀ Unit Y Y' Y'' :=
  have h_odd : s % 2 = 1 := Nat.odd_iff.mp H.1
  have h_middle := H.2.1
  have h_last := H.2.2.1
  let z (_ : Unit) : ι ⊕ ι'' := Sum.inl (Y.indexEquiv (Sum.inr ⟨s / 2, by omega⟩))
  let z' (_ : Unit) : ι ⊕ ι'' := Sum.inr (Y''.indexEquiv (Sum.inr ⟨s'' / 2, by omega⟩))
  let j := Sum.map (Y.indexEquiv ∘ Sum.inl) (Y''.indexEquiv ∘ Sum.inl)
  { zeroPart :=
      { index := ⟨z ⊕ᵥ z' ⊕ᵥ j, by simp [j, z, z', Function.Injective]⟩
        mem_range_index := by
          simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Fin.ext_iff,
            ← Function.Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        incl := fromCols (fromCols ((2 * N)⁻¹ • (inclMatrix E z - inclMatrix E z'))
          (inclMatrix E z + inclMatrix E z')) (inclMatrix E j)
        incl_eq_zero := by
          simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, inclMatrix,
            Matrix.one_apply, sub_eq_zero]
          grind
        gram_incl := by
          simp [j, z, z', Y.gram_eq, Y''.gram_eq, inclMatrix,
            conjTranspose_fromCols_eq_fromRows_conjTranspose, flipSpace, gradedGram, hypSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
          grind [Y.N_spec]
        grade_add := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    string_spec := H
    even_card_add := H'
    embX := MonoidHom.id (G E (1 : X₀ → ℤˣ))
    det_embX := by simp
    intertwines := by
      simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
        ratCoordMatrix_inclX, inclMatrix, fromCols_map, ← Matrix.ext_iff, Matrix.mul_apply,
        Matrix.one_apply]
    gradeOne := ⟨fun _ ↦ ⟨Y'.indexEquiv (Sum.inr ⟨s'' / 2, by omega⟩), by grind [gradeOf]⟩,
      by simp [Function.Injective]⟩
    stackedT_apply := by
      simp [j, z, z', ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', apply_ite star,
        stackedT, stringMap, ← Function.Embedding.toFun_eq_coe, inclMatrix, Matrix.one_apply,
        gradedGram, stringReversal]
      grind [Y.N_spec] }

/-- The pair data for s = 1 and Y'' without string, N = ppBar: no plane is removed, and z/p is
adjoined to X₀ as last basis vector of X''. -/
def lastPair (e : p * star p = N) (h : s = 1) : ArrowPair (X₀ ⊕ Unit) Empty Y Y' Y'' :=
  have h_middle := H.2.1
  have h_last := H.2.2.1
  let j := isEmptyElim ⊕ᵥ (Sum.inl ∘ Y.indexEquiv ∘ Sum.inl ⊕ᵥ (Sum.inr ∘
    Y''.indexEquiv ∘ Sum.inl ⊕ᵥ fun _ : Unit ↦ Sum.inl (Y.indexEquiv (Sum.inr ⟨0, h.ge⟩))))
  { zeroPart :=
      { index := ⟨j, by simp [j, Function.Injective]⟩
        mem_range_index := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
            ← Function.Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        incl :=
          of fun a b ↦ if a = j b then if b = Sum.inr (Sum.inr (Sum.inr ())) then p⁻¹ else 1 else 0
        incl_eq_zero := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, sub_eq_zero]
          grind
        gram_incl := by
          simp [j, Y.gram_eq, Y''.gram_eq, apply_ite star, flipSpace, gradedGram, hypSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
          grind [Y.N_spec]
        grade_add := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    string_spec := H
    even_card_add := H'
    embX := MonoidHom.comp (G.blockEmb (e := Equiv.refl (X₀ ⊕ Unit)) Sum.elim_one_one.symm)
      (MonoidHom.inl (G E (1 : X₀ → ℤˣ)) (G E (1 : Unit → ℤˣ)))
    det_embX := by
      intro k
      refine Subtype.ext ?_
      simp [G.blockEmb]
    intertwines := by
      simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Finset.univ_eq_empty,
        ratCoordMatrix_inclX, G.blockEmb, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    gradeOne := .ofIsEmpty
    stackedT_apply := by
      simp [j, ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', Finset.univ_eq_empty,
        stackedT, stringMap, ← Function.Embedding.toFun_eq_coe, gradedGram, stringReversal]
      grind }

end

end GRH
