/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.AlgebraicPartDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Non-lifts sharing one Hecke root have zero theta periods (see
New.Rows.MemberOrthogonality).

This file: Vanishing descent for one level datum passes to all data, via reflection sums. -/

@[expose] public section

namespace GRH

open Finset Fint Gf IsLocalRing Kf MatMul Matrix Space Valued

variable {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] {O : AuxPair E r n}

lemma AuxPair.exists_atPlace_eq {m} [Fintype m] g : g ∈ (supportedOn m O.places).map (.pi fun i ↦
  atPlace (O.placeAt i)) := Subgroup.pi_mem_of_mulSingle_mem g fun i ↦
  ⟨atSplit (O.apart.star_ne i i) (g i), by simp; grind [atPlace_atSplit_of_ne],
  Function.eq_update_iff.2 (by
  simp_all [atPlace_atSplit_of_ne, O.apart.injective.ne, O.apart.star_ne])⟩

attribute [local simp] prod_eq_zero_iff vecMulVec_apply MulChar.star_apply' AuxPair.resDetDatum
  AuxPair.auxLevelChar add_mul residueDatum inclMatrix mul_assoc starRingEnd_apply matToVec v_inv

lemma AuxPair.exists_annihilator_or_congr_inclMatrix {ι : r ↪ n} {w : FinPlace E} (x :
  Matrix n r (LocField w)) (h : HasLeftInv x) : ∃ l :
  Matrix n n _, l.map (LocInt w).subtype * x = 0 ∧ ((∀ c, residue _ ∘ l c ∘ ι = 0) → ∃ a : GL r
  (LocField w), ∀ i j, v ((x * a.val) i j - inclMatrix (LocInt w) ι i j) < 1) := by
  obtain ⟨b, -, h⟩ := (isValuationPair_valuationSubring (LocInt w)).exists_isPrimitiveMatrix_mul h
  obtain ⟨P, ⟨L, e⟩, rfl⟩ := by simpa [← mul_inv_eq_iff_eq_mul_of_invertible] using
    h.exists_map_subtype_eq
  refine ⟨P * L - 1, (congr($Matrix.map_mul * _).trans (Matrix.mul_assoc ..)).symm.trans
    (by simp [e]), ?_⟩
  intro vanishes
  let A : Matrix r r (LocInt w) := P.submatrix ι id
  let B : Matrix r r (LocInt w) := L.submatrix id ι
  have factor : A * B = (P * L).submatrix ι ι :=
    (Matrix.submatrix_mul P L ι id ι Function.bijective_id).symm
  have reduced : A.map (residue _) * B.map (residue _) = 1 := by
    rw [← Matrix.map_mul, factor]
    ext i j
    have zero := congrFun (vanishes (ι i)) j
    simpa [Function.comp_apply, submatrix, Matrix.one_apply, ι.injective.eq_iff] using zero
  obtain ⟨T, e⟩ := isUnit_of_mapMatrix (residue (LocInt w)) (M := B)
    (IsUnit.of_mul_eq_one_right _ reduced)
  have joined : P * B = (P * L).submatrix id ι :=
    (Matrix.submatrix_mul P L id id ι Function.bijective_id).symm
  let mapped : GL r (LocField w) := GeneralLinearGroup.map (LocInt w).subtype T
  have mapJoined : P.map ((↑) : LocInt w → LocField w) * B.map ((↑) : LocInt w → LocField w) =
      ((P * L).submatrix id ι).map ((↑) : LocInt w → LocField w) := by
    change P.map (LocInt w).subtype * B.map (LocInt w).subtype = _
    rw [← Matrix.map_mul, joined]
    rfl
  refine ⟨b * mapped, ?_⟩
  have converted : (P.map ((↑) : LocInt w → LocField w) * (↑b⁻¹ : Matrix r r (LocField w))) *
      (b * mapped).val = ((P * L).submatrix id ι).map ((↑) : LocInt w → LocField w) := by
    have eqT : mapped.val = B.map ((↑) : LocInt w → LocField w) := congrArg
      (fun M : Matrix r r (LocInt w) ↦ M.map ((↑) : LocInt w → LocField w)) e
    rw [Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (↑b⁻¹ : Matrix r r (LocField w)),
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, eqT]
    exact mapJoined
  intro i j
  rw [← coe_units_inv]
  change v (((P.map ((↑) : LocInt w → LocField w) * (↑b⁻¹ : Matrix r r (LocField w))) *
    (b * mapped).val) i j - ↑(inclMatrix (LocInt w) ι i j)) < 1
  rw [converted]
  have zero := congrFun (vanishes i) j
  simpa [Function.comp_apply, submatrix, Matrix.one_apply] using
    (residue_eq_iff_valuation_sub_lt_one.1 zero)

seal CStarMatrix in
/-- Let k ∈ K₀ have reductions τ_j with ι×ι block s_j and ι-columns (at M), ι-rows (at Q) zero
outside that block. On y of the pair's level and character, π(k)y is ∏_j ψ_j⁻¹(det s_j)
times `AuxPair.chosenGLRep` of (s_j)_{j∈M} applied to y. -/
lemma AuxPair.smul_chosenGLRep_eq {V} [AddCommGroup V] [Module ℂ V] {π :
  Representation ℂ _ V} y {k τ} (s : ∀ _, GL r _) (e : reduceFamily O.placeAt k = τ) (H : ∀ j,
  cond j.isLeft (τ j).val (τ j).valᵀ * inclMatrix _ O.incl = inclMatrix _ O.incl * cond
  j.isLeft (s j).val (s j).valᵀ) : (∏ j, (O.ψ _)⁻¹ (s j).val.det) • (O.chosenGLRep π (s <|
  .inl ·) y).val =
  π k y := by
  let S := firstBlockHom _ O.incl (s <| .inl ·)
  let α := ∏ i : O.ChosenIndex, O.ψ (O.chosenPlace i) (s (.inl i)).val.det
  let β := ∏ i : O.TwistIndex, (O.ψ (O.twistPlace i))⁻¹ (s (.inr i)).val.det
  have chosenValue :
      (O.chosenGLRep π (s <| .inl ·) y).val = α • (π (liftResidue S) y) := rfl
  have αne : α ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro i _
    exact MulChar.apply_ne_zero_iff.2
      (Matrix.isUnit_det_of_right_inverse (Units.mul_inv (s (.inl i))))
  have product :
      (∏ j, (O.ψ (O.placeAt j))⁻¹ (s j).val.det) * α = β := by
    rw [Fintype.prod_sum_type]
    have splitLeft : ∏ i : O.ChosenIndex, (O.ψ (O.chosenPlace i))⁻¹ (s (.inl i)).val.det =
        α⁻¹ := by simp [α, MulChar.inv_apply_eq_inv']
    rw [show (∏ x : O.ChosenIndex, (O.ψ (O.placeAt (.inl x)))⁻¹ (s (.inl x)).val.det) = α⁻¹
      from splitLeft]
    change α⁻¹ * β * α = β
    field_simp
  rw [chosenValue, smul_smul, product]
  have T j : S (.inr j) = 1 := rfl
  have twistBlock (i : O.TwistIndex) :
      ((τ (.inr i)).val.submatrix O.incl O.incl) = (s (.inr i)).val := by
    have blocks : (τ (.inr i)).valᵀ * inclMatrix _ O.incl =
        inclMatrix _ O.incl * (s (.inr i)).valᵀ := H (.inr i)
    have picked := congrArg (fun M ↦ (inclMatrix _ O.incl)ᵀ * M) blocks
    rw [← (inclMatrix _ O.incl)ᵀ.mul_assoc (inclMatrix _ O.incl), inclMatrix_transpose_mul_self,
      Matrix.one_mul, mul_inclMatrix, inclMatrix_transpose_mul] at picked
    exact Matrix.transpose_injective picked
  let quotient : auxLevel O.toLevelPlaces O.incl := ⟨S⁻¹ * τ,
    Sum.rec (by
      intro i _
      let columns : Matrix n r (ResField (O.placeAt (.inl i))) := inclMatrix _ O.incl
      change ((S (.inl i))⁻¹ * τ (.inl i)) ∈
        MulAction.stabilizer (GL n (ResField (O.placeAt (.inl i)))) columns.col
      rw [mem_stabilizer_col_iff, Units.val_mul, Matrix.mul_assoc]
      have upper : (τ (.inl i)).val * inclMatrix _ O.incl =
          (S (.inl i)).val * inclMatrix _ O.incl := by
        exact (H (.inl i)).trans (extendGL_mul_inclMatrix O.incl (s (.inl i))).symm
      rw [show (τ (.inl i)).val * columns = (S (.inl i)).val * columns from upper,
        ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]) (by
      intro i _
      change (S (.inr i))⁻¹ * τ (.inr i) ∈ rangeParabolic O.incl
      rw [T, inv_one, one_mul, mem_rangeParabolic_iff]
      intro a b hb
      have blocks : (τ (.inr i)).valᵀ * inclMatrix _ O.incl =
          inclMatrix _ O.incl * (s (.inr i)).valᵀ := H (.inr i)
      rw [mul_inclMatrix] at blocks
      let columns : Matrix n r (ResField (O.placeAt (.inr i))) := inclMatrix _ O.incl
      have vanish (j : r) : columns b j = 0 := by
        change (1 : Matrix n n (ResField (O.placeAt (.inr i)))) b (O.incl j) = 0
        rw [Matrix.one_apply, ite_eq_right (fun eq ↦ hb ⟨j, eq.symm⟩)]
      calc
        _ = (columns * (s (.inr i)).valᵀ) b a := congrFun₂ blocks b a
        _ = 0 := by simp only [Matrix.mul_apply, vanish, zero_mul, Finset.sum_const_zero])⟩
  have quotientChar : O.auxLevelChar quotient = β := by
    change (∏ i : O.TwistIndex, (O.ψ (O.twistPlace i))⁻¹
      (((S⁻¹ * τ) (.inr i)).val.submatrix O.incl O.incl).det) = _
    apply Finset.prod_congr rfl
    intro i _
    change (O.ψ (O.twistPlace i))⁻¹
      (((S (.inr i))⁻¹ * τ (.inr i)).val.submatrix O.incl O.incl).det =
        (O.ψ (O.twistPlace i))⁻¹ (s (.inr i)).val.det
    rw [T, inv_one, one_mul, twistBlock]
  have reduction : reduceFamily O.placeAt ((liftResidue S)⁻¹ * k) = quotient.val := by
    simp [quotient, reduceFamily_liftResidue, e]
  have acts := levelSpace_levelOf_apply y.property _ quotient reduction
  rw [quotientChar] at acts
  simpa using (congrArg (π (liftResidue S)) acts).symm

lemma AuxPair.isAutomorphic_star_algFormCoeff u (y : O.FormV) :
  (stdSpace ..).IsAutomorphic (star (algFormCoeff 1 u y.val)) :=
      (isAutomorphic_algFormCoeff y.val).conj

attribute [-simp] Sum.elim_inl Sum.elim_inr map_sub submatrix_id_mul

private lemma mem_integralBox_of_entries {ι m : Type} {places : ι → FinPlace E}
    {x : m → 𝔸f E} (entries : ∀ i j, x i (places j) ∈ LocInt (places j)) :
    x ∈ integralBox m (Set.range places) :=
  mem_integralBox.2 fun i ↦ idem_mul_mem_Ô.2 (Set.forall_mem_range.2 (entries i))

private lemma add_mem_integralBox_iff {m : Type} {S : Set (FinPlace E)}
    {x y : m → 𝔸f E} (hy : y ∈ integralBox m S) :
    x + y ∈ integralBox m S ↔ x ∈ integralBox m S := by
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using (integralBox m S).sub_mem h hy
  · exact fun hx ↦ (integralBox m S).add_mem hx hy

omit [Fintype r] in
private lemma inverse_mul_Kf (k : Kf E n) :
    k.val⁻¹.val.val * k.val.val.val = (1 : Matrix n n (𝔸f E)) := by
  change k.val.val⁻¹.val * k.val.val.val = _
  exact Units.inv_mul k.val.val

omit [Fintype r] in
private lemma matrix_mul_mem_integralBox {S : Set (FinPlace E)} (k : Kf E n)
    (x : n × r → 𝔸f E) :
    matToVec (k.val.val.val * vecToMat x) ∈ integralBox (n × r) S ↔
      x ∈ integralBox (n × r) S := by
  have forward (k : Kf E n) (x : n × r → 𝔸f E) (hx : x ∈ integralBox (n × r) S) :
      matToVec (k.val.val.val * vecToMat x) ∈ integralBox (n × r) S := by
    apply mem_integralBox.2
    rintro ⟨a, b⟩
    apply idem_mul_mem_Ô.2
    intro w hw
    have entries (i : n) : x (i, b) w ∈ LocInt w :=
      (idem_mul_mem_Ô.1 (mem_integralBox.1 hx (i, b))) w hw
    have matrixEntries : IsIntMatrix (LocInt w).toSubring (Gf.atPlace w k.val).val :=
      (mem_Kf_iff.1 k.property w).isIntMatrix
    change ((k.val.val.val * vecToMat x).map (evalAt w)) a b ∈ LocInt w
    rw [Matrix.map_mul, Matrix.mul_apply]
    exact (LocInt w).toSubring.sum_mem fun i _ ↦
      (LocInt w).toSubring.mul_mem (matrixEntries a i) (entries i)
  refine ⟨fun hx ↦ ?_, forward k x⟩
  have reverse := forward k⁻¹ _ hx
  change matToVec (k.val⁻¹.val.val * vecToMat (matToVec (k.val.val.val * vecToMat x))) ∈
    integralBox (n × r) S at reverse
  rw [vecToMat_matToVec, ← Matrix.mul_assoc, inverse_mul_Kf k,
    Matrix.one_mul, matToVec_vecToMat] at reverse
  exact reverse

omit [Fintype r] in
private lemma coset_matrix_mem_integralBox {S : Set (FinPlace E)} (k : Kf E n)
    (t : (𝔸f E)ˣ) (x q z : n × r → 𝔸f E)
    (h : t⁻¹.val • (q - matToVec (k.val.val.val * vecToMat z)) ∈ integralBox (n × r) S) :
    t⁻¹.val • (x - q) ∈ integralBox (n × r) S ↔
      t⁻¹.val • (matToVec (k.val⁻¹.val.val * vecToMat x) - z) ∈ integralBox (n × r) S := by
  have combined : t⁻¹.val • (x - q) + t⁻¹.val • (q - matToVec (k.val.val.val * vecToMat z)) =
      t⁻¹.val • (x - matToVec (k.val.val.val * vecToMat z)) := by
    rw [← smul_add, sub_add_sub_cancel]
  have shifted := add_mem_integralBox_iff (x := t⁻¹.val • (x - q)) h
  rw [combined] at shifted
  have moved := matrix_mul_mem_integralBox (S := S) k⁻¹
    (t⁻¹.val • (x - matToVec (k.val.val.val * vecToMat z)))
  have mulMove :
      matToVec (k.val⁻¹.val.val * vecToMat (t⁻¹.val • (x - matToVec (k.val.val.val * vecToMat z))))
          =
        t⁻¹.val • (matToVec (k.val⁻¹.val.val * vecToMat x) - z) := by
    change matToVec (k.val⁻¹.val.val * (t⁻¹.val • (vecToMat x - k.val.val.val * vecToMat z))) = _
    rw [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, inverse_mul_Kf k,
      Matrix.one_mul, matToVec_smul]
    rfl
  rw [← mulMove]
  exact (moved.trans shifted).symm

private noncomputable def auxDescentPairing [WeilData E]
    (u : (WeylIndex n O.κ → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ)
    (g : G E O.signs) :
    ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] O.FormV →ₗ⋆[ℂ] ℂ :=
  let K := (pairThetaKer O.W (stdSpace E n) O.a 1).swap
  ((K.liftBilin ∘ₗ (integrated _ P ∘L .apply ℂ _ (vacElem _)).toLinearMap ∘ₗ
    name _ O.places).compr₂ (.proj g)).compl₂
    (.codRestrict _ ((starLinearEquiv ℂ).toLinearMap ∘ₛₗ (algFormCoeff 1 u).domRestrict _)
      (O.isAutomorphic_star_algFormCoeff u · |>.mem_rapidFunctions))

private lemma auxDescentPairing_coset_transform [WeilData E] {y : O.FormV}
    (u : (WeylIndex n O.κ → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ)
    (g : G E O.signs) (t : (𝔸f E)ˣ)
    (A B : ∀ j, Matrix n r (LocInt (O.placeAt j))) (s : ∀ j, GL r (ResField (O.placeAt j))) z
    q (X : ∀ j, let τ := (1 + A j * (B j)ᵀ).map (residue _); (s j).val =
      (1 + (B j)ᵀ * A j).map (residue _) ∧ τ.submatrix O.incl O.incl = (s j).val ∧
      ∀ b ∉ Set.range O.incl, ∀ a, cond j.isLeft τ τᵀ b (O.incl a) = 0) (H : ∀ j a b, t⁻¹.val _ * (q
    (a, b) _ - ((1 + A j * (B j)ᵀ).map Subtype.val * (vecToMat z).map (evalAt (O.placeAt j))) a b) ∈
    LocInt _) :
    auxDescentPairing u P g (cosetIndicator O.places t q)
      ((∏ j, (O.ψ _)⁻¹ (s j).val.det) • O.formAction (s <| .inl ·) y) =
      auxDescentPairing u P g (cosetIndicator O.places t z) y := by
  have hy := O.isAutomorphic_star_algFormCoeff u y
  have hS : O.places.IsConjDisjoint := by clear * -; grind [O.apart.star_ne]
  let K := (pairThetaKer O.W (stdSpace E n) O.a 1).swap
  unfold auxDescentPairing
  obtain ⟨k, hk, e⟩ := O.exists_atPlace_eq fun j ↦
    .map (LocInt _).subtype (.mk'' _ ((det_one_add_mul_comm
    ..).substr ((isUnit_of_mapMatrix (residue _) ⟨_, (X j).1⟩).map detMonoidHom)))
  lift k to Kf E n using (mem_Kf_iff_of_supportedOn hk).2 fun _ ⟨j, h⟩ ↦ h ▸ ⟨_, congr($e.symm j)⟩
  have vacValue : pairWeil O.W (stdSpace E n) O.a 1 ((1, 1), 1, k.val)
      (vacElem _) = vacElem _ := by
    rw [pairWeil_eq_smul_of_projOn_eq ⊤ (by simp) (one_mem _) (by simp)]
    simp
  refine .trans ?_ (mul_one g ▸ K.lift_equivariant hy _ k ..).symm
  erw [pairWeil_integrated_fin _ _ _ _ 1 k.val, pairWeil_name_of_mem hS (one_mem _) k.property]
  refine congr(lift _ (integrated _ _ (name _ _ $(funext fun x ↦ if_congr ?_ rfl rfl)
    $(vacValue.symm))) (star $((congrArg _
    (O.smul_chosenGLRep_eq y _ (funext (reduceAt_eq_of_atPlace congr($e ·))) fun j ↦
    (mul_inclMatrix ..).trans <| ((eq_inclMatrix_mul_iff _).2 (X j).2.2).trans ((X j).2.1 ▸ by
    cases j <;> rfl))).trans (funext (algFormCoeff_algFormRep u k)))) _)
  have placeMatrix (j : O.ChosenIndex ⊕ O.TwistIndex) :
      (k.val.val.val * vecToMat z).map (evalAt (O.placeAt j)) =
        (1 + A j * (B j)ᵀ).map Subtype.val * (vecToMat z).map (evalAt (O.placeAt j)) :=
    Matrix.map_mul.trans (congrArg (fun M ↦ M * (vecToMat z).map (evalAt (O.placeAt j)))
      (congrArg Units.val (congrFun e j)))
  let shifted := matToVec (k.val.val.val * vecToMat z)
  have translation : t⁻¹.val • (q - shifted) ∈ integralBox (n × r) O.places := by
    apply mem_integralBox_of_entries (places := O.placeAt)
    intro place j
    change t⁻¹.val (O.placeAt j) * (q place (O.placeAt j) - shifted place (O.placeAt j)) ∈
      LocInt (O.placeAt j)
    rw [show shifted place (O.placeAt j) = _ from
      congrFun₂ (placeMatrix j) place.1 place.2]
    exact H j place.1 place.2
  change t⁻¹.val • (x - q) ∈ integralBox (n × r) O.places ↔
    t⁻¹.val • (matToVec (k.val⁻¹.val.val * vecToMat x * (1 : GL r (𝔸f E)).val) - z) ∈
      integralBox (n × r) O.places
  rw [show (1 : GL r (𝔸f E)).val = (1 : Matrix r r (𝔸f E)) from rfl, Matrix.mul_one]
  exact coset_matrix_mem_integralBox k t x q z translation

private lemma auxDescentPairing_translated_eq_zero [WeilData E] {y : O.FormV}
    (u : (WeylIndex n O.κ → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ)
    (g : G E O.signs) (A : Gf E r) (hA : A ∈ supportedOn r O.places)
    (h0 : lift (pairThetaKer _ _ O.a 1).swap (integrated _ (polyVector _ P) O.auxDatum.val)
      (star (algFormCoeff 1 u y.val)) = 0) :
    auxDescentPairing u P g (fun x ↦ residueDatum O.placeAt O.resDetDatum
      (matToVec (vecToMat x * A.val.val))) y = 0 := by
  let S := O.W.hom (stdSpace E n)
  let K := (pairThetaKer O.W (stdSpace E n) O.a 1).swap
  let Y := star (algFormCoeff 1 u y.val)
  let source := residueDatum O.placeAt O.resDetDatum
  let V := polyVector (realSigns E (homSigns O.signs 1)) P
  let datum : 𝒮 S := integrated _ V O.auxDatum.val
  let target : 𝒮 S := integrated _ V (name _ O.places
    (fun x ↦ source (matToVec (vecToMat x * A.val.val))) (vacElem _))
  let c : ℂ := ((O.a.spaceChar (Fintype.card r)).val (detOn O.places (1 : Gf E n).val) /
    ((1 : AutChar E).spaceChar (Fintype.card n)).val (detOn O.places A.val) *
      Real.sqrt (ideleAbs (detOn O.places A.val)) ^ Fintype.card n /
        Real.sqrt (ideleAbs (detOn O.places (1 : Gf E n).val)) ^ Fintype.card r)
  have hc : c ≠ 0 := by
    simp [c, ne_of_gt (Real.sqrt_pos.2 ideleAbs_pos), ← Complex.ofReal_pow]
  have hs : O.places.IsConjDisjoint := by clear * -; grind [O.apart.star_ne]
  have : IsSchwartzBruhat O.places source :=
    isSchwartzBruhat_residueDatum O.resDetDatum O.apart.star_ne
  have act : K.ω (1, (1, A)) datum = c • target := by
    change pairWeil O.W (stdSpace E n) O.a 1 ((1, A), 1, 1) datum = _
    have vacuum : O.auxDatum.val = name S O.places source (vacElem _) := by
      erw [AuxPair.auxDatum, Subtype.coe_mk, liftFn_eq_residueDatum places_levelModulus,
        places_levelModulus]
    dsimp only [datum, target]
    rw [vacuum, pairWeil_integrated_fin, pairWeil_name_on hs hA (one_mem _), map_smul]
    simp only [c, inv_one, Gf.coe_one, Units.val_one, Matrix.one_mul]
    rfl
  obtain ⟨L, hL⟩ := K.exists_clm_lift (O.isAutomorphic_star_algFormCoeff u y).mem_rapidFunctions
  refine (mul_eq_zero_iff_left hc).1 ?_
  calc
    c * auxDescentPairing u P g _ y = lift K (K.ω (1, (1, A)) datum) Y g := by
      rw [act, hL, map_smul, smul_eq_mul]
      exact congrArg (c * ·) (hL target g)
    _ = lift K datum Y (g * (1, A)) := (lift_mul_right K g (1, A)).symm
    _ = 0 := congrFun h0 _

private lemma rankOneCorrection {R : Type*} [CommRing R]
    (U : Matrix n r R) (column : r → R) (row : n → R) (Z : Matrix n r R) :
    (1 + U * vecMulVec column row) * Z = Z + vecMulVec (U *ᵥ column) (row ᵥ* Z) := by
  rw [Matrix.add_mul, Matrix.one_mul, mul_vecMulVec, vecMulVec_mul]

private lemma rankOneShift {R F : Type*} [CommRing R] [Field F] (res : R →+* F)
    (U : Matrix n r R) (row : n → R) (column tail : r → R) (Z : Matrix n r F)
    (a b : F) (inverse : b * a = 1)
    (annihilate : (res ∘ row) ᵥ* Z = fun j ↦ -(a * res (tail j))) (i : n) (j : r) :
    b * (Z i j - (((1 + U * (vecMulVec row column)ᵀ).map res) * Z) i j) =
      res ((U *ᵥ column) i * tail j) := by
  have mappedRankOne : (vecMulVec column row).map res =
      vecMulVec (res ∘ column) (res ∘ row) := by
    ext i j
    simp [Matrix.map_apply, Matrix.vecMulVec_apply, map_mul]
  have mappedColumn : U.map res *ᵥ (res ∘ column) = res ∘ (U *ᵥ column) := by
    ext i
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have mapped :
      (1 + U * (vecMulVec row column)ᵀ).map res =
        1 + U.map res * vecMulVec (res ∘ column) (res ∘ row) := by
    rw [transpose_vecMulVec, Matrix.map_add, Matrix.map_mul (f := res), Matrix.map_one,
      mappedRankOne] <;> first | exact map_add res | exact map_zero res | exact map_one res
  rw [mapped, rankOneCorrection, mappedColumn, annihilate]
  change b * (Z i j - (Z i j + res ((U *ᵥ column) i) * -(a * res (tail j)))) = _
  rw [map_mul]
  linear_combination (res ((U *ᵥ column) i) * res (tail j)) * inverse

private lemma aux_residue_datum_ne_zero (Z : Matrix n r (𝔸f E))
    (integral : ∀ i a b, Z a b (O.placeAt i) ∈ LocInt (O.placeAt i))
    (chosen : ∀ i : O.ChosenIndex, Z.map (residueOrZero ∘ evalAt (O.placeAt (.inl i))) =
      inclMatrix _ O.incl)
    (twist : ∀ i : O.TwistIndex, (Z.map (residueOrZero ∘ evalAt (O.placeAt (.inr i)))).submatrix
      O.incl id = 1) :
    residueDatum O.placeAt O.resDetDatum (matToVec Z) ≠ 0 := by
  simp only [residueDatum, matToVec, vecToMat_matToVec]
  have entries : ∀ i (p : n × r), Z p.1 p.2 (O.placeAt i) ∈ LocInt (O.placeAt i) :=
    fun i p ↦ integral i p.1 p.2
  erw [ite_eq_left entries]
  simp only [AuxPair.resDetDatum, chosen, twist, Matrix.det_one, map_one, prod_const_one]
  rw [ite_eq_left (fun _ ↦ trivial)]
  exact one_ne_zero

private lemma value_eq_zero_of_finite_coset_sum {X : Type*} (F : Finset X)
    (ψ : X → ℂ) (coset : X → X → ℂ) (pairing : (X → ℂ) →ₗ[ℂ] ℂ)
    {z : X} (nonzero : ψ z ≠ 0) (decomposition : ψ = ∑ q ∈ F, ψ q • coset q)
    (vanishes : pairing ψ = 0) {value : ℂ}
    (constant_value : ∀ q ∈ F, ψ q * pairing (coset q) = value) : value = 0 := by
  have nonempty : F.Nonempty := by
    by_contra! empty
    have zero : ψ = 0 := decomposition.trans (by rw [empty]; simp)
    exact nonzero (congrFun zero z)
  have sum_eq : pairing ψ = ∑ q ∈ F, ψ q * pairing (coset q) := by
    calc
      _ = pairing (∑ q ∈ F, ψ q • coset q) := congrArg pairing decomposition
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  exact (smul_eq_zero_iff_right (card_ne_zero.2 nonempty)).1
    ((sum_eq_card_nsmul constant_value).symm.trans (sum_eq.symm.trans vanishes))

private lemma twist_character_product_mulSingle (i : O.TwistIndex)
    (s : GL r (ResField (O.placeAt (.inr i)))) :
    let extension : ∀ j, GL r (ResField (O.placeAt j)) := Pi.mulSingle (.inr i) s
    (∏ j : O.TwistIndex, O.ψ (O.placeAt (.inr j)) ((extension (.inr j)).val.det)) =
      O.ψ (O.placeAt (.inr i)) s.val.det := by
  dsimp only
  rw [prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ different
    rw [Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne different)]
    simp
  · simp

private lemma descentsVanish_of_auxDescentPairing [WeilData E] {y : O.FormV}
    (u : (WeylIndex n O.κ → ℂ) →ₗ[ℂ] ℂ)
    (vanishes : ∀ P g (Ψ : (n × r → 𝔸f E) → ℂ), IsSchwartzBruhat O.places Ψ →
      auxDescentPairing u P g Ψ y = 0) :
    DescentsVanish O.W (stdSpace E n) O.a O.places.conjClosureᶜ
      (star (algFormCoeff 1 u y.val)) := fun f hf ↦ funext fun g ↦ by
  obtain ⟨hy, hS⟩ := O.isAutomorphic_star_algFormCoeff u y,
    (by clear * -; grind [O.apart.star_ne] : O.places.IsConjDisjoint)
  let K := (pairThetaKer O.W (stdSpace _ n) O.a 1).swap
  refine (K.exists_clm_lift hy.mem_rapidFunctions).elim fun L hL ↦
    hL .. ▸ ext_integrated _ hf fun P q h ↦ ?_
  erw [_root_.smul_apply, map_smul, map_smul, (?_ : finVec q = _), ← projOn_vacElem,
    ← name_schrodingerAct_boxIndicator hS (y := q), ← hL, mul_eq_zero]
  · exact .inr (vanishes P g _ inferInstance)
  · ext : 3 <;> simp +contextual [finVec, idem_apply, h]

/-- Suppose ψ ≠ 1 at each place of Q, the reflection sums of all nonzero rows at M kill y, and
the conjugate u-coordinate of y has zero descent to W for all data P ⊗ Υ. Then its descents
vanish for all data vacuum off M, Q and conjugates. -/
lemma AuxPair.descentsVanish_of_reflectionSum [WeilData E] {y} u (hQ : ∀ i, O.ψ (O.twistPlace i) ≠
  1) (hM : ∀ i (v : ∀ _, _), v i ≠ 0 → O.formAction.asAlgebraHom (piTensorElem fun i ↦
  reflectionSum (O.ψ _) (v i)) y = 0) (h0 : ∀ P, lift (pairThetaKer _ _ O.a 1).swap (integrated _
  (polyVector _ P) O.auxDatum.val) (star (algFormCoeff 1 u y.val)) =
  0) : DescentsVanish O.W (stdSpace
  E n) O.a O.places.conjClosureᶜ (star (algFormCoeff 1 u y.val)) := by
  refine descentsVanish_of_auxDescentPairing u fun P g Ψ hΨ ↦ ?_
  let D := auxDescentPairing u P g
  refine IsSchwartzBruhat.mem_of_cosets (S := O.places) (D.flip y).ker fun _ _ ↦
    ⟨⊤, by simp, fun t z _ _ ↦ ?_⟩
  let C z := D (cosetIndicator O.places t z)
  have lv := auxDescentPairing_coset_transform (y := y) u P g t
  let d j a : LocInt (O.placeAt j) :=
    ite (j.isRight ∧ ∀ b, a ≠ O.incl b) ⟨_, (v_uniformizer _).trans_le (by tauto)⟩ 1
  let Z j : Matrix n r (LocField (O.placeAt j)) := (vecToMat z).map (evalAt (O.placeAt j))
  choose! l hl a ha using fun j ↦ exists_annihilator_or_congr_inclMatrix (ι :=
    O.incl.trans .inl) ((diagonal (d j · |>.val) * Z j).fromRows
    (scalar r (t.val _))) ⟨fromCols 0 (scalar r (t⁻¹.val _)), by simp⟩
  let m c j := residue _ ∘ l j c ∘ .inl ∘ O.incl
  by_cases! N : ∀ j c, m c j = 0
  · obtain ⟨⟨A, hA', rfl⟩, _⟩ := exists_atPlace_eq a,
      isSchwartzBruhat_residueDatum O.resDetDatum O.apart.star_ne
    let Ψ x := residueDatum O.placeAt O.resDetDatum
      ((G.onHom ((g.1, A), (1 : G E (1 : n → ℤˣ)))).2⁻¹.val.val *ᵥ x)
    have translation (x : n × r → 𝔸f E) : (G.onHom ((g.1, A), (1 : G E (1 : n → ℤˣ)))).2⁻¹.val.val
        *ᵥ
        x = matToVec (vecToMat x * A.val.val) := by
      rw [onHom_snd_inv_mulVec]
      change matToVec ((1 : Matrix n n (𝔸f E)) * vecToMat x * A.val.val) = _
      rw [Matrix.one_mul]
    have H q (hq : Ψ q ≠ 0) : Ψ q * C q y = C (matToVec (inclMatrix _ O.incl * A⁻¹.val.val)) y := by
      obtain ⟨hx, m, p⟩ := by simpa [Ψ, -Sum.forall] using hq
      let Z i : Matrix n r (LocInt _) := (⟨_, hx i · ·⟩)
      have form_one : O.formAction 1 y = y := by simp
      refine .trans ?_ (lv (Z · - inclMatrix _ O.incl) (fun _ ↦ inclMatrix _ O.incl)
        (Sum.rec 1 (.mk'' _ <| MulChar.apply_ne_zero_iff.1 <| p ·)) _ q ?_ fun j a b ↦ ?_)
      · simp only [residueDatum, ↓onHom_snd_inv_mulVec, matToVec, Prod.snd_one, inv_one,
          OneMemClass.coe_one, Units.val_one, one_classical, Matrix.one_mul, Prod.forall,
          Sum.forall, resDetDatum, vecToMat_matToVec, inclMatrix, implies_true, and_self,
          ↓reduceIte, Set.Sum.elim_range, Fintype.prod_sum_type, Pi.one_apply, det_one, map_one,
          prod_const_one, GeneralLinearGroup.val_mk'', one_mul, ← Pi.one_def, map_smulₛₗ,
          map_prod, starRingEnd_apply, MulChar.star_apply', inv_inv, smul_eq_mul,
          mul_eq_mul_left_iff, prod_eq_zero_iff, mem_univ, and_false, exists_false, or_false,
          Ψ, hx, m, C, p]
        exact congrArg (auxDescentPairing u P g _) form_one.symm
      · rintro (j | j) <;> simp +contextual [entrywise, ↓m, @eq_comm n, show _ = (vecToMat q *
          A.val.val).map (residueOrZero ∘ evalAt _) _ _ from (residueOrZero_coe (Z ..)).symm]
      let B := inclMatrix (LocInt (O.placeAt j)) O.incl
      let M := 1 + (Z j - B) * Bᵀ
      let ev := evalAt (O.placeAt j)
      have mulIncl : M * B = Z j := by
        dsimp only [M]
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, inclMatrix_transpose_mul_self,
          Matrix.mul_one, add_sub_cancel]
      have mappedIncl : (inclMatrix (𝔸f E) O.incl).map ev = B.map Subtype.val := by
        ext a b
        by_cases h : a = O.incl b <;> simp [B, inclMatrix, ev, h, Matrix.one_apply]
      have matrixMap : (M * B).map Subtype.val = M.map Subtype.val * B.map Subtype.val :=
        Matrix.map_mul (f := (LocInt (O.placeAt j)).subtype)
      have position : (Z j).map Subtype.val = (vecToMat q * A.val.val).map ev := rfl
      have equality : M.map Subtype.val * (inclMatrix (𝔸f E) O.incl * A⁻¹.val.val).map ev =
            (vecToMat q).map ev := by
        calc
          _ = (M * B).map Subtype.val * (A⁻¹.val.val).map ev := by
            rw [Matrix.map_mul (f := ev), mappedIncl, ← Matrix.mul_assoc, matrixMap]
          _ = (vecToMat q * A.val.val * A⁻¹.val.val).map ev := by
            rw [mulIncl, position]
            exact (Matrix.map_mul (f := ev)).symm
          _ = _ := by
            have inverse : A.val.val * A⁻¹.val.val = (1 : Matrix r r (𝔸f E)) := Units.mul_inv A.val
            rw [Matrix.mul_assoc, inverse, Matrix.mul_one]
      change t⁻¹.val (O.placeAt j) * (q (a, b) (O.placeAt j) - (M.map Subtype.val * (inclMatrix (𝔸f
        E) O.incl * A⁻¹.val.val).map ev) a b) ∈ LocInt (O.placeAt j)
      rw [equality]
      change t⁻¹.val (O.placeAt j) * (q (a, b) (O.placeAt j) - q (a, b) (O.placeAt j)) ∈ _
      simp
    have h i a := by simpa [Z, atPlace, ← Matrix.map_mul] using ha i (N i) (.inl a)
    have I i a b : (vecToMat z * A.val.val) a b _ ∈ LocInt _ := if c : d i a = 1 then by
      simpa [c] using! v.map_add_le (h i a b).le (inclMatrix (LocInt _) O.incl a b).property else by
      simpa [d, (ite_ne_right_iff.1 c).1] using! v_uniformizer_inv_mul_le_one_iff.2 (h i a b)
    have J i a b (c : d i a = 1) := (residueOrZero_coe ⟨_, I ..⟩).trans
      (residue_eq_iff_valuation_sub_lt_one.2 (by simpa [c] using h i a b))
    have reduced i a b (hd : d i a = 1) :
        residueOrZero (((vecToMat z * A.val.val) a b) (O.placeAt i)) =
          if a = O.incl b then 1 else 0 := by
      rw [J i a b hd]
      change residue (LocInt (O.placeAt i)) (if a = O.incl b then 1 else 0) = _
      by_cases h : a = O.incl b <;> simp [h]
    have chosenReduced i : (vecToMat z * A.val.val).map
        (residueOrZero ∘ evalAt (O.placeAt (.inl i))) = inclMatrix _ O.incl := by
      ext a b
      rw [Matrix.map_apply]
      exact (reduced (.inl i) a b (by simp [d])).trans (by simp [Matrix.one_apply])
    have twistReduced i : ((vecToMat z * A.val.val).map
        (residueOrZero ∘ evalAt (O.placeAt (.inr i)))).submatrix O.incl id = 1 := by
      ext a b
      exact (reduced (.inr i) (O.incl a) b (by simp [d])).trans (by simp [Matrix.one_apply])
    have hz : Ψ z ≠ 0 := by
      dsimp only [Ψ]
      rw [translation]
      exact aux_residue_datum_ne_zero _ I chosenReduced twistReduced
    obtain ⟨F, hF, h⟩ := IsSchwartzBruhat.eq_sum_cosetIndicator (S := O.places) (Ψ :=
      Ψ) t fun x _ z h ↦ residueDatum_congr _ fun i p ↦ by
      rw [← Matrix.mulVec_sub, translation]
      change v (evalAt (O.placeAt i) ((vecToMat (z - x) * A.val.val) p.1 p.2)) < 1
      rw [Matrix.mul_apply, map_sum]
      refine v.map_sum_lt one_ne_zero fun c _ ↦ ?_
      rw [map_mul]
      simpa [field, vecToMat] using!
        mul_lt_of_le_one_of_lt (idem_mul_mem_Ô.1 (h (p.1, c)) _ ⟨i, rfl⟩) (ha i (N i) (.inr c) p.2)
    let center := matToVec (inclMatrix (𝔸f E) O.incl * A⁻¹.val.val)
    let pairing := D.flip y
    have translated : pairing Ψ = 0 := by
      change auxDescentPairing u P g Ψ y = 0
      have exactTranslation : Ψ = fun x ↦ residueDatum O.placeAt O.resDetDatum
          (matToVec (vecToMat x * A.val.val)) :=
        funext fun x ↦ congrArg (residueDatum O.placeAt O.resDetDatum) (translation x)
      rw [exactTranslation]
      exact auxDescentPairing_translated_eq_zero u P g A hA' (h0 P)
    have center_zero : C center y = 0 := value_eq_zero_of_finite_coset_sum F Ψ (cosetIndicator
      O.places t) pairing hz h translated (fun q hq ↦ H q (hF q hq))
    exact (mul_eq_zero_iff_left hz).1 ((H z hz).trans center_zero)
  have zeroUniformizer (j : O.ChosenIndex ⊕ O.TwistIndex) :
      residue (LocInt (O.placeAt j)) ⟨(uniformizer _).val, (v_uniformizer _).trans_le (by tauto)⟩ =
        0 := by
    rw [← residueOrZero_coe]
    exact residueOrZero_eq_zero.2 (by rw [v_uniformizer]; norm_num)
  have H (c : n ⊕ r) (s : ∀ j, GL r (ResField (O.placeAt j)))
      (h : ∀ j, ∃ x, (s j).val = 1 + vecMulVec x (m c j)) :
      C z ((∏ j, (O.ψ (O.placeAt j))⁻¹ (s j).val.det) •
        O.formAction (fun j ↦ s (.inl j)) y) = C z y := by
    obtain ⟨x, hx⟩ := Classical.skolem.1 (residue_surjective.comp_left.exists.1 <| h ·)
    let row j := l j c ∘ Sum.inl * d j
    refine lv (fun _ ↦ inclMatrix _ O.incl) (fun j ↦ vecMulVec (row j) (x j)) s z z ?_ ?_
    · simp +contextual [entrywise, hx, m, d, row, zeroUniformizer, @eq_comm n]
    intro j a b
    let Oⱼ := LocInt (O.placeAt j)
    let Z : Matrix n r (LocField (O.placeAt j)) := (vecToMat z).map (evalAt (O.placeAt j))
    let U : Matrix n r Oⱼ := inclMatrix _ O.incl
    let c₀ := t.val (O.placeAt j)
    let res : Oⱼ →+* LocField (O.placeAt j) := Oⱼ.subtype
    have annihilate : (res ∘ row j) ᵥ* Z = fun b ↦ -(c₀ * res (l j c (.inr b))) := by
      funext b
      have vanishes := congrFun₂ (hl j) c b
      change ((l j).map res * ((diagonal (d j · |>.val) * Z).fromRows
        (scalar r c₀))) c b = 0 at vanishes
      erw [Matrix.mul_apply, Fintype.sum_sum_type] at vanishes
      simp only [Matrix.map_apply, fromRows_apply_inl, fromRows_apply_inr, diagonal_mul,
        scalar_apply] at vanishes
      have bottom : (∑ i, res (l j c (.inr i)) * diagonal (fun _ : r ↦ c₀) i b) =
          c₀ * res (l j c (.inr b)) := by
        simp [Matrix.diagonal_apply, mul_comm]
      rw [bottom] at vanishes
      calc
        _ = ∑ i, res (l j c (.inl i)) * ((d j i).val * Z i b) := by
          simp only [Matrix.vecMul, dotProduct, Function.comp_apply, row, Pi.mul_apply,
            map_mul, mul_assoc]
          rfl
        _ = _ := add_eq_zero_iff_eq_neg.1 vanishes
    have unitInverse : t⁻¹.val (O.placeAt j) * c₀ = 1 := by
      exact congrArg (evalAt (O.placeAt j)) (Units.inv_mul t)
    have equality := rankOneShift res U (row j) (x j) (l j c ∘ Sum.inr) Z c₀
      (t⁻¹.val (O.placeAt j)) unitInverse annihilate a b
    exact equality.symm ▸ ((U *ᵥ x j) a * l j c (.inr b)).property
  obtain ⟨i | i, c, hv⟩ := N
  · have identity : ∀ j : O.ChosenIndex,
      ∃ u : r → ResField (O.placeAt (.inl j)), vecMulVec u (m c (.inl j)) = 0 :=
      fun j ↦ ⟨0, zero_vecMulVec (m c (.inl j))⟩
    exact (smul_eq_zero_iff_right (card_ne_zero.2 ⟨1, by
      simp only [mem_filter, mem_univ, Pi.one_apply, Units.val_one, one_classical, left_eq_add,
        true_and]
      exact identity⟩)).1
      ((sum_eq_card_nsmul fun s h ↦
      .trans (by simp; tauto) (H c (Sum.rec s 1) (Sum.rec (mem_filter.1 h).2
      (by simp)))).symm.trans
      (by simpa [reflectionSum, asAlgebraHom_eq_sum, ↓prod_ite_zero, sum_ite] using
      congr(C z $(hM i (m c <| .inl ·) hv)) :))
  obtain ⟨⟨shift, ht⟩, b, hb⟩ :=
    (O.ψ (O.placeAt (.inr i))).ne_one_iff.1 (hQ i), Function.ne_iff.1 hv
  have e : (1 + vecMulVec (Pi.single b ((shift.val - 1) / m c _ b)) (m c (.inr i))).det =
      shift := by
    calc
      _ = 1 + m c (.inr i) b * ((shift.val - 1) / m c (.inr i) b) := by
        simp [vecMulVec_eq Unit, det_one_add_mul_comm]
      _ = _ := by
        have cancel := mul_div_cancel₀ (shift.val - 1) hb
        erw [cancel, add_comm (1 : ResField (O.placeAt (.inr i))), sub_add_cancel]
  refine eq_zero_of_mul_eq_self_left ht
    (.trans ?_ (H c (Pi.mulSingle _ (.mk'' _ (e ▸ shift.isUnit)))
      fun j ↦ (eq_or_ne j (.inr i)).elim (· ▸ ⟨_, by simp; rfl⟩) (by simp [·])))
  have form_one : O.formAction 1 y = y := by simp
  simp +contextual only [Set.Sum.elim_range, LinearMap.flip_apply, Fintype.prod_sum_type, ne_eq,
    reduceCtorEq, not_false_eq_true, Pi.mulSingle_eq_of_ne, Units.val_one, one_classical, det_one,
    map_one, prod_const_one, one_mul, LinearMap.map_smulₛₗ, map_prod, starRingEnd_apply,
    MulChar.star_apply', inv_inv, smul_eq_mul, ← Pi.one_def, C]
  erw [twist_character_product_mulSingle i, GeneralLinearGroup.val_mk'', e]
  exact congrArg ((O.ψ (O.placeAt (.inr i)) shift.val) * ·)
    (congrArg (D (cosetIndicator (Set.range O.chosenPlace ∪ Set.range O.twistPlace) t z))
      form_one.symm)

end GRH
