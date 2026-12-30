/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.RowsReached
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.GridFirstColumns

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Crude rows, with integral twisted lifts and bounded conjugates. Forms of level g on the
indefinite U(Y_0) are spanned by forms whose untwisted chain of
lifts has all conjugates explicitly bounded, and whose twisted chains are integral at primes prime
to the conductor after one scalar per twist that costs little height at the chosen twists.
Rationality or integrality of theta lifts via seesaw identities and periods along U(n+1)⊃U(n) is
known. Related work: Harris, Cohomological automorphic forms on unitary groups I, 1999; Prasanna,
Integrality of a ratio of Petersson norms, 2006; Grobner–Harris–Lin, Factorization of periods, 2025.

This file: The main result `Data.crude_rows`. Pairings of twisted chains of all rows are multiples
of the end period. -/

@[expose] public section

namespace GRH

open Fintype Function Matrix MeasureTheory Real Space Submodule

variable {P : Parameters} (D : Data P)

/-- There are tidy data Φ ϑ of order 4m on `Data.path` 0, and g, α, a surjection r:
`Data.gridLevelForms` m → `Data.principalForms` Y₀ free of ϑ, with i·∫Ξ·lift(rφ) =
α·`Data.gridPeriod` Φ (ϑ, Ξ, φ) g; i = [K₀ : `Data.levelY` ϑ m], lift composes the m maps
`Data.liftY` ϑ. -/
lemma Data.exists_isTidy_integral_eq_gridPeriod : ∃ Φ, (∀ ϑ, IsTidy (4 * D.m) (D.path 0) (Φ ϑ)) ∧
  ∃ g α, ∃ r : D.gridLevelForms D.m →ₗ[ℂ] _, r.range = ⊤ ∧ ∀ (ϑ : D.MFoldTwist) Ξ φ,
  stdLevelIndex (D.levelY ϑ D.m) * ∫ x, Ξ x * D.liftChainY ϑ _ (r φ)
  x ∂(spaceY ..).quotMeasure = α * gridPeriod Φ (ϑ, Ξ, φ) zero_le g := by
  obtain ⟨⟨g, S⟩, ι⟩ := D.eq_zero_of_orthogonal_gridLevelForms, D.gridLevelForms_eq_map_iotaPlus
  choose C Λ q K using D.exists_isTidy_diagonalPeriodForm_eq
  choose r H using D.exists_restrict_bordered g
  use Λ, q, g, C, r ∘ₗ (iotaPlus ..).restrict (ι.ge ⟨·, ·, rfl⟩), orthogonal_eq_bot_iff.1
    (bot_unique fun y hy ↦
        Subtype.ext (Subtype.ext (S _ y.property (ι ▸ Set.forall_mem_image.2 fun φ
    m ↦ by simpa [periodPairing] using! (H _ 1 _ (levelSpace_anti (levelY_le_chosenLevel ..)
    y.property)).symm.trans (inner_eq_zero_symm.1 (hy _ ⟨⟨φ, m⟩, rfl⟩)))))), fun ϑ Ξ φ ↦ K .. ▸ ?_
  obtain ⟨Z, Y⟩ := (H · ϑ (conjForm (isConjKernelPair_gridKernel (by simp) true).2 (iotaPlus ϑ _ 0
    Ξ)) (mem_levelSpace_formRep_iff.2 fun k a g ↦ congr(star ($(((D.iotaPlus_adjoint_weightedChain
    false ϑ D.nat_le_of_hasLogBound 0).1 one_ne_zero).1 _ _ ((LevelPlaces.ker_reductionK₀_eq _).ge
    (mem_levelOf.1 a).2)) g)))), (D.iotaPlus_adjoint_weightedChain _ ϑ .refl · |>.2 Ξ)
  simp +unfoldPartialApp only [mem_levelSpace, MonoidHom.one_comp, MonoidHom.one_apply, one_smul,
    petersson, Pi.one_apply, diagonalPeriodForm, periodPairing, _root_.one_apply, one_mul,
    pow_zero, Prod.mk_one_one, ContinuousMap.coe_mk, LinearMap.mk₂_apply, gridPeriod, map_smul,
    LinearMap.smul_apply, smul_eq_mul, coe_conjForm, RingHomCompTriple.comp_apply,
    RingHom.id_apply,
    iotaPlus.eq_1 _ _ D.m, lt_self_iff_false, ↓reduceIte, Pi.single_eq_same,
    LinearMap.id_coe, id_eq,
    ← LevelPlaces.card_GL_levelModulus, liftChainY, liftY] at *
  erw [Y, Z]; rfl

/-- For some d(ϑ) costing k squares, tidy data of order n on path i yield tidy data of order n +
k on path j; if the new periods are constant multiples of T, the old are of T/d. -/
def Data.HasRoute {i j} (h : i ≤ D.m) (h' : j ≤ D.m) k := ∃ d : _ → ℂˣ, D.CostsSquares k (d ·) ∧ ∀ n
  Λ, (∀ ϑ, IsTidy n (D.path i) (Λ ϑ)) → ∃ Φ, (∀ ϑ, IsTidy (n + k) (D.path j) (Φ ϑ)) ∧ ∀ T : _ → ℂ,
  (∀ g, ∃ β, ∀ x, gridPeriod Φ x h' g = β * T x) → ∀ g, ∃ β, ∀ x, gridPeriod Λ x h g =
  β * (T x / d x.1)

private noncomputable def Data.routeWeight {j : ℕ}
    (ι : D.GridIndex true j (j + 1) ≃ D.GridIndex false (j + 1) j)
    (ν : D.gridSigns false 0 (j + 1) j ∘ ⇑ι.symm.symm = D.gridSigns true 0 j (j + 1))
    (s : D.gridSpace 0 true j (j + 1) = (D.gridSpace 0 false (j + 1) j).reindex ι.symm ν)
    (poly : MvPolynomial (NumberField.InfinitePlace D.E × Unit × D.GridIndex false (j + 1) j) ℂ)
    (𝔪 : Modulus D.E) (a : AutChar D.E) (z : ℂ)
    (Ψ : Matrix Unit (D.GridIndex false j.succ j) 𝔪.ResRing → ℂ) :
    ModerateWeight (D.gridSpace 0 true j (j + 1)) (D.gridSpace 0 false (j + 1) j) := by
  let e := (G.reindex (E := D.E) _ ν).symm
  have continuous : Continuous e := G.continuous_reindex _ (by simp [← ν, comp_def])
  have height x := by simpa [e, ← s] using (gridSpace ..).height_reindex _ ν (e x)
  exact ⟨⟨fun x ↦
    z * modKernel (D.gridSpace 0 false (j + 1) j) (signedSpace _ fun _ ↦ (-1) ^ j.succ)
      a WeilData.upsilonU1 𝔪 Ψ poly (e x) (1, 𝔪.flipScalar ^ j * 𝔪.flipScalar),
    by fun_prop [modKernel]⟩, ⟨e, continuous⟩, ⟨_, _, (by
      simp only [Nat.succ_eq_add_one, ContinuousMap.coe_mk, Complex.norm_mul]
      grw [modKernel, pairTheta, ((pairThetaKer ..).isModerate ..).choose_spec.choose_spec,
        height ·, mul_assoc])⟩, 1, by simp [height, e]⟩

private lemma Data.routeWeight_fourier {j : ℕ}
    (ι : D.GridIndex true j (j + 1) ≃ D.GridIndex false (j + 1) j)
    (ν : D.gridSigns false 0 (j + 1) j ∘ ⇑ι.symm.symm = D.gridSigns true 0 j (j + 1))
    (s : D.gridSpace 0 true j (j + 1) = (D.gridSpace 0 false (j + 1) j).reindex ι.symm ν)
    (poly : MvPolynomial (NumberField.InfinitePlace D.E × Unit × D.GridIndex false (j + 1) j) ℂ)
    (𝔪 : Modulus D.E) (a : AutChar D.E) (z : ℂ) (ψ : AddChar 𝔪.ResRing ℂ)
    (x : Matrix (D.GridIndex false j.succ j) Unit 𝔪.ResRing)
    (r : GInf D.E (D.gridSigns false 0 (j + 1) j))
    (G : IsConjKernelPair (gridKernel true j (j + 1)))
    (F : GridForm true j (j + 1)) (y : GridForm false (j + 1) j) :
    let K := D.routeWeight ι ν s poly 𝔪 a
    periodPairing G (K z (matrixFourier ψ (Pi.single x 1))) r F y =
      z * ∑ k, ψ (k * x).trace * periodPairing G (K 1 (Pi.single k 1)) r F y := by
  dsimp only
  simp [periodPairing, ← integral_const_mul, ← integral_finsetSum,
    (integrable_moderate_mul_forms G ..).const_mul]
  simp [Data.routeWeight, modKernel, pairTheta, modDatum_eq_sum _ _ (matrixFourier _ _),
    matrixFourier, Finset.sum_mul, Finset.mul_sum]
  ac_rfl

private lemma single_mul_of_pair_injective {A B C : Type*} [DecidableEq A]
    [DecidableEq B] [DecidableEq C] (f : A → B) (g : A → C)
    (injective : Function.Injective fun x ↦ (f x, g x)) (a b : A) :
    (Pi.single (f a) 1 : B → ℂ) (f b) * (Pi.single (g a) 1 : C → ℂ) (g b) =
      (Pi.single a 1 : A → ℂ) b := by
  by_cases equal : b = a
  · subst b
    simp
  by_cases first : f b = f a
  · have second : g b ≠ g a := fun h ↦ equal (injective (Prod.ext first h))
    simp [Pi.single_apply, equal, second]
  · simp [Pi.single_apply, equal, first]

private lemma reindexed_rows_single {R I J K L M : Type*} [DecidableEq (Matrix I J R)]
    [DecidableEq (Matrix K M R)] [DecidableEq (Matrix L M R)]
    (rows : K ⊕ L ≃ I) (cols : M ≃ J) (A B : Matrix I J R) :
    (Pi.single (A.submatrix rows cols).toRows₁ 1 : Matrix K M R → ℂ)
        (B.submatrix rows cols).toRows₁ *
      (Pi.single (A.submatrix rows cols).toRows₂ 1 : Matrix L M R → ℂ)
        (B.submatrix rows cols).toRows₂ = (Pi.single A 1 : Matrix I J R → ℂ) B := by
  refine single_mul_of_pair_injective (fun x ↦ (x.submatrix rows cols).toRows₁)
    (fun x ↦ (x.submatrix rows cols).toRows₂) ?_ A B
  intro x y h
  have submatrix : x.submatrix rows cols = y.submatrix rows cols := by
    have first := congrArg Prod.fst h
    have second := congrArg Prod.snd h
    exact (fromRows_toRows _).symm.trans
      ((congrArg₂ fromRows first second).trans (fromRows_toRows _))
  ext a b
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using
    congrFun₂ submatrix (rows.symm a) (cols.symm b)

namespace Data

private lemma routeFromGridKernel {j : ℕ} (h : j < D.m) (t : ℕ) (o : D.t = 2 * t + 1)
    (ι : D.GridIndex true j (j + 1) ≃ D.GridIndex false (j + 1) j)
    (ν : D.gridSigns false 0 (j + 1) j ∘ ⇑ι.symm.symm = D.gridSigns true 0 j (j + 1))
    (s : D.gridSpace 0 true j (j + 1) = (D.gridSpace 0 false (j + 1) j).reindex ι.symm ν)
    (Q : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
    (poly : MvPolynomial (D.Φ × D.GridIndex false (j + 1) (j + 1) ×
      D.GridIndex false (j + 1) j) ℂ) (twist : D.MFoldTwist) (edge : EdgeTuple twist)
    (g : GRH.G D.E (D.gridSigns true 0 j (j + 1)))
    (x : GRH.G D.E (D.gridSigns false 0 (j + 1) (j + 1))) :
    let N := D.GridIndex false (j + 1) j
    let u := D.gridDiagEquiv
    let block := (edge (rowEdge true j (j + 1))).submatrix (u (j + 1)) ι.symm
    let input := ((edge (rowEdge false j (j + 1))).fromCols block.toRows₁).toCols₂
    let weight :=
      D.routeWeight ι ν s Q (gridModulus twist) (gridChar twist true j N) 1
        (Pi.single block.toRows₂ 1)
    let nextPoly := renameRowsCols (u (j + 1)) ι.symm
      (renameRowsCols Sum.inl id poly * renameRowsCols Sum.inr id Q)
    weight.weightFn g *
      modKernel (D.gridSpace 0 false (j + 1) j) (D.gridSpace 0 false (j + 1) (j + 1))
        (gridChar twist true j N) (gridChar twist true j (D.GridIndex false (j + 1) (j + 1)))
        (gridModulus twist) (Pi.single input 1) poly (weight.groupMap g) x =
    1 * modKernel (D.gridSpace 0 true j (j + 1)) (D.gridSpace 0 true (j + 1) (j + 1))
      (gridChar twist true j (D.GridIndex true j (j + 1)))
      (gridChar twist true j (D.GridIndex true (j + 1) (j + 1))) (gridModulus twist)
      (Pi.single (edge (rowEdge true j (j + 1))) 1) nextPoly g
      (GRH.G.reindex (u (j + 1)) (D.gridDiagEquiv_spec h)
        (.sum (x, 1, (gridModulus twist).flipScalar ^ (j + 1)))) := by
  let u := D.gridDiagEquiv
  simp only [routeWeight, one_mul, ContinuousMap.coe_mk, toCols₂_fromCols,
    map_mul, MvPolynomial.rename_rename]
  erw [mul_comm, ← modKernel_sum_right, ← modKernel_reindex _ ν
    (u _) (D.gridDiagEquiv_spec h), ← gridSpace_diag h, ← s]
  congr! -closePost 1
  all_goals clear * - o u ν
  case e'_16 =>
    funext matrix
    exact reindexed_rows_single _ _ _ matrix
  case e'_18 =>
    change (G.reindex ι.symm ν) ((G.reindex ι.symm ν).symm _) = _
    exact (G.reindex ι.symm ν).apply_symm_apply _
  case e'_13 =>
    simp only [gridChar, cond_eq_ite, ↓reduceIte, card_gridIndex, Bool.toNat_false, add_zero,
      tsub_zero, Bool.not_true, Bool.toNat_true, add_tsub_cancel_right, mul_right_inj, o]
    grind
  case e'_14 =>
    simp only [gridChar, cond_eq_ite, ↓reduceIte, card_gridIndex, Bool.toNat_false, add_zero,
      tsub_zero, Bool.not_true, mul_assoc, ← pow_succ, Bool.toNat_true, add_tsub_cancel_right,
      mul_right_inj, o]
    congr 1
    obtain ⟨r, hr⟩ := D.r_odd
    simp only [hr, Nat.mul_add, Nat.mul_one]
    omega
  case e'_17 =>
    simp only [Nat.succ_eq_add_one, map_mul, MvPolynomial.rename_rename]
    rfl
  case e'_19 =>
    simp only [Nat.succ_eq_add_one, ← pow_succ]
    simp only [u, pow_succ]

private lemma routeToGridKernel {j : ℕ} (h : j < D.m) (t : ℕ) (o : D.t = 2 * t + 1)
    (ι : D.GridIndex true j (j + 1) ≃ D.GridIndex false (j + 1) j)
    (ν : D.gridSigns false 0 (j + 1) j ∘ ⇑ι.symm.symm = D.gridSigns true 0 j (j + 1))
    (s : D.gridSpace 0 true j (j + 1) = (D.gridSpace 0 false (j + 1) j).reindex ι.symm ν)
    (τ : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ →ₐ[ℂ]
      MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
    (twist : D.MFoldTwist) (ψ : AddChar (gridModulus twist).ResRing ℂ) (c : ℂˣ)
    (H : ∀ (poly : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
      (input : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus twist).ResRing → ℂ)
      (x : GRH.G D.E (D.gridSigns false 0 (j + 1) j)),
      modKernel (signedSpace D.E fun _ ↦ (-1) ^ j) (D.gridSpace 0 false (j + 1) j) 1
        (gridChar twist false j (D.GridIndex false (j + 1) j)) (gridModulus twist) input poly
        (1, (gridModulus twist).flipScalar ^ j) x =
      c.val * modKernel (D.gridSpace 0 false (j + 1) j) (signedSpace D.E fun _ ↦ (-1) ^ (j + 1))
        (gridChar twist true j (D.GridIndex false (j + 1) j)) WeilData.upsilonU1 (gridModulus twist)
        (matrixFourier ψ input) (τ poly) x
        (1, (gridModulus twist).flipScalar ^ j * (gridModulus twist).flipScalar))
    (A : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × D.GridIndex false j j) ℂ)
    (B : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
    (edge : EdgeTuple twist) (g : GRH.G D.E (D.gridSigns false 0 j j))
    (x : GRH.G D.E (D.gridSigns true 0 j (j + 1))) :
    let N := D.GridIndex false (j + 1) j
    let u := D.gridDiagEquiv
    let block := (edge (verticalEdge true j j)).submatrix ι.symm (u j)
    let input := ((edge (verticalEdge false j j)).fromRows block.toCols₁).toRows₂
    let weight := D.routeWeight ι ν s (τ B) (gridModulus twist) (gridChar twist true j N)
      c.val (matrixFourier ψ (Pi.single block.toCols₂ 1))
    1 * modKernel (D.gridSpace 0 true j j) (D.gridSpace 0 true j (j + 1))
      (gridChar twist false j (D.GridIndex true j j))
      (gridChar twist false j (D.GridIndex true j (j + 1))) (gridModulus twist)
      (Pi.single (edge (verticalEdge true j j)) 1)
      (renameRowsCols ι.symm (u j ∘ Sum.inl) A * renameRowsCols ι.symm (u j ∘ Sum.inr) B)
      (GRH.G.reindex (u j) (D.gridDiagEquiv_spec h.le)
      (.sum (g, 1, (gridModulus twist).flipScalar ^ j))) x =
    weight.weightFn x * modKernel (D.gridSpace 0 false j j) (D.gridSpace 0 false (j + 1) j)
      (gridChar twist false j (D.GridIndex false j j))
      (gridChar twist false j N) (gridModulus twist) (Pi.single input 1) A g
      (weight.groupMap x) := by
  let u := D.gridDiagEquiv
  simp only [ContinuousMap.coe_mk, one_mul, Nat.succ_eq_add_one, routeWeight, toRows₂_fromRows]
  erw [← H, eq_comm, mul_comm, ← modKernel_sum_left,
    ← modKernel_reindex (u _) (D.gridDiagEquiv_spec h.le) _ ν, ← gridSpace_diag h.le, ← s]
  congr 1
  all_goals clear * - o u ν
  case e_a =>
    simp only [gridChar, cond_eq_ite, Bool.false_eq_true, ↓reduceIte, card_gridIndex,
      Bool.toNat_false, add_zero, tsub_zero, Bool.not_false, Bool.toNat_true, mul_one,
      add_tsub_cancel_right, mul_right_inj, o]
    grind
  case e_b =>
    simp only [gridChar, cond_eq_ite, Bool.false_eq_true, ↓reduceIte, card_gridIndex,
      Bool.toNat_false, add_zero, tsub_zero, Bool.not_false, Bool.toNat_true,
      add_tsub_cancel_right, mul_right_inj, o]
    grind
  case e_Ψ =>
    simp only [Pi.single_apply, ← ext_iff, toCols₁_apply, submatrix_apply, Nat.succ_eq_add_one,
      toCols₂_apply, mul_ite, mul_one, mul_zero, funext_iff, reindex_equiv (u _), Sum.forall,
      reindex_equiv ι.symm]
    grind
  case e_P =>
    simp only [map_mul, MvPolynomial.rename_rename, Prod.map_comp_map, CompTriple.comp_eq]
    rfl
  exact (G.reindex ι.symm ν).apply_symm_apply _

end Data

private lemma Data.route_grid_path_side {j : ℕ} (h : j < D.m) :
    (IsMuEdge (true, j, j) (true, j, j + 1) ∧
        ¬IsMuEdge (true, j, j + 1) (true, j + 1, j + 1) ∨
      IsMuEdge (false, j, j) (false, j, j + 1) ∧
        ¬IsMuEdge (false, j, j + 1) (false, j + 1, j + 1)) ∧
    ((j ≤ D.m ∧ j < D.m) ∧ j < D.m ∧ j ≤ D.m ∧ j < D.m) ∧
      ∀ (a b a' b' : ℕ),
        a < j ∧ j + 1 = b ∧ a + 1 = a' ∧ j + 1 = b' ∨
          (j < b ∧ b < D.m) ∧ 0 = a ∧ 0 = a' ∧ b + 1 = b' →
        (a = j → ¬b = j) ∧ (a' = j → ¬b' = j) ∧ (a' = j + 1 → ¬b' = j + 1) := by
  grind

/-- For j < m there is a `Data.HasRoute` of cost 4j + 2 from path j to path j + 1: tidy data of
order n give tidy data of order n + 4j + 2, and if the new periods are multiples of T, the
old are multiples of T/d. -/
lemma Data.hasRoute_succ {j} (h : j < D.m) : D.HasRoute (j := j + 1) h.le h (4 * j + 2) := by
  obtain ⟨⟨t, o⟩, ⟨ι, ν, s⟩, H, κ₀, σ, c₃, g₃, Q⟩ := D.t_odd, gridSpace_subdiag j,
    exists_modKernel_flip_line (gridSpace ..) (-(-1) ^ j), exists_squareLaw_grid false h h
  rw [neg_neg, ← mul_neg_one (_ ^ j), ← pow_succ] at H
  generalize flipPoly (E := D.E) _ _ = τ at H
  choose κ₁ c₁ g₁ H₁ using (descent_past_gridPathMap h · .refl); let N := D.GridIndex false j.succ j
  choose ψ c hc H using fun ϑ ↦
    H (gridModulus ϑ) (gridChar ϑ false j N) (gridChar ϑ true j N) (Modulus.flipScalar _ ^ j)
  use c₁ false * c₁ true * c₃ * c⁻¹,
    (((g₁ _).mul (g₁ _) .refl).mul g₃ .refl).mul (.of_norm_sq_eq_mul_card_zpow _ 1
    (card N) (by simpa [field, eq_comm] using hc)) (by omega), fun n Λ hΛ ↦ ?_
  choose Φ₁ q₁ e₁ using (H₁ _ · _ _ _ (by simp [gridPath, legEdges]) (hΛ _))
  choose Φ₂ q₂ e₂ using (H₁ _ · _ _ _ (by simp [gridPath, legEdges]) (q₁ _))
  simp only [↓Finset.insert_union, Finset.union_insert] at q₂
  let u := D.gridDiagEquiv
  choose Φ₀ q₀ e₀ using (q₂ · |>.exists_square_move (_, _, _) ι.symm (u _) (u _) (ψ _) (Q _) (R :=
    (_, _, _)) (by
      simp only [IsAdmissibleFamily, Bool.forall_bool, MonoidHom.coe_comp,
        MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Function.comp_apply,
        MonoidHom.inl_apply, update, Prod.mk.injEq, h.ne', and_false, ↓reduceDIte, and_self,
        true_and, Bool.true_eq_false, false_and, Bool.false_eq_true, and_true, and_imp]
      clear * -
      bound)
    (by simpa [gridPath, legEdges] using route_grid_path_side D h))
  use Φ₀, by simpa +arith [path, gridPath, Finset.range_add_one] using q₀, fun T X g ↦ ?_
  choose shortIndex shortSupport shortCoeff shortPoint _ _ E using @IsTidy.isShortSum _ D
  refine (seesaw_periods _ (c := fun x ↦ T x / (c₃ / c) x.1) (T := gridSpace ..) (E <|
    q₂ ·.1) (isEdgeFamily_grid (·.1) true rfl) (isEdgeFamily_grid _ false rfl) fun P _ ↦ mul_le.2 ?_
    (mem_rename_range_mul (.map id (.map ι.symm (u _ ∘ .inl))) (.map id (.map ι.symm (u _ ∘ .inr)))
    (by simp [reindex_equiv (u _)]) P)).imp' (κ₁ false * κ₁ true * ·) fun β b x ↦
    ((e₁ _ _ (fun S ↦ diagonalPeriodForm _ _ g _) ?_).trans congr(_ * $((e₂ _ _ (fun S ↦
    (diagonalPeriodForm _ h.le g).flip _) ?_).trans congr(_ * $(b x))))).trans (by simp [field])
  focus
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    let K := D.routeWeight ι ν s (τ B)
    have Z := D.routeWeight_fourier ι ν s (τ B)
    let upperBlock (o : D.MFoldTwist) (S : EdgeTuple o) :=
      (S ((true, j, j), true, j, j + 1)).submatrix ι.symm (u j)
    let liftInput (o : D.MFoldTwist) (S : EdgeTuple o) :=
      let matrix := ((S ((false, j, j), false, j, j + 1)).fromRows (upperBlock o S).toCols₁).toRows₂
      (Pi.single matrix 1 : (type_of% matrix) → ℂ)
    let liftWeight (o : D.MFoldTwist) (S : EdgeTuple o) :=
      K (gridModulus o) (gridChar o true j N) (c o).val
        (matrixFourier (ψ o) (Pi.single (upperBlock o S).toCols₂ 1))
    let lowerBlock (o : D.MFoldTwist) (S : EdgeTuple o) :=
      (S ((true, j, j + 1), true, j + 1, j + 1)).submatrix (u (j + 1)) ι.symm
    let nextInput (o : D.MFoldTwist) (S : EdgeTuple o) :=
      let matrix := ((S ((false, j, j + 1), false, j + 1, j + 1)).fromCols
        (lowerBlock o S).toRows₁).toCols₂
      (Pi.single matrix 1 : (type_of% matrix) → ℂ)
    let nextWeight (o : D.MFoldTwist) (S : EdgeTuple o) :=
      K (gridModulus o) (gridChar o true j N) 1 (Pi.single (lowerBlock o S).toRows₂ 1)
    apply subset_span
    refine ⟨A, ?input, ?weight, ?period, ?kernel⟩
    case input =>
      exact fun o ↦ liftInput o.1
    case weight =>
      exact fun o ↦ liftWeight o.1
    case period =>
      intro r
      let J := D.MFoldTwist × D.GridForm false 0 D.m × D.GridForm true 0 D.m
      let twist (o : J) := o.1
      let liftFamily := isEdgeFamily_grid (D := D) (z := true) (i := j) (j := j + 1)
        twist true (c := true) (l := j) (i' := j + 1) (j' := j + 1) rfl
      let descentFamily := isEdgeFamily_grid (D := D) (z := false) (i := j + 1) (j := j)
        twist false (c := true) (l := j) (i' := j + 1) (j' := j + 1) rfl
      let sumNew (o : J) (f : EdgeTuple o.1 → ℂ) :
          Φ₀ o.1 f = ∑ i ∈ shortSupport (q₀ o.1),
            shortCoeff (q₀ o.1) i * f (shortPoint (q₀ o.1) i) :=
        E (q₀ o.1) f
      refine (seesaw_periods J
        (S := D.gridSpace 0 true j (j + 1)) (T := D.gridSpace 0 true (j + 1) (j + 1))
        (S' := D.gridSpace 0 false (j + 1) (j + 1)) (T' := D.gridSpace 0 false (j + 1) j)
        (X := fun o ↦ EdgeTuple o.1) (Y := fun o ↦ shortIndex (q₀ o.1))
        (c := T) (r := r) (𝔪 := fun o ↦ gridModulus o.1)
        (y := fun o S ↦ gridPathMap S true j (j + 1) o.2.2)
        (f := fun o S ↦ gridPathMap S false (j + 1) (j + 1) (levelIndex o.1 false 0 D.m • o.2.1))
        (N := fun o ↦ nextWeight o.1) (Ψ' := fun o ↦ nextInput o.1)
        sumNew liftFamily descentFamily ?fromGridSpan).imp' (κ₀ * ·) ?translate
      case fromGridSpan =>
        intro poly _
        apply subset_span
        let nextPoly := renameRowsCols (u (j + 1)) ι.symm
          (renameRowsCols Sum.inl id poly * renameRowsCols Sum.inr id (τ B))
        let liftNext (o : J) (S : EdgeTuple o.1) :=
          let matrix := S (rowEdge true j (j + 1))
          (Pi.single matrix 1 : (type_of% matrix) → ℂ)
        let weightNext (o : J) : ModerateWeight (D.gridSpace 0 false (j + 1) (j + 1))
            (D.gridSpace 0 true (j + 1) (j + 1)) := ⟨1,
          ⟨fun x ↦ .reindex (D.gridDiagEquiv (j + 1)) _ (.sum
            (x, 1, (gridModulus o.1).flipScalar ^ (j + 1))), by fun_prop⟩,
          ⟨1, 0, by simp⟩, _, fun _ ↦ gridSpace_diag h ▸
            (Space.height_reindex ..).trans_le (Space.height_sum_le ..)⟩
        refine ⟨nextPoly, liftNext, (fun o _ ↦ weightNext o), X, ?innerKernel⟩
        case innerKernel =>
          intro index vertex g x
          exact routeFromGridKernel D h t o ι ν s (τ B) poly index.1 vertex g x
      case translate =>
        intro β b o
        refine (congrArg _ (funext fun S ↦ Z ..)).trans ?_
        refine (map_smul _ (c o.1).val _).trans ?_
        exact (congr(_ * $((e₀ _ (fun S k ↦ (gridPathMap S _ j _ (levelIndex .. • o.2.1),
          periodPairing _ (K _ (gridChar o.1 true j N) 1 (Pi.single k 1)) r
            (gridPathMap S _ j _ o.2.2))) (by simp +contextual [gridPathMap_congr · ·])).trans
              congr(_ * $(b o))))).trans (by simp [field])
    case kernel =>
      intro index vertex g x
      exact routeToGridKernel D h t o ι ν s τ index.1 (ψ index.1) (c index.1)
        (H index.1) A B vertex g x
  all_goals exact (by simp +contextual [gridPathMap_congr · ·])

/-- For j ≤ m there is a `Data.HasRoute` of cost 2j² from path 0 to path j: tidy data of order
n give tidy data of order n + 2j², and if the new periods are multiples of T, the old are
multiples of T/d. -/
lemma Data.gridPeriod_climb {j} (h : j ≤ D.m) : D.HasRoute zero_le h (2 * j * j) := by
  induction j with
  | zero => use 1, .one, fun _ ↦ (⟨·, ·, by simp⟩)
  | succ j i =>
    obtain ⟨⟨c, g, X⟩, d, g', H⟩ := i (by lia), D.hasRoute_succ h
    use d * c, g'.mul g (by lia), (X · · · |>.elim fun Φ ⟨q, X⟩ ↦ (H _ Φ q).imp fun _ ↦
      .imp (by grind) (by simpa [div_div] using X _ <| · · ·))

seal HCParam.dsKernel

private lemma mul_scaled_pairing {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [Module ℂ V] [Module ℂ W] (pairing : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (base scale : ℂ) (v : V) (w : W) :
    base * (scale ^ 2 * pairing v w) = base * pairing (scale • v) (scale • w) := by
  simp [pow_two, mul_assoc, smul_eq_mul]

namespace Data

private lemma endPairing_integral (L : D.Φ → ℤ)
    (B : ∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R]
        (f : D.Φ → S →+* R) (g : U (1 : Matrix (D.EndIndex false D.m) _ S))
        (u : U (1 : Matrix Unit Unit S))
        (v' : WeylIndex (D.EndIndex false D.m) (D.endWeightData false).1 → R)
        (v : WeylIndex (D.EndIndex true D.m) (D.endWeightData true).1 → R),
      (weylRep (D.endWeightData false).1 (D.endDetExp false D.m)
        (fun τ ↦ GeneralLinearGroup.map (f τ) g.val) *ᵥ v') ⬝ᵥ
        D.endBranching.val.map Int.cast *ᵥ
          (weylRep (D.endWeightData true).1 (D.endDetExp true D.m)
            (fun τ ↦ GeneralLinearGroup.map (f τ) (U.block (D.gridDiagEquiv D.m) (g, u)).val) *ᵥ v)
            =
      ↑(∏ τ, GeneralLinearGroup.det (GeneralLinearGroup.map (f τ) u.val) ^ L τ) *
        (v' ⬝ᵥ D.endBranching.val.map Int.cast *ᵥ v))
    {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime] [PadicPlace p] (q : p.Coprime ϑ.levelNorm)
    (ν : ℕ) {g : Gf D.E (D.EndIndex false D.m)}
    {v' : WeylIndex (D.EndIndex false D.m) (D.endWeightData false).1 → ℂ}
    {v : WeylIndex (D.EndIndex true D.m) (D.endWeightData true).1 → ℂ}
    (a : weylGauge _ (D.endDetExp false D.m) g (((ν : ℂ) • ·)^[D.m] v') ≤ 1)
    (b : weylGauge _ (D.endDetExp true D.m) (endBlockPoint ϑ g)
      (((ν : ℂ) • ·)^[D.m] v) ≤ 1) :
    ‖ιₚ (((∏ τ, (D.gProd ^ D.b₁ * D.N₁) ^ (D.m * (L τ).natAbs)) * (ν ^ D.m) ^ 2 : ℕ) *
      D.endPairing v' v)‖ ≤ 1 := by
  rw [Nat.cast_mul, mul_assoc, Nat.cast_pow, Nat.cast_pow]
  rw [mul_scaled_pairing D.endPairing]
  rw [map_mul]
  erw [ιₚ.map_dotProduct]
  simp only [map_natCast, comp_def, ιₚ.map_mulVec, smul_iterate, mulVecLin_apply, weylGauge,
    ← map_inv, Matrix.map_map, map_intCast, endBlockPoint,
    pi_norm_le_iff_of_nonneg one_pos.le] at a b ⊢
  rw [← (Units.inv_mul_eq_iff_eq_mul _).2 (B _ _ _ g⁻¹ ..), ← mul_assoc, Nat.cast_prod,
    ← Finset.prod_inv_distrib, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine NormedField.valuation.integer.mul_mem (prod_mem fun τ _ ↦ ?_) (sum_mem fun _ _ ↦
    mul_mem (a _) (sum_mem fun _ _ ↦ mul_mem (by simp) (b _)))
  obtain ⟨u, n, e | e⟩ := mul_mem (((gridModulus ‹_›).generator_spec.2.2 _).1
    ((Modulus.reduction_eq_zero_iff _).2 (Ideal.mem_map_of_mem _ norm_mul_gProd_pow_mem_modulus)))
    (mul_mem (star_mem_Ô (mul_mem (Modulus.generator_spec _).1
    P.N₁_mul_α_mem)) P.inv_α_mem), (L τ).eq_nat_or_neg <;> [skip; apply star_mem_Ô at u] <;>
    use (norm_adeleExtension_le_one ((ιₚ.comp _).comp _) (pow_mem u (D.m * n))).trans_eq'
    (by simp [Modulus.flipScalar, e, scalarFin, coe_divStar, WeilData.α, ← inv_pow,
    adeleExtension_star, q.norm_natCast_eq_one, -Nat.cast_prod]; ring)

end Data

/-- Some integer 0 < N ≤ exp(x⁹⁹b²) makes N·`endPeriod Λ y` integral at every p prime to N(Q), for
tidy Λ on `Data.path` m and p-integral forms y as in `Data.FixedByEndLevels`. -/
lemma Data.exists_mul_endPeriod_mem_embValRing : ∃ N ≠ (0 : ℕ), N ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
  ∀ {ϑ n} {Λ : GridDatum ϑ} {y p} [Fact p.Prime] [PadicPlace p], IsTidy n (D.path D.m) Λ →
  FixedByEndLevels ϑ y → p.Coprime ϑ.levelNorm → (∀ z g, weylGauge _
  (endDetExp z 0) g ((D.endToAlgForm z (y z)).val g) ≤ 1) → N * endPeriod Λ y ∈ embValRing :=
  D.endBranching.property.1.elim fun L ⟨B, C, _⟩ ↦ by
  choose a b c using boxes_endWeightData_le
  use (∏ τ, (D.gProd ^ D.b₁ * D.N₁) ^ (D.m * (L τ).natAbs)) * (?ν ^ D.m) ^ 2, ?_, le_exp_of_log_le
    ?_, fun h hy q k ↦ (embValRing.toAddSubgroup.comap (.mulLeft _)).nsmul_subset .rfl
    (endPeriod_mem h hy (fun z j g v ↦ weylGauge _ (D.endDetExp z j) g (((?ν : ℂ) • ·)^[j] v) ≤ 1)
    ιₚ (fun _ _ _ j g h v ↦ .trans (by
    simpa [endKernel] using P.mem_raises_of_dvd (endDatum ..)
      (P.smul_vacuumDatum_mem_standardData norm_mul_gProd_pow_mem_modulus (by
    simp [ite_mem]) q) embValRing.one_mem (by
      grw [card_prod, b, a, a]
      · use 1
      · exact j.le
      · exact j
      · exact j) g h ((_ : ℂ) • v))) k fun {g _ _} a b ↦ ?_).choose_spec.2
  · simp only [mul_one, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ,
    NeZero.ne, and_false,
    exists_const, not_false_eq_true, or_self]
  · simp only [mul_one, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, ne_eq, Finset.prod_eq_zero_iff,
      Finset.mem_univ, NeZero.ne, and_false, exists_const, not_false_eq_true, log_mul, imp_self,
      implies_true, log_prod, log_pow, Nat.cast_ofNat]
    grw [C, b, c] <;> simp; simpa using D.le_of_hasLogBound
  · exact endPairing_integral D L B q _ a b

/-- For the trivial twist, let Λ be tidy of order 4m + 2m² on `Data.path` m, y a pair of
forms as in `Data.FixedByEndLevels`, σ an automorphism of ℂ. If the σ-conjugate values have squared
norms at most B, B′, then |σ(`Data.endPeriod`(Λ, y))| ≤ exp(x²⁰⁰b²)√B√B′. -/
lemma Data.endPeriod_le {Λ : GridDatum 1} {y} (h :
  IsTidy (4 * D.m + 2 * D.m * D.m) (D.path D.m) Λ) (hy : FixedByEndLevels 1 y)
  (σ : ℂ ≃+* ℂ) {B : _ → ℝ} (k : ∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).val g) ≤ B z) :
  ‖σ (endPeriod Λ y)‖ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true) := by
  choose a b _ using boxes_endWeightData_le
  let G := (D.x ^ 99 * D.b ^ 2).exp
  have hn z j h : _ ≤ G := (D.card_stdClasses_le_exp_mul_log (K := endLevel 1 z j) (1 * _) (a z h)
    (by with_unfolding_all exact
    Modulus.principalLevel_le_levelOfSubgroup norm_mul_gProd_pow_mem_modulus)).trans
    (by simpa [G] using D.le_of_hasLogBound)
  choose _ q r using endPeriod_mem h hy (fun z j _ v ↦ √(weylNormSq (σ ∘ v)) ≤ G ^ j * √(B z))
    σ.toRingHom (M := 1) (fun x z j o g h v u ↦ have k := ((D.endWeightData z).2.2.1 j).1
    ((P.norm_jet_le_of_isAdmissibleComb
      (P.isAdmissibleComb_vacuumDatum 1 (by simp [apply_ite, ite_le_one])) ..).2 1 k v).trans (by
    rcases D.hasLogUpper_of_le (a z o), D.hasLogUpper_of_le (a z o.le)
    simp_rw [Finset.sum_range, ← sum_prod_type']
    grw [pow_succ' G, mul_assoc G, le_abs_self (log (_ / _)), le_exp_log (_ * 1), ← exp_add,
      (Finset.single_le_sum (by simp) (by simp)).trans
      (k.1.sum_diagramWeight_eq_boxes.trans_le (b z o))]
    gcongr; simpa [G, card_𝔪, prod_q_chosenPlace, twist_one_spec] using D.le_of_hasLogBound))
    (by simp [sqrt_le_sqrt, k]) fun u v ↦ ((D.endBranching.property.1.choose_spec.2.2 _
    (b _ le_rfl) ..).trans (by grw [u, v])).trans_eq' (by simp [entrywise])
  let ⟨v, u, s⟩ := Set.mem_nsmul_iff_sum.1 r
  grw [← s, map_sum, norm_sum_le_of_le _ (by simpa [-univ_bool] using u), Fin.sum_const]
  simp only [univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.prod_insert, Bool.not_true, Bool.toNat_false, add_zero, Finset.prod_singleton,
    Bool.not_false, Bool.toNat_true, ← mul_assoc, mul_right_comm _ √(B false), nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_prod]
  · grw [hn, hn, q, ← le_exp_of_log_le]
    · simpa [log_mul, G, NeZero.ne, card_𝔪, prod_q_chosenPlace, twist_one_spec] using
        D.le_of_hasLogBound
    all_goals grind

private lemma crude_row_norm_bound {v : ℝ}
    (h : v ≤ (((((D.b₁ * D.r ^ 4 : ℕ) : ℝ) ^ (D.b₁ * D.r ^ 4)) ^ 3) *
        rexp (D.x ^ 99 * D.b ^ 2) * rexp (D.x ^ 200 * D.b ^ 2) *
        √(rexp (D.x ^ 99 * D.b ^ 2))) * √v) :
    v ≤ rexp (D.x₁ ^ 2 * D.b ^ 2) := by
  exact (sqrt_le_iff.1 (div_sqrt ▸ div_le_of_le_mul₀ (by simp) (by positivity) h)).2.trans
    (le_exp_of_log_le (by simpa [log_mul, ← exp_half, NeZero.ne] using D.le_of_hasLogBound))

namespace Data

private lemma rowPairing (α β₁ : ℂ)
    (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)) (N : ℕ) (n : N ≠ 0)
    (c : D.MFoldTwist → ℂˣ) (Φ : (ϑ : D.MFoldTwist) → GridDatum ϑ)
    (A : Matrix (WeylIndex (D.Y D.m) (D.endWeightData false).fst)
      (WeylIndex (D.Y D.m) D.columnsY) ℤ)
    (L : ∀ (R : Type) [Field R] [CharZero R] (g : D.Φ → GL (D.Y D.m) R)
        (v' : WeylIndex (D.Y D.m) (D.endWeightData false).fst → R)
        (v : WeylIndex (D.Y D.m) D.columnsY → R),
      weylRep (D.endWeightData false).fst (D.endDetExp false 0) g *ᵥ v' ⬝ᵥ
        A.map Int.cast *ᵥ (weylRep D.columnsY (D.lastEntry D.m)) g *ᵥ v =
      v' ⬝ᵥ A.map Int.cast *ᵥ v)
    (l : ∀ (signs : D.Y D.m → ℤˣ)
        (v : AlgForm (D.Y D.m) (D.endWeightData false).fst (D.endDetExp false 0))
        (x : GInf D.E signs) (g : Gf D.E (D.Y D.m)),
      ofAlgForm (-D.paramY D.m) signs v (x, g) =
        ((dotProductBilin ℂ ℂ).compl₂ (A.map Int.cast).mulVecLin) (v.val g)
          (conjWeylRep D.columnsY (D.lastEntry D.m) x (highestVector D.columnsY (D.paramY D.m))))
    (J : ∀ (ϑ : D.MFoldTwist) (Ξ : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
      stdLevelIndex (D.levelY ϑ D.m) * ∫ x, Ξ x * D.liftChainY ϑ _ (r φ)
        x ∂(D.spaceY D.m).quotMeasure =
      α * (β₁ * (D.endPeriod (Φ ϑ) (·.rec Ξ φ.val) / ↑(c ϑ))))
    (t : ℂˣ) (f : (α * β₁) * (t : ℂ) = (α * β₁) / (α * β₁))
    (η : ℤ) (ϑ : D.MFoldTwist) (x : Gf D.E (D.Y D.m))
    (v : WeylIndex (D.Y D.m) (D.endWeightData false).fst → ℂ) (φ : D.gridLevelForms D.m) :
    let ξ : levelSpace (algFormRep (D.endWeightData false).1 (D.endDetExp false 0))
      (D.levelY ϑ D.m) := deltaForm _ _ 1 x v
    let Ξ := (D.endToAlgForm false).symm ξ.val
    v ⬝ᵥ A.map (↑) *ᵥ (((c ϑ).val / c 1) • D.ι ϑ ((t.val * c 1 * η * N / card
      (WeylIndex (D.Y D.m) D.columnsY)) • r φ)).val x =
      η * ((α * β₁) / (α * β₁) * (N * D.endPeriod (Φ ϑ) (·.rec Ξ φ.val))) := by
  let ξ ϑ x v : levelSpace (algFormRep (D.endWeightData false).1 (endDetExp false 0))
    (levelY ϑ D.m) := deltaForm _ _ 1 x v
  let Ξ ϑ x v := (D.endToAlgForm false).symm (ξ ϑ x v).val
  obtain ⟨p, q⟩ := J ϑ (Ξ ϑ x v) φ, ((D.iotaAtLevel ϑ (r φ)).algFormRep_eq_self_of_mem (k := ·))
  erw [← ofAlgForm_toAlgForm D.isHCParam_Y (liftChainY _ _ _),
    integral_mul_eq_classIntegral D.isHCParam_Y (D.levelY ϑ _) (isAutomorphic_algFormCoeff _) _
    (l _ _), classIntegral_eq_classSum, classSum_deltaForm fun _ ↦ .mk' (· ⬝ᵥ _) (by simp)] at p
  · simpa [← f, n, field, -card_pi, mul_comm (c ϑ).val, mul_assoc] using! congr(η * N * $p)
  · intros
    rw [levelSpace_smoothFormRep_apply (χ := 1) (by simpa)]
    simpa using! L ..
  · intro _ h g
    simpa using! congr($((ξ ..).property ⟨_, h⟩).val g ⬝ᵥ _ *ᵥ $(q _ h).val g)

end Data

private lemma range_le_of_span_preimage {U V W : Type*}
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    (r : V →ₗ[ℂ] W) (e : U ≃ₗ[ℂ] V) {S : Set U} (spans : span ℂ S = ⊤)
    {T : Submodule ℂ W} (lands : ∀ x : V, e.symm x ∈ S → r x ∈ T) : r.range ≤ T := by
  rw [r.range_eq_map, ← e.range, e.range_eq_map, ← spans, map_span]
  change (span ℂ ((e : U → V) '' S)).map r ≤ T
  rw [e.image_eq_preimage_symm, map_span_le]
  exact lands

/-- Some nowhere zero c(ϑ) costs 2m² squares (`Data.CostsSquares`), and the forms of level K(g) on
Y₀ are spanned by the y with c(ϑ)/c(1)·ι_ϑ y integral above every l prime to the norms in Q(ϑ) and
all conjugates of values of ι₁y of squared norm ≤ exp(x₁²b²).

Crude rows: integral twisted lifts and bounded conjugates. -/
lemma Data.crude_rows : ∃ c : _ → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) ∧ span ℂ {y |
    (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
  (c ϑ / c 1 : ℂ) • D.iotaAtLevel ϑ y ∈ LevelPlaces.LevelForm.integralForms (l := l) ι) ∧
  ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ (D.ι .one y).val g) ≤ exp (D.x₁ ^ 2 * D.b ^ 2)} = ⊤ := by
  choose Λ q g α r R J using D.exists_isTidy_integral_eq_gridPeriod; choose N n C B using
    D.exists_mul_endPeriod_mem_embValRing
  choose c hc H using D.gridPeriod_climb le_rfl; choose Φ hΦ H using H _ Λ q
  choose A L l m o using
    exists_dual_pairing_of_isHCParam D.isHCParam_Y ((D.endWeightData _).2.2.2 0 bot_le)
  choose β H using H _ (D.gridPeriod_eq_endPeriod Φ) g; use c, hc, eq_top_mono ?_ R
  simp_rw [H] at J; set β := α * β
  choose t f using show Associated β (β / β) by by_cases β = 0 <;> simp [*]
  choose a b _ using boxes_endWeightData_le
  let e := (D.gridSpace 0 ..).algFormEquiv ((D.endWeightData true).2.2.2 0 bot_le)
    (principalLevel _ D.gridLevelGen)
  let ξ ϑ x v : levelSpace (algFormRep (D.endWeightData false).1 (endDetExp false 0))
    (levelY ϑ D.m) := deltaForm _ _ 1 x v
  let Ξ ϑ x v := (D.endToAlgForm false).symm (ξ ϑ x v).val
  have h' ϑ x v : D.endToAlgForm _ (Ξ ϑ x v) = _ := (endToAlgForm ..).right_inv _
  refine range_le_of_span_preimage r e (span_isShort_eq_top (B :=
    (D.x ^ 99 * D.b ^ 2).exp) (classAut_eq_bot_of_le_chosenLevel (principalLevel_le_chosenLevel
    piGBar_dvd_gridLevelGen) (a _ zero_le)) P.cycloConductor_mem_different (by grw [b, a] <;> simp)
    (by grw [shortBasisConst, a _ zero_le]; exact le_exp_of_log_le D.le_of_hasLogBound)) ?_
  have E ϑ x v (φ : D.gridLevelForms _) : FixedByEndLevels ϑ (·.rec (Ξ ϑ x v) φ.val) := Bool.rec
    (h' .. ▸ levelSpace_anti (Subgroup.map_mono fun k b ↦ funext fun i ↦ by simpa using! (congrArg
    (·.val.map (modulusResidue _ (places_levelModulus.ge ⟨i, rfl⟩))) b)) (ξ ..).property)
    (levelSpace_anti (endLevel_le_principalLevel ..) (e.symm φ).property)
  have δ (η : ℤ) ϑ x v φ : v ⬝ᵥ A.map (↑) *ᵥ (((c ϑ).val / c 1) • D.ι ϑ ((t.val * c 1 * η * N / card
    (WeylIndex (D.Y D.m) D.columnsY)) • r φ)).val x =
    η * (β / β * (N * endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.val))) := by
    exact rowPairing D α _ r N n c Φ A L l J t f η ϑ x v φ
  refine fun φ k ↦ (smul_mem_iff _ ?_).1 (subset_span ⟨fun ϑ p _ _ q ↦
    weylGauge_le_one_of_integralAbove _ fun x _ i ↦ congr($(mul_left_cancel₀ (by simp)
    (congr($(m.choose_spec _) i).symm.trans (δ ..))) ∈ embValRing).mpr (mul_mem
    (by simp [div_self_le_one]) (B (hΦ ϑ) (E ϑ x _ φ) q (Bool.rec (fun y ↦ h'
    .. ▸ (weylGauge_deltaForm_le (by simp)).trans <| by simp [IsUltrametricDist.norm_intCast_le_one,
    weylGauge_le_one_iff, *]) (by simpa using! k.1 p ·)))), fun σ x ↦ (o _).elim fun w ⟨u, v⟩ ↦
    u ▸ ?_⟩)
  · simp [n, -card_pi]
  have s := D.endPeriod_le (hΦ 1) (E 1 x (σ.symm ∘ w) φ) σ (B := (ite · (D.x ^ 99 * D.b ^ 2).exp
    (weylNormSq w))) (Bool.rec (fun _ ↦ h' .. ▸ (weylNormSq_deltaForm_le (by simp) ..).trans
    (by simp [D.classAut_eq_bot_of_le_chosenLevel (levelY_le_chosenLevel ..) (a false zero_le),
    comp_def])) (k.2 σ))
  have e := congr(‖$((PolyRep.coe_weylNormSq w).trans ((v w).symm.trans (.trans
    (by simp [dotProduct, mulVec]; rfl) congr(σ $(δ _ 1 _ (σ.symm ∘ w) _)))))‖).le
  simp only [Complex.norm_real, norm_eq_abs, weylNormSq_nonneg, abs_of_nonneg, ← mul_assoc, ne_eq,
    Units.ne_zero, not_false_eq_true, div_self, card_pi, BlockIndex.card, card_sum, card_fin,
    card_unique,
    Nat.cast_prod, map_smul, one_smul, SetLike.val_smul, Pi.smul_apply, mulVec_smul,
    dotProduct_smul, smul_eq_mul,
    map_mul, map_intCast, map_div₀, map_natCast, Complex.norm_mul, Complex.norm_intCast,
    Int.cast_pos, hookNumber_pos,
    le_of_lt, Complex.norm_div, RCLike.norm_natCast, Bool.false_eq_true, ↓reduceIte] at e s
  let weightSize := D.b₁ * D.r ^ 4
  have hook :
      (hookNumber (D.endWeightData false).fst (rankAt fun (_ : D.Φ) ↦ D.Y D.m) : ℝ) ≤
        ((weightSize : ℝ) ^ weightSize) ^ 3 := by
    exact_mod_cast (hookNumber_le (b false zero_le))
  have bounded := e.trans (mul_le_mul
    (mul_le_mul (mul_le_mul hook (div_self_le_one _) (by positivity) (by positivity))
      C (Nat.cast_nonneg _) (by positivity))
    s (norm_nonneg _) (by positivity))
  simp only [mul_one] at bounded
  have normalized : weylNormSq w ≤
      (((weightSize : ℝ) ^ weightSize) ^ 3 * rexp (D.x ^ 99 * D.b ^ 2) *
        rexp (D.x ^ 200 * D.b ^ 2) *
        √(rexp (D.x ^ 99 * D.b ^ 2))) * √(weylNormSq w) :=
    bounded.trans_eq (by ring)
  exact crude_row_norm_bound D normalized

end GRH
