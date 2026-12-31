/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Computability.Primrec.Basic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.Tower.LargeSideConstantTerm
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.StandardCoefficients
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.NonnegativeVanishing

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Orbit terms of theta kernel with standard ramified datum at parabolic points. Slice of
the standard datum factors over the two summands. Equal-rank theta integral is constant; exchange
identity at top of the tower. -/

@[expose] public section

namespace GRH

open Fintype MatMul Matrix MeasureTheory Prod SemilocalField Space WeilData Splitting

variable {E : Type} [Field E] [CMType E] [WeilData E] {n} {a : Type} {b m} [Fintype n] [Fintype a]
  [Fintype b] [Fintype m] {s t r} {X : Space E m r} (W₁ : Space E n s) (D : X.Splitting W₁ b)
  (V : Space E a t) [IsBaseAdapted D] {W : Space E a t} (D₁ : X.Splitting W Unit) {μ} (𝔠 :
  SplitTameChar E μ)

/-- The functional v ↦ θ(ϱ(x)ω_{α,γ}(p)(v ⊗ F)) on real data of the pair (W₁,V), for a vector F,
an adelic matrix x and a point p. -/
noncomputable def thetaOnRealData α γ F x p :=
  θ _ ∘L ϱ _ (matToVec x) ∘L pairWeil W₁ V α γ p ∘L (integrated _).flip F

/-- For an adapted splitting, rapid v and Schwartz–Bruhat Φ(y) = ε·1_O(y)χ⁻¹(det y(K|I)N), the
terms of the theta kernel of v ⊗ Φ at a point n(c,z)m(q,g) are integrable, and each is an
explicit factor times `thetaOnRealData` of a finite and a real slice, or 0. -/
lemma thetaTerm_stdDatum_spec {P A π} [Nontrivial (@LocProd E _ _ P)] (h : ReadsAt A π) {Φ U v β β'}
  γ χ ε (N : Matrix (b ⊕ n) a (LocProd P)) (hΦ : Φ ∈ schwartzBruhat U) (e : Φ =
  (adaptedFrame h D).stdDatum fun y : Matrix a _ (LocProd P) ↦ ε * invOnUnits χ (y * N).det) (hv :
  IsRapidDatum v) (hβ : β' = β * upsilonU1 ^ card b) c z q g : let f := localDatum X V v Φ h;
    let p := D.radicalElt c z * D.levi (q, g); (D.HasIntegrableTerms V β' γ f p ∧ ∀ x x' (Y :
      Matrix a b (𝔸 E)), V.x⁻¹.val * Matrix.map x toAdele = x' → x' * q.val = scaleIdele E • Y →
      ∀ k, let y := k.2⁻¹.val.val * Y.map snd; (delta% D.thetaTerm V β' γ f p x k) = stdAddChar E
        (toAdele 2⁻¹ * (z * (xᴴ * V.J * x).map toAdele).trace) * (((γ.spaceChar (card a)).val
        q.det : ℂ)⁻¹ * √(ideleAbs q.det) ^ card a * (ite (IsIntMatrix (Ô E) y) (vacuumFactor
        (isAdapted_homSource D V)).val 0 * thetaOnRealData W₁ V β γ (namedVector _ V (fun y' ↦
        ite (IsIntMatrix O y') (ε * invOnUnits χ (fromCols (y.map π) y' * N).det) 0) h) (x' * cᴴ *
        stdForm E s) (g, k) (realSlice D V (k⁻¹.mat * Y) v)))) ∧ ∀ t' T, ¬RepresentedBy t'
      (T.map toAdele) → (∀ x, realSlice D V x v ≠ 0 → RepresentedBy t' (xᴴ * stdForm E t * x)) →
      D.centreCoeff ((j : E) • T) (thetaIntegral X V β' γ f) p = 0 := by
  intro f p; refine (fun O ↦ ⟨O, fun _ T hT hv ↦ ?_⟩) ⟨D.hasIntegrableTerms_integrated_name _ _ _
    h.disjoint_star (h.isSchwartzBruhat hΦ) π hv fun y i ↦ ?_, fun x x' Y hx hY k ↦ ?_⟩
  · convert ← D.centreCoeff_integral_eq_tsum O.1 T
    · simp [thetaIntegral]
    · convert tsum_zero with ⟨x, ⟨⟩⟩
      convert integral_zero .. with h
      obtain ⟨q, ⟨⟩⟩ := MulAction.surjective (scaleIdele E) q
      rw [O.2 x _ _ rfl (Matrix.mul_smul ..), hT.imp_symm fun o u ↦
        (hv _ o u).imp' (· * atRealPlace q⁻¹.val u) fun y e ↦
          .trans ?_ congr($(gram_inv_of_gram_eq rfl).map (evalInf u))]
      · simp
      swap
      · rw [Matrix.map_mul, Matrix.map_mul, gram_mul, e, gram_mul, G.mat_preserves_stdForm,
          gram_mul, gram_at_point_eq_map]
        rfl
  · simp only [e, IntegralFrame.stdDatum, invOnUnits, ite_ne_right_iff, mul_ne_zero_iff] at i
    erw [← fromCols_map, ← (?_ : X.coordMatrix p (D.k.fromCols D.i) * fromBlocks q _ 0 _ =
      D.kAdelic.fromCols _), Matrix.map_mul] at i
    · have unit := (Units.mkOfMulEqOne _ _ i.2.2.1.2.choose_spec.2)⁻¹.isUnit
      exact ⟨_, by simpa [← Matrix.mul_assoc] using congr($(mul_nonsing_inv _ unit)ᵀ)⟩
    · erw [Matrix.mul_assoc, G.mat, map_inv, coe_units_inv, inv_mul_eq_iff_eq_mul_of_invertible]
      simp [p, G.ofMat, radicalElt, Splitting.levi, ↓mul_fromCols]
      simp [kAdelic, iAdelic, Space.ratMap]
      ac_rfl
  · rw [hβ, ← one_mul k, ← mk_mul_mk, ← rep_apply_apply, sourceTerm_radicalElt,
      gram_at_point_eq_map, hx, sourceTerm_levi, k⁻¹.mat.mul_assoc, hY,
      Matrix.mul_smul, h.sourceTerm_localDatum D V hΦ _ _ (imp_intro congr($e ·))]
    simp_rw [one_mul, map_smul, Matrix.map_mul]; rfl

/-- For the target V′ ⊕ W₁ and product data, the theta term at the map (c; 0) is the term for V′ at
c times the theta kernel of (W₁, W₁). -/
lemma thetaOnRealData_boxProd_eq_mul {E n b} {s t'} [Field E] [CMType E] [WeilData E] [Fintype n]
    [Fintype b] {W₁ : Space E n s} (V' : Space E b t') (α β : AutChar E)
    (f : 𝒮 (W₁.hom V')) (F : 𝒮 (W₁.hom W₁)) (c : Matrix b n (𝔸 E))
    (g : G E s) (u : G E t') (φ : PairFock E s t') (v : PairFock E s s) (l : G E s) :
    thetaOnRealData W₁ (V'.sum W₁) α (α * β) (Space.boxProd homSigns_sum_target f F)
      (.fromRows c 0) (g, .sum (u, l))
        (realBoxProd (realSigns_comp_split homSigns_sum_target) φ v) =
      thetaOnRealData W₁ V' α β f c (g, u) φ *
        pairTheta W₁ W₁ α α (integrated _ v F) (g, l) := by
  let box : 𝒮 (W₁.hom V') → 𝒮 (W₁.hom W₁) → 𝒮 (W₁.hom (V'.sum W₁)) :=
    fun a b ↦ Space.boxProd homSigns_sum_target a b
  have transport (f₁ : 𝒮 (W₁.hom V')) (f₂ : 𝒮 (W₁.hom W₁)) :
      pairWeil W₁ (V'.sum W₁) α (β * α) (g, .sum (u, l)) (box f₁ f₂) =
        box (pairWeil W₁ V' α β (g, u) f₁) (pairWeil W₁ W₁ α α (g, l) f₂) :=
    pairWeil_boxProd_target (e := Equiv.refl _) (hs := signs_comp_refl) (T := W₁)
      (a := α) (b := β) (b' := α) (g := G.sum (u, l)) (g₁ := u) (g₂ := l)
      (H := by simp [G.mat_sum]) (h := g) (f := f₁) (f' := f₂)
  have translation (f₁ : 𝒮 (W₁.hom V')) (f₂ : 𝒮 (W₁.hom W₁)) :
      ϱ (W₁.hom (V'.sum W₁)) (matToVec (fromRows c 0)) (box f₁ f₂) =
        box (ϱ (W₁.hom V') (matToVec c) f₁) f₂ :=
    (rho_boxProd ..).trans (congrArg (box _) (Heisenberg.Rep.rho_zero_apply ..))
  simp only [thetaOnRealData, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  erw [← boxProd_integrated, mul_comm α β, transport, translation, pairTheta]
  exact theta_boxProd_target (e := Equiv.refl _) (hs := signs_comp_refl) (T := W₁)
    (V := V'.sum W₁) (V₁ := V') (V₂ := W₁) (h := by simp [Space.sum]) ..


/-- Equal rank: if X has even rank and an adapted splitting along an isotropic line, and v is rapid,
the theta integral for (X, X) with a tame character and finite datum χ⁻¹∘det is constant in g. -/
lemma thetaLarge_eq_apply_one_of_even_rank [IsBaseAdapted D₁] {v} (hn : 2 ∣ card m) (hv :
  IsRapidDatum v) g :
  thetaLarge X X 𝔠 v (stdColDatum 𝔠.χ 1) g = thetaLarge X X 𝔠 v (stdColDatum 𝔠.χ 1) 1 := by
  obtain ⟨⟨_, _, _, _, L⟩, _, _, R, H⟩ := exists_constant_term_thetaLarge D₁ D₁ (.emptySum Empty _)
    (.emptySum ..) (by grind [D₁.card_eq]) μ,
    exists_isEquivariantLift X X (stdSpace E Empty) 𝔠 (.emptySum ..) hn hv isRapidDatum_vacVector 0
  obtain ⟨O,
    e⟩ := by simpa using H (.of_discrete _) (isPartner_stdRowDatum_stdColDatum (s := 0) _ nofun)
  erw [← e, (R.isAutFunction O).apply_eq_apply_one D₁ 𝔠.nonempty (by convert (R.law_on
    O · · |>.2) <;> simp [← ext_iff, MulChar.inv_apply_eq_inv']) (R.law_off _ O) fun N ↦
    ⟨_, fun t g ↦ by simpa [← e, N,
    (by ext <;> simp : .scalar _ t.det = t)] using (L 𝔠).choose_spec.2.2 v hv 0 nofun t.det g⟩]

/-- The real number |λ(v)|²/Π(rk V/2), with λ(v) the value at 1 of the theta integral `thetaLarge`
for (V, V), real datum v, finite datum χ⁻¹∘det, and Π = `lValueProdInt`. -/
noncomputable def equalRankThetaRatio v := ‖thetaLarge V V 𝔠 v (stdColDatum 𝔠.χ 1) 1‖ ^ 2 /
  lValueProdInt 𝔠 (card a / 2)

/-- v, y are rapid, and for some real C each tame character 𝔠 of weight μ has c with I(v) =
cI′(y) on standard pairs and C|c|² = Π(rk V − rk X/2)·ℓ(𝔠); I = `thetaLarge`, I′ = `thetaSmall`,
Π = `lValueProdInt`. -/
def StdExchange {t' r} (X : Space E m r) (V : Space E n s) (V' : Space E b t') μ σ v y (ℓ :
  _ → ℝ) := IsRapidDatum v ∧ IsRapidDatum y ∧ ∃ C, ∀ 𝔠 : SplitTameChar E μ, ∃ c : ℂ, C * ‖c‖ ^ 2 =
  lValueProdInt 𝔠 (card n - card m / 2) * ℓ 𝔠 ∧ ∀ z, IsIntMatrix O z →
  thetaLarge X V 𝔠 v (stdRowDatum σ 𝔠.χ z) = c • thetaSmall X V' 𝔠 y (stdColDatum 𝔠.χ z)

attribute [local simp] IsIntMatrix blockGL mem_integralBox

attribute [local simp↓] Circle.coe_ne_zero mul_eq_zero ne_eq pow_eq_zero_iff'

variable (X) {W₁} {t'} (D₁ : W₁.Splitting W Unit) (V' : Space E b t')

open scoped Classical in
private lemma gram_toCols_left {u v : Type} [Fintype u] [Fintype v] [DecidableEq u]
    {R : Type} [CommRing R] [StarRing R]
    (M : Matrix (u ⊕ v) (u ⊕ v) R) (h : Mᴴ * 1 * M = 1) :
    M.toCols₁ᴴ * (1 : Matrix (u ⊕ v) (u ⊕ v) R) * M.toCols₁ = 1 := by
  have gram : Mᴴ * M = 1 := by simpa only [Matrix.mul_one] using h
  rw [Matrix.mul_one]
  ext i j
  change (Mᴴ * M) (Sum.inl i) (Sum.inl j) = _
  rw [gram]
  simp only [Matrix.one_apply, Sum.inl.injEq]

omit [WeilData E] in
private lemma left_frame_integral (l : Gf E (b ⊕ n)) (y : Gf E b) (d : Gf E n)
    (u : Gf E b) (Y K : Matrix b b (𝔸f E)) (hu : u.val.val = Y * K)
    (hi : IsIntMatrix (Ô E) ((U.blockSumOne (y, d) * l)⁻¹.val.val * fromRows Y 0))
    (hk : IsIntMatrix (Ô E) K) :
    IsIntMatrix (Ô E) (l⁻¹ * U.blockSumOne (y⁻¹ * u, 1)).val.val.toCols₁ := by
  have column (p : Gf E b) (q : Gf E n) :
      (U.blockSumOne (p, q)).val.val.toCols₁ = fromRows p.val.val 0 := by
    ext i j
    cases i <;> rfl
  let source : Matrix (b ⊕ n) b (𝔸f E) :=
    (U.blockSumOne (y, d) * l)⁻¹.val.val * fromRows Y 0
  have matrixEq : (l⁻¹ * U.blockSumOne (y⁻¹ * u, 1)).val.val.toCols₁ = source * K := by
    change (l⁻¹.val.val * (U.blockSumOne (y⁻¹ * u, 1)).val.val).toCols₁ = _
    let leftMatrix : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E) := l⁻¹.val.val
    let rightMatrix : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E) := (U.blockSumOne (y⁻¹ * u, 1)).val.val
    change (leftMatrix * rightMatrix).toCols₁ = _
    have productCols : (leftMatrix * rightMatrix).toCols₁ = leftMatrix * rightMatrix.toCols₁ := rfl
    rw [productCols]
    change leftMatrix * (U.blockSumOne (y⁻¹ * u, 1)).val.val.toCols₁ = _
    rw [column]
    have yinverse : (U.blockSumOne (y, d) * l)⁻¹ = l⁻¹ * U.blockSumOne (y⁻¹, d⁻¹) := by
      rw [_root_.mul_inv_rev, ← map_inv]
      rfl
    let projection (g : Gf E (b ⊕ n)) : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E) := g.val.val
    have projected := congrArg projection yinverse
    change leftMatrix * fromRows (y⁻¹.val.val * u.val.val) 0 =
      (projection (U.blockSumOne (y, d) * l)⁻¹ * fromRows Y 0) * K
    rw [projected]
    change leftMatrix * fromRows (y⁻¹.val.val * u.val.val) 0 =
      ((leftMatrix * projection (U.blockSumOne (y⁻¹, d⁻¹))) * fromRows Y 0) * K
    let diagonalMatrix : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E) :=
      fromBlocks y⁻¹.val.val 0 0 d⁻¹.val.val
    change leftMatrix * fromRows (y⁻¹.val.val * u.val.val) 0 =
      ((leftMatrix * diagonalMatrix) * fromRows Y 0) * K
    let stacked : Matrix (b ⊕ n) b (𝔸f E) := fromRows Y 0
    have diagonalAction : diagonalMatrix * stacked = fromRows (y⁻¹.val.val * Y) 0 := by
      simp only [diagonalMatrix, stacked, fromBlocks_mul_fromRows, Matrix.zero_mul,
        Matrix.mul_zero, add_zero]
    have columnProduct : (diagonalMatrix * stacked) * K = fromRows (y⁻¹.val.val * (Y * K)) 0 := by
      rw [diagonalAction, fromRows_mul, Matrix.zero_mul, Matrix.mul_assoc]
    calc
      _ = leftMatrix * fromRows (y⁻¹.val.val * (Y * K)) 0 :=
        congrArg (fun M : Matrix b b (𝔸f E) ↦
          leftMatrix * (fromRows (y⁻¹.val.val * M) 0 : Matrix (b ⊕ n) b (𝔸f E))) hu
      _ = leftMatrix * ((diagonalMatrix * stacked) * K) :=
        congrArg (fun M : Matrix (b ⊕ n) b (𝔸f E) ↦ leftMatrix * M) columnProduct.symm
      _ = (leftMatrix * (diagonalMatrix * stacked)) * K :=
        (Matrix.mul_assoc leftMatrix (diagonalMatrix * stacked) K).symm
      _ = _ := congrArg (fun M : Matrix (b ⊕ n) b (𝔸f E) ↦ M * K)
        (Matrix.mul_assoc leftMatrix diagonalMatrix stacked).symm
  rw [matrixEq]
  exact hi.mul hk

private lemma exists_integral_blockSum (l : Gf E (b ⊕ n)) (w : Gf E b × Gf E n)
    (sourceIntegral : IsIntMatrix (Ô E) (l⁻¹ * U.blockSumOne w).val.val.toCols₁) :
    ∃ l₁ : Gf E b × Gf E n, U.blockSumOne l₁ * l ∈ Kf E (b ⊕ n) := by
  let shifted : Gf E (b ⊕ n) := l⁻¹ * U.blockSumOne w
  have gram := gram_toCols_left shifted.val.val shifted.property
  let frame : Matrix (b ⊕ n) b (𝔸f E) := fromRows 1 0
  have frameGram : frameᴴ * (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E)) * frame = 1 := by
    simp [frame]
  have frameIntegral : IsIntMatrix (Ô E) frame := by simp [frame, ite_mem]
  obtain ⟨k, hk, e⟩ := witt_Ohat_of_orthonormal gram frameGram sourceIntegral frameIntegral
  have image : (k * shifted).val.val.toCols₁ = frame := e
  obtain ⟨m, f⟩ := (U.mem_range_sum fromBlocks_one' (g := k * shifted)).2 isUnit_one |>.2 image
  have hblock : U.blockSumOne (1, m) = k * (l⁻¹ * U.blockSumOne w) := f
  have equality : U.blockSumOne ((1, m) / w) * l = k := by
    rw [map_div, hblock, div_eq_mul_inv, ← mul_assoc k, mul_assoc (k * l⁻¹),
      mul_inv_cancel, mul_one, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨(1, m) / w, equality.symm ▸ hk⟩

private lemma exchange_scalar_factor (R κ ε u l : ℂ) (nonzero : R * κ ≠ 0)
    (epsilonNorm : ‖ε‖ = 1) (unitNorm : ‖u‖ = 1) :
    ‖R * κ‖⁻¹ ^ 2 * ‖R * (κ * ε * u * l)‖ ^ 2 = ‖l‖ ^ 2 := by
  have normFactor : ‖R * (κ * ε * u * l)‖ = ‖R * κ‖ * ‖l‖ := by
    simp only [Complex.norm_mul, epsilonNorm, unitNorm, one_mul, mul_assoc]
  rw [normFactor, mul_pow, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero), one_pow, one_mul]

omit [WeilData E] in
private lemma stdColDatum_transpose_eq_stdDatum (𝔠 : SplitTameChar E μ) :
    (fun y : Matrix b m (LocProd 𝔠.S) ↦ stdColDatum 𝔠.χ (adaptedFrame 𝔠.readsAt D).L' yᵀ) =
      (adaptedFrame 𝔠.readsAt.star D).stdDatum fun y : Matrix b (b ⊕ n) (LocProd 𝔠.S) ↦
        1 * invOnUnits 𝔠.χ
          (y * fromRows (1 : Matrix b b (LocProd 𝔠.S)) (0 : Matrix n b (LocProd 𝔠.S))).det := by
  classical
  have block : (adaptedFrame 𝔠.readsAt D).L'ᵀ = (adaptedFrame 𝔠.readsAt.star D).K :=
    Matrix.ext fun i j ↦ congrArg (evalPlaces 𝔠.S)
      (show (D.lCoord j i).2 = star (D.kAdelic i j).2 by simp [lCoord, stdForm])
  funext y
  have determinant : ((adaptedFrame 𝔠.readsAt D).L' * yᵀ).det =
      (y * (adaptedFrame 𝔠.readsAt.star D).K).det := by
    rw [← det_transpose, transpose_mul, transpose_transpose, block]
  rw [stdColDatum, IntegralFrame.stdDatum, determinant]
  exact if_congr forall_comm (by simp [fromCols_mul_fromRows]) rfl

private lemma factor_product_right {A B C : Type} [Group A] [Group B] [Group C]
    (a : A) (x y : B × C) :
    (a, x * y) = (a, x * (y.1, 1)) * (1, 1, y.2) := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  simp only [mk_mul_mk, mul_one]

/-- `StdExchange` holds for X, V′ ⊕ W₁, V′ and ℓ = |l|²/Π(rk W₁/2) if the splittings are
adapted, rk W₁ is even, v, v′ are rapid, slices of v integrate over [U(W₁)] to ρ·l(𝔠) times
those of v′ up to the Levi factor (ρ ≥ 0, non-zero near 1), and a support or sign condition
holds. -/
lemma stdExchange_of_periods [IsBaseAdapted D₁] {σ' v v'} (l : _ → ℂ) (hn : 2 ∣ card n) {ρ :
  GInf E (t' ⊕ᵥ s) → ℝ} (h₀ : 0 ≤ ρ) (h₁ : ∀ᶠ h in nhds 1, ρ h ≠ 0) (hv : IsRapidDatum v) (hv' :
  IsRapidDatum v') (hc : ∀ 𝔠 : SplitTameChar E μ, let γ := rankTwist 𝔠.ν⁻¹ n; ∀ h, ∃ p,
    ∀ (B : GL b _) (z : _ˣ), (det <| atRealPlace B.val ·) = z.val → ∀ β f x g
    y, ∫ l, thetaOnRealData W₁ (V'.sum W₁) γ (γ * β) (boxProd homSigns_sum_target f
    (namedVector W₁ W₁ (stdColDatum 𝔠.χ 1) 𝔠.readsAt)) (fromRows x 0) (g, .sum (y, l))
    (realPairWeil (card n / 2 - μ ·) 0 (1, (G.sum p).1 * h) (realSlice D (V'.sum W₁) (G.mat ((G.sum
    p).1 * h, 1)⁻¹ * fromRows (m₂ := n) B.val 0) v)) ∂W₁.quotMeasure = ρ h *
    l 𝔠 / (𝔠.ν.baseChange.val
    (z.map (.inl ..)) * √(ideleAbs (z.map (.inl ..))) ^ card n) * thetaOnRealData W₁ V' γ β f x (g,
    y) (realSlice D V' B v')) (hz : (∀ x, realSlice D (V'.sum W₁) x v ≠ 0 → RepresentedBy t'
  (xᴴ * stdForm E (t' ⊕ᵥ s) * x)) ∨ t' = -1 ∧ ∃ i, s i = 1 ∧ 2 * negCount s ≤ card n) :
  StdExchange X (V'.sum W₁) V' μ σ' v v' fun 𝔠 ↦ ‖l 𝔠‖ ^ 2 / lValueProdInt 𝔠 (card n / 2) := by
  obtain ⟨R, hR, H⟩ :=
    exists_integral_stages_eq_mul W₁.Γ volume volume volume _ G.isClosedEmbedding_sum (fun
    g ↦ ite (∃ l, U.blockSumOne l * g.2 ∈ Kf ..) (ρ g.1) 0) (by bound) ((h₁.prod_nhds
    (isOpen_Kf.mem_nhds (one_mem _))).mono fun _ ⟨_, _⟩ ↦ by rwa [ite_eq_left ⟨1, by simpa⟩])
  let a := (scaleIdele E • V'.x).det
  let κ : ℂ := vacuumFactor (isAdapted_homSource D (V'.sum W₁)) / vacuumFactor
    (isAdapted_homSource D V') * √(ideleAbs a) ^ card n
  use hv, hv', ‖R * κ‖⁻¹ ^ 2, fun 𝔠 ↦ ?_
  obtain ⟨r, ⟨half, N⟩, ε, epsilonNorm, P⟩ := 𝔠.readsAt, hn,
    (adaptedFrame 𝔠.readsAt D).exists_stdRowDatum_eq_stdDatum (χ := 𝔠.χ) σ'
  obtain ⟨r', L, _, _, h, K⟩ := r.star, (adaptedFrame r D).blocks_spec.1, exists_isEquivariantLift X
    (V'.sum W₁) V' 𝔠 σ' (D.card_eq ▸ by omega) hv hv' (R * (κ * ε * 𝔠.ν.baseChange.val a * l 𝔠))
  obtain ⟨S', S, e⟩ := Membership.mem.transpose_mem_schwartzBruhat
    (stdColDatum_mem_schwartzBruhat 𝔠.χ L),
    K (stdColDatum_mem_schwartzBruhat _ L).1 (isPartner_stdRowDatum_stdColDatum _ L)
  have κne : κ ≠ 0 := by simp [κ]
  have rankIndex : (card (b ⊕ n) : ℤ) - (card m : ℤ) / 2 = (card n : ℤ) / 2 := by
    rw [D.card_eq, card_sum]
    omega
  have normalized : ‖R * κ‖⁻¹ ^ 2 * ‖R * (κ * ε * 𝔠.ν.baseChange.val a * l 𝔠)‖ ^ 2 =
      lValueProdInt 𝔠 ((card (b ⊕ n) : ℤ) - (card m : ℤ) / 2) *
        (‖l 𝔠‖ ^ 2 / lValueProdInt 𝔠 ((card n : ℤ) / 2)) := by
    rw [exchange_scalar_factor _ _ _ _ _ (mul_ne_zero hR κne) epsilonNorm (Circle.norm_coe _),
      rankIndex]
    rw [mul_comm, div_mul_cancel₀ _ (lValueProdInt_pos 𝔠 _).ne']
  refine ⟨_, normalized, fun _ i ↦
    sub_eq_zero.1 ((K (stdColDatum_mem_schwartzBruhat _ i).1 (isPartner_stdRowDatum_stdColDatum _
    i)).2 ▸ h.apply_stdColDatum_eq_zero D D₁ V' (fun _ c z q g t ↦ .trans (by
    simpa [e] using! (centreCoeff_sub
      (r.isTargetBounded hv (stdRowDatum_mem ..)).isAutFunction_thetaIntegral (r'.isTargetBounded
      hv' S').isAutFunction_thetaIntegral _ 1).2 ..) (sub_eq_zero.2 ?_)) S σ' i)⟩
  obtain ⟨⟨⟨i, O⟩, Z⟩, ⟨⟨i', O'⟩, Z'⟩, ⟨Y, k, hk, ⟨⟩, u, ⟨⟩⟩ | ⟨d, T⟩⟩ := thetaTerm_stdDatum_spec _
    D (V'.sum W₁) r _ _ ε 1 (stdRowDatum_mem ..) (by simpa) hv (rankTwist_eq_mul_of_splitting D) c z
    q g, thetaTerm_stdDatum_spec _ D V' r' _ _ 1 (fromRows 1 0) S'
      (stdColDatum_transpose_eq_stdDatum X D 𝔠) hv' (rankTwist_eq_mul_of_splitting D) c z q g, t
  · specialize O (fromRows 1 0) (fromRows V'.x.inv 0) (fromRows Y 0) (by simp [sum]) (by simp)
    obtain ⟨⟨v, I, H₂⟩, -, -, J⟩ := D.centreCoeff_eq_integral_stabilizer i (x₀ :=
      fromRows 1 0) (by simp) (S := W₁.Γ.map (G.sum.comp (.inr ..))) fun _ ↦
      .symm ((exists_congr fun γ ↦ and_congr_left'
        (.trans (by simp [entrywise]) (U.mem_range_sum rfl (g := γ).2 V'.isUnit_J).symm)).trans
        (by simp [Γ, sum_ratEmbed, -Subtype.exists])),
      D.centreCoeff_eq_integral_stabilizer i' (x₀ := 1) (by simp) (S := ⊥) (by simp [eq_comm])
    simp only [mul_one, conjTranspose_one, one_mul, quotMeasure_bot, Splitting.thetaTerm] at *
    erw [J, mul_assoc R, ← H _ (by fun_prop) v I _ fun ⟨h, l⟩ ↦ ?_, ← H₂]
    · simp
      rfl
    split_ifs with hl
    · obtain ⟨⟨⟨p, q⟩, hc⟩, ⟨l, m⟩, hl⟩ := hc 𝔠 h, hl; use ((p.1, l), q.1, m)
      simp_rw [← integral_const_mul]; congr with y
      let B := y⁻¹.toUnitary * Y
      let x := y.2⁻¹ * Y.map (.snd ..)
      conv_lhs => enter [2, l']; rw [factor_product_right,
        ← rep_apply_apply, pairWeil_stdRowDatum_eq_self σ' L ‹_›,
        O, show _ * Matrix.map _ _ =
        fromRows x 0 by simp [G.sum, U.sum, x], (by
        simp : IsIntMatrix .. ↔ IsIntMatrix (Ô E) x.val)]
      simp_rw [O' 1 _ Y rfl (by simp), show _ * Y.val.map snd = x by rfl, integral_const_mul]
      split_ifs with i
      · have o : x.det ∈ _ := coe_idelesUnitOff_empty.ge
          ⟨i.det_mem, ((mul_mem_cancel_right hk).1
            (mem_Kf (g := ⟨x * k, by simp [x, mul_assoc, mul_mem, u]⟩).2
              (i.mul hk.isIntMatrix))).isIntMatrix_inv.det_mem⟩
        let vacuum : 𝒮 (W₁.hom V') := (W₁.hom V').name 𝔠.S (boxIndicator _ 𝔠.S)
          (W₁.hom V').vacElem
        rw [(_ : namedVector .. = (ε * invOnUnits 𝔠.χ (evalPlaces _ x.det)) •
          boxProd homSigns_sum_target vacuum
            (namedVector W₁ W₁ (stdColDatum 𝔠.χ 1) 𝔠.readsAt)), (_ : namedVector .. =
          invOnUnits 𝔠.χ (evalPlaces _ (star x.det)) • vacuum), rankTwist_eq_mul_of_splitting D]
        · conv in (thetaOnRealData ..) _ =>
            rw [thetaOnRealData, ← mul_one g, ← mk_mul_mk]
            simp [↓map_mul, ← map_inv, pairWeil_integrated_right, -θ_apply]
          erw [integral_const_mul,
            hc B (B.det.map (.fst ..)) (funext (evalInf · |>.map_det _)).symm,
            ← mul_inv_eq_of_eq_mul (_ : B.det = .map _ _ * finIdeleIncl x.det)]
          · simp [thetaOnRealData, HeckeChar.finPart,
              ↓← eq_of_div_eq_one (𝔠.invOnUnits_mul_div_star o), rankTwist, pairWeil,
              AutChar.spaceChar, (congr(𝔠.ν.val ⟨_ * $(star_star _), _⟩) :
                𝔠.ν.baseChange.val (Unitary.toUnits _) = 𝔠.ν.val (_ * _)),
              (Units.ext rfl : y.toUnitary.val.det = Unitary.toUnits y.det),
              ideleAbs_eq_one_of_mem_unitary, κ, N, B, G.mat,
              (ideleAbs_eq_prod_of_v_eq_one (mem_idelesUnitOff.1 o · id) :
                ideleAbs (finIdeleIncl x.det) = _)]
            field (disch := simp)
          · ext : 2 <;> simp only [GeneralLinearGroup.val_det_apply, snd_det, Units.val_mul,
              Units.coe_map, MonoidHom.coe_fst, fst_det, MonoidHom.inl_apply, MonoidHom.inr_apply,
              mk_mul_mk, mul_one, one_mul]
            have eq : B.val.map (RingHom.snd ..) = x.val := by
              change (y⁻¹.toUnitary.val * Y.val).map (RingHom.snd ..) = _
              rw [Matrix.map_mul]
              rfl
            exact congrArg det eq
        · unfold vacuum
          rw [name_boxIndicator r.disjoint_star, projOn_vacElem, ← projOn_vacElem,
              ← name_boxIndicator r'.disjoint_star,
            smul_name, namedVector]
          congr with value
          simp only [IsIntMatrix, Matrix.map_apply, fromCols_mul_fromRows, mul_one, Matrix.mul_zero,
            add_zero, GeneralLinearGroup.val_det_apply, Set.star_preimage, Pi.smul_apply,
            boxIndicator_apply, mem_integralBox, Prod.forall, smul_eq_mul, mul_ite, mul_zero,
            r'.mem_iff]
          erw [← RingHom.map_det]
          rfl
        · unfold vacuum
          rw [boxProd_name _ r.disjoint_star (Ψ := boxIndicator _ 𝔠.S) (hΨ' :=
            r.isSchwartzBruhat (stdColDatum_mem_schwartzBruhat _ .one)) rfl, smul_name, namedVector]
          congr with value
          simp only [← r.mem_iff, stdColDatum, ← ite_and, mul_assoc, IsIntMatrix, Matrix.map_apply,
            Sum.forall, fromRows_map, map_zero, Matrix.map_zero, GeneralLinearGroup.val_det_apply,
            Equiv.prodCongr_refl_refl, Equiv.trans_refl, boxIndicator_apply, mem_integralBox,
            Function.comp_apply, Equiv.sumProdDistrib_symm_apply_left, Prod.forall,
            ite_mul, one_mul, zero_mul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
          erw [← fromBlocks_toBlocks (fromCols _ _), det_fromBlocks_zero₂₁',
            ← (evalPlaces _).map_det x.val]
          exact if_ctx_congr and_comm
            (congrArg _ <| invOnUnits_mul (evalPlaces_mem_O _ i.det_mem) <|
              IsIntMatrix.det_mem ·.1) (by simp)
      · ring
    · use 1
      conv_lhs =>
        enter [2, y, 2, z]
        rw [O, ite_eq_right fun i ↦ hl (by
          let frame : Gf E b := ⟨_, u⟩
          apply exists_integral_blockSum l (y.2⁻¹ * frame, 1)
          have datum : IsIntMatrix (Ô E)
              ((U.blockSumOne (y.2, z.2) * l)⁻¹.val.val * fromRows (Y.val.map snd) 0) := by
            have projection : (G.sum (y, z)).2 = U.blockSumOne (y.2, z.2) := rfl
            have mapZero : (0 : Matrix n b (𝔸 E)).map snd = 0 := by ext; rfl
            rw [map_one, one_mul, fromRows_map, mapZero, Prod.snd_mul, projection] at i
            intro row col
            exact i row col
          exact left_frame_integral l y.2 z.2 frame (Y.val.map snd) k.val rfl datum hk.isIntMatrix)]
      simp [↓zero_mul]
  · erw [hz.elim (Z _ _ T) fun ⟨e, _, a, l⟩ ↦ centreCoeff_eq_zero_of_not_negative (.inr _)
      (by simp [N]; linarith [negCount_neg_add s, 𝔠.weight_pos ·]) a (by simp [e])
      (rankTwist_eq_mul_of_splitting D) d (e ▸ T) i, Z' _ _ T fun _ _ ↦ (⟨_, gram_map_real _ ·⟩),
      mul_zero]

end GRH
