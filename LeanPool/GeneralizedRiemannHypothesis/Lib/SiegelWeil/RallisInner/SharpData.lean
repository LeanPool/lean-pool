/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Groups.IndexOfProduct
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.Flip
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Lift.Staircase
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.Formula.SiegelWeilFormula

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Rallis inner product formula by doubling. Only Weil's range is treated here, and
the forms are rapidly decreasing, not cuspidal. The boundary orbits are removed by the test datum,
and the unramified integrals are left as a convergent sum over cosets. Source: S. Rallis,
L-functions and the oscillator representation, LNM 1245 (1987); J.-S. Li, Crelle 428 (1992); unitary
unfolding written out in Y. Liu (2011) Prop 2.3 and Eischen–Harris–Li–Skinner 4.1.4.

Known result: Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1).
Source: G. Shimura, On some arithmetic properties of modular forms of one and several variables,
Ann. of Math. 102 (1975); method: T. Yang, Theta liftings and Hecke L-functions, J. reine angew.
Math. 485 (1997); Harris, Li, Skinner, The Rallis inner product formula and p-adic L-functions
(2005); Finis, Ann. of Math. 163 (2006). Form here: Values at integers k at least 2. The trivial
character of U(1) is lifted to a definite U(2k), the tame Hecke character entering through the
splitting; the squared norm is an explicit constant times the L-value, the lift is integral, and
Galois conjugates belong to conjugate characters.

Part of: Non-vanishing of theta lifts in large rank (known result; see
Lib.Weil.CompactLift.RallisFormula).

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
Lib.Weil.Lift.Edge).

This file: Doubling: inner product of theta lifts as integral of matrix coefficients; dual datum.
Reversing a pair: kernel equals reversed kernel with finite Fourier transformed datum. Lifts and
descents between discrete series types for families of characters; other polynomials scale. Rank-one
unramified doubling sum as Euler factor; sharpness of level data. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

noncomputable section

section

open ComplexConjugate ContinuousLinearMap Filter Fintype Gf Kronecker Lagrangian stdLattice MatMul
  Matrix MeasureTheory Space Valued WeilData Splitting _root_.GRH.Std Weil NumberField
  CompactlySupported
variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] {s t}
  {S : Space E n s} {T : Space E m t} (b : AutChar E)

/-- The coefficient ρ(g) = b(det g)⁻¹·conj(Δ_f(g⁻¹))^{−M} of a finite point g; for M = rk T it
is the matrix coefficient of the vacuum. -/
def vacuumCoeff M (b : AutChar E) (g : Gf E n) := (b.val (detFin 1 g) * finMultiplier g ^ M)⁻¹

/-- For a coset γ of the elements of G_f integral at A, the component above A ∪ Ā of a chosen
element of γ; it represents γ. -/
def cosetRep {A} (γ : Gf E n ⧸ localLevel n A) : supportedOn n A :=
  ⟨componentOn n A γ.out, by aesop⟩

/-- The doubling map sending (f', f) to the datum f ⊠ conj f' on Hom(S ⊕ S⁻, T),
conjugate-linear in f' and linear in f. -/
def doubleDatum : 𝒮 (S.hom T) →L⋆[ℂ] 𝒮 (S.hom T) →L[ℂ] 𝒮 ((S.sum S.neg).hom T) :=
  (boxProd homSigns_sum_source).flip.comp ((exists_theta_negSource S T).choose • negSource.map (V :=
  S.neg.hom T))

attribute [local simp] add_mem localLevel mem_stdLattice coordMatrix add_mul doubleDatum ite_mem
  mem_Kf_iff mem_LocInt mul_add mul_assoc pos_iff_ne_zero finMultiplier_inv rep_apply_apply

/-- For a rational isometry δ of S, the complete splitting of S ⊕ S⁻ whose Lagrangian kE^n is
{(δu, −u)}. -/
@[simp] def graphSplitting (S : Space E n s) (δ : U S.J) : CompleteSplitting (S.sum S.neg) n := by
  use fromRows δ (-1), fromRows δ.val.val 1 * (2⁻¹ : E) • S.J⁻¹, 0
  all_goals first
    | solve | simp [← U.form_mul_inv_eq, S.isHermitian_J.inv.eq, two_mul, ← two_smul E]
    | simp only [conjTranspose_zero, sum_J, neg_J, Matrix.zero_mul, Matrix.mul_zero, stdSpace_J]
      ext ⟨⟩

/-- The term ρ(g)⟨y′, R(g)y⟩ of a coset γ of the elements integral at A, with g = `cosetRep` γ,
R = `formRep` (right translation) and ρ
= `vacuumCoeff` M b. -/
def cosetTerm M b A {e} (y' y : S.Form e) (γ : Gf E n ⧸ localLevel n A) := vacuumCoeff M b
    (cosetRep γ).val * inner ℂ y' (S.formRep _ (cosetRep γ) y)

/-- The matrix coefficient g ↦ ⟨f′, ω(g, 1)f⟩ on the adelic unitary group of S, for ω = `pairWeil`
with characters 1 and b; by default f′ = f. -/
abbrev weilMatrixCoeff f (f' := f) g := dataInner _ f' (pairWeil S T 1 b (g, 1) f)

/-- F is clean: S is definite, or F is named by a Schwartz–Bruhat function Ψ on places A
disjoint from Ā, supported on matrices that are injective at one place w. -/
def IsClean F := (∀ i j, s i = s j) ∨ ∃ A Ψ w f, Set.IsConjDisjoint A ∧ IsSchwartzBruhat A Ψ ∧
    (∀ y, Ψ y ≠ 0 → HasLeftInv ((vecToMat y).map (_root_.GRH.evalAt w))) ∧ F = (S.hom T).name A Ψ f

/-- F is a finite datum, ⟨F,F⟩ ≠ 0, vacuum off S₀, all v ⊗ F clean (`IsClean`); for g
integral off S₀, ⟨F, ω(g)F⟩/[K₀ : J∩K₀] is c on J∩K₀ and ⟨F, ω(g)F⟩ = 0 elsewhere. -/
structure IsSharp S₀ (F : 𝒮 (S.hom T)) J c where
  self_ne_zero : dataInner _ F F ≠ 0
  mem_finitePart : F ∈ finitePart _
  vacuum_off A v : Disjoint S₀ A → projOn _ A (integrated _ v F) = integrated _ v F
  coeffIntegrand_eq : ∀ g ∈ localLevel n S₀ᶜ,
    weilMatrixCoeff b F F g = if g ∈ J ⊓ Kf E n then dataInner _ F F else 0
  mass_eq : dataInner _ F F / stdLevelIndex J = c
  clean v : IsClean (integrated _ v F)

private lemma doubleDatum_fromCols (f f' : 𝒮 (S.hom T)) (X Y : Matrix m n (𝔸 E)) :
    doubleDatum f' f (matToVec (fromCols X Y)) =
      f (matToVec X) * conj (f' ((normNegOneIdele E)⁻¹ • matToVec Y)) := by
  rw [← θ_ϱ]
  dsimp only [doubleDatum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [rho_boxProd, theta_boxProd_source, _root_.smul_apply, map_smul, ← Std.map_ϱ,
    (exists_theta_negSource ..).choose_spec.2, θ_ϱ, θ_ϱ]
  rfl

lemma zeroTerm_graphSplitting δ f f' : (graphSplitting S δ).lagrangian.zeroTerm T
  (doubleDatum f' f) = weilMatrixCoeff b f f' (S.ratEmbed δ⁻¹) := by
  let P : Matrix (m × n) (m × n) (𝔸 E) := (S.hom T).x⁻¹.val * (T.J⁻¹ ⊗ₖ S.Jᵀ).map toAdele
  have rational : ∀ x ∈ _root_.GRH.ratVectors E (m × n), P.toLin' x ∈ (S.hom T).ratVectors := by
    simp +contextual [P, map_mulVec_mem_ratVectors, mem_ratVectors_iff]
  have invertible : IsUnit P := by
    have left : IsUnit (T.x⁻¹.val * T.J⁻¹.map toAdele) := by simp [map_J_inv]
    have right : IsUnit (S.J.map toAdele * S.x.val)ᵀ := by simp [isUnit_transpose, S.map_J]
    simp only [P, hom_point_inv_mul_kronecker]
    exact (kroneckerGL left.unit right.unit).isUnit
  have periodic : IsContPeriodic (S.hom T).ratVectors fun x : m × n → 𝔸 E ↦
      pairWeil S T 1 b (S.ratEmbed δ⁻¹, 1) f x * conj (f' x) := by
    have invariance := (isThetaFunctional_rawTheta (S.hom T)).1
    apply invariance.isContPeriodic invariance
  rw [weilMatrixCoeff, dataInner_eq_quotMean, zeroTerm_lagrangian_eq_theta, θ_apply,
    Splitting.zeroTerm_apply, ← quotMean_comp (_root_.GRH.ratVectors E (m × n)) P.toLin' periodic
      rational (mulVec_surjective_iff_isUnit.2 invertible)]
  congr! with x
  let M : Matrix m n (𝔸 E) := vecToMat (P *ᵥ x)
  have frame : ((graphSplitting S δ).homSource T).kAdelic *ᵥ x =
      matToVec (fromCols (M * (S.ratEmbed δ⁻¹).mat) (normNegOneIdele E • M)) := by
    dsimp only [M, P, kAdelic, homSource, graphSplitting]
    simp_rw [hom_point_inv_mul_kronecker, kronecker_mulVec_eq_matToVec, mat_ratEmbed]
    simp [Space.sum, Space.neg, ← U.form_mul_inv_eq, Matrix.mul_assoc,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks, fromCols_map]
  have action : pairWeil S T 1 b (S.ratEmbed δ⁻¹, 1) f (P *ᵥ x) =
      f (matToVec (M * (S.ratEmbed δ⁻¹).mat)) := by
    rw [pairWeil_of_mem_Gamma S T 1 b ⟨δ⁻¹, rfl⟩ (one_mem _), kronecker_mulVec_eq_matToVec]
    simp [M]
  have scale : (normNegOneIdele E)⁻¹ • matToVec (normNegOneIdele E • M) = P *ᵥ x :=
    inv_smul_smul (normNegOneIdele E) (P *ᵥ x)
  rw [mulVec_zero, zero_add, frame, doubleDatum_fromCols, scale, ← action]
  rfl

attribute [-simp] conjTranspose_map_toAdele

/-- Let f be clean (`IsClean`). If the zero term along a Lagrangian L of S ⊕ S⁻ is nonzero on
ω(g, 1)f ⊠ conj f′, then L is a graph {(u, −δu)} for a rational isometry δ of S. -/
lemma exists_graph_eq_of_zeroTerm_ne_zero {a b f g f'} (hf : IsClean f) L (h :
  Lagrangian.zeroTerm T L (doubleDatum f' (pairWeil S T a b (g, 1) f)) ≠ 0) :
  ∃ δ, (graphSplitting S δ⁻¹).lagrangian = L := by
  obtain ⟨⟨_, D⟩, rfl⟩ := L.completeSplitting
  have e := D.k.fromRows_toRows.symm; generalize toRows₁ _ = K, toRows₂ _ = K' at e
  obtain ⟨k, rfl⟩ := by simpa [e, add_neg_eq_zero, ← two_mul] using And.intro D.gram_kk D.card_eq
  obtain ⟨B, o : K' * B = 1⟩ := ((mulLeftLinearMap n E K').linearEquivOfInjective
    (.of_ker _ fun c (i : K' * c = 0) ↦ by
    suffices K * c = 0 by simpa [*] using congr($D.gram_lk * c).symm
    obtain hs | ⟨A, Ψ, w, f, hA, _, hy, rfl⟩ := hf
    exacts [ext_col fun j ↦ eq_zero_of_isotropic_of_definite hs _ (by
      simpa [i, ← cᴴ.mul_assoc, ← conjTranspose_mul] using! congr((cᴴ * $k * c) j j)), by_contra
      fun o ↦ let F := doubleDatum f' ∘L pairWeil S T a b (g, 1); h <| name_eq_zero_of_invariant hA
        _ (S.coordMatrix g _) (ℓ := Lagrangian.zeroTerm T _ ∘L F) (fun z f ↦ by
        simpa [F, homSource_kAdelic, pairWeil, ω_ϱ,
          zeroTerm_lagrangian_eq_theta, show (c.map toAdele)ᴴ * D.lCoord = (fromCols
          ((S.coordMatrix 1 (K * c))ᴴ * stdForm E s) 0) by simp [lCoord, kAdelic, ← map_inv, *,
          sum, ← stdForm_sum, ← (c.map _)ᴴ.mul_assoc, ← conjTranspose_mul, ← Matrix.map_mul],
          ↓kronecker_mulVec_eq_matToVec, rho_boxProd, Function.comp_def, g⁻¹.mat_preserves_stdForm,
          matToVec, ← Pi.zero_def] using! (congrArg (θ _) ((D.homSource T).zeroTerm_rho_kAdelic
          (matToVec (vecToMat z * (c.map toAdele)ᴴ)) (F f)))) (S.mul_coordMatrix_ne_zero o
      T.dualFrame⁻¹ <| hy · ·) f]) (by simp [Module.finrank_matrix])).surjective 1
  use (U.of (by simp) (-K * B)
    (by simpa [o, ← Bᴴ.mul_assoc, ← conjTranspose_mul] using
    congr(Bᴴ * $k * B)))⁻¹, eq_of_le fun | _, ⟨y, rfl⟩ => ⟨-B *ᵥ y, by simp [*]⟩

lemma graphSplitting_lagrangian_injective : (graphSplitting S ·⁻¹ |>.lagrangian).Injective :=
  fun _ _ e ↦ by simpa [fromRows_ext_iff, ← Units.ext_iff, -coe_units_inv] using
  Filling.exists_mul_eq_of_col_mem_range (e.ge ⟨_, mulVec_single_one _ ·⟩)

/-- Rallis inner product formula, doubling form. Let rk T > 2 rk S, f clean (`IsClean`), f′
arbitrary, y, y′ rapidly decreasing automorphic. Then ⟨f′, ω(g,1)f⟩⟨y′, R(g)y⟩ is integrable
on U(S)(𝔸), and ⟨θ_{f′}y′, θ_f y⟩ is vol[U(T)] times its integral.

Known result: Rallis inner product formula by doubling. -/
lemma inner_product_formula (h : 2 * card n < card m) a b {f} (hf : IsClean f) {y y'} (hy :
  y ∈ S.rapidFunctions) (hy' : y' ∈ S.rapidFunctions) (f' :=
  f) : let k g := weilMatrixCoeff b f f' g * S.petersson y' (rightRegular ℂ _ ℂ g y); Integrable k ∧
    T.petersson (lift (pairThetaKer S T a b) f' y') (lift (pairThetaKer S T a b) f y) =
    T.quotMeasure.real .univ * ∫ g, k g := by
  choose _ η hη hB using ((pairThetaKer S T 1 b).swap.exists_rat_norm_le_height 1).exists
  let u (y : _ → ℂ) g := y g • (pairThetaKer S T 1 b).swap.ω (1, η g * g)
  let d g g' := doubleDatum (u y' g' f') (u y g f)
  have q g g' h : θ _ (splitWeil _ T (1, h) (d g g')) =
    conj (θ _ (pairWeil S T a b (g', h) f') * y' g') * (θ _ (pairWeil S T a b (g, h) f) * y g) := by
    dsimp [d, u, -θ_apply]; rw [show ∀ c, splitWeil _ T _ =
      pairWeil _ T (a * (a⁻¹ * upsilonU1 ^ card n)) c (.sum (1, G.neg 1), h) by simp [pairWeil,
      ← two_mul], pairWeil_boxProd_source, theta_boxProd_source, mul_comm, _root_.smul_apply,
      map_smul, pairWeil_negSource a b, (exists_theta_negSource ..).choose_spec.2,
      ← (pairThetaKer ..).theta_rat_mul _ (hη g') g', ← (pairThetaKer ..).theta_rat_mul _ (hη g) g]
    simp [pairWeil, ← map_mul]; ring_nf
  obtain ⟨⟨V, W⟩, ⟨N, i, o, H⟩, _, _⟩ := siegel_weil T (graphSplitting S 1) h,
    theta_normalisedTorus_le T (graphSplitting S 1) h, hy.1.continuous, hy'.1.continuous
  let Φ := fun (x, g) ↦ weilMatrixCoeff b f f' g * (conj (y' x) * y (x * g))
  let ε g g' := Equiv.trans (β := S.Γ) (.ofInjective _ S.ratEmbed_injective) (.trans
    (.mulLeft ⟨_, hη g'⟩⁻¹) (.mulRight ⟨_, hη g⟩))
  have e g g' δ : (graphSplitting S δ⁻¹).lagrangian.zeroTerm T (d g g') =
    Φ (g', g'⁻¹ * (ε g g' δ * g)) := by
    rw [zeroTerm_graphSplitting b, weilMatrixCoeff, ← dataInner_pairWeil _ _ 1 b ((η g' * g')⁻¹, 1)]
    simp only [_root_.mul_inv_rev, inv_inv, rep_apply_apply, Prod.mk_mul_mk, mul_assoc, mul_one]
    erw [Equiv.trans_apply]
    have periodic : y ((η g')⁻¹ * (S.ratEmbed δ * (η g * g))) = y g := by
      simpa only [mul_assoc] using hy.1.rat_mul (((η g')⁻¹ * S.ratEmbed δ) * η g)
        (mul_mem (mul_mem (inv_mem (hη g')) ⟨δ, rfl⟩) (hη g)) g
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
      MulEquiv.coe_prodComm, Function.comp_apply, Prod.swap_prod_mk, _root_.smul_apply, map_smul,
      rep_apply_apply, Prod.mk_mul_mk, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one,
      Prod.mk_one_one, map_one, one_apply_eq_self, ContinuousLinearMap.map_smulₛₗ, smul_eq_mul,
      Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, Subgroup.coe_mul,
      InvMemClass.coe_inv, mul_inv_cancel_left, u, Φ]
    erw [periodic]
    ring!
  have k {y} (r : S.IsRapid y) g := show ‖u y g‖ₑ ≤ .ofReal _ by
    grw [← ofReal_norm, norm_smul, hB, mul_left_comm, (r _).choose_spec]
  have l {c} (_ : c ≠ ⊤) : ∫⁻ g, c * ‖d g.2 g.1‖ₑ ∂S.quotMeasure.prod S.quotMeasure < ⊤ := by
    grw [le_opENorm₂, le_opENorm, le_opENorm, k hy.2, k hy'.2, lintegral_const]; finiteness
  have P := (measurePreserving_prod_inv_mul S.quotMeasure _).comp (.comp (.prod (.id _)
    measurePreserving_orbitMeasure) (measurePreserving_prodAssoc _ S.quotMeasure _))
  have J : Integrable Φ _ := ⟨Continuous.aestronglyMeasurable (by fun_prop),
    (l (tsum_eNorm_ne_top_iff_summable_norm.2
    (V.comp_injective graphSplitting_lagrangian_injective))).trans_le' (by
    grw [← P.lintegral_comp (by fun_prop), lintegral_prod_le]; gcongr
    · grw [lintegral_count, ← (ε ..).tsum_eq, ← ENNReal.tsum_mul_right, ← le_opENorm]
      focus
        simp_rw [e]
        rfl
)⟩
  simp_rw [petersson, lift, ← integral_const_mul (dataInner _ f' _), ← integral_conj,
    ← integral_prod_mul]
  use J.integral_prod_right; erw [← integral_prod_symm _ J, ← (P.fubini J).2,
    ← integral_integral_swap ⟨by fun_prop, (l o).trans_le' (by
    simp_rw [← lintegral_mul_const _ i]; grw [lintegral_prod_le, ← H _ 0]; simp [q])⟩]
  simp_rw [← q, integral_count_eq_tsum, ← integral_const_mul, W]
  congr!; rw [← (ε ..).tsum_eq, ← graphSplitting_lagrangian_injective.tsum_eq fun L ↦ by
    simpa [d, u, -doubleDatum] using fun _ _ ↦ exists_graph_eq_of_zeroTerm_ne_zero hf L,
    funext (e _ _)]; rfl

omit [WeilData E] in
lemma isOpen_localLevel A : IsOpen {g : G E s | g.2 ∈ localLevel n A} :=
    (Subgroup.isOpen_mono (by simp_all [LE.le]) isOpen_Kf).preimage_of_continuous

/-- The integral of Φ over the points of the adelic unitary group G whose finite part is
integral at every place of A. -/
def partialIntegral A (Φ : G E s → ℂ) := ∫ g in {g | g.2 ∈ localLevel n A}, Φ g

private lemma dataInner_omega_supportedOn {ι : Type} [Fintype ι] {sign : ι → ℤˣ}
    (D : Space E ι sign) {A : Set (FinPlace E)} {f φ : 𝒮 D} {k : Gf E ι}
    (hf : D.projOn A f = f) (hφ : D.projOn A φ = φ) (hk : k ∈ supportedOn ι A) :
    D.dataInner f (D.ω (1, k) φ) = (finMultiplier k⁻¹)⁻¹ * D.dataInner f φ := by
  calc
    _ = D.dataInner (D.projOn A f) (D.ω (1, k) φ) :=
      congrArg (fun a ↦ D.dataInner a (D.ω (1, k) φ)) hf.symm
    _ = D.dataInner f (D.projOn A (D.ω (1, k) φ)) :=
      D.dataInner_projOn (S := A) f (D.ω (1, k) φ)
    _ = _ := by rw [projOn_ω D hk hφ, map_smul, smul_eq_mul]

private lemma pairChar_mul_inverse_multiplier (b : AutChar E) (u : Gf E n) :
    let p : G E s × G E t := ((1, u), 1)
    let k := (G.onHom p).2
    (pairChar 1 b p : ℂ) * (finMultiplier k⁻¹)⁻¹ = vacuumCoeff (card m) b u := by
  dsimp only
  simp only [pairChar_apply, OneMemClass.coe_one, map_one, Circle.coe_one, one_mul,
    finMultiplier_inv, finMultiplier_onHom_left, map_pow, RingHomCompTriple.comp_apply,
    RingHom.id_apply, vacuumCoeff, detFin, _root_.mul_inv_rev, fieldEq]
  ac_rfl

private lemma dataInner_pairWeil_supportedOn {A b f φ} (hf : projOn (S.hom T) A f = f)
    (hφ : projOn (S.hom T) A φ = φ) (u : supportedOn n A) :
    dataInner _ f (pairWeil S T 1 b ((1, u.val), 1) φ) =
      vacuumCoeff (card m) b u.val * dataInner _ f φ := by
  let D := S.hom T
  let p : G E s × G E t := ((1, u.val), 1)
  let k := (G.onHom p).2
  let scalar : ℂ := pairChar 1 b p
  have pureFinite : G.onHom p = (1, k) := G.onHom_fin u.val 1
  have supported : k ∈ supportedOn (m × n) A := by
    exact G.onHom_mem_supportedOn (p := p) u.property (show (1 : Gf E m) ∈ supportedOn m A
        from one_mem _)
  have action : pairWeil S T 1 b p φ = scalar • D.ω (1, k) φ := by
    rw [pairWeil_apply, pureFinite]
  have coefficient : scalar * (finMultiplier k⁻¹)⁻¹ = vacuumCoeff (card m) b u.val :=
    pairChar_mul_inverse_multiplier (s := s) (t := t) b u.val
  change D.dataInner f (pairWeil S T 1 b p φ) = _
  rw [action, map_smul, smul_eq_mul, dataInner_omega_supportedOn D hf hφ supported,
    ← mul_assoc, coefficient]

private lemma weilMatrixCoeff_supportedOn_mul {A b f} (hf : projOn (S.hom T) A f = f)
    (u : supportedOn n A) (g : G E s) (hg : g.2 ∈ localLevel n A) :
    weilMatrixCoeff b f f (((1, u.val) : G E s) * g) =
      vacuumCoeff (card m) b u.val * weilMatrixCoeff b f f g := by
  have integralAt (w : FinPlace E) (hw : w ∈ A) :
      (G.onHom (g, (1 : G E t))).2.atPlace w ∈ Kw (m × n) w :=
    G.onHom_atPlace_mem (mem_localLevel.1 hg w hw) (by simp)
  have projection := projOn_pairWeil (a := 1) (b := b) hf (g, (1 : G E t)) integralAt
  change dataInner _ f (pairWeil S T 1 b (((1, u.val) : G E s) * g, 1) f) = _
  erw [← Prod.mk_one_mul_mk_one, map_mul]
  exact dataInner_pairWeil_supportedOn (S := S) (T := T) hf projection u

/-- Let f be vacuum at A, Φ_c(g) = ⟨f, ω(g)f⟩c(g) integrable, G_A integral at B, K_D = K_A ∩
K_B, the t_γ ∈ G_A representing G_f/K_A. Then ∑ ρ(t_γ)∫_D Φ_{c(t_γ ·)} sums to ∫_B Φ_c, with
ρ = `vacuumCoeff`, ∫_B = `partialIntegral` B. -/
lemma hasSum_partialIntegral_coset B {D A ι b f c} (t : ι → supportedOn n A) (hf :
  projOn (S.hom T) A f = f) (hΦ : Integrable (weilMatrixCoeff b f * c)) (o : supportedOn n A ≤
  localLevel n B) (e : localLevel n D = localLevel n A ⊓ localLevel n B) (ht : ∀ g, ∃! γ, (t
  γ).val⁻¹ * g ∈ localLevel n A) : HasSum (fun γ ↦ vacuumCoeff (card m) b (t γ).val *
  partialIntegral D
  (weilMatrixCoeff b f * (c <| (t γ).val * ·))) (partialIntegral B (weilMatrixCoeff b f * c)) := by
  let region : Set (G E s) := {g | g.2 ∈ localLevel n D}
  let coset (γ : ι) : Set (G E s) := (fun (g : G E s) ↦ (1, (t γ).val) * g) '' region
  have openRegion : IsOpen region := isOpen_localLevel (s := s) D
  have openCoset γ : IsOpen (coset γ) := isOpenMap_mul_left (1, (t γ).val) _ openRegion
  have membership (γ : ι) (g : G E s) :
      g ∈ coset γ ↔ (t γ).val⁻¹ * g.2 ∈ localLevel n D := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (t γ).val⁻¹ * ((t γ).val * x.2) ∈ localLevel n D
      simpa only [inv_mul_cancel_left] using (show x.2 ∈ localLevel n D from hx)
    · intro h
      refine ⟨((1, (t γ).val) : G E s)⁻¹ * g, h, ?_⟩
      exact mul_inv_cancel_left ..
  have disjoint : Pairwise (fun i j ↦ Disjoint (coset i) (coset j)) := by
    intro i j ne
    refine Set.disjoint_left.2 fun g hi hj ↦ ne ?_
    have left := (membership i g).1 hi
    have right := (membership j g).1 hj
    rw [e] at left right
    exact (ht g.2).unique left.1 right.1
  have cover : (⋃ γ, coset γ) = {g | g.2 ∈ localLevel n B} := by
    ext g
    simp only [Set.mem_iUnion, membership, e, Subgroup.mem_inf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, _, h⟩
      exact (mul_mem_cancel_left (inv_mem (o (t γ).property))).1 h
    · intro h
      obtain ⟨γ, hγ⟩ := (ht g.2).exists
      exact ⟨γ, hγ, mul_mem (inv_mem (o (t γ).property)) h⟩
  have := Pairwise.countable_of_isOpen_disjoint disjoint openCoset fun γ ↦
    ⟨_, 1, (show (1 : Gf E n) ∈ localLevel n D from one_mem _), rfl⟩
  have sum := hasSum_integral_iUnion (fun γ ↦ (openCoset γ).measurableSet) disjoint
    (hΦ.integrableOn (s := ⋃ γ, coset γ))
  rw [cover] at sum
  refine sum.congr_fun fun γ ↦ ?_
  unfold coset partialIntegral
  rw [(measurePreserving_mul_left ..).setIntegral_image_emb (measurableEmbedding_mulLeft _),
    ← integral_const_mul, ← setIntegral_congr_fun openRegion.measurableSet fun g k ↦ ?_]
  simp only [Pi.mul_apply]
  have hg : g.2 ∈ localLevel n A := by
    change g.2 ∈ localLevel n D at k
    rw [e] at k
    exact k.1
  rw [weilMatrixCoeff_supportedOn_mul hf (t γ) g hg]
  ring

omit [WeilData E] in
/-- For Φ integrable, the integral of Φ over the points integral at the places of R outside B
tends, as the finite set R exhausts the places, to its integral over the points integral at
all places outside B. -/
lemma tendsto_partialIntegral B {Φ : G E s → ℂ} (hΦ : Integrable Φ) : Tendsto (fun R :
  Finset (FinPlace E) ↦ partialIntegral (R \ B) Φ) atTop (nhds (partialIntegral Bᶜ Φ)) :=
  (tendsto_setIntegral_of_antitone (fun _ ↦ (isOpen_localLevel _).measurableSet) (fun _ ↦ by aesop)
  ⟨∅, by simpa⟩).trans_eq (by congr with; simpa using ⟨(· {·} _ (by simp)), by tauto⟩)

/-- If 2n ≤ m, there is an m×n matrix x over Ô with xᴴx = 0 (an integral isotropic frame), some
n of whose rows form the identity matrix. -/
lemma exists_integral_isotropic_frame (h : 2 * card n ≤ card m) : ∃ x : Matrix m n _,
  (∀ i j, x i j ∈ Ô E) ∧ xᴴ * x = 0 ∧ ∃ u : n ↪ m, ∀ i, x (u i) = Pi.single i 1 := by
  have ⟨ι⟩ := @Function.Embedding.nonempty_of_card_le (n ⊕ n) m _ _ (by simp; lia)
  use inclMatrix _ (ι ∘ .inl) + (inclMatrix _ (ι ∘ .inr)).map (Weil.normNegOne.val.val * ·), ?_, ?_,
    .trans .inl ι <;> simp [inclMatrix, entrywise, apply_ite star, ite_add_ite, funext_iff, eq_comm]

/-- Let rk T > 2 rk S, and let f be a vacuum above the finite set A (fixed by
`Space.projOn`). There is f' with ⟨f', ω(g,1)f⟩ = ⟨f, ω(g,1)f⟩ for g integral at A, and
0 for other g. -/
lemma exists_dual_datum (h : 2 * card n < card m) {f A} (hf : projOn (S.hom T) A f = f) (hA :
  A.Finite) : ∃ f', ∀ g,
  weilMatrixCoeff b f f' g = if g.2 ∈ localLevel n A then weilMatrixCoeff b f f g else 0 := by
  obtain ⟨⟨x, hx, _, u, hu⟩, N, _, hN⟩ := exists_integral_isotropic_frame (E := E) h.le,
    @exists_forall_mul_mem_Ô E _ _ _ hA.cj (singleAdele ·.val (uniformizer _).val⁻¹ * (j⁻¹ : E))
  let z := idem A.conjClosure * (j / N : E)
  let κ := G.onHom (s := s) (s' := t) (1, 1, U.of (by simp) (1 + z • x * xᴴ) (by
    simp [z, ← xᴴ.mul_assoc, neg_div, *]))
  have V p q y (h : (p⁻¹ * q : G ..).2.val.val *ᵥ y ∈ _) := by
    simpa [*] using congr(ω _ p $(finHeisOp_projOn _ (S := A) h f))
  use finHeisOp _ (idem A.conjClosure • ∑ k, Pi.single (u k,
    k) 1) (ω _ κ (finMultiplier κ.2⁻¹ • f)), inv_surjective.forall.2 fun g ↦ ?_; split_ifs with c
  · unfold κ; erw [G.onHom_fin]
    rw [weilMatrixCoeff, ← projOn_pairWeil hf _, ← finHeisOp_projOn, dataInner_finHeisOp,
      ← dataInner_projOn, projOn_ω] <;>
      simp +contextual [atPlace, *, z, finMultiplier_ne_zero, Units.ext_iff, ← ext_iff, apply_ite]
  suffices vanishing : (S.hom T).dataInner
      (finHeisOp _ (idem A.conjClosure • ∑ k, Pi.single (u k, k) 1) (ω _ κ f))
      (ω _ (G.onHom (g⁻¹, 1)) f) = 0 by
    simpa [weilMatrixCoeff, pairWeil, finMultiplier_ne_zero] using vanishing
  contrapose c
  have K w (_ : w ∈ A.conjClosure) i k : v (g.2.val i k w) ≤ 1 := (@Finite.exists_max _ _ _ ⟨k⟩ _
    (v <| g.2.val i · w)).elim fun l hp ↦ (hp k).trans (_root_.not_lt.1 fun o ↦
    have Z : 1 < v (z w) := by simpa [z, ← map_natCast (algebraMap E (𝔸f E)), -map_natCast, field,
      ← WithZero.lt_mul_exp_iff_le, *] using mem_Ô.1 (hN ⟨w, ‹_›⟩) w
    have ⟨μ, hμ⟩ := w.valuedAdicCompletion_surjective E (v (z w) ⊔ v (g.2.val i l w))
    let σ := singleAdele w μ⁻¹
    have I y : y * σ ∈ Ô E ↔ v (y w) ≤ v μ := by
      rw [mem_Ô, ← and_forall_ne w]; aesop (add simp field)
    mt (forall_psi₀_mul_eq_one_iff (idem A.conjClosure * idem A.conjClosure * z * g.2.val i l *
    σ)).1
      (by simp [↓I, *, o.pos, Z.pos]) fun d hd ↦ star_inj.1 (mul_right_cancel₀ c (by
    nth_rw 2 [← dataInner_finHeisOp _
      (idem A.conjClosure • (κ * G.onHom (g⁻¹, 1)).2 *ᵥ Pi.single (u l, i) (d * σ))]
    have frame (j : n) : (x * xᴴ) (u j) (u l) = if j = l then 1 else 0 := by
      by_cases eq : j = l <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hu,
        Pi.single_apply, eq, eq_comm (a := l)]
    have phase : (starRingEnd ℂ) ((psi₀ E)
        (d * (idem A.conjClosure * (idem A.conjClosure * (g.2.val.val i l * (z * σ)))))) =
        (starRingEnd ℂ) ((psi₀ E) (d * (idem A.conjClosure * (idem A.conjClosure *
          ((∑ j, (x * xᴴ) (u j) (u l) * (z * g.2.val.val i j)) * σ))))) := by
      simp [frame, mul_assoc, mul_left_comm z]
    have integral (a : m) : (if a = u l then d * σ else 0) +
        d * ((x * xᴴ) a (u l) * (z * σ)) ∈ Ô E := by
      have hσ : σ ∈ Ô E := by
        rw [← one_mul σ, I, hμ, finAdele_one_apply, map_one]
        exact Z.le.trans (le_max_left ..)
      have hzσ : z * σ ∈ Ô E := (I z).2 (by rw [hμ]; exact le_max_left ..)
      exact add_mem (ite_mem.mpr ⟨fun _ ↦ mul_mem hd hσ, fun _ ↦ zero_mem _⟩)
        (mul_mem hd (mul_mem (by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          exact sum_mem fun k _ ↦ mul_mem (hx _ _) (star_mem_Ô (hx _ _))) hzσ))
    rw [V, finHeisOp_comm, V] <;> simp (maxDischargeDepth := 4) [κ, ← map_inv, ← map_mul,
      G.onHom_snd, psi₀_eq_one_of_mem, sum_dotProduct, (psi₀ E).map_add_eq_mul, mul_left_comm _ d,
      mul_mem, mul_left_comm z, mul_comm σ, *])))
  exact fun w h ↦ mem_intGL.2 ⟨by rw [atPlace_star (star_star w)]; simp [atPlace, *], by tauto⟩

attribute [local simp] G.mat_scalarFin Modulus.disjoint_places_star dataInner_name coe_divStar
  matToVec

variable {E n m : Type} [Field E] [CMType E] [Fintype n] [Fintype m]
  {s t : _} [WeilData E] (𝔪 : Modulus E) (S : Space E n s) (T : Space E m t)

/-- The scalar matrix ū / u in the finite adelic unitary group of rank n, where u is α times the
chosen idele generating 𝔪. -/
def Modulus.flipScalar (n := Unit) [Fintype n] := scalarFin n (divStar (star (𝔪.generator * α)))

attribute [-simp] boxIndicator_apply

private lemma flipTranslatedVacuum (V : Space E m (-t)) (a b : AutChar E)
    (w : n × m → Ô E) :
    let k := scalarFin m (divStar (star 𝔪.generator))
    let dSource := detOn 𝔪.places k.val
    let dTarget := detOn 𝔪.places (1 : Gf E n).val
    ((a.spaceChar (card m)).val dTarget / (b.spaceChar (card n)).val dSource *
      (√(ideleAbs dSource) : ℂ) ^ card n / (√(ideleAbs dTarget) : ℂ) ^ card m : ℂ) •
      (V.hom S).name 𝔪.places (𝔪.liftFn (Pi.single (𝔪.reduction ∘ w) 1)) (V.hom S).vacElem =
    pairWeil V S a b ((1, k), 1)
      ((V.hom S).name 𝔪.places
        (fun x ↦ boxIndicator _ 𝔪.places (x + -𝔪.generator⁻¹.val • (↑) ∘ w))
        (V.hom S).vacElem) := by
  dsimp only
  let k := scalarFin m (divStar (star 𝔪.generator))
  let Φ (x : n × m → 𝔸f E) := boxIndicator _ 𝔪.places (x + -𝔪.generator⁻¹.val • (↑) ∘ w)
  have supported : k ∈ supportedOn m 𝔪.places := by
    simp only [scalarFin, codRestrict_apply, MonoidHom.coe_comp, Function.comp_apply,
      mem_supportedOn, atPlace, subtype_apply, Units.ext_iff, GeneralLinearGroup.val_map_apply,
      GeneralLinearGroup.coe_scalar, Unitary.val_toUnits_apply, coe_divStar, Units.coe_star,
      Units.coe_star_inv, star_star, map_mul, scalar_apply, diagonal_mul_diagonal, map_zero,
      diagonal_map, evalAt_apply, finAdele_star_apply, map_units_inv, Units.val_one,
      one_classical, diagonal_eq_one, k]
    intro w hw hstar
    funext index
    simp [𝔪.generator_spec.2.1 w hw, 𝔪.generator_spec.2.1 (star w) hstar]
  have equality : 𝔪.liftFn (Pi.single (𝔪.reduction ∘ w) 1) =
      fun x ↦ Φ (matToVec ((1 : Gf E n)⁻¹.val.val * vecToMat x * k.val.val)) := by
    rw [𝔪.liftFn_single w]
    ext
    simp only [boxIndicator, mem_integralBox, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mem_Ô,
      finAdele_mul_apply, idem_apply, finAdele_sub_apply, ite_mul, one_mul, zero_mul, Prod.forall,
      neg_smul, Pi.add_apply, Pi.neg_apply, Function.comp_apply, mul_add, mul_neg,
      finAdele_add_apply, finAdele_neg_apply, inv_one, OneMemClass.coe_one, Units.val_one,
      one_classical, vecToMat, Matrix.one_mul, scalarFin, codRestrict_apply, MonoidHom.coe_comp,
      GeneralLinearGroup.coe_scalar, Unitary.val_toUnits_apply, coe_divStar, Units.coe_star,
      Units.coe_star_inv, star_star, scalar_apply, matToVec, mul_diagonal, of_apply,
      finAdele_star_apply, Φ, k]
    congr! 6
    grind [Modulus.generator_spec, Modulus.disjoint_places_star]
  have action := pairWeil_name_on (a := a) (b := b) (S := V) (T := S) (Ψ := Φ)
    𝔪.disjoint_places_star supported (one_mem _) (V.hom S).vacElem
  rw [equality]
  exact action.symm

private lemma flipTranslatedVacuum_mass (source : Space E n s)
    (V : Space E m (-t)) (a b : AutChar E)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ((√(ideleAbs (detOn 𝔪.places (scalarFin m (divStar (star 𝔪.generator))).val)) ^ card n)⁻¹ *
      ‖z‖⁻¹) ^ 2 * (card 𝔪.ResRing : ℝ) ^ (card m * card n) = 1 := by
  have equality := flipTranslatedVacuum 𝔪 source V a b 0
  simpa [Modulus.localInner_liftFn, name_boxIndicator, field, mul_comm, hz] using
    congr(‖dataInner _ $equality $equality‖⁻¹)

/-- Let c ∈ Ô, ccBar = −1, T of rank m, V of opposite signs with point (1,c) times that of T, n = rk
S. Then θ^{V,S}_{a,b}[D,P](g,h) = C θ^{S,T}_{b⁻¹υⁿ,a⁻¹υᵐ}[D̂,P′](h,gu), |C|² = N𝔪^(−nm), C
independent of D, P, g, h; D̂(ρ) = ∑_v D(v)ψ_𝔪(−cBar tr ρv), P′ = `flipPoly` of P,
u = `Modulus.flipScalar`. -/
lemma Modulus.exists_modKernel_flip (c : (Ô E)ˣ) (hc : star c.val.val * c = -1) V
  (hl : ((1, c) : 𝔸 E) • T.x.val = V.x) a b : ∃ C, ‖C‖ ^ 2 * card 𝔪.ResRing ^ (card m * card n) =
      1 ∧
    ∀ D P g h, modKernel V S a b 𝔪 D P (.neg g) h = C * modKernel S T (b⁻¹ * upsilonU1 ^ card n)
  (a⁻¹ * upsilonU1 ^ card m) 𝔪 (matrixFourier (𝔪.primAddChar.mulShift (𝔪.reduction (-star c))) D)
  (flipPoly t s P) h (g * (1, 𝔪.flipScalar m)) := by
  have H := flipTranslatedVacuum 𝔪 S V a b
  choose z hz hF using exists_pairTheta_flip (c := -c) (by simpa) (by simp) V S T (1, scalarFin _
    (divStar (star α))) (by simp [← hl, val_flipIdele, smul_smul, Prod.star_def]; grind) b
  let dSource := detOn 𝔪.places (scalarFin m (divStar (star 𝔪.generator))).val
  let dTarget := detOn 𝔪.places (1 : Gf E n).val
  let amplitude : ℂ := (a.spaceChar (card m)).val dTarget / (b.spaceChar (card n)).val dSource *
    (√(ideleAbs dSource) : ℂ) ^ card n / (√(ideleAbs dTarget) : ℂ) ^ card m
  have normalization : ‖(z * amplitude)⁻¹‖ ^ 2 * card 𝔪.ResRing ^ (card m * card n) = 1 := by
    simpa [amplitude, dSource, dTarget] using flipTranslatedVacuum_mass 𝔪 S V a b z hz
  refine ⟨(z * amplitude)⁻¹, normalization, fun D P g h ↦ ?_⟩
  have pointwise (v : Matrix n m 𝔪.ResRing) :
      z • amplitude • modKernelBilin V S a b 𝔪 (.neg g) h (Pi.single v 1) P =
      modKernelBilin S T (b⁻¹ * upsilonU1 ^ card n) (a⁻¹ * upsilonU1 ^ card m) 𝔪 h
        (g * (1, 𝔪.flipScalar m))
        (fun i ↦ 𝔪.primAddChar (-(𝔪.reduction (star ↑c) • (i * v).trace))) (flipPoly t s P) := by
    erw [← (𝔪.reduction_surjective.comp_left.comp_left v).choose_spec, modKernelBilin_apply,
      modKernel, modDatum, Pi.single_comp_equiv (.curry ..), smul_eq_mul, ← map_smul, ← map_smul,
      ← map_smul, H, ← isSchwartzBruhat_boxIndicator.schrodingerAct_idem,
      name_schrodingerAct_boxIndicator, ← pairWeil_integrated_fin, ← pairTheta, ← pairTheta_mul,
      ← hF, projOn_vacElem, map_integrated,
      ← (apply_finVec (flipCoords ..) _).trans (congrArg _ ?_), map_ϱ, map_vacElem,
      ← projOn_vacElem, ← 𝔪.name_char_eq_translate_projOn _
      (-star c.val • matToVec _ ∘ .swap), realMap_flipCoords_polyVector]
    · congr with x
      · simp [dotProduct, sum_prod_type, mul_left_comm (x _), ← Finset.mul_sum]
        rfl
      · simp
      · simp
    all_goals simp only [mul_one, Units.val_neg, NegMemClass.coe_neg, star_neg,
      mul_neg, neg_mul, hc, neg_neg, flipCoords, starCoordEquiv, Function.comp_apply,
      Equiv.prodComm_apply, star_mul', Equiv.prodComm_symm, Equiv.coe_prodComm, Units.coe_map,
      MonoidHom.coe_ofClass, eq_intCast, Equiv.prodCongr_apply, Equiv.Perm.coe_one, RCLike.star_def,
      Units.val_inv_eq_inv_val, star_inv₀, star_intCast, Equiv.prodCongr_symm, Units.map_neg,
      Subring.subtype_apply, inv_neg, Units.coe_map_inv, neg_smul, smul_smul, star_smul,
      ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.smul_apply, Pi.star_apply,
      Pi.neg_apply, matToVec, Prod.swap_swap, smul_eq_mul, Subring.coe_mul, coe_star_Ô, star_star,
      mul_assoc, smul_neg, funext_iff, Prod.forall, G.mat_mul, G.mat_scalarFin, coe_divStar,
      Units.coe_star, Units.coe_star_inv, G.mat_neg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      one_mul, Prod.mk_mul_mk, disjoint_places_star]
    all_goals first
      | solve
        | unfold Modulus.flipScalar
          rw [G.mat_scalarFin]
          simp only [Matrix.mul_smul, Matrix.mul_one]
          congr 1
          ext <;> simp [coe_divStar, mul_assoc, mul_left_comm]
      | solve
        | have idempotent : idem 𝔪.places.conjClosure * idem 𝔪.places = idem 𝔪.places := by
            rw [idem_conjClosure_eq_add_star 𝔪.disjoint_places_star, add_mul, idem_mul_self,
              mul_comm (star (idem 𝔪.places)), idem_mul_star 𝔪.disjoint_places_star, add_zero]
          intro i j
          rw [← mul_assoc (idem 𝔪.places.conjClosure), idempotent]
          let term : 𝔸f E := (𝔪.reduction_surjective.comp_left.comp_left v).choose i j
          change (c : 𝔸f E) * (idem 𝔪.places * (𝔪.generator⁻¹.val * (star (c : 𝔸f E) * term))) =
            -(idem 𝔪.places * (𝔪.generator⁻¹.val * term))
          calc
            _ = (star (c : 𝔸f E) * c) * (idem 𝔪.places * (𝔪.generator⁻¹.val * term)) := by ring
            _ = _ := by rw [hc, neg_one_mul]
  have nonzero : z * amplitude ≠ 0 := by
    intro zero
    simp [zero] at normalization
  nth_rw 1 [eq_inv_mul_iff_mul_eq₀ nonzero, pi_eq_sum_univ' D]
  simpa [matrixFourier.eq_unfold, ← modKernelBilin_apply, Finset.smul_sum, ← smul_eq_mul,
    ← Pi.smul_def, ← Finset.sum_fn, smul_comm _ (D _)] using
    Finset.sum_congr rfl (fun v _ ↦ congrArg (D v • ·) (pointwise v))

/-- Reversal of a pair: the conjugate of θ^{S,T}_{a,b}[D,P](g,h) is c
θ^{T,S}_{b,a}[D′,P′](h,gu), D′ the Fourier transform of DBar for `Modulus.primAddChar`, P′ the
signed transpose `flipPoly` of PBar, u = `Modulus.flipScalar`, |c|² = N𝔪^(−nm), c independent of D,
P, g, h. -/
lemma exists_conj_modKernel_eq_swap a b : ∃ c, ‖c‖ ^ 2 * card 𝔪.ResRing ^ (card n * card m) = 1 ∧
  ∀ D P g h, conj (modKernel S T a b 𝔪 D P g h) = c * modKernel T S b a 𝔪 (matrixFourier
  𝔪.primAddChar (conj <| D ·)) (flipPoly s t (P.map conj)) h (g * 𝔪.flipScalar n) := by
  obtain ⟨⟨c, _, K⟩, C, _, H⟩ := exists_modKernel_neg_left S T,
    𝔪.exists_modKernel_flip T S _ star_normNegOne_mul_self S.neg rfl ..
  refine ⟨c * C, by simp [*], fun D P g h ↦ ?_⟩
  have transform :
      matrixFourier (𝔪.primAddChar.mulShift (𝔪.reduction (-(star normNegOne : (Ô E)ˣ))))
        (fun w ↦ conj (D (𝔪.normNegOne⁻¹ • w))) =
      matrixFourier 𝔪.primAddChar fun w ↦ conj (D w) := by
    ext ρ
    apply sum_equiv (MulAction.toPerm 𝔪.normNegOne⁻¹)
    simp only [Units.coe_star, AddChar.mulShift_apply, MulAction.toPerm_apply, Matrix.mul_smul,
      trace_smul, mul_eq_mul_left_iff, map_eq_zero]
    exact fun w ↦ Or.inl rfl
  rw [K, H, transform, mul_assoc]
  simp

/-- For a sign u, S of rank n, k finite, there are an additive character ψ of O_E/𝔪 and c, |c|²
= N𝔪^(−n), with θ^{⟨−u⟩,S}_{1,b}[D,P](k,h) = c·θ^{S,⟨u⟩}_{a′,υ}[D̂,P′](h,k𝐮) for all P, D,
h; D̂ the ψ-Fourier transform, P′ = `flipPoly` P, 𝐮 = `Modulus.flipScalar`. -/
lemma exists_modKernel_flip_line u 𝔪 b a' k : ∃ ψ, ∃ c : ℂˣ, ‖c.val‖ ^ 2 * card (n → 𝔪.ResRing) =
    1 ∧
  ∀ P D h, modKernel (signedSpace E fun _ ↦ -u) S 1 b 𝔪 D P (1, k) h = c
  * modKernel S (signedSpace E fun _ ↦ u) a' upsilonU1 𝔪 (matrixFourier ψ D) (flipPoly (fun _ ↦
  u) s P) h (1, k * 𝔪.flipScalar) := by refine ⟨_, (𝔪.exists_modKernel_flip S _
  (normNegOne ^ u.val) ?_ _ ?_ ..).elim fun _ H ↦ ⟨.mk0 _ (fun _ ↦ by simp_all) *
  Circle.toUnits ((b⁻¹ * upsilonU1 ^ card n / a').val (G.det (1, k * 𝔪.flipScalar))),
  .trans ?_ H.1, by
  intros; erw [H.2 _ _ (1, k)]; rw [← mul_div_cancel a' (_ * _),
  mul_comm 1⁻¹, modKernel_twist]; simp [field]⟩⟩ <;> fin_cases u <;>
  simp [signedSpace, ← Matrix.ext_iff, normNegOneIdele, normNegOne_inv, mul_comm normNegOne.val.val]

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [Fintype n'] (l : InfinitePlace E → _) (s : n → _) {s'}

/-- The pair formed by the kernels `typeKernel` of the parameter l (at false) and of −l (at
true). -/
def kernelPair d := typeKernel (negIf d l) s

variable {l l' s} (S : Space E n s) (T : Space E n' s') (a : ∀ n [Fintype n], AutChar E) {𝔪 :
  _} (P Ψ)

/-- The theta lift of forms of type e on S to type e′ on T, with characters a(n), a(n′) and
datum the polynomial P at infinity, Ψ modulo 𝔪. -/
abbrev modLift e e' :=
  formLift (pairThetaKer S T (a n) (a n')) e e' (modDatum S T 𝔪 Ψ (polyVector _ P))

/-- The descent: the theta lift of forms of type e′ on T to forms of type e on S, for the same
kernel and datum as `modLift`. -/
abbrev modDescent e' e :=
  formLift (pairThetaKer S T (a n) (a n')).swap e' e (modDatum S T 𝔪 Ψ (polyVector _ P))

variable {S T P Ψ} {I : Type*} (a : I → ∀ n [Fintype n], AutChar E) (k : Bool → GInf E s → ℂ)
  (k' : Bool → GInf E s' → ℂ)

/-- Let k, k' be integral finite points of the two unitary groups and x = k'⁻¹yk modulo 𝔪. Then
(k, k') sends the datum v ⊗ 1_x ⊗ vac to a(det k') b(det k)⁻¹ times the datum v ⊗ 1_y ⊗ vac. -/
lemma pairWeil_modDatum_single {a b x y v} k k' (h : x =
  (𝔪.reductionK₀ k')⁻¹.val * y * (𝔪.reductionK₀ k).val := by simp; rfl) :
  let g := ((1, k.val), 1, k'.val); pairWeil S T a b g (modDatum S T 𝔪 (Pi.single x 1) v) =
  pairChar a b g • modDatum S T 𝔪 (Pi.single y 1) v := by simp [pairWeil_modDatum_Kf, h, funext
  (Pi.single_apply _ _), Matrix.mul_left_inj_of_invertible, Matrix.mul_right_inj_of_invertible]

/-- The two functions k(false), k(true) on G_∞ are complex conjugates of each other, and each
satisfies `IsCuspKernel` of order 0. -/
def IsConjKernelPair := ∀ d, IsCuspKernel 0 (k d) ∧ k (!d) = star (k d)

/-- k, k′ are conjugate cuspidal pairs; a(i, n), a(i, n′) have weights γ, γ′ free of i and equal
tame parts; (k d, k′ d, v_Φ) is a `IsEdge` for `realPairWeil`. -/
def IsEdgeFamily d Φ := IsConjKernelPair k ∧ IsConjKernelPair k' ∧ ∃ γ γ', ∃ ψ : I → _,
  (∀ i, (a i n).HasWeight γ (ψ i)) ∧
  (∀ i, (a i n').HasWeight γ' (ψ i)) ∧ IsEdge (realPairWeil γ γ') (k d) (k' d) (polyVector _ Φ)

omit [WeilData E] in
lemma isConjKernelPair_kernelPair {d} [Nonempty n] (h : ∀ w,
  (toHCParam s (negIf d l w)).HasLargeGap 0) : IsConjKernelPair (kernelPair l s) := by
  have := (h · |>.neg)
  cases d <;> simp_all [IsConjKernelPair, kernelPair, typeKernel, isCuspKernel_typeKernel,
    funext_iff] <;> simp [← conj_dsKernel_neg (h _)]

lemma isEdgeFamily_of_paramsCorrespond [Nonempty n] [Nonempty n'] {γ : ∀ n [Fintype n], _} {ψ : _ →
  _} d [H : ∀ i n [Fintype n], (a i n).HasWeight (γ n) (ψ i)] (h : ParamsCorrespond (γ n) (γ n')
  (negIf d l) (negIf d l') s s') : IsEdgeFamily a (kernelPair l s) (kernelPair l' s') d
  (jointHarmonic (γ n) (γ n') (negIf d l) (negIf d l') s s') := ⟨isConjKernelPair_kernelPair
  (by simpa using h · |>.swap.hasLargeGap.neg), isConjKernelPair_kernelPair (h · |>.hasLargeGap), _,
  _, _, (H · _), (H · _), h.isEdge_jointHarmonic⟩

variable {a k k' d} (h : IsEdgeFamily a k k' d P) {i}

omit [WeilData E] in
lemma IsConjKernelPair.form_mem_rapidFunctions (h : IsConjKernelPair k) (y : S.Form (k d)) :
  ↑y ∈ S.rapidFunctions := y.property.mem_rapidFunctions (h _).1

include h

/-- Along an edge, the datum with real part v_P and any finite part Ψ mod 𝔪 lifts forms of type
k d on S to forms of type k′ d on T, and descends forms of the conjugate types from T to S
(`IsArrow`). -/
lemma IsEdgeFamily.isArrow_modDatum : let K := pairThetaKer S T (a i n) (a i
    n'); let φ := modDatum S T 𝔪 Ψ (polyVector _ P)
    IsArrow K (k d) (k' d) φ ∧ IsArrow K.swap (k' !d) (k !d) φ := have ⟨A, B, _, _, _, _, _, v⟩ := h
  by simp [A d, B d, modDatum, v.isArrow, name_mem_finitePart]

lemma IsEdgeFamily.exists_lift_eq_realConv Q : ∃ α : C_c(_, ℂ), ∀ i S T 𝔪 x y,
  lift (pairThetaKer S T (a i n) (a i n')) (modDatum S T 𝔪 x (polyVector _ Q)) y.val =
  realConv α (modLift S T (a i) P x (k d) (k' d) y) := have ⟨_, _, _, _, _, v⟩ := h.2.2
  (v.lift_isForm_and_eq_realConv _ ⟨Q,
    rfl⟩).imp (by introv m; simpa [h.isArrow_modDatum.1.coe_formLift] using!
    (m _ (pairWeil_integrated _ _ _ _) y.property).2)

/-- Along an edge with polynomial P, each polynomial Q has a constant κ, free of spaces and
finite data, such that the Petersson product on T of z with the conjugate of the Q-lift of yBar
is κ⟨descent of z with P, y⟩. -/
lemma IsEdgeFamily.petersson_descent_eq Q : ∃ κ, ∀ i S T 𝔪 x y z,
  T.petersson z.val (star (lift (pairThetaKer S T (a i n) (a i n')) (modDatum S T
  𝔪 x (polyVector _ Q)) (star y.val))) = κ * inner ℂ (modDescent S T (a i) P x (k' !d) (k !d) z)
  y :=
  (h.exists_lift_eq_realConv Q).imp' _ (by introv m; erw [m (y := conjForm _ y),
  h.isArrow_modDatum.2.inner_formLift_adjoint h.isArrow_modDatum.1,
  ← z.property.petersson_realConv_realConv (h.2.1 _).1 (Subtype.prop _) _ (star a).integrable,
  z.property.realConv_eq] <;>
  simp [Space.petersson, realConv, ← integral_conj, h.1 d, h.2.1 d,
      ↓(h.2.1 _).1.toIsIdempotentKernel.integrable]; rfl)

end

attribute [local simp↓] Modulus.disjoint_places_star Modulus.localInner_liftFn Space.dataInner_name

variable {E n m : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [Fintype m] {s t}
  [WeilData E] {S : Space E n s} (T : Space E m t) {w : FinPlace E}

/-- Suppose the signs of S agree or 𝔪 ≠ (1), b has trivial tame part off 𝔪, and F ≠ 0 on
matrices mod 𝔪 has Ly = 1 on its support, L fixed. Then F ⊗ vac is sharp for principal level
𝔪, at the places dividing 𝔪𝔪Bar. -/
lemma isSharp_modDatum b (hn : (∀ i j, s i = s j) ∨ Nonempty 𝔪.places) (L : Matrix n m 𝔪.ResRing)
  {F : Matrix m n _ → ℂ} (u : ∀ y, F y ≠ 0 → L * y = 1) {γ ψ} [hb : AutChar.HasWeight b γ ψ] (hψ :
  ∀ w ∉ 𝔪.places, ψ w = 1) (ne : star F ⬝ᵥ F ≠ 0) : IsSharp b 𝔪.places.conjClosure
  ((S.hom T).name 𝔪.places (𝔪.liftFn (F ∘ vecToMat)) (Space.vacElem _)) (𝔪.levelOfSubgroup ⊥)
  (star F ⬝ᵥ F / Fintype.card (m × n → 𝔪.ResRing) / Fintype.card (GL n 𝔪.ResRing)) := by
  erw [← comp_equiv_dotProduct_comp_equiv _ _ (.curry ..)] at *
  have q := isPrimitiveMatrix_of_liftFn_ne_zero Prod.mk fun _ ↦ (⟨L, u _ ·⟩)
  refine ⟨by simpa, Space.name_mem_finitePart .., by simp_all [Space.projOn_name_vacElem], fun g _ ↦
    ?_, by simp [Modulus.stdLevelIndex_levelOfSubgroup]; rfl, fun _ ↦ hn.imp_right fun ⟨w⟩ ↦ ⟨_, _,
    _, _, by simp, inferInstance, fun _ ↦ (q w.property ·|>.2.imp (by tauto)), Space.integrated_name
               ..⟩⟩
  by_cases k : g ∈ Kf E n
  · have reduction_one :
        g ∈ 𝔪.levelOfSubgroup (⊥ : Subgroup (GL n 𝔪.ResRing)) ⊓ Kf E n ↔
          𝔪.reductionK₀ ⟨g, k⟩ = 1 := by
      constructor
      · rintro ⟨⟨g', hg', e⟩, _⟩
        have e' : g' = ⟨g, k⟩ := Subtype.ext e
        subst g'
        exact Subgroup.mem_bot.mp hg'
      · intro equality
        exact ⟨⟨⟨g, k⟩, Subgroup.mem_bot.mpr equality, rfl⟩, k⟩
    erw [weilMatrixCoeff, ← modDatum_vacVector, pairWeil_modDatum_Kf _ _ _ _ _ ⟨g, k⟩ 1]
    rw [reduction_one]
    split_ifs with reduction
    · simp [hb.apply_det_eq_charOfTamePart hψ ⟨g, k⟩, reduction]
    · simp only [hb.apply_det_eq_charOfTamePart hψ ⟨g, k⟩, ↓modDatum_vacVector,
        OneMemClass.coe_one, detFin, Prod.mk_one_one, map_one, one_mul, Circle.coe_inv, inv_one,
        Units.val_one, one_classical, map_smul, ↓Modulus.disjoint_places_star,
        ↓Space.dataInner_name, ↓Modulus.localInner_liftFn, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ,
        Fintype.card_prod, Nat.cast_pow, Space.projOn_vacElem, Space.dataInner_vacElem_vacElem,
        mul_one, smul_eq_mul]
      have support : star (F ∘ vecToMat) ⬝ᵥ
          ((fun x ↦ F (x * (𝔪.reductionK₀ ⟨g, k⟩).val)) ∘ vecToMat) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        by_contra product
        have left := u (vecToMat x) (by
          intro zero
          exact product (by simp [Function.comp_apply, zero]))
        have right := u (vecToMat x * (𝔪.reductionK₀ ⟨g, k⟩).val) (by
          intro zero
          exact product (by simp [Function.comp_apply, zero]))
        rw [← Matrix.mul_assoc, left, Matrix.one_mul] at right
        exact reduction (Units.ext right)
      simp only [Matrix.one_mul, support, zero_div, mul_zero]
  · have outside : g ∉ 𝔪.levelOfSubgroup (⊥ : Subgroup (GL n 𝔪.ResRing)) ⊓ Kf E n :=
      fun mem ↦ k mem.2
    rw [ite_eq_right outside, weilMatrixCoeff, pairWeil_apply, (Space.omega_name ..).2,
      map_smul, Space.dataInner_name, localInner,
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero] <;> simp_intro .. [k]
    by_contra! c
    have o w h : IsPrimitiveMatrix _ (g.atPlace w).val :=
      (q h c.1).mul_iff.1 (Matrix.map_mul.subst (q h c.2 :))
    grind [mem_Kf_iff, Gf.atPlace_star_mem_iff, mem_localLevel, isPrimitiveMatrix_iff_mem_intGL]

/-- The sign −1 if w precedes wBar in a fixed well-ordering, else 1: so 1 if w = wBar, and one of
each sign on a split pair. -/
def realZetaCoeff (w : FinPlace E) : ℂ := ite (WellOrderingRel w (star w)) (-1) 1

omit [WeilData E] in
lemma realZetaCoeff_factor_mul (hw : w.IsSplit) x :
  (1 - realZetaCoeff (star w) * x) * (1 - realZetaCoeff w * x) = 1 - x ^ 2 := by
  grind [realZetaCoeff, star_star, trichotomous_of WellOrderingRel, @asymm _ WellOrderingRel]

private lemma geometric_split {x y : ℂ} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) :
    (1 - x * y) / ((1 - x) * (1 - y)) = (1 - x)⁻¹ + ((1 - y)⁻¹ - 1) := by
  field_simp
  ring

/-- Let ν have trivial tame part at w, wBar, and k > 1. Over some representatives, supported at w,
wBar, of U(1)(𝔸_f) modulo elements integral at w, `vacuumCoeff`(2k, νυ^k) sums to
∏_{u∈{w,wBar}} (1 − ε_u q_u^{−k})/(1 − νTilde(ϖ_u)⁻¹q_u^{−k}), ε = `realZetaCoeff`, νTilde =
`AutChar.baseChange` ν. -/
lemma exists_hasSum_vacuumCoeff_at_place {ν l ψ k} (hν : ν.HasWeight l ψ) (hψ : ψ w = 1) (hψ' :
  ψ (star w) = 1) (hk : 1 < k) : ∃ (ι : Type) (t : ι → Gf.supportedOn _ {w}), (∀ g, ∃! γ,
  (t γ).val⁻¹ * g ∈ localLevel Unit {w}) ∧
  HasSum (vacuumCoeff (2 * k) (ν * WeilData.upsilonU1 ^ k) <|
  t ·|>.val) (∏ u ∈ {w, star w}, (1 - realZetaCoeff u / u.q ^ k) / (1 - (ν.baseChange.atUnif u)⁻¹ /
  u.q ^ k)) := have m g : g ∈ Kw Unit w ↔ (Valued.v g.val.det).log =
    0 := mem_intGL_iff_det.trans (by simp [← @WithZero.exp_eq_one ℤ, -Matrix.det_unique]; aesop)
  if h : _ then ⟨Unit, 1, fun g ↦ by simpa [m, self_eq_neg, localLevel] using congr((Valued.v
    $(g.atPlace_star h).det).log), by simp [vacuumCoeff, finMultiplier_eq_one_of_mem, irrefl,
    HeckeChar.atUnif, hk.ne_zero, realZetaCoeff, *, (hν.exists_baseChange_finPart_locIdele ..).2,
    MulChar.one_apply, w.one_lt_q.ne']⟩ else ⟨ℤ, (⟨_, atSplit_mem_supportedOn h <| diagGL fun _ ↦
    uniformizer w ^ ·⟩), by simp [m, localLevel, add_eq_zero_iff_eq_neg, -Matrix.det_unique], by
    have d (z : ℤ) := by apply glMultiplier_eq_pow_of_local (b := locGL w (diagGL fun () ↦
      uniformizer w ^ z)) (y := diagGL fun _ ↦ uniformizer w ^ (-z).toNat) _ ⟨_, _, _, _, 1, _,
      eq_add_of_sub_eq rfl⟩ <;> cases z <;> simp_all
      [mem_subring_matrix_iff, sub_mem, (LocInt w).pow_mem ((v_uniformizer w).trans_le (by decide))]
    have B (u : FinPlace E) : ‖ν.baseChange.atUnif u / u.q ^ k‖ < 1 := by
      simp only [norm_div, HeckeChar.norm_atUnif, norm_pow, Complex.norm_natCast, one_div]
      exact inv_lt_one_of_one_lt₀
        (one_lt_pow₀ (by exact_mod_cast u.one_lt_q) hk.ne_zero)
    convert! have H u := hasSum_geometric_of_norm_lt_one (B u)
      (H (star w)).int_rec ((hasSum_nat_add_iff' 1).2 (H w))
    · erw [vacuumCoeff, finMultiplier, glMultiplier_mul (by grind [evalAt_star_locGL,
        evalAt_locGL_of_ne]), G.det_of_supportedOn, detOn_eq_prod _ {w}, Finset.prod_singleton,
        ((hν.mul_upsilonU1_pow k).charUnramifiedAt _ _).apply_locFullIdele] <;> simp [*,
        ↓hν.atUnif_star, ← map_inv, Pi.inv_def, ← zpow_neg, HeckeChar.atUnif, HeckeChar.finPart,
        glMultiplier_star]
      cases ‹ℤ› <;> simp [zpow_add_one₀, mul_pow, div_pow, add_nonneg,
        ← Circle.coe_inv_eq_conj, w.q_eq_sqrt_sq] <;> field
    · have identity : (1 - realZetaCoeff w / (w.q : ℂ) ^ k) *
          (1 - realZetaCoeff (star w) / (w.q : ℂ) ^ k) /
          ((1 - (ν.baseChange.atUnif w)⁻¹ / (w.q : ℂ) ^ k) *
            (1 - ν.baseChange.atUnif w / (w.q : ℂ) ^ k)) =
          (1 - (ν.baseChange.atUnif w)⁻¹ / (w.q : ℂ) ^ k)⁻¹ +
            ((1 - ν.baseChange.atUnif w / (w.q : ℂ) ^ k)⁻¹ - 1) := by
        have unit : ν.baseChange.atUnif w ≠ 0 :=
          norm_ne_zero_iff.1 (by rw [HeckeChar.norm_atUnif]; exact one_ne_zero)
        rw [← geometric_split (sub_ne_zero.2 (ne_of_apply_ne norm (by
            rw [norm_one, ← hν.atUnif_star hψ hψ', ← q_star w]
            exact (B (star w)).ne')))
          (sub_ne_zero.2 (ne_of_apply_ne norm (by rw [norm_one]; exact (B w).ne')))]
        congr 1
        have cancel : (ν.baseChange.atUnif w)⁻¹ * ν.baseChange.atUnif w = 1 := inv_mul_cancel₀ unit
        linear_combination realZetaCoeff_factor_mul h ((w.q : ℂ) ^ k)⁻¹ +
          (((w.q : ℂ) ^ k)⁻¹) ^ 2 * cancel
      simp [*, hν.atUnif_star, Ne.symm]⟩

end

end GRH
