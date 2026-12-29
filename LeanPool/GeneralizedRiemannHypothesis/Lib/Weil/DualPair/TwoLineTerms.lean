/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.HeckeCharacter.LocalCharacters
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.PairSumNegation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Rules for theta kernels with data mod m: twists, level action, sums, conjugation. Two
mixed models along isotropic lines: Levi action and Poisson equality of sums. -/

@[expose] public section

namespace GRH

noncomputable section

open NumberField Matrix MvPolynomial ComplexConjugate WeilData Space Weil
  _root_.GRH.Std Modulus Fintype
  Function Pi Ideal.Quotient
variable {E : Type} [Field E] [CMType E] {n} {n' n₁ n₂ : Type} [Fintype n]
  [Fintype n'] [Fintype n₁] [Fintype n₂] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (𝔪 : Modulus E) (V : Space E n₁ s₁)

/-- Reduction modulo 𝔪, as a homomorphism from the stabiliser of Ô^n in the finite adelic
unitary group to GL_n(O_E/𝔪). -/
def Modulus.reductionK₀ {E : Type} [Field E] [NumberField E] [IsCMField E] {n : _} [Fintype n]
    (𝔪 : Modulus E) := Kf.map n 𝔪.reduction

omit [WeilData E] in
@[simp] lemma Modulus.factor_reductionK₀ {𝔪 𝔫 h} {k : Kf E n} :
    (reductionK₀ 𝔫 k).val.map (factor h) = (reductionK₀ 𝔪 k).val := by ext; simp [reductionK₀]

attribute [local simp↓] liftFn_apply disjoint_places_star pairTheta modKernel modDatum smul_comp
  pairSign Equiv.prodSumDistrib

attribute [-simp] θ_apply

seal Space.boxProd realBoxProd

/-- The theta kernel θ^{S,T}_{a,b}[Ψ, P](g, (1, h)) for T = I_{n′} the sum of n′ norms and h a
finite adelic point of its unitary group. -/
abbrev modKernelI Ψ P g h := modKernel S (stdSpace E n') a b 𝔪 Ψ P g (1, h)

/-- The datum Ψ ⊗ vac on Hom(S,T), as an element of 𝒲_f: Ψ, a function on matrices modulo 𝔪,
named at the places dividing 𝔪 and applied to the vacuum. -/
def vacuumDatum Ψ := (⟨(S.hom T).name 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMat)) (vacElem _),
  name_mem_finitePart ..⟩ : finitePart _)

/-- For maps e, f of row and column indices, the ℂ-algebra map of polynomial rings sending the
variable X_(i,r,c) to X_(i,e(r),f(c)). -/
abbrev renameRowsCols {ι a b c d} (e : a → c) (f : b → d) :=
  rename (R := ℂ) (Prod.map (@id ι) (Prod.map e f))

/-- The value θ^{S,T}_{a,b}[Ψ, P](g, h) of the theta kernel as a complex bilinear form in the
function Ψ modulo 𝔪 and the polynomial P. -/
def modKernelBilin (g : G E s) (h : G E s') :
    (Matrix n' n 𝔪.ResRing → ℂ) →ₗ[ℂ]
      MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ := by
  apply LinearMap.mk₂ ℂ (fun Ψ P ↦ modKernel S T a b 𝔪 Ψ P g h) <;> simp [Pi.add_comp]

@[simp] lemma modKernelBilin_apply g h Ψ P : modKernelBilin S T a b 𝔪 g h Ψ P =
  modKernel S T a b 𝔪 Ψ P g h := rfl

/-- Twisting the characters: for characters μ, μ′ of [U(1)], θ_{aμ,bμ′}[Ψ,P](g,h) = μ(det h)
μ′(det g)⁻¹ θ_{a,b}[Ψ,P](g,h), for all Ψ modulo 𝔪, polynomials P, and g, h. -/
lemma modKernel_twist μ μ' Ψ P g h : modKernel S T (a * μ) (b * μ') 𝔪 Ψ P g h =
  μ.val h.det / μ'.val g.det * modKernel S T a b 𝔪 Ψ P g h := by simp [pairWeil, field]

/-- For integral finite k in U(S) and k′ in U(T), ω_{a,b}(k, k′) sends the datum (Ψ mod 𝔪, v) to
a(det k′) b(det k)⁻¹ times the datum (x ↦ Ψ(k′⁻¹xk), v), with k, k′ reduced modulo 𝔪. -/
lemma pairWeil_modDatum_Kf k k' Ψ v : pairWeil S T a b ((1, k.val), 1,
    k'.val) (modDatum S T 𝔪 Ψ v) =
  (a.val (detFin s' k'.val) * (b.val (detFin s k.val))⁻¹).val • modDatum S T 𝔪 (Ψ <|
  (𝔪.reductionK₀ k')⁻¹.val * · * (𝔪.reductionK₀ k).val) v := by
  erw [pairWeil_integrated_fin, pairWeil_name_of_mem, pairWeil_eq_smul_of_projOn_eq ⊤]
  all_goals try solve | simp
  simp only [↓liftFn_apply, Gf.coe_inv, coe_units_inv, Prod.forall, Function.comp_apply, detFin,
      Circle.coe_mul, Circle.coe_inv, map_smul, ↓modDatum, ne_eq, mul_eq_zero, Circle.coe_ne_zero,
      inv_eq_zero, or_self, not_false_eq_true, smul_right_inj]
  congr with x; simpa using! liftIntegralFn_mul (M := idem 𝔪.places • _) _ _
    (Kf.map _ (.id _) k) (Kf.map _ (.id _) k'⁻¹)

lemma modKernel_mul_Kf_left k Ψ P g h : modKernel S T a b 𝔪 Ψ P (g * (1, k.val)) h =
  modKernel S T a b 𝔪 ((b.val (detFin s k.val) : ℂ)⁻¹ • (Ψ <| · *
      (𝔪.reductionK₀ k).val)) P g h := by
  simpa using (pairWeil_modDatum_Kf S T a b _ k 1 .. ▸ pairTheta_mul (p := (g, h)) .. :)

lemma modKernel_mul_Kf_right k Ψ P g x h : modKernel S T a b 𝔪 Ψ P g (x, h * k.val) =
    modKernel S T a
  b 𝔪 ((a.val (detFin s' k.val) : ℂ) • (Ψ <| (𝔪.reductionK₀ k)⁻¹.val * ·)) P g (x, h) := by
  simpa using (pairWeil_modDatum_Kf S T a b _ 1 .. ▸ pairTheta_mul (p := (g, x, h)) .. :)

omit [WeilData E] in
private lemma liftFn_toRows {m m' l : Type _} (Ψ : Matrix m l 𝔪.ResRing → ℂ)
    (Ψ' : Matrix m' l 𝔪.ResRing → ℂ) :
    𝔪.liftFn ((fun x : Matrix (m ⊕ m') l 𝔪.ResRing ↦ Ψ x.toRows₁ * Ψ' x.toRows₂) ∘ vecToMat) =
      fun x ↦ 𝔪.liftFn (Ψ ∘ vecToMat) (fun i ↦ x (.inl i.1, i.2)) *
        𝔪.liftFn (Ψ' ∘ vecToMat) fun i ↦ x (.inr i.1, i.2) := by
  funext x
  by_cases upper : ∀ i : m × l, idem 𝔪.places * x (.inl i.1, i.2) ∈ Ô E
  · by_cases lower : ∀ i : m' × l, idem 𝔪.places * x (.inr i.1, i.2) ∈ Ô E
    · have both : ∀ i, idem 𝔪.places * x i ∈ Ô E
        | (.inl a, b) => upper (a, b)
        | (.inr a, b) => lower (a, b)
      rw [Modulus.liftFn_apply, Modulus.liftFn_apply, Modulus.liftFn_apply, dite_eq_left both,
        dite_eq_left upper, dite_eq_left lower]
      rfl
    · have zero : 𝔪.liftFn (Ψ' ∘ vecToMat) (fun i : m' × l ↦ x (.inr i.1, i.2)) = 0 :=
        dite_eq_right lower
      rw [zero, mul_zero]
      exact dite_eq_right fun both ↦ lower fun i ↦ both (.inr i.1, i.2)
  · have zero : 𝔪.liftFn (Ψ ∘ vecToMat) (fun i : m × l ↦ x (.inl i.1, i.2)) = 0 :=
        dite_eq_right upper
    rw [zero, zero_mul]
    exact dite_eq_right fun both ↦ upper fun i ↦ both (.inl i.1, i.2)

/-- Seesaw identity in the second space: the kernel of (S, T ⊕ V) for characters a, bb′, the
product ΨΨ′ on the two row blocks and PP′, at (g, h ⊕ h′), is θ^{S,T}_{a,b}[Ψ,P](g,h) ·
θ^{S,V}_{a,b′}[Ψ′,P′](g,h′). -/
lemma modKernel_sum_right b' Ψ Ψ' P P' g h h' :
  modKernel S (T.sum V) a (b * b') 𝔪 (fun x ↦ Ψ x.toRows₁ * Ψ'
  x.toRows₂) (renameRowsCols .inl id P * renameRowsCols .inr id P') g (.sum (h, h')) = modKernel S T
  a b 𝔪 Ψ P g h * modKernel S V a b' 𝔪 Ψ' P' g h' := by erw [← theta_boxProd_target signs_comp_refl,
  ← pairWeil_boxProd_target, boxProd_integrated, realBoxProd_polyVector, boxProd_name] <;>
  first | exact liftFn_toRows .. | aesop

/-- Seesaw identity in the first space: the kernel of (S ⊕ V, T) for characters aa′, b, the
product ΨΨ′ on the two column blocks and PP′, at (g ⊕ g′, h), is θ^{S,T}_{a,b}[Ψ,P](g,h) ·
θ^{V,T}_{a′,b}[Ψ′,P′](g′,h). -/
lemma modKernel_sum_left a' Ψ Ψ' P P' g g' h : modKernel (S.sum V) T (a * a') b 𝔪 (fun x ↦ Ψ
  x.toCols₁ * Ψ' x.toCols₂) (renameRowsCols id .inl P * renameRowsCols id .inr P') (.sum (g, g')) h
  = modKernel S T a b 𝔪 Ψ P g h * modKernel V T a' b 𝔪 Ψ' P' g' h := by erw [← theta_boxProd_source,
  ← pairWeil_boxProd_source, boxProd_integrated, realBoxProd_polyVector, boxProd_name] <;> aesop

/-- The unit of O_E/𝔪 that is the reduction of the chosen element of norm −1 of Ô. -/
def Modulus.normNegOne := Weil.normNegOne.map 𝔪.reduction.toMonoidHom

/-- Negating S conjugates kernels: for some c of modulus one depending only on S and T,
θ^{S⁻,T}_{a⁻¹υⁿ,b⁻¹υ^{n′}}[Ψ′, PBar](g,h) is c times the conjugate of θ^{S,T}_{a,b}[Ψ,P](g,h),
where Ψ′(x) is the conjugate of Ψ(η⁻¹x), η = `Modulus.normNegOne`. -/
lemma exists_modKernel_neg_left : ∃ c, ‖c‖ = 1 ∧ ∀ a b 𝔪 Ψ P g h, conj (modKernel S T a b 𝔪 Ψ P g
  h) = c * modKernel S.neg T (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') 𝔪 (conj <| Ψ <|
  𝔪.normNegOne⁻¹ • ·) (map conj P) (.neg g) h := by
  obtain ⟨c, norm_c, theta⟩ := exists_theta_negSource S T
  refine ⟨c, norm_c, ?_⟩
  simp_intro ..
  rw [← theta, map_smul, ← pairWeil_negSource, map_integrated, map_name]
  focus
    congr!
    focus ext
  · simp only [realMap, negSource, ContinuousAddEquiv.mk', Heisenberg.IsVacuum.transport_apply,
      ContinuousAddEquiv.refl_apply, polyVector_apply, holCoord_eq, ↓pairSign, one_mul,
      Pi.star_apply, RCLike.star_def, map_mul, map_eval, comp_def, apply_ite,
      RingHomCompTriple.comp_apply, RingHom.id_apply, eval_map,
      isVacuum_realVac (ε := 1).conj_apply,
      Pi.neg_apply, mul_neg, neg_eq_iff_eq_neg, ← Int.units_ne_iff_eq_neg, ne_eq, ite_not]
  · simp only [↓liftFn_apply, ↓← mem_integralBox, integralBox, stdLattice, negSource,
      ContinuousAddEquiv.mk', ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Homeomorph.coe_toEquiv,
      Homeomorph.smul_apply, AddSubgroup.mem_comap, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      smul_comm (idem _), AddSubgroup.mem_mk, Submodule.mem_toAddSubmonoid,
      Submodule.smul_mem_iff', Pi.smul_apply, mul_smul_comm, Function.comp_apply, apply_dite conj,
      map_zero]
    rcongr
    exact .symm (map_mul ..).symm
  · simp only [negSource, ContinuousAddEquiv.mk', ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk,
      Homeomorph.coe_toEquiv, Homeomorph.smul_apply, smul_comm (idem _), implies_true]
  · simp only [negSource, ContinuousAddEquiv.mk', ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk,
      Homeomorph.coe_toEquiv, Homeomorph.smul_apply, smul_comm (idem _), implies_true]
  · simp only [↓disjoint_places_star]
  · simp only [↓disjoint_places_star]

variable {S T a b 𝔪}

/-- If the ideal 𝔪′ is contained in 𝔪, the datum modulo 𝔪′ given by the pullback of Ψ under
reduction to O_E/𝔪 and by v equals the datum modulo 𝔪 given by Ψ and v. -/
lemma modDatum_factor {𝔪'} h Ψ v : modDatum S T 𝔪' (Ψ <| ·.map (factor h)) v =
  modDatum S T 𝔪 Ψ v := by
  rw [eq_comm, modDatum, ← projOn_vacElem, ← name_boxIndicator, ← name_union,
    Set.union_sdiff_cancel]
  · congr with
    simp only [Pi.mul_apply, ↓liftFn_apply, idem_mul_mem_Ô, Prod.forall, Function.comp_apply,
      boxIndicator_apply, mem_integralBox, Set.mem_sdiff, and_imp, mul_ite, mul_one, mul_zero]
    split_ifs
    · rcongr
      simp only [vecToMat, Matrix.map_apply, of_apply, Modulus.factor_reduction]
      apply reduction_congr
      simp [idem_apply]
      grind [not_le_star, places]
    all_goals grind [not_le_star, places]
  all_goals grind [not_le_star, places]

/-- The theta kernel θ[Ψ, P](g, h) is unchanged when the coordinates of S and T are relabelled
by sign-compatible bijections e, e′ and Ψ, P, g, h are relabelled accordingly. -/
lemma modKernel_reindex e he e' he' Ψ P g h : modKernel (S.reindex (t := s₁) e he) (T.reindex (t :=
  s₂) e' he') a b 𝔪 (Ψ <| ·.submatrix e' e) (renameRowsCols e' e P) (.reindex e he g)
  (.reindex _ he' h) = modKernel S T a b 𝔪 Ψ P g h := by
  subst_vars
  simp only [↓modKernel, ↓pairTheta, pairWeil, pairChar_apply, G.det, U.det,
    GeneralLinearGroup.val_det_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.mk'_apply, MonoidHom.coe_ofClass, Function.comp_apply, ← G.mat.eq_1,
    MonoidHom.coe_mk, OneHom.coe_mk, G.mat_reindex, det_submatrix_equiv_self, ↓modDatum,
    _root_.smul_apply, map_smul, smul_eq_mul, mul_eq_mul_left_iff, mul_eq_zero, Circle.coe_ne_zero,
    inv_eq_zero, or_self, or_false]
  convert mul_one _
  rw [← (_ : θ _ (ω _ 1 (integrated _ (polyVector _ 1) (name (stdSpace E Empty) _ (𝔪.liftFn 1)
    _))) = 1), ← theta_boxProd (e := .trans (.sumEmpty ..) (e'.prodCongr e)), ← omega_boxProd,
    boxProd_integrated, realBoxProd_polyVector, boxProd_name]
  focus aesop
  all_goals simp [funext_iff, ← ext_iff, hom, Space.reindex, ← map_inv, liftFn_one,
    name_boxIndicator, vacElem_apply_eq_prod_lineTheta, θ_apply, reindex_equiv e, reindex_equiv e']
  aesop

/-- Seesaw identity for I_n = I_{n₁} ⊕ I_{n₂} along a bijection ε: with Ψ, P read on the n₁ rows
and Ψ′, P′ on the n₂ rows, θ^{T,I_n}_{a,bb′}[ΨΨ′, PP′](g, h₁ ⊕ h₂) =
θ^{T,I_{n₁}}_{a,b}[Ψ,P](g,h₁) · θ^{T,I_{n₂}}_{a,b′}[Ψ′,P′](g,h₂) for finite adelic h₁, h₂. -/
lemma modKernelI_block (ε : n₁ ⊕ n₂ ≃ n) b' Ψ Ψ' P P' g h h' : modKernelI T a (b * b') 𝔪 (fun x ↦ Ψ
    (x.submatrix (ε ∘ .inl) id) * Ψ' (x.submatrix (ε ∘ .inr) id)) (renameRowsCols (ε ∘ .inl) id P *
  renameRowsCols (ε ∘ .inr) id P') g (U.block ε (h, h')) = modKernelI T a b 𝔪 Ψ P g h * modKernelI T
  a b' 𝔪 Ψ' P' g h' := by erw [← theta_boxProd_target (e := ε), ← pairWeil_boxProd_target,
  boxProd_integrated, realBoxProd_polyVector, boxProd_name] <;> aesop (add simp (reindex_equiv ε))

open Kronecker Splitting MatMul

attribute [-simp] map_inv₀ inv_mul_cancel₀ Unitary.mul_star_self_of_mem Algebra.smul_mul_assoc
  map_zero

variable {E : _} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [Fintype n']
  [Fintype r] [Fintype r'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s}
  {W' : Space E n' s'} {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit)
  (X : V'.Splitting V Unit)

/-- For lines split off W' and V', the operator from data of Hom(W',V') to data of Hom(W,V):
translate by a rank-one map scaled by a, then take both zero terms; β selects one of two
models. -/
def lineTerm (β : Bool) (a : 𝔸 E) :=
  ite β ((X.homTarget _).zeroTerm ∘L A.sourceTerm _ (a • X.kAdelic)) ((A.homSource _).zeroTerm ∘L
  (X.homTarget _).zeroTerm ∘L ϱ _ (matToVec (a • X.lAdelic * A.lCoord)))

attribute [local simp] pow_add lineTerm sourceTerm removePlanes

/-- If u = 1 or rk V = rk W, the Levi elements (u, g), (c, h) pass through `lineTerm`:
with x = cu, ξ becomes ξx for β true and ξxBar⁻¹ otherwise, up to `AutChar.spaceChar` a (rk W) at
x⁻¹ and powers of |u|, |x|. -/
lemma lineTerm_pairWeil_levi {u} (hu : u = 1 ∨ card r = card n) a β ξ g c h f : let x := c * u
  lineTerm A X β ξ (pairWeil _ _ (a * upsilonU1) (a * upsilonU1) (A.levi (.scalar _ u, g),
    lineLevi X (c, h)) f) = (√(ideleAbs u) ^ (2 * card r + 2) /
    ((a.spaceChar (card n)).val x * √(ideleAbs x) ^ (card n + ite β 0 2)) :
    ℂ) • pairWeil W V a a (g, h) (lineTerm A X β (ξ * ite β ↑x (star ↑x⁻¹)) f) := by
  rcases @homTarget_zeroTerm_pairWeil (hk := X.levi_mul_kAdelic (.scalar _ c⁻¹) h),
    @homSource_zeroTerm_pairWeil (hk := A.levi_mul_kAdelic (.scalar _ u) g)
  revert β; simp_all [lineLevi, A.card_eq, X.card_eq, Pi.star_def, smul_smul, varrho_pairWeil,
    pow_mul', conjTranspose_coord, G.mat_inv, ← smul_eq_diagonal_mul, mul_pow,
    AutChar.spaceChar, -matToVec_smul, Splitting.levi, -Subtype.forall]
  cases hu <;> simp [*] <;> constructor <;> field_simp <;> ring_nf

attribute [local simp] kAdelic lAdelic iAdelic kCoord lCoord iCoord Space.map_J Splitting.symm
  hom_point_inv_mul_kronecker Splitting.comp mixedTerm conjTranspose_nonsing_inv

attribute [local simp ←] map_inv

section

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [Fintype n']
  [Fintype r] [Fintype r'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s}
  {W' : Space E n' s'} {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit)
  (X : V'.Splitting V Unit)

/-- The index set of the isotropic frames that split `W'.hom V'` over `W.hom V`. The right summand
indexes one line of the hyperbolic plane `Hom(A, B) ⊕ Hom(A*, B*)`, where `A`, `A*` are the lines
spanned by `A.k`, `A.l` and `B`, `B*` those spanned by `X.k`, `X.l`. -/
private abbrev LineIndex (n r : Type) : Type := (Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit

/-- A shortcut: the search for this instance inside larger index sets exceeds the default size. -/
local instance instDecidableEqLineIndex :
    DecidableEq ((Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit) :=
  inferInstance

include A X in
/-- The splitting of `Hom(W', V')` along `Hom(W ⊕ A*, B) ⊕ Hom(A*, V)`, over the plane
`Hom(A, B) ⊕ Hom(A*, B*)` plus `Hom(W, V)`. Here `hypSum p T` is the orthogonal sum of
`card p` hyperbolic planes and `T`, and `A`, `A*`, `B`, `B*` are the lines as in `LineIndex`. -/
private noncomputable def planeSplitting :
    (W'.hom V').Splitting (hypSum (Unit × Unit) (W.hom V))
      (Unit × (n ⊕ Unit) ⊕ r × Unit) := by
  -- `A.kᴴ * W'.J`, `A.lᴴ * W'.J` and `W.J⁻¹ * A.iᴴ * W'.J` are the coordinates on `W'` along
  -- `A*`, `A` and `W`. The relations of the frame follow from those of `A` and `X`.
  let k := (A.kᴴ : Matrix Unit n' E) * (W'.J : Matrix n' n' E)
  let l := (A.lᴴ : Matrix Unit n' E) * (W'.J : Matrix n' n' E)
  let m := (W.J⁻¹ : Matrix n n E) * (A.iᴴ : Matrix n n' E) * (W'.J : Matrix n' n' E)
  refine ⟨fromCols (X.k ⊗ₖ (fromRows (W.J * m) k)ᵀ) ((X.i * V.J⁻¹) ⊗ₖ kᵀ),
    fromCols (X.l ⊗ₖ (fromRows m l)ᵀ) (X.i ⊗ₖ lᵀ),
    fromCols (fromCols (X.k ⊗ₖ lᵀ) (X.l ⊗ₖ kᵀ)) (X.i ⊗ₖ mᵀ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [k, l, m, hom, hypSum, conjTranspose_J, ← W'.J⁻¹.mul_assoc,
      ← Matrix.mul_assoc _ (i _), -Matrix.mul_assoc,
      conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, gram_kk, gram_ki, gram_ll, gram_li, gram_il,
      gram_ii, gram_lk, gram_kl, gram_ik, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  -- `↓`: the Gram relations must fire before their subterms are simplified.
  all_goals simp [← ext_iff, A.card_eq, X.card_eq, Matrix.mul_assoc, ↓gram_ik, ↓gram_ii, ↓gram_il,
    fromBlocks_one]
  ring

variable (W V) in
/-- The two splittings over `Hom(W, V)` of the plane `Hom(A, B) ⊕ Hom(A*, B*)` plus `Hom(W, V)`.
For `β = true` the first line is the frame `l` of the translation and the second the frame `k` of
the zero term; for `β = false` the two lines are exchanged. -/
private noncomputable def planeModel (β : Bool) :
    (hypSum (Unit × Unit) (W.hom V)).Splitting (W.hom V) (Unit × Unit) :=
  cond β (removePlanes (Unit × Unit) (W.hom V)) (removePlanes (Unit × Unit) (W.hom V)).symm

private lemma planeModel_translation (β : Bool) :
    (planeSplitting A X).iAdelic * (planeModel W V β).lAdelic =
      (W'.hom V').x⁻¹.val * (((planeSplitting A X).i * (planeModel W V β).l).map toAdele) := by
  simpa only [iAdelic, lAdelic, ← coe_units_inv] using
    (Space.ratMap_mul_toAdele (W'.hom V') _ (planeSplitting A X).i (planeModel W V β).l)

/-- In each model, the adelic frame `l` of the plane, embedded in `Hom(W', V')` by `planeSplitting`,
is the Kronecker product of the frames of the two lines that translate in `lineTerm`. -/
private lemma planeSplitting_iAdelic_mul_planeModel_lAdelic (β : Bool) :
    (planeSplitting A X).iAdelic * (planeModel W V β).lAdelic =
      cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ) := by
  rw [planeModel_translation]
  cases β <;> simp [planeModel, planeSplitting, removePlanes, Splitting.symm, kAdelic, lAdelic,
    kCoord, lCoord, Space.map_J, hom_point_inv_mul_kronecker, conjTranspose_map_toAdele,
    Matrix.mul_assoc, fromCols_mul_fromRows, -coe_units_inv, -transpose_mul]

/-- Each line term is the zero term for `planeSplitting` followed by the mixed term `slice`
(translation by `l`, then the zero term) of `planeModel W V β`, the model `β` of the hyperbolic
plane, at the vector with single coordinate `a`. -/
private lemma lineTerm_eq_comp_zeroTerm (β : Bool) (a : 𝔸 E) :
    lineTerm A X β a =
      (planeModel W V β).mixedTerm (matToVec (scalar Unit a)) ∘L (planeSplitting A X).zeroTerm := by
  -- Both sides are a zero term in stages after the same translation.
  have h_zeroTerm : cond β ((A.homSource V').comp (X.homTarget W)).zeroTerm
      ((X.homTarget W').comp (A.homSource V)).zeroTerm =
      ((planeSplitting A X).comp (planeModel W V β)).zeroTerm := by
    -- The hypotheses of `zeroTerm_congr`: the frames `k` are orthogonal, the embeddings `i` equal.
    cases β <;> apply zeroTerm_congr <;>
      simp [planeModel, planeSplitting, removePlanes, Splitting.symm, Splitting.comp, hom,
        homSource, homTarget, conjTranspose_J, ← W'.J⁻¹.mul_assoc,
        ← Matrix.mul_assoc _ (i _), -Matrix.mul_assoc,
        conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        fromCols_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, gram_kk, gram_ki,
        gram_kl, gram_lk, conjTranspose_kronecker,
        conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
    -- `↓`: the Gram relation must fire before its product is reassociated.
    all_goals simp [Matrix.mul_assoc, ↓gram_ik]
  have h_point : ((planeSplitting A X).iAdelic * (planeModel W V β).lAdelic) *ᵥ
      matToVec (diagonal fun _ : Unit ↦ a) =
      a • matToVec (cond β (X.kAdelic * A.kCoord) (X.lAdelic * A.lCoord)) := by
    rw [planeSplitting_iAdelic_mul_planeModel_lAdelic]
    cases β <;> simp [matToVec_smul, kronecker_mulVec_eq_matToVec,
      ← smul_eq_mul_diagonal, vecToMat_matToVec]
  ext1 f
  cases β with
  | false =>
    have zeroTerms : ((X.homTarget W').comp (A.homSource V)).zeroTerm = _ := h_zeroTerm
    simp only [lineTerm, Bool.false_eq_true, ↓reduceIte, lCoord, kAdelic, coe_units_inv,
      conjTranspose_mul, conjTranspose_map_toAdele, conjTranspose_nonsing_inv, Matrix.mul_assoc,
      smul_mul, matToVec_smul, ContinuousLinearMap.comp_apply, ← zeroTerm_comp, Splitting.comp,
      mixedTerm, scalar_apply, ← zeroTerm_rho_iAdelic, mulVec_mulVec, h_point, kCoord, cond_eq_ite]
    exact congrArg (fun (Z : 𝒮 (W'.hom V') →L[ℂ] 𝒮 (W.hom V)) ↦ Z _) zeroTerms
  | true =>
    have zeroTerms : ((A.homSource V').comp (X.homTarget W)).zeroTerm = _ := h_zeroTerm
    simp only [lineTerm, ↓reduceIte, sourceTerm, kAdelic, coe_units_inv, kCoord, smul_mul,
      Matrix.mul_assoc, matToVec_smul, ContinuousLinearMap.comp_apply, ← zeroTerm_comp,
      Splitting.comp, mixedTerm, scalar_apply, ← zeroTerm_rho_iAdelic, mulVec_mulVec, h_point,
      lCoord, conjTranspose_mul, conjTranspose_map_toAdele, conjTranspose_nonsing_inv, cond_eq_ite]
    exact congrArg (fun (Z : 𝒮 (W'.hom V') →L[ℂ] 𝒮 (W.hom V)) ↦ Z _) zeroTerms

/-- Poisson's formula along the line: the values of the theta functional `θ` at the line terms,
summed over the rational points `ξ : E`, have the same sum in the model `β` as in `true`. -/
private lemma lineTerm_tsum_eq_true (β : Bool) (f : 𝒮 (W'.hom V')) :
    ∑' ξ : E, θ (W.hom V) (lineTerm A X true (toAdele ξ) f) =
      ∑' ξ : E, θ (W.hom V) (lineTerm A X β (toAdele ξ) f) := by
  -- Both sums are the theta value of the zero term of `f` for `planeSplitting`.
  have h_sum (b : Bool) : ∑' ξ : E, θ (W.hom V) (lineTerm A X b (toAdele ξ) f) =
      θ (hypSum (Unit × Unit) (W.hom V)) ((planeSplitting A X).zeroTerm f) := by
    let _ : Unique (Unit × Unit) := Unique.mk' (Unit × Unit)
    let e : (Unit × Unit → E) ≃ E := Equiv.funUnique (Unit × Unit) E
    have h_point (ξ : E) : matToVec (scalar Unit (toAdele ξ)) = toAdele ∘ e.symm ξ :=
      funext fun _ ↦ by simp [e, matToVec]
    simp only [lineTerm_eq_comp_zeroTerm, h_point, ContinuousLinearMap.comp_apply]
    rw [← ((planeModel W V b).hasSum_theta_mixedTerm _).tsum_eq, ← e.symm.tsum_eq]
  rw [h_sum, h_sum]

/-- The splitting of `Hom(W', V')` over `Hom(W, V)` behind the model `β`. -/
private noncomputable def lineTermSplitting (β : Bool) :
    (W'.hom V').Splitting (W.hom V) (LineIndex n r) :=
  (planeSplitting A X).comp (planeModel W V β)

variable (W V) in
/-- The block-diagonal change of basis, built from `star W.x` and `adaptedHomBasis Unit V`, in which
the frame of `lineTermSplitting` is adapted (`isAdapted_lineTermSplitting`). -/
private noncomputable def lineTermBasis : GL (LineIndex n r) (𝔸 E) :=
  blockGL (blockGL (kroneckerGL 1 (transposeGL (blockGL (star W.x, 1))),
    adaptedHomBasis Unit V), 1)

/-- Each line term is the mixed term `slice` (translation by `l`, then the zero term) of
`lineTermSplitting`, the composite of `planeSplitting` and the model `β`, at the vector with last
coordinate `a` and all others `0`, transformed by the conjugate transpose of the inverse of the
basis `lineTermBasis` (`matToVec` reads a matrix as a vector). -/
private lemma lineTerm_eq_mixedTerm (β : Bool) (a : 𝔸 E) :
    lineTerm A X β a = (lineTermSplitting A X β).mixedTerm
      ((lineTermBasis W V)⁻¹.valᴴ *ᵥ (0 ⊕ᵥ matToVec (scalar Unit a))) := by
  -- Both sides are one zero term, taken in stages, after the same translation.
  have h_point (v : Unit × Unit → 𝔸 E) :
      ((lineTermSplitting A X β).lAdelic * (lineTermBasis W V)⁻¹.valᴴ) *ᵥ (0 ⊕ᵥ v) =
        ((planeSplitting A X).iAdelic * (planeModel W V β).lAdelic) *ᵥ v := by
    rw [planeModel_translation]
    simp [lineTermSplitting, lineTermBasis, Splitting.comp, lAdelic, ← map_inv, fromCols_map,
      fromBlocks_conjTranspose, fromCols_mul_fromBlocks, Matrix.mul_assoc, -coe_units_inv]
  rw [lineTerm_eq_comp_zeroTerm]
  ext1 f
  simp only [mixedTerm, ContinuousLinearMap.comp_apply]
  rw [← zeroTerm_rho_iAdelic, ← zeroTerm_comp]
  simp only [mulVec_mulVec, h_point]
  rfl

/-- The frame of `lineTermSplitting` in the basis `lineTermBasis` at the group element `1`
(`frameAt`: the columns of `l`, `k` and `i` in adelic coordinates), as a block matrix of Kronecker
products of the frames of `X` and `A`; `stdForm` is the diagonal matrix of the signs. The two models
differ by the exchange of two columns. -/
private lemma frameAt_lineTermSplitting (β : Bool) :
    (lineTermSplitting A X β).frameAt 1 (lineTermBasis W V) =
      ((((X.lAdelic ⊗ₖ fromCols A.iCoordᵀ A.kCoordᵀ).fromCols (X.iAdelic ⊗ₖ A.kCoordᵀ)).fromCols
            (cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ))).fromCols
          (((X.kAdelic ⊗ₖ fromCols (A.iAdelicᴴ * stdForm E s')ᵀ A.lCoordᵀ).fromCols
              ((X.iAdelic * stdForm E t) ⊗ₖ A.lCoordᵀ)).fromCols
            (cond β (X.lAdelic ⊗ₖ A.lCoordᵀ) (X.kAdelic ⊗ₖ A.kCoordᵀ)))).fromCols
        (X.iAdelic ⊗ₖ A.iCoordᵀ) := by
  -- Compare the three column blocks: the basis and its dual are block diagonal, so they act on each
  -- frame separately.
  simp only [Splitting.frameAt, inv_one, G.mat_one, Matrix.one_mul, fromCols_ext_iff]
  cases β
  -- The second `simp` may open `hom` only after `hom_point_inv_mul_kronecker` has been used.
  all_goals
    simp [lineTermSplitting, lineTermBasis, adaptedHomBasis, kroneckerGL, transposeGL, ← map_inv,
      fromBlocks_conjTranspose, conjTranspose_kronecker, planeSplitting, planeModel, map_J_inv,
      conjTranspose_transpose_eq_transpose_conjTranspose, star, Space.ratMap, removePlanes, kAdelic,
      lAdelic, iAdelic, kCoord, lCoord, iCoord, Space.map_J, Splitting.symm, Splitting.comp,
      hom_point_inv_mul_kronecker, Matrix.mul_assoc, fromCols_mul_fromRows, fromCols_map,
      fromRows_map, fromCols_mul_fromBlocks, conjTranspose_map_toAdele, ← mul_kronecker_mul,
      ← transpose_mul, -coe_units_inv]
    simp [hom, transpose_fromRows, conjTranspose_nonsing_inv,
      Matrix.mul_assoc, ← mul_kronecker_mul, ← transpose_mul]

/-- If the frames of `A` and `X` are orthonormal at the infinite places and integral at the finite
ones, so is the frame of `lineTermSplitting` in the basis `lineTermBasis`. -/
private lemma isAdapted_lineTermSplitting [hA : IsBaseAdapted A] [hX : IsBaseAdapted X] (β : Bool) :
    (lineTermSplitting A X β).IsAdapted 1 (lineTermBasis W V) := by
  -- Up to signs `stdForm` on both sides, the frame is a choice of columns, listed by `cols`, of the
  -- Kronecker product of the adapted frame of `X` and the entrywise conjugate of that of `A`. Here
  -- `colMap .inl` lists the columns of the frame `l` and `colMap .inr` those of `k`.
  let colMap (x : Unit → Unit ⊕ Unit) : LineIndex n r → ((Unit ⊕ Unit) ⊕ r) × ((Unit ⊕ Unit) ⊕ n)
    | .inl (.inl (b, .inl i)) => (.inl (x b), .inr i)
    | .inl (.inl (b, .inr a)) => (.inl (x b), .inl (x a))
    | .inl (.inr (j, a)) => (.inr j, .inl (x a))
    | .inr (b, a) => (.inl (cond β (x b).swap (x b)), .inl (cond β (x a) (x a).swap))
  let signs : (LineIndex n r ⊕ LineIndex n r) ⊕ r × n → ℤˣ :=
    (fun p : Unit × (n ⊕ Unit) ↦ (s ⊕ᵥ 1) p.2) ⊕ᵥ 1 ⊕ᵥ 1 ⊕ᵥ
      (1 ⊕ᵥ (fun p : r × Unit ↦ t p.1) ⊕ᵥ 1) ⊕ᵥ fun p : r × n ↦ s p.2
  let cols : (LineIndex n r ⊕ LineIndex n r) ⊕ r × n → ((Unit ⊕ Unit) ⊕ r) × ((Unit ⊕ Unit) ⊕ n) :=
    colMap .inl ⊕ᵥ colMap .inr ⊕ᵥ Prod.map .inr .inr
  have h_cols : Injective cols := by cases β <;> simp [cols, colMap, Injective]
  refine .of_eq_submatrix_mul (.mul (.of_stdForm fun p ↦ s' p.2)
    (hX.isOrthoIntegral.kronecker hA.isOrthoIntegral)) cols (.of_stdForm signs) ?_ h_cols
  rw [frameAt_lineTermSplitting]
  -- The matrix identity, block by block: every entry is a signed product of entries of the frames.
  cases β
  all_goals
    simp only [lAdelic, coe_units_inv, iCoord, stdForm, iAdelic, Matrix.mul_assoc, kCoord,
      conjTranspose_mul, conjTranspose_map_toAdele, conjTranspose_nonsing_inv, kAdelic, lCoord,
      cond_eq_ite, Bool.false_eq_true, ↓reduceIte,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, Sum.swap_inl, Sum.swap_inr, ← ext_iff,
      mul_diagonal, submatrix_apply, id_eq, diagonal_mul, kroneckerMap_apply, transpose_apply,
      Sum.forall, fromCols_apply_inl, Sum.elim_inl, Prod.forall, conjTranspose_apply,
      fromRows_apply_inr, fromCols_apply_inr, fromRows_apply_inl, Sum.elim_inr, Pi.one_apply,
      Units.val_one, Int.cast_one, Subsingleton.forall₂_iff, Prod.map_fst, Prod.map_snd, cols,
      colMap, signs]
    simp only [← Matrix.mul_assoc, Matrix.mul_diagonal]
    ac_nf
    grind


/-- Poisson summation: the sums over ξ in E of θ of the terms `lineTerm` agree in both
models. Each model is the mixed Schrödinger model of one splitting of Hom(W',V') over
Hom(W,V) with explicit frames, adapted when A and X are. -/
lemma tsum_lineTerm [hA : IsBaseAdapted A] [hX : IsBaseAdapted X] : ∀ β,
  (∀ f, ∑' ξ, θ _ (lineTerm A X true (toAdele ξ) f) = ∑' ξ, θ _ (lineTerm A X β (toAdele ξ) f)) ∧
  ∃ D, ∃ u : GL ((Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × _) _, (∀ a, lineTerm A X β a = D.mixedTerm
  (u⁻¹.valᴴ *ᵥ (0 ⊕ᵥ matToVec (scalar _ a)))) ∧ IsAdapted D 1 u ∧ D.frameAt 1 u = ((((X.lAdelic ⊗ₖ
  fromCols A.iCoordᵀ A.kCoordᵀ).fromCols (X.iAdelic ⊗ₖ A.kCoordᵀ)).fromCols (cond β (X.kAdelic ⊗ₖ
  A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ))).fromCols (((X.kAdelic ⊗ₖ fromCols (A.iAdelicᴴ * stdForm E
  s')ᵀ A.lCoordᵀ).fromCols ((X.iAdelic * stdForm E t) ⊗ₖ A.lCoordᵀ)).fromCols (cond β
  (X.lAdelic ⊗ₖ A.lCoordᵀ) (X.kAdelic ⊗ₖ A.kCoordᵀ)))).fromCols (X.iAdelic ⊗ₖ A.iCoordᵀ) := by
  intro β
  exact ⟨lineTerm_tsum_eq_true A X β, lineTermSplitting A X β, lineTermBasis W V,
    lineTerm_eq_mixedTerm A X β, isAdapted_lineTermSplitting A X β,
    frameAt_lineTermSplitting A X β⟩

end

end

end GRH
