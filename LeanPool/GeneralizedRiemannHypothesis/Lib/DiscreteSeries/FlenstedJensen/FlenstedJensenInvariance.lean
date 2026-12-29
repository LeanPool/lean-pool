/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Rigidity.CasimirBound
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Holomorphic.MinorEquivariance

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
(known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).

This file: Flensted-Jensen integral is analytic and independent of the accretive splitting. -/

@[expose] public section

namespace GRH

open Matrix MeasureTheory Finset ComplexConjugate ComplexOrder Norms.L2Operator ContinuousMap
variable {n} [Fintype n] (ε) {l h} (hg : @HasGap n _ ε l h) {s v : Matrix n n ℂ}
attribute [local simp] add_mul Fintype.sum_prod_type diagChar twoRho mem_blockDiagAlg le_of_lt
  conj_weightMinors BlockTriangular

lemma twoRho_lt_twoRho {l} {a b : n} (o : l a < l b) : twoRho l ⊤ a < twoRho l ⊤ b := by
  simpa [← sum_boole, ← sum_sub_distrib] using sum_lt_sum (by lia) (by grind)

@[fun_prop] lemma analyticAt_matrix_inv (h : s.det ≠ 0) : AnalyticAt ℂ (·⁻¹) s :=
  by simpa [nonsing_inv_eq_ringInverse] using! analyticAt_inverse (s.nonsingInvUnit h.isUnit)

lemma fderiv_eq_of_borel_equivariant {f o w D i j} (hf : HasFDerivAt (𝕜 := ℂ) f D s) (hY : o j ≤
  o i) (m : ε i = ε j) (c : _ → _) (h : ∀ᶠ x in nhds s, ∀ b ∈ blockDiagAlg ε, IsBorelMatrix (-o) b →
  x = c b → f x = diagChar w b * f s)
  (e : ∀ t : ℂ, s + t • v = c (1 + t • single i j 1) := by simp [mul_add, add_mul, -smul_single])
  : D v = ite (i = j) (w i : ℂ) 0 * f s := by simpa [single, ite_and, comm] using
  ((hf.hasLineDerivAt v).unique (((HasDerivAt.fun_finsetProd fun _ _ ↦ (hasDerivAt_zpow _ _ (by
  simp)).comp 0 ((hasDerivAt_mul_const _).const_add _)).mul_const _).congr_of_eventuallyEq (.mp
  (ContinuousAt.eventually_ne (by fun_prop) (by simp)) (.mono (Continuous.tendsto' (by fun_prop) _ s
  (by simp) h) fun t ↦ (· _ (by simp; grind) ⟨by simp; grind, ·⟩ (e t))))))

variable {ε} (g : USign ε)

lemma isAnalyticFamily_flenstedJensen (l : HCParam ε) {a} (h : AnalyticAt ℂ a g.val.val) (e : a g =
  blockDiagPart ε g) : IsAnalyticFamily (fun x (k : maxCompactU
  ε) ↦ weightMinors l.lowestKType (a x * k) * conj (weightMinors l.lowestKType k) / weightMinors
  (-paramAddRho l) (k.val.val.valᴴ * ((a x)⁻¹ * x) * k)) g :=
  by
    simp only [conj_weightMinors]
    apply IsAnalyticFamily.of_analyticAt (.prodMk ..) fun (x, y, z) ↦ weightMinors _ (a x *
  y) * weightMinors _ z / weightMinors _ (z * ((a x)⁻¹ * x) * y) <;> fun_prop (disch := simp_all)

/-- For every integer vector l = 2λ, the function ψ_λ on complex n×n matrices is complex
analytic at every point g of U(diag ε). -/
lemma HCParam.analyticAt_dsCoeff : AnalyticAt ℂ l.dsCoeff g :=
  ((isAnalyticFamily_flenstedJensen g l (by fun_prop) rfl).analyticAt_integral _).div_const

include hg

grind_pattern twoRho_lt_twoRho => paramAddRho l a, paramAddRho l b

lemma HCParam.HasGap.paramAddRho_lt_iff {i j} : paramAddRho l i < paramAddRho l j ↔
  l i < l j := by grind [paramAddRho, HasGap]

lemma HCParam.HasGap.isKDominant_neg_paramAddRho :
  IsKDominant 1 l (-paramAddRho l) := by simp_all [IsKDominant, hg.paramAddRho_lt_iff]

/-- If l = 2λ is a parameter of gap h, then Λ = λ + ρ − 2ρ_c is K-dominant: Λ_j ≤ Λ_i whenever
ε_i = ε_j and l_i > l_j. -/
lemma HCParam.HasGap.isKDominant_lowestKType : IsKDominant ε (-l) l.lowestKType := fun i j e o ↦ by
  suffices 2 * l.lowestKType j - l j - (2 * l.lowestKType i - l i) ≤ #(Ico (l j) (l i)) by aesop
  grw [← card_le_card_of_injOn (fun (i, (j : Fin 2)) ↦ l i - j) (mem_filter_univ · |>.1) fun _ ↦ by
    grind [HasGap, Fin.ext_iff]]
  change -l i < -l j at o
  have order : l j < l i := neg_lt_neg_iff.1 o
  let contribution (a k : n) : ℤ :=
    ((if ε a ≠ ε k ∧ l k < l a then 1 else 0) -
      (if ε a ≠ ε k ∧ l a < l k then 1 else 0)) -
    ((if ε a = ε k ∧ l k < l a then 1 else 0) -
      (if ε a = ε k ∧ l a < l k then 1 else 0))
  have weightSum (a : n) : 2 * l.lowestKType a - l a = ∑ k, contribution a k := by
    simp only [contribution, two_mul_lowestKType, twoRho, ← sum_boole, ← sum_sub_distrib]
    conv_rhs => rw [sum_sub_distrib]
    abel
  rw [weightSum, weightSum, ← sum_sub_distrib, ← sum_boole, Fintype.sum_prod_type]
  push_cast
  apply sum_le_sum
  intro k _
  simp only [Fin.sum_univ_two, Fin.coe_ofNat_eq_mod, Fin.isValue, Nat.zero_mod,
    Nat.cast_zero, sub_zero, Nat.mod_succ, Nat.cast_one, Set.mem_Ico, contribution, e]
  by_cases same : ε j = ε k
  · simp only [ne_eq, same, not_true_eq_false, false_and, true_and, ↓reduceIte]
    split_ifs <;> omega
  · simp only [ne_eq, same, not_false_eq_true, true_and, false_and, ↓reduceIte]
    split_ifs <;> omega

/-- Let l be a parameter of some gap (hypothesis `hg`), a and b block diagonal for ε with a⁻¹g and
b⁻¹g of positive definite hermitian part. Then Ξ(b, b⁻¹g) = Ξ(a, a⁻¹g), Ξ = `flenstedJensen` (for
any matrix g). -/
lemma flenstedJensen_eq_of_accretive {g a b} (ha : a ∈ blockDiagAlg ε) (h1 :
  (a⁻¹ * g).IsAccretive) (hb : b ∈ blockDiagAlg ε) (h2 : (b⁻¹ * g).IsAccretive) :
  l.flenstedJensen b (b⁻¹ * g) = l.flenstedJensen a (a⁻¹ * g) := by
  have x s (F : Matrix n n ℂ → _ → ℂ) (h : ∀ k : maxCompactU ε, AnalyticAt ℂ F.uncurry (s,
    k.val.val.val) := by fun_prop (disch := simp [*, maxCompactU.coe_inv])) : ∃ d, HasFDerivAt (∫ k,
    F · k ∂haarK ε) (strongIntegral (haarK ε) (evalCLM ℂ) ∘L d) s ∧ ∀ k, HasFDerivAt (F · k.val)
    (evalCLM ℂ k ∘L d) s := have ⟨_, ⟨_, h⟩, e⟩ := IsAnalyticFamily.of_analyticAt (by fun_prop) _ h
    ⟨_, by constructor <;> intros <;> exact ((ContinuousLinearMap.hasFDerivAt _).comp _
      h.hasFDerivAt).congr_of_eventuallyEq (e.mono (by simp_all [strongIntegral_eval]))⟩
  obtain ⟨H, I, _, _, h1, h2⟩ := @IsAccretive.det_ne_zero_and_inv_mul (k := g), hg.neg.injective,
    hg.isKDominant_lowestKType, (by simp_all [IsKDominant, hg.paramAddRho_lt_iff] :
    IsKDominant ε (-l) (paramAddRho l)), h1.det_ne_zero_and_inv_mul, h2.det_ne_zero_and_inv_mul
  let Φ a y := weightMinors l.lowestKType (a * y) * weightMinors l.lowestKType y⁻¹ / weightMinors
    (paramAddRho l) (y⁻¹ * (g⁻¹ * a) * y)
  simp only [flenstedJensen, conj_weightMinors, ← maxCompactU.coe_inv, det_mul, det_nonsing_inv,
    Ring.inverse_eq_inv', ne_eq, mul_eq_zero, inv_eq_zero, GeneralLinearGroup.det_ne_zero, or_self,
    not_false_eq_true, weightMinors_neg, Matrix.mul_inv_rev, isUnit_iff_ne_zero,
    nonsing_inv_nonsing_inv, ← mul_assoc _ (_ * _), h2, H, h1]
  congr 1
  refine (LipschitzOnWith.zero_iff _).1 ((convex_iff_forall_pos.2 fun _ x _ y _ _ a b _ ↦ by
    simpa [IsAccretive, mul_add, add_add_add_comm] using! (x.smul a).add (y.smul b) :
    Convex ℝ {a : blockDiagAlg ε |
    (g⁻¹ * a).IsAccretive}).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := 0) (fun a (h :
    IsAccretive _) ↦ (x a.val Φ).elim fun d ⟨f, e⟩ ↦ (f.comp_hasFDerivWithinAt a (blockDiagAlg
    ε).toSubmodule.subtypeL.hasFDerivWithinAt).congr_fderiv ?_) (by simp)) ⟨_, hb⟩ h2.2 ⟨_, ha⟩ h1.2
  ext ⟨X, m⟩; let s : Finset _ := {(i, j) | ε i = ε j ∧ l i < l j}
  let P := fun (i, j) y ↦ Φ a y * (entryLinearMap ℂ ℂ i j).toContinuousLinearMap ((a * y)⁻¹ * X * y)
  choose D G E using (x 1 fun x y ↦ P · (y * x))
  simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Subalgebra.toSubmodule_subtype,
    LinearMap.coe_ofClass, Pi.zero_apply, _root_.zero_apply]
  erw [(_ : d X = ∑ p ∈ s, D p (single p.1 p.2 1)), map_sum, sum_eq_zero fun p o ↦
    fderiv_eq_on_blockDiagAlg (G p) 0 (fun _ h ↦ funext (integral_mul_right_eq_self
    (μ := haarK ε) (P p ·) ⟨_, h ·⟩) ▸ deriv_const ..) (by simp; grind)]
  ext k
  simp only [coe_sum, Finset.sum_apply]
  have y := mem_blockDiagAlg.1 (mul_mem (mul_mem (blockDiagAlg.inv_mem
    (mul_mem a.property (mem_maxCompactU.1 k.property))) m) (mem_maxCompactU.1 k.property));
    set Y := _ * X * _
  let c := LinearMap.mulLeftRight ℂ (a.val * k, k⁻¹)
  have h4 i j (o : (i, j) ∈ s) := ((E (i, j) k).hasLineDerivAt (single i j 1)).unique
    (((((hasDerivAt_id 0).mul ((hasDerivAt_mul_const (Y j i)).const_sub (Y i i - Y j j))).add_const
    (Y i j)).mul ((e k).hasLineDerivAt (c (single i j 1)))).congr_of_eventuallyEq (
    .of_forall fun t ↦ by
    have ⟨q, _⟩ : (1 + single i j t) * (1 - single i j t) = 1 ∧ ∀ x, ¬(i = x ∧ j = x) := by
      simp [mul_sub, (by grind : j ≠ i)]
    simp +zetaDelta [mul_assoc, *, det_ne_zero_of_right_inverse q, inv_eq_right_inv q,
      IsKDominant.weightMinors_oppBorel_mul
      (ε := ε) I _ _ (by simp; grind) ⟨by simp; grind, det_ne_zero_of_left_inverse q⟩]
    simp [mul_add, sub_mul]; simp [← mul_assoc, ← mul_smul_comm]; ring))
  rw [sum_congr rfl (h4 ·.1 _), (by simp +zetaDelta [mul_assoc, *, ← matrix_eq_sum_single] : X =
    c (∑ ⟨i, j⟩ : n × n, Y i j • single i j 1)), map_sum, map_sum, ContinuousMap.sum_apply,
    ← s.sum_compl_add_sum]
  simp +contextual only [compl_filter, ↓not_and_or, not_lt, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, sum_filter, ite_or, ne_eq, not_false_eq_true, y, zero_mul,
    ite_not, by
    simpa using fun i j (o : l j ≤ l i) q ↦
      fderiv_eq_of_borel_equivariant ε (w := l.lowestKType - paramAddRho l) (v := c (single i j 1))
      (e k) o q c (by simp +contextual +zetaDelta [← mul_assoc, zpow_sub₀,
      IsBorelMatrix.diag_ne_zero I, *, field, IsKDominant.weightMinors_mul_borel (ε := ε) I])
      (by simp [c, ↓map_add, ↓map_smul]), lowestKType, twoRho, Int.cast_sub, Int.cast_natCast,
    sub_sub_cancel_left, neg_sub, sub_mul, mul_ite, mul_sub, mul_zero, Fintype.sum_prod_type,
    sub_zero, one_mul, id_eq, mul_neg, neg_zero, add_zero, zero_smul, Pi.mul_apply, sub_self,
    zero_add, ContinuousLinearMap.comp_apply, evalCLM_apply, sum_add_distrib, sum_sub_distrib,
    add_left_inj, s]
  nth_rw 3 [sum_comm]; simp [sum_ite, eq_comm, mul_left_comm (Y ..)]

/-- Independence of the splitting: for a parameter l = 2λ of some gap, g in U(diag ε) and a
block diagonal matrix a such that a⁻¹g has positive definite hermitian part, ψ_λ(g) is the
normalised integral `HCParam.flenstedJensen` at (a, a⁻¹g). -/
lemma dsCoeff_eq_flenstedJensen {g : USign ε} {a} (ha : a ∈ blockDiagAlg ε) (h :
  (a⁻¹ * g).IsAccretive) : l.dsCoeff g = l.flenstedJensen a (a⁻¹ * g) :=
  flenstedJensen_eq_of_accretive hg ha h (blockDiagPart_mem _) (by simp)

end GRH
