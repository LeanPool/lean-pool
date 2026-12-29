/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.FlenstedJensen.RepresentationDefs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Reduction.MahlerForms

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: reduction theory, namely Mahler-Godement compactness, finite covolume and adelic
Minkowski theorems. Only unitary groups over CM fields are treated, by counting reduced bases, and
Weil's convergence criterion is given only when twice the number of vectors is below the rank.
Minkowski's second theorem and the class number come with crude explicit bounds. Source: A. Borel,
Some finiteness properties of adele groups over number fields, Publ. IHES 16 (1963), pp. 5–30,
4.5-5.8; A. Weil, Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113
(1965), pp. 1–87, Prop. 8; Bombieri-Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Haar measure on the adelic unitary group and on its automorphic quotient. Finite covolume
of unitary groups and Weil's convergence criterion for 2t < n. Automorphic functions, forms of a
type, Petersson product, theta kernels, right convolution at infinity. -/

@[expose] public section

namespace GRH

noncomputable section

open Finset ENNReal Fintype MatMul Matrix MeasureTheory Set Submodule

deriving instance MeasurableMul₂, MeasurableInv for G

attribute [-instance] instSecondCountableTopologySubtypeMem_new

variable {E : Type} {n : Type} [Field.{0} E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  {s : n → _}

/-! `GInf` and `G` carry product measures (`volume`): compact-dual measure at the infinite places,
and the Haar measure on `Gf` that gives `Kf` mass one. -/

instance : (@volume (G E s) _).IsHaarMeasure := Measure.prod.instIsHaarMeasure ..

instance : @SFinite (G E s) _ volume := inferInstance

variable {E n : Type} [Field.{0} E] [CMType E] [Fintype n] {s : n → _} in
/-- The measure on G that computes integrals over the quotient Γ\G for the space V: Haar measure
weighted by a chosen cutoff for counting measure on Γ. -/
abbrev Space.quotMeasure (V : Space E n s) := V.Γ.qms

variable {E' n' : Type*} {E n : Type} [Field.{0} E] [CMType E] [Fintype n] {s : n → ℤˣ}
  (V : Space E n s)

/-- For a compact set B of adelic n × n matrices there is a finite C such that, for all integers
x_i, at most C·2^{f∑_{i,j} max(x_i+x_j,0)} hermitian T over E lie in B after scaling T_ij by
2^{−(x_i+x_j)} at infinity; f counts infinite places. -/
lemma encard_hermitian_le [Field E'] [CMType E'] [Fintype n'] {B} (hB : IsCompact B) : ∃ C ≠ ∞,
  ∀ x : n' → ℤ, {T | Tᴴ = T ∧ (of fun i j ↦ ↑(twoAtInfinity E' ^ (-(x i + x j))) * toAdele (T i j :
  E')) ∈ B}.encard ≤ C * .ofReal ((2 ^ numInfPlaces E') ^ ∑ i, ∑ j, (x i + x j).toNat) :=
  exists_isUnit_sub_star.elim fun θ h ↦ ((rpow_left_surjective two_ne_zero).exists.1
  (encard_le_of_dyadic_box (α := Matrix n' n' E' × Matrix n' n' E')
    ((hB.add (hB.smul (toAdele (θ : E')))).image_auto vec (by fun_prop [vec])))).imp
  fun C ↦ .imp (by simp) fun k x ↦ by
  let good : Set (Matrix n' n' E') :=
    {T | Tᴴ = T ∧
      (of fun i j ↦ ↑(twoAtInfinity E' ^ (-(x i + x j))) * toAdele (T i j)) ∈ B}
  change (good.encard : ℝ≥0∞) ≤ _
  grw [← ENNReal.pow_le_pow_left_iff two_ne_zero, sq, ← ENat.toENNReal_mul, ← encard_prod]
  have bound := k (x · + x ·).uncurry (S := good ×ˢ good)
    (fun (S, T) ↦ (S + θ • T).vec)
    (fun (T, U) a (S, R) c e ↦ by
      have := congr(star $e)
      simp [good, ← ext_iff, ↓funext_iff] at *
      grind)
    (fun T a ↦ ⟨_, add_mem_add a.1.2 (smul_mem_smul_set a.2.2), by ext1 ⟨⟩; simp; ring_nf⟩)
  simpa [mul_pow, sum_prod_type, ← pow_mul] using bound

namespace Space

lemma ideleAbs_det_x [Field n'] [CMType n'] [Fintype E'] {s} (V : Space n' E' s) : ideleAbs
  V.x.det = 1 := by simpa [field, pow_eq_one_iff_of_nonneg] using congr(ideleAbs $(show (star V.x *
  .map toAdele V.isUnit_J.unit * V.x) ^ 2 = 1 by ext1; simp [sq, star, V.gram_point]).det)

private lemma profileExponent {n t : Type*} [Fintype n] [Fintype t]
    (x : n → ℤ) (σ : Equiv.Perm n) (c d : ℤ)
    (h : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ x (σ i) + x i - d)
    (hy : ∀ i, x (σ i) + x i ≤ (∑ j, x j) + (∑ j, x j) - card n * d + d)
    (hx : ∑ i, x i ≤ c) (z : Nonempty n → 2 * card t < card n) :
    let K := 9 * (2 * c - card n * d + |d|).toNat
    let W a j := (a - x j).toNat
    card t * ((∑ i, (-x i).toNat) * 2) + (∑ i, (x i).natAbs.div2) +
        (∑ i, ∑ j, (x i + x j).toNat) ≤
      (card n + 1) ^ 2 * K + (∑ i, ∑ j, W (x i) j) * 2 := by
  intro K W
  have profile : ∑ i, (2 * (x i).natAbs.div2 + ∑ j, 2 * (W 0 (σ i) + (x i + x j).toNat)) ≤
      ∑ i, (K + W 0 i + W 0 (σ i) + ∑ j, (W (x i) j + 3 * W (x i) (σ j) + K)) := by
    clear * - h hy hx
    gcongr <;> grind
  have rankBound := sum_mono fun i ↦ mul_le_mul_left (z ⟨i⟩) (W 0 i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, card_univ] at profile
  have permuteZero : (∑ i, W 0 (σ i)) = ∑ i, W 0 i := Equiv.sum_comp σ (W 0)
  have permuteRow (i : n) : (∑ j, W (x i) (σ j)) = ∑ j, W (x i) j :=
    Equiv.sum_comp σ (W (x i))
  simp only [permuteZero, permuteRow] at profile
  simp only [← Finset.mul_sum, Nat.succ_eq_add_one] at rankBound
  have negativeSum : ∑ i, W 0 i = ∑ i, (-x i).toNat := by simp [W]
  rw [← negativeSum]
  nlinarith only [profile, rankBound, Nat.zero_le K, Nat.zero_le (card n * K)]

/-- For V = (J, x), a compact set Ω of adelic n×t matrices and 2t < n (or n = 0), the number of
rational n×t matrices ξ with (xgx⁻¹)⁻¹ξ ∈ Ω has finite integral in g over Γ\G for
`Space.quotMeasure`.

Known result: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
theorems. -/
lemma lintegral_encard_ne_top {t} [Fintype t] {Ω} (hΩ : IsCompact Ω) (z : Nonempty n → 2 * card t <
    card n) : ∫⁻ g, {ξ : Matrix n t E | (V.toRatCoords g).val⁻¹.val * ξ.map toAdele ∈ Ω}.encard
  ∂V.quotMeasure ≠ ⊤ := ne_of_lt ((exists_isCompact_profileBases E n).rec fun M ⟨c, hM, h₀⟩ ↦ by
  have hN := (hM.mul
    (isCompact_setOf_le_ideleAbs_det isCompact_closedBall_prod_integral.matrix one_pos)).union hM
  choose S hS s using exists_compact_gram_entry hN isCompact_singleton
  let coordinates (p : GL n (𝔸 E) × Matrix n t (𝔸 E)) (ji : t × n) : 𝔸 E :=
    ((p.1⁻¹).val * V.x.inv * p.2) ji.2 ji.1
  have continuousInverse : Continuous
      (fun p : GL n (𝔸 E) × Matrix n t (𝔸 E) ↦ (↑p.1⁻¹ : Matrix n n (𝔸 E))) :=
    Units.continuous_val.comp continuous_fst.inv
  have coordinatesContinuous : Continuous coordinates := by
    apply continuous_pi
    intro ji
    change Continuous (fun p : GL n (𝔸 E) × Matrix n t (𝔸 E) ↦
      ((p.1⁻¹).val * V.x.inv * p.2) ji.2 ji.1)
    fun_prop
  obtain ⟨⟨d, hd⟩, ⟨C, _, k⟩, ⟨C₁, _, h₁⟩, b⟩ := exists_eq_zero_of_zpow_mul_mem hS,
    encard_hermitian_le (n' := n) hS.matrix,
    encard_le_of_dyadic_box ((hM.prod hΩ).image_auto coordinates coordinatesContinuous),
    G.isClosedEmbedding_mat.isCompact_preimage ((hN.mul hN.inv).image_auto (·.val))
  let K := 9 * (2 * c - card n * d + |d|).toNat
  let rootBound : ℝ≥0∞ :=
    .ofReal (((2 * NumberField.rootDiscr E) ^ numInfPlaces E) ^ card (n × n))
  choose! A r a hr using (@id <| ∃ g, ∃ Z ∈ profileBases _ · (V.move g).x, star Z.val * V.J * Z = ·)
  let gram (x : n → ℤ) : Set (Matrix n n E) :=
    {T | Tᴴ = T ∧
      (of fun i j ↦ ↑(twoAtInfinity E ^ (-(x i + x j))) * toAdele (T i j)) ∈ S.matrix}
  let growth (x : n → ℤ) : ℝ≥0∞ :=
    .ofReal ((2 ^ numInfPlaces E) ^ ∑ i, ∑ j, (x i + x j).toNat)
  let weight (x : n → ℤ) : ℝ≥0∞ :=
    (∏ i, (2 ^ numInfPlaces E)⁻¹ ^ (x i).natAbs.div2) *
      (C₁ * (2 ^ (numInfPlaces E * (card n).succ ^ 2 * K) * rootBound)) / growth x
  have measurableWeight (p : Σ x, Elem (gram x)) :=
    (@measurable_const ℝ≥0∞ _ (borel _) _ (weight p.1)).indicator
      (measurable_const_mul (A p.1 p.2.val)⁻¹ b.measurableSet)
  grw [lintegral_mono fun g ↦ ?_, lintegral_orbitMeasure_lintegral
    (.tsum (L := .unconditional _) measurableWeight),
    lintegral_tsum (measurableWeight · |>.aemeasurable), lintegral_indicator_const_le]
  focus
    simp only [union_inv, measure_preimage_mul, tsum_sigma', ENNReal.tsum_const,
      ENat.card_coe_set_eq] at b ⊢
    have cancel (x : n → ℤ) (v₀ : ℝ≥0∞) : C * growth x * (weight x * v₀) ≤
        C * ((∏ i, (2 ^ numInfPlaces E)⁻¹ ^ (x i).natAbs.div2) *
          (C₁ * (2 ^ (numInfPlaces E * (card n).succ ^ 2 * K) * rootBound))) * v₀ := by
      rw [show C * growth x * (weight x * v₀) = C * (growth x * weight x) * v₀ by ac_rfl]
      exact mul_le_mul' (mul_le_mul' le_rfl ENNReal.mul_div_le) le_rfl
    grw [k, cancel, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      @tsum_prod_le_prod_tsum _ _ ℤ ((2 ^ numInfPlaces E)⁻¹ ^ ·.natAbs.div2),
      le_of_add_le_left (tsum_nat_add_neg (by simp)).ge]
  swap
  focus
    choose x Y v hx using h₀ _
    have ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero ((star Y * V.isUnit_J.unit * Y).det_ne_zero
      ∘ (det_apply _).trans)
    have h i m := sub_nonneg.2 (not_lt.1 (prod_ne_zero_iff.1 (right_ne_zero_of_smul hσ) i m
      <| hd _ · (s (V.move g).gram_point (.inr v) ..))); have hy i := single_le_sum h (mem_univ i)
    grw [h₁ (-x ·.2) _
      (vec_bijective.1.comp Y⁻¹.val.mul_right_injective_of_invertible).injOn fun ξ _ ↦
      ⟨(_, _), ⟨v, ‹_›⟩, by
        have mapInverse : ((GeneralLinearGroup.map toAdele Y)⁻¹).val = (Y⁻¹.val).map toAdele :=
          (congrArg (fun u : GL n (𝔸 E) ↦ u.val)
            (map_inv (GeneralLinearGroup.map toAdele) Y)).symm
        have inverseEquality : (Y.val.map toAdele)⁻¹ = (Y⁻¹.val).map toAdele :=
          (Matrix.coe_units_inv (GeneralLinearGroup.map toAdele Y)).symm.trans mapInverse
        have productEquality : (Y.val.map toAdele)⁻¹ * ξ.map toAdele =
        ((Y.val)⁻¹ * ξ).map toAdele := by
          rw [inverseEquality, ← Matrix.map_mul, Matrix.coe_units_inv]
        funext p
        simp [coordinates, dyadicDiag, move, toRatCoords, Matrix.mul_assoc,
          productEquality, -Matrix.map_mul]⟩,
      lintegral_count, tsum_comm, ← tsum_prod, ← tsum_comp_le_tsum_of_injective (f :=
      fun Z : profileBases _ x _ ↦ ⟨⟨x, _, IsSelfAdjoint.conjugate' V.conjTranspose_J _, s (V.move
      g).gram_point Z.property⟩, _,
      ⟨_, gram_mul_of_gram_eq (hr x _ ⟨_, _, Z.property, rfl⟩) (gram_inv_of_gram_eq rfl)⟩,
      rfl⟩) (by simp +contextual [Function.Injective, V.ratEmbed_injective.eq_iff]), funext fun Z ↦
      indicator_of_mem (by exact ⟨_, Set.mul_mem_mul (a x _ ⟨_, _, Z.property, rfl⟩)
      (inv_mem_inv.2 Z.property), by simp [move, ratEmbed, toRatCoords, G.mat, U.map]⟩) _]
    let W a j := (a - x j).toNat
    simp only [sum_sub_distrib, sum_add_distrib, ne_eq, coe_univ, Set.subset_univ, σ.sum_comp,
      sum_const, card_univ, Int.nsmul_eq_mul, tsub_le_iff_right, ideleAbs_det_x, Std.le_refl,
      forall_const] at hy hx
    simp only [Nat.succ_eq_add_one, Nat.ofNat_nonneg, pow_nonneg, ofReal_pow, ofReal_ofNat,
      ENNReal.tsum_const, ENat.card_coe_set_eq, ge_iff_le, weight, growth]
    have reorder (q t p : ℝ≥0∞) :
        q * p * (C₁ * (t * rootBound)) = C₁ * (t * (rootBound * q) * p) := by ac_rfl
    let scale := dyadicDiag (E := E) (fun ij : n × n ↦ W (x ij.1) ij.2)
    let box : Set (n × n → E) := {ξ | ∀ i,
      (scale⁻¹.val *ᵥ (toAdele ∘ ξ)) i ∈ Metric.ball 0 1 ×ˢ (Ô E : Set (𝔸f E))}
    have boxCount : ENNReal.ofReal (ideleAbs scale.det) ≤ rootBound * box.encard :=
      minkowski_first scale
    grw [mul_div, ← mul_assoc, reorder, ← mul_div,
      ← encard_image_le (Y.inv * ·.val - 1 |>.vec), ← encard_mono (a := box) fun u k ↦ ?_,
      ← boxCount, ideleAbs_det_dyadicDiag_natCast,
      prod_pow_eq_pow_sum, ← ENNReal.inv_pow, ← division_def]
    focus
      have exponentBound :
          card t * ((∑ i, (-x i).toNat) * 2) + (∑ i, (x i).natAbs.div2) +
              (∑ i, ∑ j, (x i + x j).toNat) ≤
            (card n + 1) ^ 2 * K + (∑ i, ∑ j, W (x i) j) * 2 :=
        profileExponent x σ c d h hy hx z
      simp only [← pow_mul, sum_prod_type, Finset.sum_const, nsmul_eq_mul,
        card_univ, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      apply mul_le_mul' le_rfl
      rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inr (by finiteness)),
        ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inr (by finiteness))]
      simp only [← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      convert Nat.mul_le_mul_left (numInfPlaces E) exponentBound using 1 <;> push_cast <;> ring_nf
    have e (p : n × n) (ordering : x p.1 ≤ x p.2) : u p = 0 := by
      have zeroExponent : W (x p.1) p.2 = 0 := Int.toNat_of_nonpos (sub_nonpos.mpr ordering)
      have unscaled : toAdele (u p) ∈ Metric.ball 0 1 ×ˢ (Ô E : Set (𝔸f E)) := by
        simpa [scale, dyadicDiag, ← map_inv, zeroExponent] using k p
      exact eq_zero_of_norm_Φ (algebraMap_mem_Ô.1 unscaled.2) (by
        simpa [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff] using unscaled.1)
    use Y * .mk'' (1 + (of u.curry)ᵀ)
      (by rw [det_eq_one_of_unitriangular (lev := x)] <;> simp +contextual [e]), .inl
      ⟨_, v, _, ⟨fun i j ↦ ?_, by simp [field]⟩, mul_inv_cancel_left ..⟩, by
        simp only [Units.inv_eq_val_inv, coe_units_inv, transpose_of, Units.val_mul,
          GeneralLinearGroup.val_mk'', Matrix.mul_add, mul_one, inv_mul_of_invertible,
          inv_mul_cancel_left_of_invertible, add_sub_cancel_left, vec_of, funext_iff,
          Prod.forall, Function.uncurry_apply_pair]
        exact fun _ _ ↦ rfl
    focus
      have inverseDifference (a b : ℤ) :
          (twoAtInfinity E ^ (a - b))⁻¹ =
            twoAtInfinity E ^ b * (twoAtInfinity E ^ a)⁻¹ := by
        rw [_root_.zpow_sub, _root_.mul_inv_rev, inv_inv]
      have inside := (k (j, i)).imp_left (·.out.le)
      revert inside
      by_cases i = j <;> rcases le_total (x j) (x i) with le | le <;>
        simp [*, scale, dyadicDiag, W, ← map_inv diagGL, -map_inv,
          mul_comm, mul_assoc]
  simp [← tsum_even_add_odd (f := (_ ^ ·.div2)), one_lt_pow₀, tsum_add, b.measure_lt_top, rootBound,
    mul_lt_top_iff, Ne.lt_top, *])

instance isFiniteMeasure_quotMeasure : IsFiniteMeasure V.quotMeasure :=
  ⟨by simpa [ENat.card, Cardinal.mk_eq_one]
  using (V.lintegral_encard_ne_top (t := Empty) isCompact_univ (by simp [card_pos_iff])).lt_top⟩

/-- The function x ↦ ∏_w e_{l_w}(x_w) on G_∞, the product over the infinite places of the
functions `dsKernel` on U(diag s) with parameters l_w. -/
abbrev _root_.GRH.typeKernel (l : _ → n → ℤ) (s : n → _) (x : GInf E s) :=
  ∏ w, dsKernel (l w) (x w)

/-- Right convolution over the real points: R(k)F(g) = ∫_{G_∞} k(x) F(gx) dx, for k on G_∞ and F
on G. -/
def _root_.GRH.realConv (k F : _ → ℂ) (g : G E s) := ∫ x, k x * F (g * (x, 1))

variable (E s) in
/-- The representation of G_f on complex functions on G by right translation. -/
abbrev _root_.GRH.finRightRep : Representation ℂ (Gf E n) (G E s → ℂ) :=
  (rightRegular ..).comp (.inr ..)

/-- A theta kernel θ(ω(g,h)φ) for spaces S, T: a jointly continuous representation ω of both
groups on X and a bounded functional θ, the kernel left invariant under rational points. -/
structure _root_.GRH.ThetaKernel {n'} [Fintype.{0} n'] {t} (X)
    [NormedAddCommGroup X] [NormedSpace ℂ X] (S : Space E n s) (T : Space E n' t) where
  /-- The representation of both adelic groups on the theta data. -/
  ω : G E s × G E t →* X →L[ℂ] X
  /-- The bounded linear functional that evaluates the theta kernel. -/
  θ : X →L[ℂ] ℂ
  continuous : Continuous ↿(ω · ·)
  rat_mul {γ γ'} : γ ∈ S.Γ → γ' ∈ T.Γ → ∀ g k φ, θ (ω (γ * g, γ' * k) φ) = θ (ω (g, k) φ)

attribute [fun_prop] ThetaKernel.continuous

/-- F on G is automorphic: continuous, left Γ-invariant, and right invariant under some open
subgroup of G_f. -/
structure IsAutomorphic (F : G E s → ℂ) where
  continuous : Continuous F
  rat_mul : V.Γ.FixesLeft F
  exists_level : ∃ K : OpenSubgroup _, HasLevel F K

lemma isAutomorphic_const c : V.IsAutomorphic fun _ ↦ c := by use ?_ <;> continuity

/-- The Petersson product ⟨F, F'⟩ = ∫_{Γ\G} conj(F) F', taken with the measure
`Space.quotMeasure`. -/
def petersson (F F' : G E s → ℂ) := ∫ g, starRingEnd ℂ (F g) * F' g ∂V.quotMeasure

attribute [local simp] petersson realConv funext_iff mul_assoc

/-- F is a form of type e, for a function e on G_∞: F is automorphic, bounded, and R(e)F = F if
e is integrable. -/
structure IsForm (e : GInf E s → ℂ) (F : G E s → ℂ) extends V.IsAutomorphic F where
  bounded : ∃ C, ∀ g, ‖F g‖ ≤ C
  realConv_eq : Integrable e → realConv e F = F

variable {V} {F F' : G E s → ℂ} (V' : Space E n s) (e : GInf E s → ℂ)

/-- If F and F' are automorphic functions on G for V, and f : ℂ × ℂ → ℂ is jointly continuous,
then g ↦ f(F(g), F'(g)) is automorphic for V. -/
lemma IsAutomorphic.map₂ (h : V.IsAutomorphic F) (h' : V.IsAutomorphic F') (f : _ → _ → ℂ)
    (c : Continuous ↿f := by fun_prop) : V.IsAutomorphic fun g ↦ f (F g) (F' g) := by
  obtain ⟨⟨_, _, ⟨K⟩⟩, _, _, ⟨L⟩⟩ := h, h'
  use by fun_prop, ?_, K ⊓ L <;> aesop

lemma IsAutomorphic.conj (h : V.IsAutomorphic F) : V.IsAutomorphic (star F) := h.map₂ h fun _ ↦ star

lemma IsAutomorphic.comp_mul_right (h : V.IsAutomorphic F) a :
  V.IsAutomorphic (F <| · * a) := have ⟨_, _, K, k⟩ := h
  ⟨by fun_prop, by aesop, K.comap (MulAut.conj a.2⁻¹) (.mul_const (by fun_prop) _),
                                        fun _ r _ ↦ .trans (by aesop) (k _ r _)⟩

/-- The Petersson product is definite: an automorphic function F that is square integrable on
Γ\G and has ⟨F, F⟩ = 0 vanishes everywhere. -/
lemma IsAutomorphic.eq_zero_of_petersson_self (h : V.IsAutomorphic F) (b :
  MemLp F 2 V.quotMeasure) (e : V.petersson F F = 0) : F = 0 := by
  apply h.continuous.ext_on
    (dense_of_ae_orbitMeasure _ ((integral_eq_zero_iff_of_nonneg _ b.integrable_norm_pow').1
    _)) (by fun_prop)
  · simp_all only [petersson, RCLike.conj_mul, Complex.coe_algebraMap, EqOn, Pi.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero,
      mem_ofPred_eq, implies_true]
  · simp_all only [petersson, RCLike.conj_mul, Complex.coe_algebraMap, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, Subtype.forall,
      Subgroup.mk_smul, smul_eq_mul, h.rat_mul, implies_true]
  · simp_all only [petersson, RCLike.conj_mul, Complex.coe_algebraMap, Pi.le_def, Pi.zero_apply,
      norm_nonneg, pow_succ_nonneg, implies_true]
  · simp_all only [petersson, RCLike.conj_mul, Complex.coe_algebraMap]
    assumption_mod_cast

lemma IsForm.isBoundedMeasurable {e} {F : G E s → ℂ} (k : V.IsForm e F) : IsBoundedMeasurable F :=
  .of k.bounded k.toIsAutomorphic.continuous

lemma IsForm.memLp {e} (k : V.IsForm e F) : MemLp F 2 V.quotMeasure :=
  k.isBoundedMeasurable.memLp_top.mono_exponent le_top

lemma IsForm.comp_mul_right {e} (k : V.IsForm e F) a :
    V.IsForm e (F <| · * (1, a)) := by use k.toIsAutomorphic.comp_mul_right _ <;> cases k <;> aesop

/-- The complex vector space of forms of type e for the space V, as a type; it carries the
Petersson inner product. -/
def Form : Type :=
  ↥(show Submodule ℂ (G E s → ℂ) from
    ofLinearComb {F : G E s → ℂ | V'.IsForm e F}
      ⟨0, isAutomorphic_const .., ⟨0, by simp⟩, by simp [realConv]⟩ fun F h F' k x y ↦ by
    refine ⟨h.map₂ k.toIsAutomorphic (x * · + y * ·), ?_, ?_⟩
    · refine ⟨‖x‖ * h.bounded.choose + ‖y‖ * k.bounded.choose, fun g ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      grw [norm_add_le, norm_mul, norm_mul, h.bounded.choose_spec, k.bounded.choose_spec]
    · have integrable (F : G E s → ℂ) (h : V'.IsForm e F) i :=
        (And.intro (h.realConv_eq i) fun g ↦
          (h.isBoundedMeasurable.integrable_mul_comp i (g * ⟨·, 1⟩)).const_mul)
      simp_all [mul_add, integral_add, mul_left_comm]) deriving AddCommGroup, Module ℂ

instance : CoeFun (V'.Form e) fun _ ↦ G E s → ℂ := ⟨(·.val)⟩

instance peterssonCore : InnerProductSpace.Core ℂ (V'.Form e) := by
  have k (F F' : V'.Form e) :=
    (integral_congr_ae (F.property.memLp.coeFn_toLp.comp₂ (inner ℂ)
        F'.property.memLp.coeFn_toLp)).symm
  refine ⟨⟨⟨(fun F F' : V'.Form e ↦ V'.petersson F F')⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp_all only [RCLike.inner_apply, ↓← L2.inner_def, petersson, mul_comm, inner_conj_symm,
      implies_true]
  · simp_all only [RCLike.inner_apply, ↓← L2.inner_def, petersson, mul_comm,
      inner_self_eq_norm_sq_to_K, Lp.norm_toLp, Complex.coe_algebraMap, sq, RCLike.mul_re,
      RCLike.re_to_complex, Complex.ofReal_re, RCLike.im_to_complex, Complex.ofReal_im,
      mul_zero, sub_zero]
    bound
  · simp_all only [RCLike.inner_apply, ↓← L2.inner_def, petersson, mul_comm, ← inner_add_left]
    bound
  · simp_all only [RCLike.inner_apply, ↓← L2.inner_def, petersson, mul_comm, ← inner_smul_left]
    bound
  · rintro ⟨_, h⟩
    exact Subtype.ext ∘ h.eq_zero_of_petersson_self h.memLp

instance : NormedAddCommGroup (V'.Form e) := (peterssonCore ..).toNormedAddCommGroup

instance : InnerProductSpace ℂ (V'.Form e) := .ofCore _

/-- The representation of G_f on forms of type e by right translation. -/
def formRep (V : Space E n s) (e : GInf E s → ℂ) : Representation ℂ (Gf E n) (V.Form e) :=
  (finRightRep ..).subrepresentation _ fun _ _ ↦ (·.comp_mul_right _)

end Space

end

end GRH
