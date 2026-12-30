/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.ZerosCostDegree
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.BesselOrthonormal
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.FrameNorm
public import LeanPool.GeneralizedRiemannHypothesis.New.DiscreteSeries.TwoFactorSetup

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Record tying a Bessel system to its weight, degree and discrete series projector. Point
of controlled size, from Lagrange weights, where the Bessel phases cancel. A discrete series Bessel
function explicitly large at a point where phases cancel. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Matrix

/-- A fixed unitary matrix p with pᴴJ₁p the diagonal matrix of the signs ε, where J₁ =
`Shape.J₁`. -/
class Frame (𝔰 : Shape) (ε :
  outParam _) extends SignFrame 𝔰.J₁ ε where mem_unitary : p.val ∈ unitary _

/-- B has type (l, kw): degree given by Weyl's dimension formula for l, full function transforming
under U(κ) by weight kw and fixed by right integration against `dsKernel` ε l. -/
structure Filling.IsBessel {𝔰 ε b f} [Frame 𝔰 ε] (B : BesselSystem 𝔰 b f) (l : HCParam ε) kw where
  deg_eq : B.deg = weylDimensionPoly l
  equiv_schur : letI V := WeylIndex 𝔰.κ fun _ : Unit ↦
      kw; ∃ (A : Matrix V ..) (A' : Matrix B.I V ℂ), A * A' = 1 ∧ A' * A = 1 ∧ ∀ g y,
      A *ᵥ B.W .full (toBesselH 𝔰 1 g * y) = (schur _ fun _ ↦ gᵀ)ᵀ *ᵥ A *ᵥ B.W .full y
  kernel_fix y i : ∫ x, l.dsKernel x * B.W .full (y * frameEquiv.symm x) i = B.W .full y i

open Fin Subgroup Complex ComplexConjugate Filling Finset IsHermInvolution MatMul MeasureTheory
  Norms.L2Operator
variable (𝔰 : Shape)

/-- The group S = H𝐔 as a graph: the pairs (g, h) in G₁ × U(κ) with h⁻¹g in the unipotent group
𝐔, h embedded in G₁ by `embedH`. -/
noncomputable def Shape.besselGraph : Subgroup (𝔰.G₁ × U (1 : Matrix 𝔰.κ _ ℂ)) := .ofDiv
    {s | (embedH s.2)⁻¹ * s.1 ∈ besselU} ⟨1, by simp⟩ fun _ a t b ↦ by
  simpa [mul_assoc] using (besselS_le_normalizer_besselU
    (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem t.2)) _).1 (mul_mem a (inv_mem b))

instance : IsClosed (SetLike.coe 𝔰.besselGraph) := by
  change IsClosed ((fun s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦ (embedH s.2)⁻¹ * s.1) ⁻¹'
    ((besselU : Subgroup 𝔰.G₁) : Set 𝔰.G₁))
  exact (isClosed_of_entries_eq_one mem_besselU).preimage (by fun_prop)

attribute [simp] ofDiv

/-- The homeomorphism 𝐔 × U(κ) → S (S = `Shape.besselGraph`) sending (u, h) to the pair (hu, h). -/
@[simps!] noncomputable def Shape.besselGraphChart :=
  (.mk ⟨fun q ↦ ⟨(embedH q.2 * q.1.val, q.2), by simp [besselGraph]⟩,
  fun s ↦ (⟨_, s.property⟩, s.val.2), by simp_intro _, by
  simp_intro _⟩ : besselU × _ ≃ₜ 𝔰.besselGraph)

/-- The measure on S = `Shape.besselGraph` that is the image, under (u, h) ↦ (hu, h), of the
product of `Shape.besselHaar` on 𝐔 and the compact dual measure on U(κ). -/
noncomputable def Shape.besselGraphMeasure := (𝔰.besselHaar.prod volume).map 𝔰.besselGraphChart

instance : 𝔰.besselGraphMeasure.IsOpenPosMeasure :=
  𝔰.besselGraphChart.continuous_toFun.isOpenPosMeasure_map 𝔰.besselGraphChart.surjective

instance Shape.besselGraphMeasure_finiteOnCompacts :
  IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure := Measure.IsFiniteMeasureOnCompacts.map ..

lemma Shape.measurePreserving_besselGraph_mul_right : ∀ t : 𝔰.besselGraph,
    MeasurePreserving (· * t) 𝔰.besselGraphMeasure 𝔰.besselGraphMeasure :=
  (reindex_equiv 𝔰.besselGraphChart).1.2 fun t ↦
    (𝔰.besselGraphChart.measurable.measurePreserving _).of_semiconj
      (((measurePreserving_conj_bessel mem_besselU besselS_le_normalizer_besselU
        (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem t.2⁻¹))).mul_right _ t.1).prod
        (measurePreserving_mul_right _ t.2)) (by intro; ext1; simp; group) (by fun_prop)

instance Shape.besselGraphMeasure_isMulRightInvariant : 𝔰.besselGraphMeasure.IsMulRightInvariant :=
  ⟨fun t ↦ (𝔰.measurePreserving_besselGraph_mul_right t).map_eq⟩

variable {𝔰} (s : 𝔰.besselGraph) {x : 𝔰.G₁} {ε} [p : Frame 𝔰 ε]

@[simp] lemma besselGraph_fst_mem_besselS : s.val.1 ∈ besselS := mem_besselS.2 ⟨_,
    inv_mem s⁻¹.property,
  embedH s.val.2, by simp⟩

/-- Unfolding: for x in G₁ and measurable f ≥ 0 on G₁, ∫f(g)dg = ∫∫f(xsy) dν_S(s) dν(y), with s
in S = `Shape.besselGraph` read in G₁, ν_S = `Shape.besselGraphMeasure`, and ν = `besselQuotMeasure`
the measure for integrating over G₁ modulo 𝐔. -/
lemma lintegral_unfold_besselGraphMeasure f (m : Measurable f) : ∫⁻ g, f g = ∫⁻ y, ∫⁻ s,
  f (x * (s.val.1 * y)) ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
  simp (disch := fun_prop) only [Shape.besselGraphMeasure, lintegral_map,
    Shape.besselGraphChart_apply_coe, mul_assoc, lintegral_prod]
  erw [lintegral_orbitMeasure_lintegral (f := fun g ↦ ∫⁻ k, f (x * (embedH k * g))),
    lintegral_lintegral_swap] <;>
    simp only [← mul_assoc, lintegral_mul_left_eq_self] <;> first | solve | simp | fun_prop

attribute [local simp] FI.level forall_fin_succ' BlockTriangular inclMatrix val_toBesselH_apply_coe

/-- Let s = (g, h) lie in `Shape.besselGraph`, that is g ∈ h𝐔 with h in U(κ) embedded in G₁. Then
tr(Mg) = tr(Mh) for every M that is block upper triangular for the levels `FI.level`. -/
lemma besselGraph_trace_mul_sub_eq_zero {M : Matrix _ _ ℂ} (h : M.BlockTriangular FI.level) :
    trace (M * (s.val.1.val.val - (embedH s.val.2).val.val)) = 0 := by
  erw [← mul_inv_cancel_left _ s.val.1, ← mul_sub_one, ← mul_assoc]
  exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ mul_eq_zero.2 ((lt_or_ge ..).imp (h.mul (by
    simp; lia) ·) (sub_eq_zero.2 ∘ mem_besselU.1 s.property j i))

/-- For x in `Shape.G₁`, the homomorphism (g, k) ↦ (p⁻¹x⁻¹gxp, k) from `Shape.besselGraph` to U(diag
ε) × U(κ), where p is a basis with Gram matrix diag ε. -/
noncomputable def besselPairHom (x : 𝔰.G₁) : 𝔰.besselGraph →* USign ε × @USign 𝔰.κ _ 1 :=
  .domRestrict (.prodMap (.comp (frameEquiv (ε := ε)) (MulAut.conj x⁻¹).toMonoidHom)
  (inclusion (by simp [USign]))) _

/-- W is a Bessel function for rep with W∗(deg_λ ψ) = W, W(x) ≠ 0, and for all y: ‖W(y)‖ ≤ ∫_S
|ψ(x⁻¹sy)| dν, ∫_S (2/‖p⁻¹x⁻¹syp‖)^{8r²+1} dν ≤ P‖W(x)‖, ψ = `HCParam.psiInFrame`,
ν = `Shape.besselGraphMeasure`. -/
structure HasPeakAt {I} [Fintype I] (l : HCParam ε) rep W x P extends IsBesselFunction (I :=
  I) rep W where
  (convolve_eq : convolve W (l.formalDegree * l.psiInFrame ·) = W) (apply_ne_zero : W x ≠ 0)
  enorm_le y : ‖W y‖ₑ ≤ ∫⁻ s, ‖l.psiInFrame (x⁻¹ * (s.val.1 * y))‖ₑ ∂𝔰.besselGraphMeasure
  lintegral_le y : ∫⁻ s, .ofReal ((2 / ‖(frameEquiv (x⁻¹ * (s.val.1 * y))).val.val‖) ^
    (8 * 𝔰.r ^ 2 + 1)) ∂𝔰.besselGraphMeasure ≤ .ofReal P * ‖W x‖ₑ

/-- Match the interpolation frame to the Bessel frame by Witt extension. -/
private lemma exists_bessel_frame_transport {X : Type} [Finite X] (τ : X ⊕ Unit ≃ 𝔰.κ)
    (C : Matrix 𝔰.BesselIndex (X ⊕ ℕ) ℂ)
    (hC : ∀ {a b : X ⊕ ℕ},
      a.elim (fun _ : X ↦ (0 : ℕ)) Nat.pred + b.elim (fun _ : X ↦ (0 : ℕ)) Nat.pred ≤ 2 * 𝔰.ϱ →
      ((p.p.val * C)ᴴ * 𝔰.J₁ * (p.p.val * C)) a b =
        fromBlocks 1 0 0 (of fun j k ↦
          if j + k = 0 then 1 else if j + k = 2 * 𝔰.ϱ + 2 then -1 else 0) a b) :
    let f := @Sum.map X _ Unit ℕ id 0 ⊕ᵥ .inr ∘ .succ ∘ @val 𝔰.n
    let Y := inclMatrix ℂ (.inr ∘ .inl ∘ .inl ∘ τ ⊕ᵥ 𝔰.besselFrame)
    ∃ g : 𝔰.G₁, (g.val * p.p).val * C.submatrix id f = Y := by
  let _ := Fintype.ofFinite X
  let V := p.p.val * C
  let f := @Sum.map X _ Unit ℕ id 0 ⊕ᵥ .inr ∘ .succ ∘ @val 𝔰.n
  let Y := inclMatrix ℂ (.inr ∘ .inl ∘ .inl ∘ τ ⊕ᵥ 𝔰.besselFrame)
  have frameGram (a b : (X ⊕ Unit) ⊕ Fin 𝔰.n) :
      (Yᴴ * 𝔰.J₁ * Y) a b =
        fromBlocks 1 0 0
          (of fun j k ↦ if j + k = 0 then 1 else if j + k = 2 * 𝔰.ϱ + 2 then -1 else 0)
          (f a) (f b) := by
    have eq : Yᴴ * 𝔰.J₁ * Y =
        𝔰.J₁.submatrix (.inr ∘ .inl ∘ .inl ∘ τ ⊕ᵥ 𝔰.besselFrame)
          (.inr ∘ .inl ∘ .inl ∘ τ ⊕ᵥ 𝔰.besselFrame) := by
      dsimp only [Y]
      rw [Matrix.mul_assoc, conjTranspose_inclMatrix_mul, mul_inclMatrix]
      rfl
    rw [eq]
    have boundIndex (i : Fin 𝔰.n) : i.val ≤ 𝔰.ϱ := Nat.le_of_lt_succ i.isLt
    rcases a with (a | a) | a
    · rcases b with (b | b) | b
      · simp [f, splitGram, middleGram]
      · simp [f, splitGram, middleGram]
      · cases b using Fin.lastCases <;> simp [f, splitGram, middleGram]
    · rcases b with (b | b) | b
      · simp [f, splitGram, middleGram]
      · simp [f, splitGram, middleGram]
      · cases b using Fin.lastCases <;> simp [f, splitGram, middleGram] <;> omega
    · rcases b with (b | b) | b
      · cases a using Fin.lastCases <;> simp [f, splitGram, middleGram]
      · cases a using Fin.lastCases <;> simp [f, splitGram, middleGram] <;> omega
      · cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
          simp [f, splitGram, middleGram] <;> omega
  have submatrixGram (a b : (X ⊕ Unit) ⊕ Fin 𝔰.n) :
      ((V.submatrix id f)ᴴ * 𝔰.J₁ * V.submatrix id f) a b = (Yᴴ * 𝔰.J₁ * Y) a b := by
    let level : X ⊕ ℕ → ℕ := (fun _ ↦ 0) ⊕ᵥ Nat.pred
    have h_index (i : (X ⊕ Unit) ⊕ Fin 𝔰.n) : level (f i) ≤ 𝔰.ϱ := by
      rcases i with (i | i) | i
      · simp [f, level]
      · simp [f, level]
      · simpa [f, level] using Nat.le_of_lt_succ i.isLt
    have h_add := Nat.add_le_add (h_index a) (h_index b)
    have h_bound : level (f a) + level (f b) ≤ 2 * 𝔰.ϱ := by omega
    have pr := (hC h_bound).trans (frameGram a b).symm
    have right : 𝔰.J₁ * V.submatrix id f = (𝔰.J₁ * V).submatrix id f := by
      simpa only [Matrix.submatrix_id_id] using
        (Matrix.submatrix_mul 𝔰.J₁ V id id f Function.bijective_id).symm
    rw [conjTranspose_submatrix, Matrix.mul_assoc, right,
      ← Matrix.submatrix_mul Vᴴ (𝔰.J₁ * V) f id f Function.bijective_id, ← Matrix.mul_assoc]
    exact pr
  have hp : p.p.val * C.submatrix id f = V.submatrix id f :=
    (Matrix.submatrix_mul p.p.val C id id f Function.bijective_id).symm
  have hZ : (p.p.val * C.submatrix id f)ᴴ * 𝔰.J₁ * (p.p.val * C.submatrix id f) =
      Yᴴ * 𝔰.J₁ * Y := hp ▸ Matrix.ext submatrixGram
  have transport : ∃ g : 𝔰.G₁, (g.val * p.p).val * C.submatrix id f = Y := by
    simp only [Units.val_mul, Matrix.mul_assoc]
    refine witt ⟨I, by simp⟩ isHermitian isUnit ⟨_,
      (Matrix.mul_assoc ..).trans (nonsing_inv_mul _
      (det_eq_one_of_unitriangular
        (lev := (fun _ ↦ (0 : ℕ)) ⊕ᵥ Fin.val)
        (Z := diagonal (1 ⊕ᵥ -1) * (Vᴴ * 𝔰.J₁).submatrix
          (f ∘ .inl ⊕ᵥ (.inr <| 2 * 𝔰.ϱ + 1 - Fin.val ·)) id * _) ?_ ▸
      isUnit_one))⟩ ⟨_, inclMatrix_gram_eq_one (by simp)⟩ hZ
    intro a b sorted
    erw [Matrix.mul_assoc, diagonal_mul, hC]
    · rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
        simp only [Sum.elim_inl, Std.le_refl, Pi.one_apply, Nat.add_eq_zero_iff,
          Sum.elim_comp_inl, Sum.map_inl, id_eq, fromBlocks_apply₁₁, Matrix.one_apply, mul_ite,
          mul_one, mul_zero, Sum.inl.injEq, f, Sum.map_inr, Pi.zero_apply, fromBlocks_apply₁₂,
          Matrix.zero_apply, reduceCtorEq, Sum.elim_inr,
          nonpos_iff_eq_zero, val_eq_zero_iff, Function.comp_apply, Nat.succ_eq_add_one,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, and_self, ↓reduceIte,
          one_ne_zero, and_false, zero_add, Nat.add_right_cancel_iff, mul_neg, ite_eq_right_iff,
          neg_eq_zero, imp_false, _root_.zero_le, Pi.neg_apply, and_true, add_zero, neg_neg,
          val_fin_le, Sum.inr.injEq] at sorted ⊢
      · have hb : b.val < 𝔰.ϱ + 1 := b.isLt
        omega
      · have ha : a.val ≤ 𝔰.ϱ := Nat.le_of_lt_succ a.isLt
        have ne_zero : 2 * 𝔰.ϱ + 1 - a.val ≠ 0 := by omega
        have ne_end : 2 * 𝔰.ϱ + 1 - a.val ≠ 2 * 𝔰.ϱ + 2 := by omega
        simp [ne_zero, ne_end]
      · have ha : a.val < 𝔰.ϱ + 1 := a.isLt
        have hb : b.val < 𝔰.ϱ + 1 := b.isLt
        have eq : 2 * 𝔰.ϱ + 1 - a.val + (b.val + 1) = 2 * 𝔰.ϱ + 2 ↔ a = b := by
          rw [Fin.ext_iff]
          omega
        by_cases equal : a = b
        · rw [ite_eq_left (eq.mpr equal), ite_eq_left equal]
        · rw [ite_eq_right (mt eq.mp equal), ite_eq_right equal]
    · rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
        simp [f, Shape.n] at sorted ⊢ <;> omega
  exact transport

/-- Assume `IsSteep`, p unitary, `lowestKType` 1 u = (0,…,0,a), B ≥ 1, 3B+a ≤ 2b², b ≥ 8(ϱ+1).
For some x with `besselSize` x ≤ b^{5(ϱ+1)}, the map `besselPairHom` x satisfies `IsTwoFactor`, with
phase σ − σBar, σ(s) = `simpleRootSum` of s. -/
lemma IsSteep.exists_isTwoFactor_besselPairHom {X} [Fintype X] {B} {l : HCParam ε} {e :
  X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} (H : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ) {u : HCParam 1}
  {a : ℕ} (ha : ∀ i, u.lowestKType i = ite (i = τ (.inr ())) a 0) {b} (hB : 1 ≤ B) (hb : 3 * B + a ≤
  b ^ 2 * 2) (b1 : 8 * (𝔰.ϱ + 1) ≤ b) : ∃ x, besselSize x ≤ b ^ (5 * 𝔰.n) ∧ IsTwoFactor l u
  (besselPairHom x) (τ ∘ .inl) B e fun s ↦
      simpleRootSum s.val.1 - conj (simpleRootSum s.val.1) := by
  let t i := l.lowestKType (e (.inr i)) - a
  have : 1 ≤ b := by bound
  have tb i : t i ^ 2 ≤ b ^ 5 := by simp [t]; nlinarith [(H.weight_mem i).symm, sq_nonneg (b ^ 2)]
  have ⟨c, c1, hc⟩ := exists_lagrange_weights (.vecCons (f :=
    t) (H.weight_strictAnti.add_const _) (sub_neg.2 (by rify; linarith [(H.weight_mem 0).2])))
  let C := (fromBlocks (l := X) 1 0 0
    (of fun i n ↦ (c 0 ^ 0 ^ n * t i ^ n / c i.succ : ℂ))).submatrix e.symm id
  let V := p.p.val * C
  have hC : ∀ {a b}, a.elim 0 .pred + b.elim 0 .pred ≤ 2 * 𝔰.ϱ → (Vᴴ * 𝔰.J₁ * V) a b = fromBlocks
      1 0 0 (of fun j k ↦ ite (j + k = 0) 1 (ite (j + k = 2 * 𝔰.ϱ + 2) (-1) 0)) a b := by
    simp only [↓gram_mul, ↓Matrix.mul_apply (N := C), conjTranspose_submatrix,
      fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, p.gram_eq, signMatrix,
      mul_diagonal, submatrix_apply, id_eq, reindex_equiv e, Equiv.symm_apply_apply,
      Fintype.sum_sum_type, H.sign_inl, Units.val_one, Int.cast_one, mul_one, H.sign_inr,
      Units.val_pow_eq_pow_val, Units.val_neg, Int.reduceNeg, Int.cast_pow, Int.cast_neg,
      Nat.add_eq_zero_iff, Sum.forall, Sum.elim_inl, Pi.zero_apply, add_zero, fromBlocks_apply₁₁,
      Matrix.one_apply, @eq_comm X, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte,
      fromBlocks_apply₂₁, Matrix.zero_apply, sum_const_zero, Sum.elim_inr, Nat.pred_eq_sub_one,
      fromBlocks_apply₁₂, fromBlocks_apply₂₂, of_apply, zero_add, _root_.zero_le, imp_self,
      implies_true, tsub_le_iff_right, zero_mul, and_self, conjTranspose_apply, star_div₀,
      star_mul', star_pow, RCLike.star_def, conj_ofReal, star_intCast, true_and, C, V]
    intro a b h; linear_combination (norm := skip) c 0 ^ 0 ^ a * c 0 ^ 0 ^ b * congr(ofReal
      $((hc (.X ^ (a + b)) (by simp; norm_cast; lia)).trans (sum_univ_succ _)))
    simp [mul_add, mul_sum, pow_succ, zero_pow_eq]; grind [ofReal_eq_zero, ofReal_one]
  let f := @Sum.map X _ Unit ℕ id 0 ⊕ᵥ .inr ∘ .succ ∘ @val 𝔰.n
  let Y := inclMatrix ℂ (.inr ∘ .inl ∘ .inl ∘ τ ⊕ᵥ 𝔰.besselFrame)
  obtain ⟨g, z⟩ : ∃ g : 𝔰.G₁, (g.val * p.p).val * C.submatrix id f = Y :=
    exists_bessel_frame_transport τ C hC
  use g, pow_succ' b _ ▸ ge_trans (by gcongr) (besselSize_le_of_dual g (by bound) (.toLp 2 <| Vᵀ <|
    .inr ·.succ) (fun k ↦ by
    ext; simpa [frameVector, Y, ↓mul_inclMatrix] using! (congr((g⁻¹.val.val *
    $z) _ (.inr k)).symm)) (fun k h ↦ (l2_opNorm_mulVec _ _).trans (le_of_sq_le_sq (by
    simp only [C, submatrix_apply, CStarRing.norm_of_mem_unitary p.mem_unitary, id_eq,
      Nat.succ_eq_add_one, of_apply, one_mul,
      PiLp.norm_sq_eq_of_L2, reindex_equiv e, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      fromBlocks_apply₁₂, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero, fromBlocks_apply₂₂, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, pow_zero, Complex.norm_div, norm_pow, norm_intCast, norm_real,
      Real.norm_eq_abs, div_pow, pow_right_comm _ _ 2, sq_abs, zero_add, Nat.mul_eq]
    grw [← (c1 _).1, tb]
    simp only [one_pow, div_one, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← pow_mul]
    grw [(by bound : _ + 2 ≤ b), ← pow_succ']; gcongr; lia) (by bound))) fun a b h ↦ .trans
    (dotProduct_comm ..) (by simpa +arith using! @hC (.inr a.succ) (.inr b.succ) h))
  have hq := gram_mul_of_gram_eq g.property p.gram_eq; set q := _ * p.p
  have J s : subOnePair (besselPairHom g) s = (q⁻¹.val * (s.val.1 - 1) * q,
    s.val.2.val.val - 1) := by simp [q, besselPairHom, frameEquiv, U.conj]
  refine ⟨H, fun s ↦ ?_, fun s ↦ ?_, by
    simp only [Subgroup.coe_mul, Prod.fst_mul, besselGraph_fst_mem_besselS, simpleRootSum_mul,
      map_add, Subtype.forall, Prod.forall]
    intros
    ring, by simp, by
    simp [ha], by simp [ha, ite_nonneg], fun v hw ↦
    (exists_unitary_sub_one_eq_inclMatrix τ (by simp) hw.1).rec fun (⟨k, _⟩ : USign 1) hk ↦
    ⟨𝔰.besselGraphChart (1, ⟨k, by rwa [← signMatrix_one]⟩), (J _).trans (Prod.ext ?_ hk)⟩⟩
  · rw [HCParam.phase, J, trace_mul_comm, mul_assoc, trace_mul_cycle]
    set D := _ * q⁻¹.val
    have d i := by
      have entries : ∀ j, let m := Sum.map id castSucc j
          (D * Y) i m =
            (f m).elim (fun _ ↦ 0) (Y i m * a + Y i (.inr (j.elim 0 succ)) * c 0 ^ 0 ^ ·) := by
        rw [← z]
        simp only [Matrix.mul_assoc, intDiagonal, coe_units_inv, Int.cast_sub, Int.cast_natCast,
          submatrix_submatrix, CompTriple.comp_eq, isUnit_iff_ne_zero, ne_eq,
          GeneralLinearGroup.det_ne_zero, not_false_eq_true, nonsing_inv_mul_cancel_left,
          q.val.mul_apply, diagonal_mul, submatrix_apply, reindex_equiv e, Equiv.symm_apply_apply,
          Fintype.sum_sum_type, H.weight_eq_zero, Int.cast_zero, zero_mul, mul_zero,
          sum_const_zero, zero_add, Sum.elim_inr, Function.comp_apply, Nat.succ_eq_add_one,
          fromBlocks_apply₁₂, Matrix.zero_apply, fromBlocks_apply₂₂, of_apply, Nat.add_eq_zero_iff,
          val_eq_zero_iff, one_ne_zero, and_false, zero_pow, pow_zero, one_mul, sum_mul,
          Sum.forall, Sum.map_inl, id_eq, Sum.elim_inl, Pi.zero_apply, coe_ofNat_eq_mod,
          Nat.zero_mod, pow_one, fromBlocks_apply₂₁, fromBlocks_apply₁₁, Matrix.one_apply, mul_ite,
          mul_one, sum_ite_eq', mem_univ, ↓reduceIte, add_zero, implies_true, Sum.map_inr, ←
          sum_add_distrib, forall_const, true_and, val_castSucc, val_succ, D, C, t, f]
        constructor <;> congr! 1 <;> ring
      simpa [↓mul_inclMatrix, Y, f, @eq_comm 𝔰.BesselIndex i] using entries
    have o : ∀ c x, 𝔰.besselFrame c = .inr x ↔ c = 𝔰.top ∧ .inl (.inr ()) = x := by simp
    have frame_pair (i : Fin 𝔰.n) (j : Fin 𝔰.ϱ) :
        𝔰.J₁ (𝔰.besselFrame i) (.inl j) = 0 := by
      cases i using Fin.lastCases <;> simp
    have adjoint : 𝔰.J₁ * D = Dᴴ * 𝔰.J₁ := by
      simp [D, signMatrix, ← gram_inv_of_gram_eq hq, mul_comm,
        conjTranspose_nonsing_inv, ← mul_assoc (diagonal _)]
    have lower_row (b : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
        D (.inr (.inr b)) j = (Dᴴ * 𝔰.J₁) (.inl b) j := by
      have left : (𝔰.J₁ * D) (.inl b) j = D (.inr (.inr b)) j := by
        simp [Matrix.mul_apply, splitGram]
      rw [← left, adjoint]
    have frameNotLeft (i : Fin 𝔰.n) (j : Fin 𝔰.ϱ) :
        oppositeIndex (𝔰.besselFrame i) ≠ .inl j := by
      cases i using Fin.lastCases <;> simp [oppositeIndex]
    have frameOpposite (i : Fin 𝔰.n) (j : Fin 𝔰.ϱ) :
        oppositeIndex (𝔰.besselFrame i) = eStar j ↔ 𝔰.besselFrame i = .inl j := by
      cases i using Fin.lastCases <;> simp [oppositeIndex]
    have htri : (D - besselCharMatrix (𝔰.middleGram 1)).BlockTriangular FI.level := by
      simp [besselCharMatrix, d, o, lower_row, Matrix.mul_apply, add_mul, ↓Sum.forall,
        frameNotLeft, frameOpposite]
      grind
    rw [← sub_eq_zero, ← besselGraph_trace_mul_sub_eq_zero s htri]
    simp [↓trace_besselCharMatrix_mul, simpleRootSum_inv,
      simpleRootSum_eq_zero_of_mem_besselH, -val_toBesselH_apply_coe]
    simp [trace, Matrix.mul_apply, diagonal, reindex_equiv τ, *]
    ring
  · have trace_graph : trace s.val.1.val.val = trace (embedH s.val.2).val.val := by
      apply sub_eq_zero.mp
      simpa only [Matrix.one_mul, Matrix.trace_sub] using
        besselGraph_trace_mul_sub_eq_zero s (M := (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
          blockTriangular_one
    rw [J s, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
      Matrix.trace_sub, trace_graph]
    simp [trace]
  · let left : Matrix 𝔰.BesselIndex X ℂ := inclMatrix ℂ (e ∘ .inl)
    let mid : Matrix 𝔰.κ X ℂ := inclMatrix ℂ (τ ∘ .inl)
    let outer : Matrix 𝔰.BesselIndex 𝔰.κ ℂ := inclMatrix ℂ (.inr ∘ .inl ∘ .inl)
    let right : Matrix 𝔰.BesselIndex X ℂ := outer * mid
    have right_eq :
        right = inclMatrix ℂ (.inr ∘ .inl ∘ .inl ∘ τ ∘ .inl) := by
      dsimp only [right, mid, outer]
      rw [mul_inclMatrix]
      rfl
    have columns : q.val * left = right := by
      have submatrix_eq : left = (C.submatrix id f).submatrix id (.inl ∘ .inl) := by
        ext i x
        obtain ⟨j, rfl⟩ := e.surjective i
        cases j <;> simp [left, C, f, inclMatrix, Matrix.one_apply, eq_comm]
      rw [submatrix_eq, right_eq]
      have cols := Matrix.submatrix_mul q.val (C.submatrix id f) id id (.inl ∘ .inl)
        Function.bijective_id
      rw [Matrix.submatrix_id_id, z] at cols
      exact cols.symm
    have pos_right : rightᴴ * 𝔰.J₁ = rightᴴ := by
      rw [right_eq, conjTranspose_inclMatrix_mul]
      ext i j
      rcases j with j | ((j | j) | j) <;>
        simp [inclMatrix, splitGram, middleGram, Matrix.one_apply, eq_comm]
    have pos_left : leftᴴ * signMatrix ε = leftᴴ := by
      dsimp only [left]
      rw [conjTranspose_inclMatrix_mul]
      ext i j
      simp [signMatrix, diagonal, inclMatrix, Matrix.one_apply, H.sign_inl, eq_comm]
    have rows : rightᴴ * q.val = leftᴴ := calc
      _ = rightᴴ * 𝔰.J₁ * q.val := by rw [pos_right]
      _ = leftᴴ * (q.valᴴ * 𝔰.J₁ * q.val) := by
        rw [← columns, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hq, pos_left]
    let point : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) := ⟨k, by rwa [← signMatrix_one]⟩
    simp only [Shape.besselGraphChart_apply_coe, Subgroup.coe_one, mul_one]
    change q⁻¹.val * (((embedH point).val.val : Matrix 𝔰.BesselIndex _ ℂ) - 1) * q.val =
      left * (v - 1) * leftᴴ
    have embedding :
        (embedH point).val.val - 1 = outer * (point.val.val - 1) * outerᴴ := by
      rw [coe_embedH, actOnCols]
      change 1 - outer * outerᴴ + outer * point.val.val * outerᴴ - 1 =
        outer * (point.val.val - 1) * outerᴴ
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      abel
    have inverse_columns : q⁻¹.val * right = left := by
      rw [← columns, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    change point.val.val - 1 = mid * (v - 1) * midᴴ at hk
    rw [embedding, hk]
    have embedDiff : outer * (mid * (v - 1) * midᴴ) * outerᴴ =
        right * (v - 1) * rightᴴ := by
      simp only [right, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [embedDiff]
    calc
      _ = (q⁻¹.val * right) * (v - 1) * (rightᴴ * q.val) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [inverse_columns, rows]

open ContinuousLinearMap ENNReal HCParam InnerProductSpace

lemma isProperMap_fst_besselPairHom {𝔰 ε} [Frame 𝔰 ε] (x : 𝔰.G₁) : IsProperMap
  ((MonoidHom.fst ..).comp (besselPairHom x)) := ((Homeomorph.smul (x⁻¹ : ConjAct _)).trans
  frameEquiv.toHomeomorph).isProperMap.comp (isProperMap_fst_of_compactSpace.restrict inferInstance)

/-- For continuous rep with ⟨v, rep(·)v⟩ = ψ_u, l `HCParam.HasLargeGap`, b ≥ 16,
and phase σ − σBar at x,
ν right Haar on `Shape.besselGraph`, ν(‖p⁻¹x⁻¹sxp − 1‖ ≤ 1) ≤ bⁿ|∫θ dν|: some Bessel W = W∗(deg·ψ)
has W(x) ≠ 0, ‖W(y)‖ ≤ ∫|ψ(x⁻¹sy)|dν, ∫(2/‖p⁻¹x⁻¹syp‖)^N dν ≤ b^{N+n}‖W(x)‖ for all y, N =
8·rank²+1; θ = `HCParam.laplaceIntegrand`, σ = `simpleRootSum`. -/
lemma exists_isBesselFunction {𝔰 I ε} [Fintype I] [Frame 𝔰 ε] {x v A b l u n} {rep :
  _ →* unitaryGroup I ℂ} (c : Continuous rep) (hc : ∀ k, ⟪v, (besselValueRep rep k).val v⟫_ℂ =
  u.dsCoeff k) (hG : l.HasLargeGap A) (b0 : 16 ≤ b)
  (La : 𝔰.besselGraphMeasure.real {s | ‖(subOnePair (besselPairHom x) s).1‖ ≤ 1} ≤ b ^ n * ‖∫ s,
  l.laplaceIntegrand u (besselPairHom x) (fun s ↦
  simpleRootSum s.val.1 - conj (simpleRootSum s.val.1))
  s ∂𝔰.besselGraphMeasure‖) : ∃ W, HasPeakAt l rep W x (b ^ (8 * 𝔰.r ^ 2 + 1 + n)) := by
  have hj := isProperMap_fst_besselPairHom x
  let f y (s : 𝔰.besselGraph) := l.psiInFrame (x⁻¹ * (s.val.1 * y)) • wave (-simpleRootSum s.val.1)
      •
    (besselValueRep rep s.val.2⁻¹).val v
  obtain ⟨C0, mf : Continuous f.uncurry, v1 : ‖v‖ = 1⟩ :=
    measure_ball_ne_top_of_isProperMap 𝔰.besselGraphMeasure hj 1, show Continuous fun _ ↦ _ • _ •
    WithLp.toLp 2 (_ *ᵥ _) by fun_prop [simpleRootSum, wave], by simpa using congr(√‖$(hc 1)‖)
  have nf y s := show ‖f y s‖ₑ = ‖(_ : ℂ)‖ₑ by
    simp [f, ← ofReal_norm, norm_smul, v1, Unitary.norm_map]; rfl
  have hd y := (lintegral_decay_le 𝔰.besselGraphMeasure hj .refl (frameEquiv (x⁻¹ * y))).trans_eq'
    (by simp [besselPairHom, ← map_mul, mul_assoc, -Fintype.card_sum]; rfl)
  have hb y := (hd y).trans' (lintegral_mono fun _ ↦ by grw [← norm_dsCoeff_le_pow hG
    (by simp [gapThreshold]; norm_cast; lia), ofReal_norm, ← psiInFrame, ← nf])
  have iF y : Integrable _ _ := ⟨by fun_prop, (hb y).trans_lt (by finiteness)⟩
  have E s y := (integral_mul_right_eq_self (f (s.val.1 * y)) s⁻¹).symm.trans (.trans
    (by
      simp only [wave, map_neg, sub_neg_eq_add, map_inv, smul_smul, Subgroup.coe_mul,
        InvMemClass.coe_inv, Prod.fst_mul, Prod.fst_inv, mul_assoc, inv_mul_cancel_left,
        besselGraph_fst_mem_besselS, inv_mem_iff, simpleRootSum_mul, simpleRootSum_inv,
        neg_add_rev, neg_neg, map_add, Prod.snd_mul, Prod.snd_inv, map_mul, _root_.mul_inv_rev,
        inv_inv, Submonoid.coe_mul, mul_apply_eq_comp, map_smul, smul_apply, ← exp_add, f]
      congr! 5
      ring) ((wave _ • (besselValueRep rep s.val.2).val).integral_comp_comm (iF y)))
  erw [← le_ofReal_iff_toReal_le C0 (by bound), (congrArg _ (by simp [← hc, besselPairHom,
    laplaceIntegrand, f, wave, inner_smul_right, ← Unitary.star_eq_inv, star, adjoint_inner_right,
    neg_add_eq_sub, mul_assoc, mul_comm (cexp _), psiInFrame])).trans (integral_inner (iF x) v),
    ENNReal.ofReal_mul' (norm_nonneg _)] at La
  grw [norm_inner_le_norm, v1, one_mul, ofReal_norm] at La
  exact ⟨_, ⟨⟨mf.stronglyMeasurable.integral_prod_right, _, (toReal_mono (by finiteness) <|
    (eNorm_integral_le_lintegral_eNorm _).trans <| hb ·)⟩,
    (by simpa using E <| 𝔰.besselGraphChart ⟨⟨·, ·⟩, 1⟩), (by
    simpa [simpleRootSum_eq_zero_of_mem_besselH, wave] using! E <| 𝔰.besselGraphChart ⟨1, ·⟩)⟩, by
    ext1; simp only [convolve, ← integral_smul]
    rw [integral_integral_swap ⟨⟨_, by fun_prop, .rfl⟩, (lintegral_prod_le _).trans_lt _⟩]
    · simp [f, smul_smul, ← mul_assoc, integral_smul_const, (by
        simpa [psiInFrame.eq_1 l 1, ne_of_gt, ← mul_assoc, mul_right_comm _ (ofReal _)] using
          (isIdempotentKernel_psiInFrame hG).integral_inv_mul_translate · 1)]
    · simp only [Function.uncurry_apply_pair]
      simp_rw [eNorm_smul, lintegral_const_mul' _ _ eNorm_ne_top]
      grw [hb, lintegral_mul_const'] <;>
        finiteness [(isIdempotentKernel_psiInFrame hG).integrable.comp_inv.2],
    measure_sublevel_ne_zero _ ∘
    nonpos_iff_eq_zero.1 ∘ (La.trans_eq <| by simp [·]), by simp [eNorm_integral_le_lintegral_eNorm,
    ← nf], fun y ↦ by grw [hd, La, pow_add, ENNReal.ofReal_mul (by bound), b0, mul_assoc]⟩

end GRH
