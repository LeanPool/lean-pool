/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.GaussSum.ShearInvariance

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

Part of: Exchange of theta kernels with explicit determinant polynomials (see New.Rows.Carrier).

This file: Sections over cosets; matched pairs are GL-stable and determined by one side. Block
determinant functions on the open cell are partners, by Jacobi's complementary minors. -/

@[expose] public section

namespace GRH

noncomputable section

open Matrix schwartzBruhat SemilocalField  Finsupp MatMul MulChar Function
variable {F : Type} [SemilocalField F] {a b n : Type} [Fintype a] [Fintype b] [Fintype n] (χ :
  MulChar F ℂ) (e : b ⊕ a ≃ n) (y : Matrix n b F)

/-- There are matrices r_q, q ∈ GL_b(F)/GL_b(O), and a linear functional ℓ equal to f ↦ ∑_q
f(r_q) when that sum is finite, such that each left invertible y has y·r_q primitive for
exactly one q, and y·r_q⁻¹ primitive for exactly one q. -/
lemma exists_common_coset_reps : ∃ (ℓ : (_ → ℂ) →ₗ[ℂ] ℂ) (r : GL b F ⧸ intGL b O → GL b F), (∀ t f,
  (∀ q, f (r q) ≠ 0 → q ∈ t) → ℓ f = ∑ q ∈ t, f (r q)) ∧ ∀ y : Matrix n b F, HasLeftInv y → (∃! q,
  IsPrimitiveMatrix O (y * (r q).val)) ∧ ∃! q, IsPrimitiveMatrix O (y * (r q).val⁻¹) :=
  match Classical.skolem.1
  (exists_invTransposeGL_inv_eq valPair ·.out),
  lcoeFun.dualMap_surjective_of_injective DFunLike.coe_injective (lsum ℂ 1)
  with | ⟨k, _⟩, ⟨ℓ, L⟩ => ⟨ℓ ∘ₗ .funLeft .., (·.out) * k, fun t f h ↦ congr($L (onFinset t _
  h)).trans (by simp), fun y h ↦ (valPair.exists_isPrimitiveMatrix_mul h).elim fun u p ↦ by
  have := (p.2.mul_iff.trans <| isPrimitiveMatrix_iff_mem_intGL <| u⁻¹ * ·)
  simp_all [← coe_units_inv, -Pi.mul_apply]
  simp_all [↓← invTransposeGL_mem_intGL (_ * _⁻¹), ← QuotientGroup.eq, mul_assoc]⟩

/-- The functional Ψ ↦ ℓ(g ↦ χ(det g)Ψ(yg)), with ℓ chosen from `exists_common_coset_reps`: the sum
of χ(det r_q)Ψ(y·r_q) over the representatives r_q whenever finitely many terms are non-zero. -/
def localSection :=
  (@exists_common_coset_reps F _ b n).choose ∘ₗ .mulLeft ℂ (χ ·.val.det) ∘ₗ .funLeft ℂ ℂ (y * ·.val)

/-- Pairs of Schwartz–Bruhat functions Φ on surjective, Ψ on injective matrices whose
χ(det)-averages over GL_a(F), GL_b(F) satisfy ΦCheck(x_k) = χ(det k)ΨCheck(y_k) for all k in
GL_n(F), x_k the rows of k⁻¹ indexed by a, y_k the columns of k indexed by b. -/
def matchingPairs :=
  .prod (schwartzBruhat {x | HasLeftInv xᵀ}) (schwartzBruhat {y | HasLeftInv y}) ⊓
  (LinearMap.pi fun k ↦ (localSection χ (invLastRows e k)ᵀ ∘ₗ .funLeft ℂ ℂ transpose).coprod
  (-(χ k.val.det • localSection χ (firstCols e k)))).ker

omit [Fintype a] [Fintype b] in
lemma mul_firstCols (g k : GL n F) : g.val * firstCols e k = firstCols e (g * k) := rfl

lemma matchingPairs.translate_mem {p} (h : p ∈ matchingPairs χ e) (g : GL n F) :
  (χ g.val.det • (p.1 <| · * g.val), (p.2 <| g⁻¹.val * ·)) ∈ matchingPairs χ e := ⟨⟨(schwartzBruhat
  _).smul_mem _ (schwartzBruhat.comp h.1.1 (· * g.inv) fun _ ↦ .imp' (· * g.valᵀ) (by simp
  [← transpose_mul])),
    schwartzBruhat.comp h.1.2 (g.val * ·) fun _ ↦ .imp' (· * g.inv) (by simp)⟩, by
  simpa [↓funext_iff, mul_add, localSection, Pi.mul_def, ← mul_firstCols, ← mul_assoc, ← map_mul,
    ← det_mul] using! congr(χ g.det • $(h.2) ∘ (g⁻¹ * ·))⟩

/-- For left invertible y there is g in GL_b(F) with yg primitive such that `localSection` χ y Ψ =
χ(det g)Ψ(yg) for every Ψ supported on primitive matrices. -/
lemma localSection_of_primitive (hy : HasLeftInv y) : ∃ g : GL b F,
    IsPrimitiveMatrix O (y * g.val) ∧
  ∀ Ψ, (∀ x, Ψ x ≠ 0 → IsPrimitiveMatrix O x) → localSection χ y Ψ = χ g.val.det * Ψ (y * g.val) :=
  exists_common_coset_reps.choose_spec.elim fun _ ⟨S,
  R⟩ ↦ (R y hy).1.imp' _ fun p ↦ .imp_right (by intros; erw [S {p}] <;> aesop)

omit [Fintype a] [Fintype b] in
lemma TameLocalChar.isClopen_primitive [Finite a] (_ : TameLocalChar χ) (e : b ⊕ a ≃ n) :
    IsClopen {y : Matrix n a F | IsPrimitiveMatrix O y} := by
  let := Fintype.ofFinite a
  exact ⟨by simpa [Set.image, eq_comm,
  valPair.exists_firstCols_iff] using ((isCompact_intGL isCompact_O).image_auto (firstCols (.trans
  (.sumComm ..) e))).isClosed, isOpen_iff_forall_mem_open.2 fun _ ⟨_, _, h, _⟩ ↦
  ⟨_ ⁻¹' {0}ᶜ, isPrimitiveMatrix_of_stdColDatum_ne_zero h,
  (stdColDatum_mem_schwartzBruhat χ h).1 _, by simp [stdColDatum, invOnUnits, *]⟩⟩

/-- Let χ be tame and Λ linear with χ(det g)Λ(Φ(g·)) = Λ(Φ) for all g in GL_a(F) and
Schwartz–Bruhat Φ supported on surjective matrices. Then some linear T has T(Ψ) = Λ(Φ) for
all pairs (Φ,Ψ) in `matchingPairs`. -/
lemma matchingPairs.exists_linear_factor {X} (hχ : TameLocalChar χ) (Λ : _ →ₗ[ℂ] X → ℂ) (hΛ :
  ∀ g : GL a F, ∀ Φ ∈ schwartzBruhat {x | HasLeftInv xᵀ}, χ g.val.det • Λ (Φ <| g.val * ·) = Λ Φ) :
    ∃ T : _ →ₗ[ℂ] _, ∀ p ∈ matchingPairs χ e, T p.2 = Λ p.1 := by
  choose! k _ K using
    (exists_invLastRows_iff_transpose e (x := ·).2 ∘ ((@valPair F _).exists_firstCols_iff _).2)
  use Λ ∘ₗ .pi fun x ↦
    ite (IsPrimitiveMatrix O xᵀ) (χ (k x).det) 0 • localSection χ (firstCols e (k x))
  rintro pair ⟨⟨m⟩, h⟩
  choose r S R using (@exists_common_coset_reps F _ a n).choose_spec
  have o q : _ ∈ schwartzBruhat _ :=
    ⟨(LocallyConstant.indicator ⟨_, m.1⟩ ((hχ.isClopen_primitive _ e).preimage
    (f := (·ᵀ * (r q).inv)) (by fun_prop))).isLocallyConstant,
    m.2.imp (·.mono (by simp)) (.trans (by
    simp))⟩
  choose! _ p _ U using (R _ ∘ @m.2.2 ·)
  let ⟨t, ht⟩ := ((m.1 {0}).isClosed_compl.closure_eq.subst m.2.1).elim_finite_subcover _
    (o · |>.1 {0}ᶜ) fun _ ↦ by simp; tauto
  have cover (x : Matrix a n F) (nonzero : pair.1 x ≠ 0) :
      ∃ q ∈ t, IsPrimitiveMatrix O (xᵀ * (r q).val⁻¹) := by
    have covered := ht (by simpa using nonzero : x ∈ (pair.1 ⁻¹' {0})ᶜ)
    simpa [LocallyConstant.indicator_apply, nonzero, ← coe_units_inv] using covered
  convert congr(∑ q ∈ t, $(hΛ (transposeGL (r q)) _ (o q))) <;> simp only [← map_smul, ← map_sum,
    Λ.comp_apply] <;> congr with x <;>
    simp only [GeneralLinearGroup.val_det_apply, ite_smul, zero_smul, LinearMap.pi_apply,
      val_transposeGL, det_transpose, Units.inv_eq_val_inv, coe_units_inv, Set.preimage_ofPred_eq,
      LocallyConstant.toFun_eq_coe, LocallyConstant.indicator_apply, LocallyConstant.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator, Set.mem_ofPred_eq]
  · have translate (q : GL a F ⧸ intGL a O) : (((r q).valᵀ * x)ᵀ * (r q).val⁻¹) = xᵀ := by
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← coe_units_inv,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    simp only [translate]
    split_ifs with primitive
    · apply (sub_eq_zero.1 congr($h _) ▸ S t ..).trans <;>
        simp only [← K _ primitive, LinearMap.fst_apply,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, Pi.mul_apply,
          LinearMap.funLeft_apply, transpose_mul, transpose_transpose, ne_eq, mul_eq_zero,
          not_or, and_imp]
      intro q _ nonzero
      obtain ⟨q', member, witness⟩ := cover ((r q).valᵀ * x) nonzero
      have original : IsPrimitiveMatrix O (((r q).valᵀ * x)ᵀ * (r q).val⁻¹) :=
        (translate q).symm ▸ primitive
      have same := (U _ nonzero q original).trans (U _ nonzero q' witness).symm
      exact same ▸ member
    · simp only [LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]
  · by_cases nonzero : pair.1 x ≠ 0
    · obtain ⟨q, member, witness⟩ := cover x nonzero
      rw [Finset.sum_eq_single q, ite_eq_left witness]
      · intro i _ distinct
        exact ite_eq_right fun primitive ↦ distinct ((U _ nonzero i primitive).trans
          (U _ nonzero q witness).symm)
      · simp [member]
    · simp [not_ne_iff.mp nonzero]

/-- For any function f, the functions Φ(x₁ x₂) = χ⁻¹(det x₂)f(x₂⁻¹x₁) and Ψ(y₁; y₂) = χ⁻¹(det
y₁)f(−y₂y₁⁻¹), with blocks cut by e and x₂, y₁ square, are partners for χ over R
(`IsPartner`). -/
lemma partner_block {n a b R} [Fintype n] [Fintype a] [Fintype b] [CommRing R] (e : b ⊕ a ≃
    n) (χ : MulChar R ℂ) (f : _ → ℂ) : IsPartner ⊤ e χ (fun x ↦ let x := x.submatrix id e
  χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁)) fun y ↦ let y := y.submatrix e id
  χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹)) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, (reindex_equiv (reindexGL e)).1.2 fun k _ ↦ ?_⟩
  · have unit :
        IsUnit (fromBlocks 1 0 (x.submatrix id e).toCols₁ (x.submatrix id e).toCols₂).det := by
      simpa [apply_eq_zero_iff] using left_ne_zero_of_mul hx
    exact ⟨reindexGL e (.mk'' _ unit)⁻¹, by simp [mem_intGL, ← ext_iff, e.surjective.forall]⟩
  · have unit :
        IsUnit (fromBlocks (y.submatrix e id).toRows₁ 0 (y.submatrix e id).toRows₂ 1).det := by
      simpa [apply_eq_zero_iff] using left_ne_zero_of_mul hy
    exact ⟨reindexGL e (.mk'' _ unit), by simp [mem_intGL, ← ext_iff, e.surjective.forall]⟩
  · set x : Matrix a (b ⊕ a) R := invLastRows (.refl _) k with hx
    set y : Matrix (b ⊕ a) b R := firstCols (.refl _) k with hy
    suffices blocks : χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁) =
        χ k.val.det * (χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹))) by
      simpa [hx, hy, invLastRows, firstCols, ← Function.comp_assoc, reindex_equiv e] using blocks
    have determinant : y.toRows₁.det = x.toCols₂.det * k.val.det := by
      set s : Matrix b (b ⊕ a) R := fromCols 1 0 with hs
      have jacobi : (fromRows s x).det * k.val.det = (s * y).det :=
        det_fromRows_invLastRows (.refl _) k s
      have leftBlocks : fromRows s x = fromBlocks 1 0 x.toCols₁ x.toCols₂ :=
        (congrArg (fromRows s) x.fromCols_toCols.symm).trans
          (fromRows_fromCols_eq_fromBlocks 1 0 x.toCols₁ x.toCols₂)
      have rightBlock : s * y = y.toRows₁ := by
        calc
          s * y = fromCols (1 : Matrix b b R) 0 * fromRows y.toRows₁ y.toRows₂ :=
            congrArg (s * ·) y.fromRows_toRows.symm
          _ = _ := by rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
      have leftDet : (fromRows s x).det = x.toCols₂.det := by
        rw [leftBlocks, det_fromBlocks_zero₁₂', det_one, one_mul]
      rw [leftDet, rightBlock] at jacobi
      exact jacobi.symm
    have annihilates : x.toCols₁ * y.toRows₁ + x.toCols₂ * y.toRows₂ = 0 := by
      simpa [← fromCols_mul_fromRows] using invLastRows_mul_firstCols (.refl _) k
    by_cases unitX : IsUnit x.toCols₂.det
    · have unitK : IsUnit k.val.det := k.isUnit.map Matrix.detMonoidHom
      have unitY : IsUnit y.toRows₁.det := determinant ▸ unitX.mul unitK
      have lower : y.toRows₂ = -(x.toCols₂⁻¹ * x.toCols₁ * y.toRows₁) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_neg, add_eq_zero_iff_eq_neg.1 annihilates,
          neg_neg, Matrix.nonsing_inv_mul_cancel_left _ _ unitX]
      have argument : x.toCols₂⁻¹ * x.toCols₁ = -(y.toRows₂ * y.toRows₁⁻¹) := by
        rw [lower, Matrix.neg_mul, neg_neg, Matrix.mul_nonsing_inv_cancel_right _ _ unitY]
      have cancel : χ k.val.det * χ⁻¹ k.val.det = 1 := by
        rw [inv_apply_eq_inv']
        exact mul_inv_cancel₀ (unitK.map χ).ne_zero
      rw [argument, determinant, map_mul, ← mul_assoc, mul_left_comm (χ k.val.det), cancel, mul_one]
    · simp [determinant, χ⁻¹.map_nonunit unitX]

end

end GRH
