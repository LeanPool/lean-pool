/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.RibetCramer
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.BlocksAndCocycles
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.BlockFittingBound

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
New.Selmer.RibetElement).

This file: Fitting ideal of one character contains ∏X_j times a polynomial with bounded
constant term. Abstract first-order Ribet lemma with congruent blocks, ties and Fitting ideal
bound. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Submodule Finset IsDiscreteValuationRing fittingIdeal MvPolynomial
variable {O G J n : Type} [CommRing O] [DVR O] [LinearOrder J] {s :
  Finset G} {Φ : (n → O) →ₗ[O] s → MvPolynomial J O}

/-- For some L ⊆ G: members of Z zero on L have C·c(τ_j) = C·c(τ'_j), j ∈ I, once earlier
τ-pairs, and earlier φ-pairs in I, agree; and the length of Z restricted to L plus that of S
modulo C-torsion is ≤ b, for S ⊆ Z zero on L and all τ, with equal φ-pairs on I. -/
def HasTriangleCost {B} [AddCommGroup B] [Module O B] (Z : Submodule O (G → B)) (τ φ : _ → G)
    (I : Finset J) C b := ∃ L, (∀ j ∈ I, ∀ c ∈ Z ⊓ .pi L ⊥, (∀ i < j, c (τ (i, true)) =
    c (τ (i, false)) ∧ (i ∈ I → c (φ (i, true)) = c (φ (i, false)))) → C • c (τ (j, true)) =
    C • c (τ (j, false))) ∧ ∀ S ≤ Z ⊓ .pi L ⊥, (∀ c ∈ S, (∀ k, c (τ k) = 0) ∧ ∀ j ∈ I,
    c (φ (j, true)) = c (φ (j, false))) → relLength Z (.pi L ⊥) + relLength S (torsionBy O _ C) ≤ b

/-- Let N ⊆ O[X_J]^s contain pΦ(O^n), p ≠ 0, all Φ(z g) − e_g, all Φ(z τ_k) − X_jΦ(z φ_k) (k a
copy of j), and X_iO[X_J]^s for i ∉ I below a member of I. Under `HasTriangleCost` for
`formsMod`, some G∏_{j∈I}X_j lies in `fittingIdeal` N with v(G(0)) ≤ b + (|I| +
|s|)v(C). -/
lemma exists_mem_fittingIdeal_block [Finite n] [Finite J] {z : G → _} {N p τ φ C I b}
  (hp : p ≠ 0) (h :
  HasTriangleCost (formsMod Φ z N p) τ φ I C b) (hN : ∀ v, Φ (p • v) ∈ N) (hs : ∀ g : s,
  Φ (z g) - (1 : Matrix ..) g ∈ N) (hτ : ∀ k, Φ (z (τ k)) - X (R := O) k.1 • Φ (z (φ k)) ∈ N) (hI :
  ∀ j ∈ I, ∀ i < j, i ∈ I ∨ ∀ v, X (R := O) i • v ∈ N) : ∃ G, addVal O (constantCoeff G) ≤
  b + (#I + #s) * addVal O C ∧ G * ∏ j ∈ I, X j ∈ fittingIdeal N := by
  let := Fintype.ofFinite n
  exact h.elim fun L ⟨h₂, h₃⟩ ↦
    have ⟨e, K, l, v₁, hL, D₁⟩ := exists_cost_le_relLength z hp hN (.pi L ⊥)
    have Z {K'} (k : K ≤ K') : formsMod Φ z K' p ≤ formsMod .. ⊓ .pi L ⊥
      | _, ⟨Ψ, h, rfl⟩ => ⟨⟨Ψ, by tauto⟩, fun _ _ ↦ h (k (by tauto))⟩
    have W i := by simpa [sub_sub_sub_comm, smul_sub] using l (sub_mem (hτ _) (hτ _))
    have ⟨T, t, hv, D₂⟩ := triangle (C • X ·) fun j hj T t m ↦
      (sub_mem_iff_right _ (mem_of_forall_form_eq_zero hp (by tauto)
      fun c hc ↦ (map_smul ..).trans ((C • c).sub_mem_ker_iff.2
      (h₂ j hj _ (Z t ⟨c, hc, rfl⟩) fun i h
      ↦ ⟨c.sub_mem_ker_iff.1 (hc ((sub_mem_iff_left _ ((hI j hj i h).elim (smul_mem _ _ <| m ⟨·, h⟩)
      (by tauto))).1 (t (W i)))), (c.sub_mem_ker_iff.1 <| hc <| m ⟨·, h⟩)⟩)))).1
      (by simpa [smul_sub] using T.smul_of_tower_mem C (t (W j)))
    have l' := le_sup_of_le_left (b := RingHom.ker constantCoeff • ⊤) t
    have ⟨f, M, k, v₄, hC, D⟩ := exists_cost_le_relLength z hp (l' <| l <| hN ·) (torsionBy O _ C)
    have ⟨d₄, D₄, _, m, k⟩ := mem_sup.1 (sup_smul_top_le (D _ (subset_span ⟨C • 1, fun g ↦ by
      simpa [smul_sub] using! sub_mem (@hC (C • z g) (by simp +contextual [_root_.funext_iff]))
        (M.smul_of_tower_mem C (k (l' (l (hs g))))), rfl⟩)))
    ⟨(e * C ^ #I) • d₄, by
      simp only [eq_sub_of_add_eq k, Matrix.det_smul_of_tower, Fintype.card_coe, Matrix.det_one,
        constantCoeff_smul, map_sub, map_one, smul_eq_mul, mul_one, ← m.symm, sub_zero,
        AddValuation.map_mul, AddValuation.map_pow, nsmul_eq_mul, add_mul]
      grw [v₄, v₁, add_add_add_comm, h₃ _ (Z l') fun | _, ⟨c, hc, rfl⟩ => ⟨fun k ↦ hc
        ((sub_mem_iff_left _ (mem_sup_right (smul_mem_smul (by simp) mem_top))).1 (l' (l (hτ k)))),
        fun j k ↦ by simpa using hc (mem_sup_left (hv k))⟩], by
      simpa [prod_smul, mul_smul] using D₁ _ (D₂ _ D₄)⟩

open Module CompleteLattice Matrix MonoidAlgebra Polynomial Sum Matrix.Module

attribute [-simp] Subtype.forall map_eq_zero map_smul

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [Group G]
  (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- S contains the variables X_j and characteristic polynomial coefficients of u; 𝒥 contains the
families p·tr u(g) and tr((u(τ_k) − 1)u(g)) − X_k·tr(((X − 1)ε_k)(u(φ_k))u(g)). -/
def IsTraceIdeal {A K} [CommRing A] [Algebra O A] [Algebra A L] (u : Y → G → Matrix σ σ A) (p :
  O) (τ φ : K → G) (k : K → J) (ε : J → O[X]) := (∀ j, (fun _ ↦ .X j) ∈ S) ∧ (∀ g k,
  (fun x ↦ .C (algebraMap A L ((u x g).charpoly.coeff k))) ∈ S) ∧ ∀ g, (fun x ↦ .C (algebraMap A L
  (p • (u x g).trace))) ∈ 𝒥 ∧ ∀ i, (fun x ↦ .C (algebraMap A L ((u x (τ i) - 1) * u x g).trace) - .X
  (k i) * .C (algebraMap A L (((.X - 1) * ε (k i)).aeval (u x (φ i)) * u x g).trace)) ∈ 𝒥

/-- Ribet's element: β lies in S and some f ∈ S has fβ ∈ 𝒥; on 𝓧, β vanishes and f has no
monomial properly dividing ∏X_j, whose coefficient at π is c. -/
def IsRibetElement [Fintype J] (β : Y → L) {𝓧 : Set Y} (π : 𝓧) c := (.C <| β ·) ∈ S ∧ ∃ f :
    S, f.val * (.C <| β ·) ∈ 𝒥 ∧ (∀ x : 𝓧, β x = 0 ∧ ∀ d < ∑ j, .single j 1, (f.val x).coeff d =
        0) ∧
    (f.val π).coeff (∑ j, .single j 1) = c

attribute [local instance] algebraMvPolynomial

attribute [local simp low] obeyingCocycles AlgHom.map_smul_of_tower mul_sum
  Finsupp.apply_linearCombination Finsupp.sum Matrix.sum_apply MvPolynomial.smul_eq_C_mul
  aeval_eq_sum_range eval_eq_sum_range Set.subset_def mem_obeying_cocycleRels sub_eq_iff_eq_add'

private lemma eval_factor_of_divisor {O A Λ : Type} [CommRing O] [Ring A] [CommRing Λ]
    [Algebra O A] [Algebra O Λ] (evaluation : A →ₐ[O] Λ)
    {u : A} {root p d : O} {ε : Polynomial O} (image : evaluation u = algebraMap O Λ root)
    (difference : ε.eval root - 1 = p * d) :
    evaluation (Polynomial.aeval u ε) = (1 : Λ) + algebraMap O Λ p * algebraMap O Λ d := by
  have value : ε.eval root = 1 + p * d := by rw [← difference]; ring
  rw [← Polynomial.aeval_algHom_apply evaluation, image,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, value, map_add, map_one, map_mul]

private lemma det_of_nested_blocks {R W U V : Type} [CommRing R] [Fintype W] [Fintype U]
    [Fintype V] (A : Matrix (W ⊕ U ⊕ V) (W ⊕ U ⊕ V) R) (zero : A.toBlocks₁₂ = 0)
    (diagonal : A.toBlocks₁₁.IsDiag) (identity : A.toBlocks₂₂.toBlocks₁₁ = 1) :
    A.det = (∏ w, A.toBlocks₁₁ w w) *
      (A.toBlocks₂₂.toBlocks₂₂ - A.toBlocks₂₂.toBlocks₂₁ * A.toBlocks₂₂.toBlocks₁₂).det := by
  conv_lhs => rw [← fromBlocks_toBlocks A, zero, det_fromBlocks_zero₁₂']
  have firstDet : A.toBlocks₁₁.det = ∏ w, A.toBlocks₁₁ w w := by
    rw [← diagonal.diagonal_diag, det_diagonal]
    simp only [diagonal_apply_eq, diag_apply]
  have secondDet : A.toBlocks₂₂.det =
      (A.toBlocks₂₂.toBlocks₂₂ - A.toBlocks₂₂.toBlocks₂₁ * A.toBlocks₂₂.toBlocks₁₂).det := by
    conv_lhs => rw [← fromBlocks_toBlocks A.toBlocks₂₂, identity, det_fromBlocks_one₁₁']
  rw [firstDet, secondDet]

private lemma lift_reindex_fromBlocks {O R G r σ : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Group G] [Fintype r] [Fintype σ] {t : ℕ} (coordinateEquivalence : r ⊕ Fin t ≃ σ)
    (u : G →* Matrix σ σ O) (ρ : G →* Matrix r r O) (ξ : Fin t → G →* O)
    (blocks : ∀ g, u g = reindex coordinateEquivalence coordinateEquivalence
      (fromBlocks (ρ g) 0 0 (diagonal (ξ · g)))) (a : R[G]) :
    lift R (Matrix σ σ R) G ((Algebra.ofId O R).mapMatrix.toRingHom.toMonoidHom.comp u) a =
      reindex coordinateEquivalence coordinateEquivalence
        (fromBlocks (lift R (Matrix r r R) G
            ((Algebra.ofId O R).mapMatrix.toRingHom.toMonoidHom.comp ρ) a) 0 0
          (diagonal (fun i ↦ lift R R G ((Algebra.ofId O R).toRingHom.toMonoidHom.comp (ξ i))
          a))) := by
  apply (Equiv.symm_apply_eq _).mp
  ext1 ⟨⟩ ⟨⟩ <;> simp [blocks, lift_apply, Finsupp.sum, Matrix.sum_apply, diagonal,
    apply_ite (algebraMap O R)]

private lemma det_comp_map_fromBlocks {R A ι r σ : Type} [CommRing R] [Fintype ι] [Fintype r]
    [Fintype σ] {t : ℕ} (coordinateEquivalence : r ⊕ Fin t ≃ σ) {χ : A → Matrix σ σ R}
    {ψ : A → Matrix r r R} {η : Fin t → A → R}
    (blocks : ∀ a, χ a = reindex coordinateEquivalence coordinateEquivalence
      (fromBlocks (ψ a) 0 0 (diagonal (η · a)))) (M : Matrix ι ι A) :
    (Matrix.comp ι ι σ σ R (M.map χ)).det =
      (Matrix.comp ι ι r r R (M.map ψ)).det * (blockDiagonal (M.map <| η ·)).det := by
  let equiv : ι × r ⊕ ι × Fin t ≃ ι × σ :=
    (Equiv.prodSumDistrib ι r (Fin t)).symm.trans (.prodCongr (.refl ι) coordinateEquivalence)
  refine ((Matrix.comp ι ι σ σ R (M.map χ)).det_submatrix_equiv_self equiv).symm.trans ?_
  convert ((Matrix.comp ..) (M.map ψ)).det_fromBlocks_zero₂₁ 0 (blockDiagonal (M.map <| η ·))
  ext1 ⟨⟩ ⟨⟩ <;> simp [equiv, blocks, blockDiagonal, diagonal]

private lemma det_character_rows {O G J W : Type} [CommRing O] [Group G]
    {t : ℕ} {ξ : Fin t → G →* O} {C : O}
    [Fintype W] {δ : W → G} {o : W → O[X]}
    (hδ : ∀ (v : W) (e : Fin t), (ξ e) (δ v) = 1) {s : Finset G} :
  let Λ := MvPolynomial J O;
  let U := MonoidAlgebra.of Λ G;
  let κ := Algebra.ofId O Λ;
  let η := fun e ↦ (lift Λ Λ G) (κ.toRingHom.toMonoidHom.comp (ξ e));
  (∀ (e : Fin t) (g : G), (η e) (U g) = MvPolynomial.C ((algebraMap O O) ((ξ e) g))) →
    ∀ (q : Fin t → Λ[G]),
      (∀ (e k : Fin t), (η k) (q e) = if k = e then MvPolynomial.C C else 0) →
        ∀ (s₀ : Finset G),
          let E := fun e ↦ LinearMap.funLeft Λ Λ inr ∘ₗ (η e).toLinearMap.compLeft (W ⊕ ↥s₀ ⊕ ↥s);
          ∀ (ν : ↥s₀ → W ⊕ ↥s₀ ⊕ ↥s → Λ[G]),
            (∀ (i : ↥s₀), ∀ e ∈ univ, ∀ (j : ↥s₀),
              (η e) (ν i (inr (inl j))) = if j = i then 1 else 0) →
              let A := fun e ↦ ((-(Matrix.of fun x ↦ (E e) (ν x)).toCols₂).fromRows 1).vecMulLinear;
              let a := (∏ v, Polynomial.eval 1 (o v)) * C ^ #s;
              ∀ (n : Fin t → ℕ) (B : (x1 : Fin t) → Fin (n x1) → Matrix (↥s) (↥s) Λ)
                (w' : (x1 : Fin t) → Fin (n x1) → ↥s → W ⊕ ↥s₀ ⊕ ↥s → Λ[G]),
                (∀ (x1 : Fin t) (x2 : Fin (n x1)) (i : ↥s),
                  (A x1 ∘ₗ E x1) (w' x1 x2 i) = B x1 x2 i) →
                  let M := fun i ↦
                    Matrix.of
                      ((fun v ↦ Pi.single (inl v) ((Polynomial.aeval (U (δ v))) (o v))) ⊕ᵥ
                        (ν ⊕ᵥ fun x ↦ ∑ e, q e • w' e (i e) x));
                  ∀ (j : (x : Fin t) → Fin (n x)) (i : Fin t),
                    (Matrix.of fun x1 x2 ↦ (η i) (M j x1 x2)).det =
                      MvPolynomial.C a * (B i (j i)).det := by
  intros Λ U κ η hη q hq s₀ E ν hn' A a n B w' k' M j i
  let matrix : Matrix (W ⊕ s₀ ⊕ s) (W ⊕ s₀ ⊕ s) Λ := of (η i <| M j · ·)
  have zero : matrix.toBlocks₁₂ = 0 := by
    ext
    simp [matrix, M, toBlocks₁₂]
  have diagonal : matrix.toBlocks₁₁.IsDiag := by
    simp +contextual [matrix, M, toBlocks₁₁, IsDiag, Pairwise, eq_comm]
  have identity : matrix.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext1 u v
    simp [matrix, M, toBlocks₂₂, toBlocks₁₁, hn', Matrix.one_apply, @eq_comm ↥s₀]
  have diagonalEntry (v : W) :
      matrix.toBlocks₁₁ v v = (MvPolynomial.C ((o v).eval 1) : Λ) := by
    let index : W ⊕ ↥s₀ ⊕ ↥s := Sum.inl v
    let row : W ⊕ ↥s₀ ⊕ ↥s → Λ[G] :=
      Pi.single index (Polynomial.aeval (U (δ v)) (o v))
    change η i (row index) = _
    dsimp only [row]
    rw [Pi.single_eq_same]
    change ((η i).restrictScalars O) (Polynomial.aeval (U (δ v)) (o v)) = _
    rw [← aeval_algHom_apply ((η i).restrictScalars O)]
    simp only [AlgHom.restrictScalars_apply, hη, hδ, map_one]
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (R := O) (A := Λ) _ _
  rw [show (of (η i <| M j · ·)) = matrix from rfl, det_of_nested_blocks _ zero diagonal identity,
    show matrix.toBlocks₂₂.toBlocks₂₂ - matrix.toBlocks₂₂.toBlocks₂₁ *
      matrix.toBlocks₂₂.toBlocks₁₂ = κ C • B i (j i) by
    ext1 u v
    simp +contextual only [toBlocks₂₂, aeval_eq_sum_range, Matrix.of_apply, elim_inr,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hq, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte, toBlocks₂₁, toBlocks₁₂, elim_inl, Matrix.sub_apply,
      Matrix.mul_apply, univ_eq_attach, mul_assoc, sub_eq_neg_add, Matrix.smul_apply, ← k',
      LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, vecMulBilin_apply,
      vecMul_eq_sum, LinearMap.funLeft_apply, LinearMap.compLeft_apply, AlgHom.coe_toLinearMap,
      Fintype.sum_sum_type, fromRows_apply_inl, Matrix.neg_apply, toCols₂_apply, mul_neg,
      sum_neg_distrib, fromRows_apply_inr, Matrix.one_apply, eq_comm, mul_ite, mul_one,
      mul_zero, mem_attach, mul_add, mul_sum, matrix, M, A, E, κ, Λ, Algebra.ofId_apply,
      MvPolynomial.algebraMap_eq]]
  simp only [diagonalEntry, Matrix.det_smul]
  change (∏ v, (MvPolynomial.C ((o v).eval 1) : Λ)) *
    ((MvPolynomial.C C : Λ) ^ Fintype.card s * (B i (j i)).det) = _
  rw [← map_prod (MvPolynomial.C : O →+* Λ), ← map_pow (MvPolynomial.C : O →+* Λ),
    ← mul_assoc, ← map_mul (MvPolynomial.C : O →+* Λ)]
  simp only [Fintype.card_coe, a]

private lemma ribet_base_rows
    {O A Y G J σ r ι : Type} [CommRing O] [DVR O] [Ring A] [Algebra O A]
    [Group G] [Fintype σ] [Fintype r] [Fintype ι]
    (u : Y → G →* Matrix σ σ O) (ρ : G →* Matrix r r O) (x : ι → G)
    (z : G → ι → O) (U : G →* A) (ψ : A →ₐ[O] Matrix r r O)
    (ψU : ∀ g, ψ (U g) = ρ g) (ψSurj : Function.Surjective ψ) (N : Submodule A (ι → A))
    {p₀ C y : O} {n : G →₀ ℕ} {γ a : G} {b₀ : ℕ∞} {τ : J × Bool → G}
    (φ : J × Bool → G) (tie : J × Bool → A) (tieEval : ∀ k, ψ (tie k) = 0)
    (h₀ : ρ γ = y • 1) (hy : IsUnit (y - 1)) (hp₀ : p₀ ≠ 0)
    (hlt : b₀ < addVal O p₀)
    (hb₀ : length O ↥(obeyingCocycles u ρ p₀ ⊓ .pi (.range τ) ⊥ ⊓
      (LinearMap.proj γ).ker) ≤ b₀) :
    let v := (LinearMap.toSpanSingleton O _ (U 1)).compLeft ι
    let ω := Finsupp.linearCombination O z (ribetNormaliser γ a y (p₀ * C) n)
    (∀ g h, v (z (g * h) - z g) - U g • v (z h) ∈ N) →
    (∀ i, v (z (x i)) - Pi.single i 1 ∈ N) →
    (∀ θ, Finsupp.linearCombination O (fun g ↦ (u · g - 1)) θ = 0 →
      v (Finsupp.linearCombination O z θ) ∈ N) →
    (∀ k, v (z (τ k)) - tie k • v (z (φ k)) ∈ N) →
    ((U γ - 1) • v ω - (U γ - 1) • (v (z (γ * a) - z γ) - U γ • v (z a)) ∈ N) →
    ∃ B : Matrix ι ι A, (∀ i, B i ∈ N) ∧ addVal O ((Matrix.comp ..) (B.map ψ)).det ≤ b₀ := by
  intro v ω hg hx hK hτ hω
  apply exists_rows_addVal_det_le ψ ψSurj N hp₀ hlt
    ((length_le_of_le_map (.funLeft _ _ x) _ le_rfl).trans hb₀)
  intro w H
  let l := Fintype.linearCombination O w
  have eval (m : ι → O) : ∑ j, ψ (v m j) • w j = l m := by
    simp [v, l, Fintype.linearCombination]
  exact ⟨l ∘ z, .imp (.imp_right hy.smul_eq_zero.1) _root_.funext (by
    simpa [eval, mul_smul, ← smul_sum, sub_smul, ψU, ω, ribetNormaliser, smul_sub, h₀,
      add_smul, ↓Set.forall_mem_range, tieEval,
      show ∀ b : r → QuotSpan p₀, p₀ • b = 0 by
        simp [↓_root_.funext_iff, smul_quot_eq_zero_of_dvd],
      ← Finsupp.apply_linearCombination] using
      (⟨⟨⟨⟨(fun g h ↦ H _ (hg g h)), (fun θ h ↦ H _ (hK θ h))⟩,
        (fun k ↦ H _ (hτ k))⟩, H _ hω⟩, fun i ↦ H _ (hx i)⟩ :
        (((_ ∧ _) ∧ _) ∧ _) ∧ _))⟩

private lemma det_rowCombination_eq_zero {O G r σ : Type} [CommRing O] [Fintype σ]
    {t : ℕ} [NeZero t] (coordinateEquivalence : r ⊕ Fin t ≃ σ) {u : G → Matrix σ σ O}
    {ρ : G → Matrix r r O} [Monoid G] {ξ : Fin t → G →* O} (ξ₀ : ξ 0 = 1)
    (blocks : ∀ g, u g = reindex coordinateEquivalence coordinateEquivalence
      (fromBlocks (ρ g) 0 0 (diagonal (ξ · g)))) (w : G →₀ O) :
    (Finsupp.linearCombination O (u · - 1) w).det = 0 := by
  have column (g : G) (i : σ) :
      u g i (coordinateEquivalence (inr 0)) =
        (1 : Matrix σ σ O) i (coordinateEquivalence (inr 0)) := by
    obtain ⟨i | i, rfl⟩ := coordinateEquivalence.surjective i
    · simp [blocks]
    · simp +contextual [blocks, ξ₀, Matrix.one_apply, diagonal_apply]
  apply det_eq_zero_of_column_eq_zero (coordinateEquivalence (inr 0))
  intro i
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply, column]

private lemma ribet_constantCoeff_valuation {O J W : Type} [CommRing O] [DVR O] [Fintype J]
    [Fintype W] {t s : ℕ} {C : O} (coefficient : W → O) (Γ : Fin t → MvPolynomial J O)
    (ty : J → Fin t) (b : Fin t → ℕ∞) {b₀ : ℕ∞} {P : MvPolynomial J O}
    (base : addVal O P.constantCoeff ≤ b₀)
    (bounds : ∀ e, addVal O (Γ e).constantCoeff ≤ b e +
      (↑(#{j | ty j = e}) + ↑s) * addVal O C) :
    addVal O (P * MvPolynomial.C (C * ((∏ v, coefficient v) * C ^ s) ^ t) *
      ∏ e, Γ e).constantCoeff ≤ b₀ + (∑ e, b e +
      ↑t * (∑ v, addVal O (coefficient v) + 2 * ↑s * addVal O C) +
      (↑(Fintype.card J) + 1) * addVal O C) := by
  simp only [map_mul, MvPolynomial.constantCoeff_C, map_prod, addVal_mul, addVal_pow,
    addVal_prod]
  grw [bounds, base]
  simp only [Finset.sum_add_distrib, add_mul, ← sum_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum]
  have fibers : ∑ e : Fin t, #{j : J | ty j = e} = Fintype.card J := by
    simpa only [Finset.card_univ] using (Finset.card_eq_sum_card_fiberwise
      (f := ty) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [fibers]
  ring_nf
  rfl

private lemma constantCoeff_det_comp {O J ι r : Type} [CommRing O] [Fintype ι] [Fintype r]
    (M : Matrix ι ι (Matrix r r (MvPolynomial J O))) :
    MvPolynomial.constantCoeff ((Matrix.comp ..) M).det =
      ((Matrix.comp ..) (M.map (MvPolynomial.aeval (0 : J → O)).mapMatrix)).det := by
  let coefficientMap := (MvPolynomial.constantCoeff : MvPolynomial J O →+* O)
  change coefficientMap _ = _
  rw [RingHom.map_det coefficientMap]
  congr 1
  ext ⟨i, a⟩ ⟨j, b⟩
  change (M i j a b).constantCoeff = MvPolynomial.aeval (0 : J → O) (M i j a b)
  simp only [MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply]

private lemma normaliser_annihilates_principal {O G I M : Type} [CommRing O] [DVR O]
    [Group G] [AddCommGroup M] [Module O M] {t : ℕ} [NeZero t] {ξ : Fin t → G →* O} (ξ₀ : ξ 0 = 1)
    (e : Fin t) (z : G → I → O) (Ψ : (I → O) →ₗ[O] M) {γ a : G} {y p₀ C : O}
    (n : G →₀ ℕ) (hy : IsUnit (y - 1)) (hγ : ξ e γ = 1) (positive : addVal O p₀ ≠ 0)
    (divides : ∏ k ∈ {e}ᶜ, (ξ e a - ξ k a) ∣ C) (m : M)
    (principal : ∀ g, Ψ (z g) = (ξ e g - 1) • m)
    (vanishes : ∀ g, Ψ ((ξ e g - 1) • Finsupp.linearCombination O z
      (ribetNormaliser γ a y (p₀ * C) n)) = 0) :
    ∀ g, (ξ e a - 1) • Ψ (z g) = 0 := by
  intro g
  rw [principal g]
  by_contra nonzero
  obtain ⟨w, W⟩ := (dvd_prod_of_mem (a := 0) _ (by
    simp only [mem_compl, mem_singleton]
    rintro rfl
    simp [ξ₀] at nonzero)).trans divides
  let ω := Finsupp.linearCombination O z (ribetNormaliser γ a y (p₀ * C) n)
  have K : Ψ ω = _ := congr($(show Ψ ∘ₗ Finsupp.linearCombination O z =
    (Finsupp.linearCombination O (ξ e · - 1)).smulRight m by ext : 2; simpa using principal _) _)
  let r := Finsupp.linearCombination O (ξ e · - 1)
    (Finsupp.linearCombination ℕ (fun g ↦ Finsupp.single g 1) n)
  have formula : Ψ ω = ((ξ e a - 1) - y * (ξ e a - 1) +
      p₀ * ((ξ e a - 1) * w) * r) • m := by
    simpa [ribetNormaliser, W, ξ₀, hγ, r] using K
  refine IsLocalRing.nonunits_add (nonzero <| ·.smul_eq_zero.1 ?_) (by
    simp [← addVal_eq_zero_iff, positive]) ((sub_add_cancel _ (p₀ * (w * r))).substr hy)
  linear_combination (norm := module) (ξ e g - 1) • formula -
    (Ψ.map_smul ..).symm.trans (vanishes g)

/-- Ribet's lemma to first order: on 𝓧, u_x is a block plus characters ξ_e, ξ_0 = 1; β_x is the
determinant of the combination `ribetNormaliser` of the u_x(g) − 1. Some f in S has fβ ∈ 𝒥; on 𝓧,
β = 0 and f has no term properly dividing ∏X_j; that coefficient at π has valuation ≤ b₀ + Σ
b_e + explicit losses.

Ribet's method with congruent blocks and tied auxiliary primes. -/
lemma ribet_first_order [DVR O] [Finite Y] [Fintype J] [LinearOrder J] {r : Type} [Fintype r] {t}
  [NeZero t] coordinateEquivalence {𝓧 : Set Y} π (ρ : 𝓧 → G →* Matrix r r O)
  {ξ : Fin t → G →* O} (ξ₀ : ξ 0 = 1)
  (hu : ∀ (x : 𝓧) g, u x g = reindex coordinateEquivalence coordinateEquivalence
    (fromBlocks (ρ x g) 0 0 (diagonal (ξ · g)))) (hρ : span O
  (.range (ρ π)) = ⊤) {γ : 𝓧 → G} {y : 𝓧 → O} (h₀ : ∀ x, ρ x (γ x) = y x • 1) (hy : ∀ x, IsUnit
  (y x - 1)) (hγ : ∀ x e, ξ e (γ x) = 1) {p τ φ ε C p₀ n b₀} (hp : p ≠ 0) (h𝒥 : IsTraceIdeal 𝒥 (u ·)
  p τ φ Prod.fst ε) (hε : ∀ e k, p ∣ (ε k.1).eval (ξ e (φ k)) - 1) a (hC : ∀ e, ∏ k ∈ {e}ᶜ, (ξ e a -
  ξ k a) ∣ C) (ty : J →o _) (hp₀ : p₀ ≠ 0) {β : _ → _} (hβ : ∀ x, β x = algebraMap O L
  (Finsupp.linearCombination O (u x · - 1) (ribetNormaliser (γ π) a (y π) (p₀ * C) n)).det) (hlt :
  b₀ < addVal O p₀) (hb₀ : length O ↥(obeyingCocycles u (ρ π) p₀ ⊓ .pi (.range τ) ⊥ ⊓
  (LinearMap.proj (γ π)).ker) ≤ b₀) [Fintype W] {δ : W → G} {o : W → _} (hδ : ∀ v e,
  ξ e (δ v) = 1) (hH : ∀ v x, Polynomial.aeval (u x (δ v)) (o v * (.X - 1)) = 0) {s} {b : _ →
  _} (hb : ∀ e Z, (∀ c ∈ Z, c ∈ obeyingCocycles u ((scalar Unit).toMonoidHom.comp (ξ e)) p ∧
  (∀ v, c (δ v) = 0) ∧ ∀ m, (∀ g, c g = (ξ e g - 1) • m) → ∀ g, (ξ e a - 1) • c g = 0) →
  HasTriangleCost Z τ φ {j | ty j = e} C (b e) ∧ ∀ c ∈ Z, (∀ g ∈ s, c g = 0) → c = 0) : ∃ c,
  IsRibetElement 𝒥 β π (algebraMap O L c) ∧ addVal O c ≤ b₀ + (∑ e, b e + t * (∑ v, addVal O
  (Polynomial.eval 1 (o v)) + 2 * #s * addVal O C) + (Fintype.card J + 1) * addVal O C) := by
  let := Fintype.ofFinite Y
  let Λ := MvPolynomial J O
  let U := of Λ G
  let κ := Algebra.ofId O Λ
  let μ := κ.mapMatrix (m := σ)
  let χ x := (lift Λ ..) (μ.toRingHom.toMonoidHom.comp (u x))
  let ψ x := (lift Λ ..) (κ.mapMatrix.toRingHom.toMonoidHom.comp (ρ x))
  let η e := (lift Λ ..) (κ.toRingHom.toMonoidHom.comp (ξ e))
  have hη e g : η e (U g) = .C _ := lift_of ..
  obtain ⟨k, hk', hk⟩ := univ.induction_on (motive := (∃ k, (∀ e, η e k = 1) ∧ ∀ x ∈ ·, ψ x k = 0))
    ⟨1, by simp⟩ fun x _ _ ⟨k, h', h⟩ ↦ (hy x).exists_left_inv.elim fun z e ↦ ⟨k * z • (κ (y x)
    • 1 - U (γ x)), by simpa [h', hη, hγ, κ, Λ] using congr(κ $e), by
    simp +contextual [h]; simp +zetaDelta [h₀, smul_one_eq_diagonal]⟩
  choose q hq using fun e ↦ show ∃ q, ∀ k, η k q = ite (k = e) (.C C) 0 from (hC e).elim fun w h ↦
    ⟨w • Polynomial.aeval (U a) (Lagrange.nodal {e}ᶜ (κ <| ξ · a)), fun k ↦ by split <;> simp [κ, Λ,
    mul_comm, Lagrange.nodal, -aeval_eq_sum_range, ← aeval_algHom_apply, prod_eq_zero (i := k), *]⟩
  obtain ⟨⟨s₀, h₁⟩, _⟩ := ((fg_iff_compact _).1 .of_finite).exists_finset_of_le_iSup
    (fun g ↦ O ∙ (u · g - 1)) le_rfl, coordinateEquivalence.symm.nonempty
  let x : W ⊕ s₀ ⊕ s → G := δ ⊕ᵥ ((↑) ⊕ᵥ (↑))
  let T := Fintype.linearCombination O fun i ↦ (u · (x i) - 1)
  have includeSpan : (⨆ g ∈ s₀, O ∙ (u · g - 1)) ≤ T.range := by
    refine iSup_le fun g ↦ iSup_le fun hg ↦ (span_singleton_le_iff_mem _ _).mpr ?_
    refine ⟨Pi.single (inr <| inl ⟨g, hg⟩) 1, ?_⟩
    simp [T, x, Fintype.linearCombination]
  choose z hz using by simpa using h₁.trans includeSpan
  let V := Fintype.linearCombination Λ[G] (U ∘ x - 1)
  let v {ι} := (LinearMap.toSpanSingleton O _ (U 1)).compLeft ι
  have hU y g : χ y (U g) = _ := lift_of ..
  have scalarImage y (c : O) :
      χ y (MonoidAlgebra.single 1 (algebraMap O Λ c)) = algebraMap O _ c := by
    simp [χ, lift_single, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have hv y m : χ y (V (v m)) = μ (T m y) := by
    simp [V, v, T, hU, Fintype.linearCombination, scalarImage, ← Algebra.smul_def]
  let ω := Finsupp.linearCombination O z (ribetNormaliser (γ π) a (y π) (p₀ * C) n)
  let N := Submodule.comap V (span _ {r | ∀ g, (fun x ↦ algebraMap _ _ (χ x r * χ x (U g)).trace) ∈
    𝒥} ⊔ .map (.mulRight _ (V (v ω))) (RingHom.ker (η 0).toRingHom))
  have le r (h : ∀ x, χ x (V r) = 0) : r ∈ N := mem_sup_left (subset_span (by
    simp [h, ← Pi.zero_def]))
  have hg g h := le (v (z (g * h) - z g) - U g • v (z h)) (by simp [*, mul_sub])
  have hx i := le (v (z (x i)) - Pi.single i 1) (by simp [V, *])
  have hK θ (h : Finsupp.linearCombination O (fun g ↦ (u · g - 1)) θ = 0) :=
    le (v (Finsupp.linearCombination O z θ)) (by simp [↓hv, Function.comp_def, *])
  have tr A : .C (algebraMap O L A.trace) = algebraMap _ (MvPolynomial J L) (μ A).trace := by
    simp +zetaDelta [trace]
  have hτ k : v (z (τ k)) - (.X k.1 : Λ) • Polynomial.aeval (U (φ k)) (ε k.1) • v (z (φ k)) ∈ N :=
    mem_sup_left
    (subset_span fun g ↦ by simpa [*, Λ, mul_comm (Polynomial.X - _), sub_mul] using (h𝒥.2.2 g).2 k)
  have hω g : (U g - 1) • v ω ∈ N := mem_sup_right ⟨U g - 1, by simp [*]⟩
  have hW w : p • w ∈ N := mem_sup_left ((by simp : V w • p • U 1 = V (p • w)) ▸ smul_mem _ _
    (subset_span fun g ↦ by simpa [*, Λ] using (h𝒥.2.2 g).1))
  let ψ₀ := (MvPolynomial.aeval (S₁ := O) 0).mapMatrix.comp ((ψ π).restrictScalars O)
  have ψU g : ψ₀ (U g) = ρ π g := Matrix.ext (by simp +zetaDelta)
  have ψSurj := ψ₀.toLinearMap.range_eq_top.1 (eq_top_mono (by simp [span_le, ← ψU]) hρ)
  obtain ⟨B₀, hB₀, e₀⟩ := ribet_base_rows u (ρ π) x z U ψ₀ ψU ψSurj N φ
    (fun k ↦ (.X k.1 : Λ) • Polynomial.aeval (U (φ k)) (ε k.1))
    (fun k ↦ by simp [ψ₀, Matrix.map_smul']) (h₀ π) (hy π) hp₀ hlt hb₀ hg hx hK
    (fun k ↦ by simpa only [smul_assoc] using hτ k)
    (sub_mem (hω (γ π)) (N.smul_mem (U (γ π) - 1) (hg (γ π) a)))
  have R x a : χ x.val a = reindex coordinateEquivalence coordinateEquivalence
      (fromBlocks (ψ x a) 0 0 (diagonal (η · a))) :=
    lift_reindex_fromBlocks coordinateEquivalence (u x) (ρ x) ξ (hu x) a
  have D (x : 𝓧) (M : type_of% B₀) := det_comp_map_fromBlocks coordinateEquivalence (R x) M
  let E e := .funLeft _ _ inr ∘ₗ (η e).toLinearMap.compLeft (W ⊕ s₀ ⊕ s)
  have B {e r} {A : _ →ₗ[_] r → _} {K} (l : (N.restrictScalars _).map (A ∘ₗ E e) ≤ K) :=
    hb e (formsMod ((A ∘ₗ E e).restrictScalars O ∘ₗ v) z K p) (fun _ ⟨Ψ, H, Q⟩ ↦ Q ▸
    have h m {w} k (q : ∀ x, η e _ = η e _) := @H m (l ⟨w, k, congr(A $(_root_.funext q))⟩)
    ⟨by simpa using! And.intro (fun g g' ↦ h (z (g * g') - z g - ξ e g • z g') (hg g g') (by
      simp [hη, Λ])) (H <| l ⟨_, hK · ·, rfl⟩), fun v ↦ h _ (hx (inl v)) (by simp [x]),
      fun m L ↦ normaliser_annihilates_principal ξ₀ e z Ψ n (hy π) (hγ π e) hlt.ne_zero
        (hC e) m L
        (fun g ↦ h ((ξ e g - 1) • ω) (hω g) (by simp [hη, Λ]))⟩)
  choose m hm k₁ using fun e i ↦ (((N.restrictScalars _).map (.funLeft _ _ inl ∘ₗ E
    e)).sub_mem_iff_right (mem_of_forall_form_eq_zero hp (by exact ⟨_, hW <|
    v ·, by simp⟩) fun Ψ h ↦ congr($((B le_rfl).2 _ ⟨Ψ, h, rfl⟩ (h ⟨_, hx <| inr <|
    inr ⟨·, ·⟩, by ext; simp [E, x]⟩)) _))).1 ⟨_, hx (inr (inl i)), map_sub ..⟩
  simp only [E, _root_.funext_iff, LinearMap.comp_apply, LinearMap.funLeft_apply,
    LinearMap.compLeft_apply, AlgHom.toLinearMap_apply, Function.comp_apply] at k₁
  choose ν hn hn' using fun i ↦ univ.induction_on (motive := (∃ w ∈ N, ∀ e ∈ ·, ∀ j, η e (w (inr
    (inl j))) = ite (j = i) 1 0)) ⟨0, by simp⟩ fun e _ _ ⟨w, h, H⟩ ↦ ⟨_, add_mem h (N.sum_smul_mem
    (t := univ) (Pi.single i 1 - w ∘ inr ∘ inl) fun j _ ↦ hm e j), by simp +contextual [H, k₁]⟩
  let A e := vecMulLinear (fromRows (m₂ := s) (-(of (E e <| ν ·)).toCols₂) 1)
  let 𝔮 := restrictSupportIdeal O _ (IsLowerSet.Iic (a := ∑ j : J, .single j 1)).compl
  have evaluateFactor (e : Fin t) (k : J × Bool) (d : O)
      (hd : (ε k.1).eval (ξ e (φ k)) - 1 = p * d) :
      η e (Polynomial.aeval (U (φ k)) (ε k.1)) = (1 : Λ) + κ p * κ d :=
    eval_factor_of_divisor ((η e).restrictScalars O) (hη e (φ k)) hd
  have evaluateSMul (e : Fin t) (d : O) (g : G) (j : W ⊕ ((↥s₀) ⊕ (↥s))) :
      η e (v (d • z g) j) = κ d * η e (v (z g) j) := by
    rw [map_smul, Pi.smul_apply, AlgHom.map_smul_of_tower]
    rw [Algebra.smul_def]
    exact congrArg (· * η e (v (z g) j)) (Algebra.ofId_apply (R := O) (A := Λ) d).symm
  choose Γ hl hΓ using fun e ↦ exists_mem_fittingIdeal_block hp (@B e _ (A e)
    (_ ⊔ 𝔮.colon {∏ j with ty j < e, .X j} • ⊤) le_sup_left).1
    (mem_sup_left ⟨_, hW <| v ·, by simp⟩) (mem_sup_left ⟨_,
    hx <| inr <| inr ·, by ext1; simp [E, A, x, vecMul_eq_sum]⟩) (fun k ↦ (hε e k).elim fun d h ↦
    mem_sup_left ⟨_, add_mem (hτ k) (hW ((.X k.1 : Λ) • v (d • z (φ k)))), by
    erw [← (A e).map_smul, ← (A e).map_sub]; congrm A e fun _ ↦ ?_
    have eval := evaluateFactor e k d h
    simp only [E, LinearMap.comp_apply, LinearMap.funLeft_apply, LinearMap.compLeft_apply,
      AlgHom.toLinearMap_apply, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      map_add, map_sub]
    rw [AlgHom.map_smul_of_tower, smul_eq_mul, smul_eq_mul, map_mul, eval]
    rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, smul_eq_mul, evaluateSMul,
      Algebra.smul_def, ← Algebra.ofId_apply (R := O) (A := Λ) p, smul_eq_mul]
    ring⟩) fun j h i hi ↦
    ((mem_filter.1 h).2 ▸ ty.mono hi.le).eq_or_lt.imp (by simp) fun k _ ↦ mem_sup_right
    (smul_mem_smul (by simpa [MvPolynomial.X, ← monomial_sum_one, 𝔮, Finsupp.le_def,
      ← 𝔮.restrictScalars_mem O] using ⟨i, by simp [k, Finsupp.single_apply]⟩) trivial)
  choose d hd ζ hI h₃ using (mem_sup.1 <| fittingIdeal.sup_smul_top_le <| hΓ ·)
  let a := (∏ v, (o v).eval 1) * C ^ #s
  choose _ w z hw using (mem_span_set'.1 <| hd ·)
  choose B h e' using (z · · |>.property)
  choose w' h k' using h
  let M (i : ∀ _, _) := of ((fun v ↦
    Pi.single (inl v) (Polynomial.aeval (U (δ v)) (o v))) ⊕ᵥ (ν ⊕ᵥ (∑ e, q e • w' e (i e) ·)))
  have e j i : (of (η i <| M j · ·)).det = .C a * (B i (j i)).det := by
    exact det_character_rows (J := J) hδ hη q hq s₀ ν hn' _ B w' k' j i
  have hd' D := by simpa [𝔮, ← 𝔮.restrictScalars_mem O, mem_restrictSupport_iff, not_imp_not,
    mul_sub, h₃, sum_fiberwise, MvPolynomial.X, ← mul_assoc, ← monomial_sum_one,
    coeff_mul_monomial'] using 𝔮.mul_mem_left D ((sub_eq_of_eq_add' (prod_add_ordered univ d
    ζ)).symm.subst (sum_mem fun e _ ↦ 𝔮.mem_of_dvd (by simp [h₃, mul_dvd_mul_left,
    prod_fiberwise_eq_prod_filter, Dvd.dvd.mul_right]) (hI e ⟨_, rfl, rfl⟩)))
  have ⟨hS, P⟩ := exists_ribet_element_cramer χ (MvPolynomial.aeval (⟨_, h𝒥.1 ·⟩)).toRingHom (by
      ext <;>
    simp [Λ]) (by simp +zetaDelta [Algebra.ofId, ↓charpoly_map, h𝒥.2.1]) 𝒥 (v ω) V (.C <| β ·)
    (by simp [hβ, hv, ω, μ, hz, Finsupp.linearCombination, det_apply', κ, Λ])
  choose f hf hf' using fun i ↦ P (k * (∏ e, w e (i e)) • q 0) (B₀ + k • (M i - B₀)) fun j ↦
    add_mem (hB₀ j) (N.smul_mem _ (sub_mem (j.rec (fun v ↦ le (Pi.single _ _) fun y ↦ by
    simpa [V, x, hU] using congr(μ $(hH v y))) (Sum.rec hn
      (N.sum_smul_mem _ fun e _ ↦ h e _ ·))) (hB₀ j)))
  have H (y : 𝓧) n hn : ((∑ i, f i).val y).coeff n = _ := .trans (by
    simp [(hf · y fun m (k : η 0 m = 0) ↦ by simp +contextual [*]), ↓D, (det_classical _).symm.trans
      (det_blockDiagonal _), R, trace, e, ← hw, ← e', hq, Fintype.prod_sum, hk, hk',
      ← coordinateEquivalence.sum_comp, Matrix.map, κ, Λ, ← MvPolynomial.coeff_map]
    ac_rfl) (congrArg (algebraMap O L) (hd' (((Matrix.comp ..)
    (B₀.map (ψ y))).det * κ (C * a ^ t)) n
      hn).symm)
  have zero (y : 𝓧) : β y = 0 := by
    rw [hβ, det_rowCombination_eq_zero coordinateEquivalence ξ₀ (hu y), map_zero]
  let basePolynomial := ((Matrix.comp ..) (B₀.map (ψ π))).det
  let coefficient := (basePolynomial * κ (C * a ^ t) * ∏ e, Γ e).constantCoeff
  have chosen : ((∑ i, f i).val π).coeff (∑ j, Finsupp.single j 1) =
      algebraMap O L coefficient := by
    simpa only [le_refl, ↓reduceIte, tsub_self, ← constantCoeff_eq, coefficient, basePolynomial]
      using H π _ le_rfl
  have baseBound : addVal O basePolynomial.constantCoeff ≤ b₀ := by
    have determinant : basePolynomial.constantCoeff = ((Matrix.comp ..) (B₀.map ψ₀)).det :=
      constantCoeff_det_comp (B₀.map (ψ π))
    exact determinant ▸ e₀
  have valuation : addVal O coefficient ≤ b₀ + (∑ e, b e + t * (∑ v, addVal O
      (Polynomial.eval 1 (o v)) + 2 * #s * addVal O C) + (Fintype.card J + 1) * addVal O C) :=
    ribet_constantCoeff_valuation (fun v ↦ (o v).eval 1) Γ ty b baseBound hl
  refine ⟨coefficient, ⟨hS, ∑ i, f i, ?_, fun y ↦
    ⟨zero y, fun d h ↦ by simp [↓H y d h.le, h.not_ge]⟩, chosen⟩, valuation⟩
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  exact sum_mem fun i _ ↦ hf' i

end GRH
