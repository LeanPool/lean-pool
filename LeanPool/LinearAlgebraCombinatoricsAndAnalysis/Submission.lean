/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.BesselGeneratingFunction
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.ContDiffIsMeagreImage
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.DetPascalMatrix
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.EulerCosineProduct
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.EulerPartitionCounts
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.EulerSoundEquation
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.FugledeKadisonDetCommutative
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.GramCorrection
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.MonoidRightZero
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.RealMatrixComplexEigenvector
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.SingularValuesSigmaTwo
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.SupPrimeDistrib
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sum_powersetCard_two_prod_singularValues_add_le.{u_1, u_2, u_3} :
    ∀ {𝕜 : Type u_1} [RCLike 𝕜] {E : Type u_2} [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F]
      [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E]
      [FiniteDimensional 𝕜 F] (u v : E →ₗ[𝕜] F) (n : ℕ),
      ∑ t ∈ Finset.powersetCard 2 (Finset.range n),
          ∏ i ∈ t, ((u + v).singularValues : ℕ → ℝ) i ≤
        ∑ t ∈ Finset.powersetCard 2 (Finset.range n),
              ∏ i ∈ t, (u.singularValues : ℕ → ℝ) i +
            HMul.hMul (α := ℝ) (∑ j ∈ Finset.range n, (u.singularValues : ℕ → ℝ) j)
              (∑ j ∈ Finset.range n, (v.singularValues : ℕ → ℝ) j) +
          ∑ t ∈ Finset.powersetCard 2 (Finset.range n),
            ∏ i ∈ t, (v.singularValues : ℕ → ℝ) i :=
  _root_.LinearMap.sum_powersetCard_two_prod_singularValues_add_le

public theorem problem_det_pascal.{u_1} :
    ∀ (R : Type u_1) [CommRing R] (n : ℕ),
      Matrix.det (n := Fin n)
          ((Matrix.of : (Fin n → Fin n → R) → Matrix (Fin n) (Fin n) R) fun (i j : Fin n) ↦
            (↑(((↑i : ℕ) + (↑j : ℕ)).choose (↑i : ℕ)) : R)) =
        1 :=
  _root_.Matrix.det_pascal

public theorem problem_exists_forall_mul_eq_self_iff_of_finite.{u} :
    ∀ {M : Type u} [Monoid M] [Finite M],
      (∃ (p : M), ∀ (u : M), u * p = p) ↔
        (∀ (u v : M), ∃ (u' : M) (v' : M), u * u' = v * v') ∧
          ∀ (G : Type u) [Group G] (f : M →* G), f = 1 :=
  _root_.Monoid.exists_forall_mul_eq_self_iff_of_finite

public theorem problem_isMeagre_image.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {A : Set E} {f : E → E},
      ContDiffOn ℝ 1 f A → IsOpen A → ∀ {B : Set E}, B ⊆ A → IsMeagre B → IsMeagre (f '' B) :=
  _root_.ContDiffOn.isMeagre_image

public theorem problem_fugledeKadisonDet_mul.{u_1, u_2} :
    ∀ {α : Type u_1} {𝕜 : Type u_2} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
      [NormedAddCommGroup 𝕜] [Mul 𝕜] [NormMulClass 𝕜] {a b : α → 𝕜},
      (∀ᵐ x ∂μ, a x ≠ 0) → (∀ᵐ x ∂μ, b x ≠ 0) →
        MeasureTheory.Integrable (fun x => Real.log ‖a x‖) μ →
          MeasureTheory.Integrable (fun x => Real.log ‖b x‖) μ →
            MeasureTheory.fugledeKadisonDet μ (a * b) =
              MeasureTheory.fugledeKadisonDet μ a * MeasureTheory.fugledeKadisonDet μ b :=
  _root_.MeasureTheory.fugledeKadisonDet_mul

public theorem problem_eventually_fugledeKadisonDet_lt.{u_1, u_2, u_3} :
    ∀ {α : Type u_1} {𝕜 : Type u_2} {ι : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
      [NormedAddCommGroup 𝕜] {l : Filter ι} {f : α → 𝕜} {g : ι → α → 𝕜} {δ : ℝ},
      0 < δ → (∀ᵐ x ∂μ, δ ≤ ‖f x‖) → MeasureTheory.Integrable (fun x => Real.log ‖f x‖) μ →
        (∀ i, ∀ᵐ x ∂μ, g i x ≠ 0) →
          (∀ i, MeasureTheory.Integrable (fun x => Real.log ‖g i x‖) μ) →
            (∀ i, MeasureTheory.Integrable (fun x => g i x - f x) μ) →
              Filter.Tendsto (fun i => ∫ x, ‖g i x - f x‖ ∂μ) l (nhds 0) →
                ∀ {ε : ℝ}, 0 < ε →
                  ∀ᶠ i in l, MeasureTheory.fugledeKadisonDet μ (g i) <
                    MeasureTheory.fugledeKadisonDet μ f + ε :=
  _root_.MeasureTheory.eventually_fugledeKadisonDet_lt

public theorem problem_exists_not_tendsto_fugledeKadisonDet.{u_1, u_3} :
    ∀ {α : Type u_1} {ι : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
      {l : Filter ι} [l.NeBot] {s : ι → Set α},
      (∀ i, MeasurableSet (s i)) → (∀ i, 0 < μ.real (s i)) →
        Filter.Tendsto (fun i => μ.real (s i)) l (nhds 0) →
          ∃ a : ι → α → ℝ, (∀ i, ∃ δ > 0, ∀ x, δ ≤ a i x ∧ a i x ≤ 1) ∧
            (∀ i, MeasureTheory.MemLp (a i) ⊤ μ) ∧
            (∀ i, MeasureTheory.Integrable (fun x => a i x - 1) μ) ∧
            Filter.Tendsto (fun i => ∫ x, ‖a i x - 1‖ ∂μ) l (nhds 0) ∧
            (∀ i, MeasureTheory.fugledeKadisonDet μ (a i) = Real.exp (-1)) ∧
            ¬Filter.Tendsto (fun i => MeasureTheory.fugledeKadisonDet μ (a i)) l
              (nhds (MeasureTheory.fugledeKadisonDet μ (1 : α → ℝ))) :=
  _root_.MeasureTheory.exists_not_tendsto_fugledeKadisonDet

public theorem problem_linearIndependent_pair_of_rotation.{u_1, u_2} :
    ∀ {K : Type u_1} {V : Type u_2} [CommRing K] [AddCommGroup V] [Module K V] [LinearOrder K]
      [IsStrictOrderedRing K] [Module.IsTorsionFree K V] (c : V →ₗ[K] V) {x y : V} {a b : K},
      b ≠ 0 →
        c x = a • x - b • y →
          c y = b • x + a • y → x ≠ 0 ∨ y ≠ 0 → LinearIndependent K ![x, y] :=
  _root_.LinearMap.linearIndependent_pair_of_rotation

public theorem problem_linearIndependent_re_im_of_mulVec_eq_smul.{u_1} :
    ∀ {n : Type u_1} [Fintype n] (M : Matrix n n ℝ) {v : n → ℂ} {ζ : ℂ},
      (M.map ((↑) : ℝ → ℂ)).mulVec v = ζ • v →
        v ≠ 0 →
          ζ.im ≠ 0 → LinearIndependent ℝ ![fun i ↦ (v i).re, fun i ↦ (v i).im] :=
  _root_.Matrix.linearIndependent_re_im_of_mulVec_eq_smul

public theorem problem_toMatrix_restrict_span_pair_of_rotation.{u_1, u_2} :
    ∀ {K : Type u_1} {V : Type u_2} [CommRing K] [AddCommGroup V] [Module K V] (c : V →ₗ[K] V)
      {x y : V} {a b : K} (hx : c x = a • x - b • y) (hy : c y = b • x + a • y)
      (hli : LinearIndependent K ![x, y]),
      LinearMap.toMatrix (Module.Basis.span hli) (Module.Basis.span hli)
          (c.restrict (LinearMap.mapsTo_span_pair_of_rotation c hx hy)) =
        !![a, b; -b, a] :=
  _root_.LinearMap.toMatrix_restrict_span_pair_of_rotation

public theorem problem_apply_gramCorrection_gramCorrection.{u_1, u_2, u_3} :
    ∀ {K : Type u_1} {V : Type u_2} [CommRing K] [AddCommGroup V] [Module K V] {r : Type u_3}
      [Fintype r] [DecidableEq r] (B : V →ₗ[K] V →ₗ[K] K) (D : r → V),
      (∀ x y, B x y = B y x) → IsUnit (LinearMap.bilinGram B D).det → ∀ (α β : V),
        B (LinearMap.gramCorrection B D α) (LinearMap.gramCorrection B D β) =
          B α β - (Matrix.mulVec (LinearMap.bilinGram B D)⁻¹ (LinearMap.bilinCol B D α)) ⬝ᵥ
            LinearMap.bilinCol B D β :=
  _root_.LinearMap.apply_gramCorrection_gramCorrection

public theorem problem_forall_supPrime_iff_inf_sup_le.{u_1} :
    ∀ {α : Type u_1} [Lattice α] [OrderBot α] [WellFoundedLT α],
      (∀ x : α, SupIrred x → SupPrime x) ↔ ∀ x y z : α, x ⊓ (y ⊔ z) ≤ x ⊓ y ⊔ x ⊓ z :=
  _root_.forall_supPrime_iff_inf_sup_le

public theorem problem_tendsto_euler_cos_prod :
    ∀ z : ℂ, Filter.Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - z ^ 2 / (2 * (j : ℂ) + 1) ^ 2)) Filter.atTop
      (nhds (Complex.cos (Real.pi * z / 2))) :=
  _root_.Complex.tendsto_euler_cos_prod

public theorem problem_integral_cosh_sub_one_div_mul_sinh :
    ∀ {a b : ℝ}, |a| < b →
      MeasureTheory.IntegrableOn
          (fun t ↦ (Real.cosh (a * t) - 1) / (t * Real.sinh (b * t))) (Set.Ioi 0) ∧
        ∫ t in Set.Ioi (0 : ℝ), (Real.cosh (a * t) - 1) / (t * Real.sinh (b * t)) =
          -Real.log (Real.cos (Real.pi * a / (2 * b))) :=
  _root_.Real.integral_cosh_sub_one_div_mul_sinh

public theorem problem_integral_cosh_sub_one_div_mul_exp_sub_one :
    ∀ {a b : ℝ}, |a| < b →
      MeasureTheory.IntegrableOn
          (fun t ↦ (Real.cosh (a * t) - 1) / (t * (Real.exp (b * t) - 1))) (Set.Ioi 0) ∧
        ∫ t in Set.Ioi (0 : ℝ), (Real.cosh (a * t) - 1) / (t * (Real.exp (b * t) - 1)) =
          -Real.log (Real.sinc (Real.pi * a / b)) / 2 :=
  _root_.Real.integral_cosh_sub_one_div_mul_exp_sub_one

public theorem problem_hasSum_besselJ_mul_zpow :
    ∀ (x : ℂ) {z : ℂ}, z ≠ 0 →
      HasSum (fun n : ℤ => Complex.besselJ n x * z ^ n) (Complex.exp (x / 2 * (z - z⁻¹))) :=
  _root_.Complex.hasSum_besselJ_mul_zpow

public theorem problem_besselJ_succ_pos_lt :
    ∀ {x : ℝ}, 0 < x → ∀ {n : ℕ}, x ≤ n + 1 →
      0 < (Complex.besselJ (n + 1 : ℕ) x).re ∧
        (Complex.besselJ (n + 1 : ℕ) x).re < (Complex.besselJ n x).re :=
  _root_.Complex.besselJ_succ_pos_lt

public theorem problem_firstRoot_mem_Ioo :
    ∀ {L : ℕ}, 10 ≤ L →
      IsLeast (EulerSound.soundRoots L) (EulerSound.firstRoot L) ∧
        1 - 3 / (2 * L) < EulerSound.firstRoot L ∧ EulerSound.firstRoot L < 1 :=
  _root_.EulerSound.firstRoot_mem_Ioo

public theorem problem_tendsto_firstRoot :
    Filter.Tendsto EulerSound.firstRoot Filter.atTop (nhds 1) :=
  _root_.EulerSound.tendsto_firstRoot

public theorem problem_card_filter_card_parts_eq_and_nodup :
    ∀ (n m : ℕ),
      Finset.card {p : n.Partition | Multiset.card p.parts = m ∧ p.parts.Nodup} =
        if m * (m + 1) / 2 ≤ n then
          Finset.card (Nat.Partition.restricted (n - m * (m + 1) / 2) (· ≤ m))
        else 0 :=
  _root_.Nat.Partition.card_filter_card_parts_eq_and_nodup

public theorem problem_card_binaryPartitions_two_mul_add_two :
    ∀ (n : ℕ),
      Finset.card (Nat.Partition.binaryPartitions (2 * n + 2)) =
        Finset.card (Nat.Partition.binaryPartitions (2 * n + 1)) +
          Finset.card (Nat.Partition.binaryPartitions (n + 1)) :=
  _root_.Nat.Partition.card_binaryPartitions_two_mul_add_two

public theorem problem_prod_range_one_sub_pow_two_pow.{u_1} :
    ∀ {R : Type u_1} [CommRing R] (K : ℕ) (x : R),
      ∏ k ∈ Finset.range K, (1 - x ^ 2 ^ k) =
        ∑ m ∈ Finset.range (2 ^ K), (-1) ^ (Nat.digits 2 m).sum * x ^ m :=
  _root_.Finset.prod_range_one_sub_pow_two_pow
