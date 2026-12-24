/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.OrbitNet.Orbit
public import LeanPool.OrdinaryChowla.OrbitReduction.Axis
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealifiedMultidegree
public import LeanPool.OrdinaryChowla.Progressions.Linear.BoundedAdaptedBasis
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHOuterGridChangeBasis

/-! # The coefficient reduction input for polynomial wave nets -/

@[expose] public section
noncomputable section

/-! ## Simultaneous reduction of all polynomial coefficients

At each basis index we correct the finite support of the current logarithm.
The support can change after a correction. The triangular identities show
that earlier basis indices stay fixed and that no new monomials appear at
the current index.
-/

section

open Module Finset OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction.Grid

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

theorem adjust (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (S : Finset (σ →₀ ℕ)) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α ∈ S, |coord b q α j| ≤ B) ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ∉ S) → coord b q β i = coord b p β i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p, Same.refl Γ p, by simp, fun _ _ _ _ => rfl⟩
  | @insert α S hα ih =>
    obtain ⟨p', hp', ha, hb⟩ := ih
    obtain ⟨q, hq, hqα, hq'⟩ := H.move p' j α
    refine ⟨q, hq.trans hp', ?_, ?_⟩
    · intro β hβ
      rcases mem_insert.mp hβ with h | h
      · exact h.symm ▸ hqα
      · rw [hq' _ _ le_rfl (.inr (fun he => hα (he ▸ h)))]
        exact ha β h
    · intro β i hi h
      rw [hq' _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inl he))))]
      exact hb _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inr he))))

theorem adjust_row (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) (j : Fin d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α, |coord b q α j| ≤ B) ∧
      ∀ β i, i < j → coord b q β i = coord b p β i := by
  classical
  obtain ⟨q, hq, hb, hu⟩ := H.adjust p j (coefficients p.log).support
  refine ⟨q, hq, ?_, fun β i hi => hu _ _ hi.le (.inl hi.ne)⟩
  intro α
  by_cases ha : α ∈ (coefficients p.log).support
  · exact hb _ ha
  · rw [hu _ _ le_rfl (.inr ha), coord, Finsupp.notMem_support_iff.mp ha]
    simpa only [map_zero, Finsupp.zero_apply, abs_zero] using H.pos.le

theorem adjust_first (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (n : ℕ) (hn : n ≤ d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧
      ∀ α (j : Fin d), j.val < n → |coord b q α j| ≤ B := by
  induction n with
  | zero => exact ⟨p, Same.refl Γ p, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨p', hp', h⟩ := ih (Nat.le_of_succ_le hn)
    let j : Fin d := ⟨n, hn⟩
    obtain ⟨q, hq, hj, he⟩ := H.adjust_row p' j
    refine ⟨q, hq.trans hp', ?_⟩
    intro α i hi
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)) with hlt | hr
    · rw [he _ _ (show i < j from hlt)]
      exact h α i hlt
    · rw [show i = j from Fin.ext hr]
      exact hj α

theorem reduce (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ ∀ α j, |coord b q α j| ≤ B := by
  obtain ⟨q, hq, h⟩ := H.adjust_first p d le_rfl
  exact ⟨q, hq, fun α j => h α j j.isLt⟩

end Chowla.OrbitReduction.Grid

end

/-! ## A common integral step along every adapted basis direction

When replacing the given rational basis by an adapted one, clear the finitely
many rational change-of-basis entries with one positive integer. Only the
inner grid of the input lattice is needed.
-/

section

open Module OAI.Erdos3
open scoped TensorProduct
namespace Chowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s d l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

/-- Grid denominator incorporating the coordinate change between the two bases. -/
def gridStep (b : Basis (Fin d) ℚ L) (l : ℕ) : ℕ :=
  l * arrayDenominator (fun ji : Fin d × ι => e.repr (b ji.1) ji.2)

theorem axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ), (⟨((n : ℚ) * (B : ℚ)) • b j⟩ : F.Group) ∈ Γ := by
  classical
  let q : Fin d × ι → ℚ := fun ji => e.repr (b ji.1) ji.2
  refine ⟨Nat.mul_pos hl (arrayDenominator_pos q), ?_⟩
  intro j n
  apply (bchSubgroupCoordinates_repr e Γ _).mp
  apply hin
  refine ⟨fun i => n * clearedArray q (j, i), ?_⟩
  funext i
  change e.equivFun (((n : ℚ) * ((l * arrayDenominator q : ℕ) : ℚ)) • b j) i = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply,
    Int.cast_mul, clearedArray_cast, Nat.cast_mul]
  change _ = l * ((n : ℚ) * ((arrayDenominator q : ℚ) * e.repr (b j) i))
  ring

theorem real_axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B : ℝ := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ),
      (⟨((n : ℝ) * B) • (b.baseChange ℝ) j⟩ : F.realification.Group) ∈
        Γ.map NilpotentLieBCHGroup.realificationHom := by
  let B := gridStep e b l
  obtain ⟨hB, h⟩ := axes F e Γ hl hin b
  refine ⟨Nat.cast_pos.mpr hB, ?_⟩
  intro j n
  refine ⟨_, h j n, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change rationalLieInclusion (((n : ℚ) * (B : ℚ)) • b j) = ((n : ℝ) * (B : ℝ)) • (b.baseChange ℝ) j
  rw [map_smul, ← algebraMap_smul ℝ ((n : ℚ) * (B : ℚ))]
  simp only [map_mul, map_intCast, map_natCast, rationalLieInclusion_apply,
    Basis.baseChange_apply]

omit [Fintype ι] in
theorem real_layer (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) (k : ℕ) :
    (F.realLayer k).toSubmodule = Submodule.span ℝ ((b.baseChange ℝ) '' {j | k ≤ ω j}) := by
  change (F.layer k).baseChange ℝ = _
  rw [h, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext j
  exact (Basis.baseChange_apply ℝ b j).symm

theorem grid_for_basis (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ) (hsort : Monotone ω)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) :
    Grid F.realification (b.baseChange ℝ) (Γ.map NilpotentLieBCHGroup.realificationHom)
      ω (gridStep e b l) := by
  obtain ⟨hB, hstep⟩ := real_axes F e Γ hl hin b
  refine ⟨hB, hsort, ?_, ?_, hstep⟩
  · intro j t
    change t • (b.baseChange ℝ) j ∈ (F.realLayer (ω j)).toSubmodule
    rw [real_layer F b ω h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp, rfl⟩)
  · intro k j hj v hv
    change v ∈ (F.realLayer k).toSubmodule at hv
    rw [real_layer F b ω h, (b.baseChange ℝ).mem_span_image] at hv
    by_contra hne
    exact (not_le_of_gt hj) (hv (Finsupp.mem_support_iff.mpr hne))

theorem exists_grid (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ) (B : ℝ),
      Grid F.realification (b.baseChange ℝ)
        (Γ.map NilpotentLieBCHGroup.realificationHom) ω B := by
  let : FiniteDimensional ℚ L := Module.Finite.of_basis e
  obtain ⟨b, ω, hsort, _, h⟩ := F.exists_sorted_adapted_basis
  exact ⟨b, ω, _, grid_for_basis F e Γ hl hin b ω hsort h⟩

end Chowla.OrbitReduction

end

/-! ## Uniform reduction for polynomial orbits in a rational filtered group

The bound depends only on the original rational model and its inner grid.
It is independent of the number of parameters and their weights.
-/

section

open Module Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

theorem basis_transfer {ι κ M : Type*} [Finite ι] [Finite κ] [AddCommGroup M]
    [Module ℝ M] (b : Basis κ ℝ M) (e : Basis ι ℝ M) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : M, (∀ j, |b.repr v j| ≤ B) → ∀ i, |e.repr v i| ≤ C := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  classical
  let f : ι → ℝ := fun i => ∑ j, B * |e.repr (b j) i|
  have hp (i : ι) : 0 ≤ f i :=
    sum_nonneg (fun j _ => mul_nonneg hB.le (abs_nonneg _))
  have hsum := sum_nonneg (s := univ) (fun i _ => hp i)
  refine ⟨1 + ∑ i, f i, by linarith, ?_⟩
  intro v h i
  have hu : f i ≤ ∑ k, f k := single_le_sum (fun k _ => hp k) (mem_univ i)
  refine le_trans ?_ (show f i ≤ 1 + ∑ k, f k by linarith)
  change |e.coord i v| ≤ f i
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

/-- Right multiplication by integer-valued polynomial corrections produces
a representative with every logarithmic coefficient in a fixed box. -/
theorem exists_bounded_representative (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : Type*} (w : σ → ℕ) (p : F.realification.PolynomialOrbit w),
      ∃ q : F.realification.PolynomialOrbit w,
        Same (Γ.map NilpotentLieBCHGroup.realificationHom) q p ∧
          ∀ α i, |(e.baseChange ℝ).repr (coefficients q.log α) i| ≤ C := by
  obtain ⟨b, ω, B, h⟩ := exists_grid F e Γ hl hin
  obtain ⟨C, hC, hv⟩ := basis_transfer (b.baseChange ℝ) (e.baseChange ℝ) h.pos
  refine ⟨C, hC, ?_⟩
  intro σ w p
  obtain ⟨q, hq, hq'⟩ := h.reduce p
  exact ⟨q, hq, fun α => hv _ (hq' α)⟩

end Chowla.OrbitReduction

end

open Module OAI.Erdos3
namespace Chowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

theorem reduction (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    OrbitNet.Reduction F.realification (Γ.map NilpotentLieBCHGroup.realificationHom)
      (e.baseChange ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_bounded_representative F e Γ hl hin
  refine ⟨C, hC, ?_⟩
  intro g
  obtain ⟨g', hg', hb⟩ := h (fun _ : Unit => 1) g
  exact ⟨g', fun t => hg' (fun _ => t), hb⟩

end Chowla.OrbitReduction
