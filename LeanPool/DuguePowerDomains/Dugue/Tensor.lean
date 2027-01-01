/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Block
public import LeanPool.DuguePowerDomains.Dugue.Geometry

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Products in disjoint variables

Binary tensor products preserve all block axioms and intersect pass sets.
Iteration yields exact finite product coefficients in additive coordinates.
-/

open MvPowerSeries Finset Set

noncomputable section

namespace Dugue

/-- Internal component of the Dugué power-domain formalization. -/
local instance instFintypeOfFinite {α : Type} [Finite α] : Fintype α := Fintype.ofFinite α

variable {d : ℕ} {σ τ : Type}

/-- Splitting a multi-index on disjoint variable sets. -/
abbrev splitIndex : (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp

/-- Series product using disjoint variable sets. -/
def tensorSeries (A : MvPowerSeries σ ℝ) (B : MvPowerSeries τ ℝ) :
    MvPowerSeries (σ ⊕ τ) ℝ :=
  fun w => coeff (splitIndex w).1 A * coeff (splitIndex w).2 B

theorem coeff_tensor (A : MvPowerSeries σ ℝ) (B : MvPowerSeries τ ℝ) (w : σ ⊕ τ →₀ ℕ) :
    coeff w (tensorSeries A B) = coeff (splitIndex w).1 A * coeff (splitIndex w).2 B := rfl

theorem coeff_tensor_pair (A : MvPowerSeries σ ℝ) (B : MvPowerSeries τ ℝ)
    (x : σ →₀ ℕ) (y : τ →₀ ℕ) :
    coeff (splitIndex.symm (x, y)) (tensorSeries A B) = coeff x A * coeff y B := by
  rw [coeff_tensor, AddEquiv.apply_symm_apply]

theorem tensor_one :
    tensorSeries (1 : MvPowerSeries σ ℝ) (1 : MvPowerSeries τ ℝ) = 1 := by
  classical
  ext w
  rw [coeff_tensor, coeff_one, coeff_one, coeff_one]
  have he : w = 0 ↔ (splitIndex w).1 = 0 ∧ (splitIndex w).2 = 0 := by
    rw [← splitIndex.injective.eq_iff, map_zero, Prod.mk.injEq]
    rfl
  simp only [he, ite_mul, one_mul, zero_mul, ite_and]

theorem tensor_mul (A C : MvPowerSeries σ ℝ) (B D : MvPowerSeries τ ℝ) :
    tensorSeries (A*C) (B*D) = tensorSeries A B * tensorSeries C D := by
  classical
  ext w
  rw [coeff_tensor, coeff_mul, coeff_mul, coeff_mul, Finset.sum_mul_sum]
  let e : (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ) := splitIndex
  let f (z : ((σ →₀ ℕ) × (σ →₀ ℕ)) × ((τ →₀ ℕ) × (τ →₀ ℕ))) :=
    coeff z.1.1 A * coeff z.1.2 C * (coeff z.2.1 B * coeff z.2.2 D)
  symm
  refine Eq.trans ?_ (Finset.sum_product (antidiagonal (e w).1)
    (antidiagonal (e w).2) f)
  refine Finset.sum_equiv
    ((Equiv.prodCongr e.toEquiv e.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)) ?_ ?_
  · intro z
    rw [mem_product, mem_antidiagonal, mem_antidiagonal, mem_antidiagonal,
      ← e.injective.eq_iff, map_add, Prod.ext_iff]
    rfl
  · intro z _
    rw [coeff_tensor, coeff_tensor]
    exact mul_mul_mul_comm _ _ _ _

theorem tensor_mass {A : MvPowerSeries σ ℝ} {B : MvPowerSeries τ ℝ}
    (ha : HasSum (fun k => coeff k A) 1) (hb : HasSum (fun k => coeff k B) 1) :
    HasSum (fun k => coeff k (tensorSeries A B)) 1 := by
  have hm := ha.mul hb (ha.summable.norm.mul_norm hb.summable.norm).of_norm
  rw [one_mul] at hm
  let e : (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ) := splitIndex
  have h := e.toEquiv.hasSum_iff.mpr hm
  exact h

theorem CoeffNonneg.tensor {A : MvPowerSeries σ ℝ} {B : MvPowerSeries τ ℝ}
    (ha : CoeffNonneg A) (hb : CoeffNonneg B) : CoeffNonneg (tensorSeries A B) :=
  fun _ => mul_nonneg (ha _) (hb _)

theorem EntireCoeffs.tensor [Finite σ] [Finite τ]
    {A : MvPowerSeries σ ℝ} {B : MvPowerSeries τ ℝ}
    (ha : EntireCoeffs A) (hb : EntireCoeffs B) : EntireCoeffs (tensorSeries A B) := by
  intro R hR
  have hs := (ha R hR).mul_of_nonneg (hb R hR) (fun _ => by positivity) (fun _ => by positivity)
  let e : (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ) := splitIndex
  refine (e.toEquiv.summable_iff.mpr hs).congr fun w => ?_
  have hd : w.sum (fun _ k => k) =
      (e w).1.sum (fun _ k => k) + (e w).2.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  simp only [Function.comp_apply, coeff_tensor, abs_mul, hd, pow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- Independent product of two whole blocks. -/
def Block.tensor [Fintype σ] [Fintype τ] (A : Block d σ) (B : Block d τ) :
    Block d (σ ⊕ τ) where
  a q := tensorSeries (A.a q) (B.a q)
  zero := by rw [A.zero, B.zero, tensor_one]
  add q t := by rw [A.add, B.add, tensor_mul]
  mass q := tensor_mass (A.mass q) (B.mass q)
  pos q := by
    rw [coeff_tensor, map_zero]
    exact mul_pos (A.pos q) (B.pos q)
  cont k := (A.cont _).mul (B.cont _)
  major K hK := by
    obtain ⟨G, hg, hge, hgk⟩ := A.major K hK
    obtain ⟨H, hh, hhe, hhk⟩ := B.major K hK
    refine ⟨_, hg.tensor hh, hge.tensor hhe, fun q hq k => ?_⟩
    rw [coeff_tensor, coeff_tensor, abs_mul]
    exact mul_le_mul (hgk _ hq _) (hhk _ hq _) (abs_nonneg _) (hg _)

/-- A failure in one factor remains visible by using degree zero in the other. -/
theorem Block.pass_tensor [Fintype σ] [Fintype τ] (A : Block d σ) (B : Block d τ) :
    (A.tensor B).pass = A.pass ∩ B.pass := by
  ext q
  change CoeffNonneg (tensorSeries (A.a q) (B.a q)) ↔
    CoeffNonneg (A.a q) ∧ CoeffNonneg (B.a q)
  constructor
  · intro h
    constructor
    · intro w
      have hx := h (splitIndex.symm (w, 0))
      rw [coeff_tensor_pair] at hx
      exact nonneg_of_mul_nonneg_left hx (B.pos q)
    · intro w
      have hx := h (splitIndex.symm (0, w))
      rw [coeff_tensor_pair] at hx
      exact nonneg_of_mul_nonneg_right hx (A.pos q)
  · exact fun h => h.1.tensor h.2

/-- The product of zero copies has one atom on the empty set of variables. -/
def Block.empty (d : ℕ) : Block d Empty where
  a _ := 1
  zero := rfl
  add _ _ := (one_mul _).symm
  mass _ := by
    classical
    simpa only [coeff_one] using (hasSum_ite_eq (0 : Empty →₀ ℕ) (1 : ℝ))
  pos _ := by rw [coeff_zero_one]; exact zero_lt_one
  cont _ := continuous_const
  major _ _ := by
    have he (w : Empty →₀ ℕ) : coeff w (1 : MvPowerSeries Empty ℝ) = 1 := by
      rw [Subsingleton.elim w 0, coeff_zero_one]
    exact ⟨1, fun w => (he w).symm ▸ zero_le_one, fun _ _ => (hasSum_fintype _).summable,
      fun _ _ w => by simp [he w]⟩

theorem Block.pass_empty (d : ℕ) : (Block.empty d).pass = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q w
  change 0 ≤ coeff w (1 : MvPowerSeries Empty ℝ)
  rw [Subsingleton.elim w 0, coeff_zero_one]
  exact zero_le_one

/-- Internal component of the Dugué power-domain formalization. -/
def finSplit (n : ℕ) (M : Type) [AddCommMonoid M] :
    (Fin (n + 1) → M) ≃+ M × (Fin n → M) where
  toEquiv := (Fin.consEquiv fun _ => M).symm
  map_add' _ _ := rfl

/-- An explicit additive identification of the multi-index semigroup of the
product with tuples of individual multi-indices. -/
theorem Block.copies [Finite σ] (A : Block d σ) (n : ℕ) :
    ∃ (τ : Type) (_ : Fintype τ) (B : Block d τ)
      (e : (Fin n → (σ →₀ ℕ)) ≃+ (τ →₀ ℕ)),
      (∀ q w, coeff (e w) (B.a q) = ∏ i, coeff (w i) (A.a q)) ∧ A.pass ⊆ B.pass := by
  induction n with
  | zero =>
    refine ⟨Empty, inferInstance, Block.empty d, AddEquiv.ofUnique, ?_, ?_⟩
    · intro q w
      rw [Subsingleton.elim (AddEquiv.ofUnique w : Empty →₀ ℕ) 0, Finset.prod_of_isEmpty]
      exact coeff_zero_one
    · rw [Block.pass_empty]
      exact Set.subset_univ _
  | succ n ih =>
    obtain ⟨τ, hτ, B, e, he, hp⟩ := ih
    let e' : (Fin (n+1) → σ →₀ ℕ) ≃+ (σ ⊕ τ →₀ ℕ) :=
      ((finSplit n _).trans ((AddEquiv.refl _).prodCongr e)).trans splitIndex.symm
    refine ⟨σ ⊕ τ, inferInstance, A.tensor B, e', ?_, ?_⟩
    · intro q w
      change coeff (splitIndex.symm (w 0, e (fun i => w i.succ))) (tensorSeries (A.a q) (B.a q)) = _
      rw [coeff_tensor_pair, he, Fin.prod_univ_succ]
    · rw [Block.pass_tensor]
      exact Set.subset_inter (Set.Subset.refl _) hp

/-- Linear change of the block's parameter coordinates. -/
def Block.precomp (A : Block d σ) (π : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) : Block d σ where
  a q := A.a (π q)
  zero := by rw [map_zero, A.zero]
  add q t := by rw [map_add, A.add]
  mass q := A.mass _
  pos q := A.pos _
  cont k := (A.cont k).comp π.continuous
  major K hK := by
    obtain ⟨G, hg, he, hm⟩ := A.major _ (hK.image π.continuous)
    exact ⟨G, hg, he, fun q hq => hm _ (Set.mem_image_of_mem π hq)⟩

theorem Block.closed_pass (A : Block d σ) : IsClosed A.pass := by
  simp only [pass, CoeffNonneg, Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le continuous_const (A.cont k)

theorem Block.add_pass (A : Block d σ) {x y} (hx : x ∈ A.pass) (hy : y ∈ A.pass) :
    x + y ∈ A.pass := by
  change CoeffNonneg (A.a (x+y))
  rw [A.add]
  exact CoeffNonneg.mul hx hy

/-- Every required closure property follows from the block axioms.
The only extra input here is realizability of a linear halfspace. -/
theorem finitePass_family (half : ∀ h : (Fin d → ℝ) →L[ℝ] ℝ, FinitePass {x | 0 ≤ h x}) :
    PassFamily (@FinitePass d) where
  closed := by
    rintro _ ⟨σ, _, A, rfl⟩
    exact A.closed_pass
  add := by
    rintro _ ⟨σ, _, A, rfl⟩
    exact fun hx hy => A.add_pass hx hy
  univ := ⟨Empty, inferInstance, Block.empty d, (Block.pass_empty d).symm⟩
  inter := by
    rintro _ _ ⟨σ, hσ, A, rfl⟩ ⟨τ, hτ, B, rfl⟩
    exact ⟨σ ⊕ τ, inferInstance, A.tensor B, (A.pass_tensor B).symm⟩
  halfspace := half
  preimage := by
    rintro π _ ⟨σ, hσ, A, rfl⟩
    exact ⟨σ, hσ, A.precomp π, rfl⟩

end Dugue
